module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_24489.TrigSums
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recursive Formulas and Half-Interval Algebraic Identities for Explicit Area Sums

This module establishes the order-reducing recurrences for the closed-form trigonometric sums
`sinAreaFormulaOdd`, `cosAreaFormulaOdd`, `sinAreaFormulaEven`, and `cosAreaFormulaEven` via
termwise differentiation, trigonometric power reductions, the fundamental theorem of calculus,
and reduction formulas for integrals of powers of sine and cosine. It also proves the half-point
and reflection algebraic identities used to relate $[1/2, 1]$-interval limits to $[0, 1/2]$ values
and to recover the explicit modulo-$4$ sums at $\rho = 1$.

## Main declarations

* `sinAreaFormulaOdd_rec`, `cosAreaFormulaOdd_rec`, `sinAreaFormulaEven_rec`,
  `cosAreaFormulaEven_rec`: order-$2$ recurrences for the explicit area sum formulas ($n \ge 3$).
* `sinHalfLimitOdd_eq_sub`, `cosHalfLimitOdd_eq_sub`: algebraic identification of the odd-$n$
  asymptotic half-interval limit sums with $I_{n, 1/2} - I_{n, 1 - \rho}$ and
  $J_{n, 1/2} - J_{n, 1 - \rho}$.
* `sinAreaFormulaOdd_one_half_eq_cosAreaFormulaOdd_one_half`,
  `sinAreaFormulaEven_one_half_eq_cosAreaFormulaEven_one_half`: coincidence of the sine and cosine
  explicit area sums at $\rho = 1 / 2$.
* `two_mul_sinAreaFormulaOdd_one_half`,
  `two_mul_sinAreaFormulaEven_one_half_mod_four_eq_two`,
  `two_mul_sinAreaFormulaEven_one_half_mod_four_eq_zero`: explicit modulo-$4$ formulas for twice
  the half-point area sums.

## Source correspondence

Formalized from `arXiv:2607.24489v1`:

* Section 4 (proof of ): `sinAreaFormulaOdd_rec`, `cosAreaFormulaOdd_rec`,
  `sinAreaFormulaEven_rec`, `cosAreaFormulaEven_rec`.
* Section 5 (proof of , odd-$n$ algebraic matching): `sinHalfLimitOdd_eq_sub`,
  `cosHalfLimitOdd_eq_sub`.
* Section 1 and Section 5.1 (special case $I_{n, 1} = J_{n, 1}$ and Dombrowski--Dresden sums):
  `sinAreaFormulaOdd_one_half_eq_cosAreaFormulaOdd_one_half`,
  `sinAreaFormulaEven_one_half_eq_cosAreaFormulaEven_one_half`,
  `two_mul_sinAreaFormulaOdd_one_half`,
  `two_mul_sinAreaFormulaEven_one_half_mod_four_eq_two`,
  `two_mul_sinAreaFormulaEven_one_half_mod_four_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open MeasureTheory
open scoped BigOperators

/-! ### Power-of-two, sign, and central binomial helpers -/

private lemma two_zpow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma two_zpow_sub_two {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ (n - 1) / 2 := by
  rw [show (n : ℤ) - 2 = ((n - 1 : ℕ) : ℤ) - 1 by omega,
    zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one]

private lemma two_zpow_sub_three {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 3) = (2 : ℝ) ^ (n - 1) / 4 := by
  rw [show (n : ℤ) - 3 = ((n - 1 : ℕ) : ℤ) - 2 by omega,
    zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast]
  norm_num

private lemma two_zpow_sub_four {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 4) = (2 : ℝ) ^ (n - 1) / 8 := by
  rw [show (n : ℤ) - 4 = ((n - 1 : ℕ) : ℤ) - 3 by omega,
    zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast]
  norm_num

private lemma neg_one_pow_odd_succ_half {n : ℕ} (hn : Odd n) :
    (-1 : ℝ) ^ ((n + 1) / 2) = -((-1 : ℝ) ^ ((n - 1) / 2)) := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 - 1) / 2 = k by omega, pow_succ]
  ring

private lemma neg_one_pow_even_pred_half {n : ℕ} (hn₀ : 0 < n) (hn : Even n) :
    (-1 : ℝ) ^ ((n - 2) / 2) = -((-1 : ℝ) ^ (n / 2)) := by
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [show (k + 1 + (k + 1) - 2) / 2 = k by omega, show (k + 1 + (k + 1)) / 2 = k + 1 by omega,
    pow_succ]
  ring

private lemma choose_half_div_two_pow_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) :
    (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n =
      ((n : ℝ) - 1) / (n : ℝ) * (((n - 2).choose ((n - 2) / 2) : ℝ) / (2 : ℝ) ^ (n - 2)) := by
  obtain ⟨s, rfl⟩ := hn
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  rw [show r + 1 + (r + 1) = 2 * r + 2 by omega, show (2 * r + 2) / 2 = r + 1 by omega,
    show 2 * r + 2 - 2 = 2 * r by omega, show (2 * r) / 2 = r by omega]
  have hnat : (2 * r + 2).choose (r + 1) * (r + 1) = 2 * ((2 * r + 1) * (2 * r).choose r) := by
    calc
      (2 * r + 2).choose (r + 1) * (r + 1)
          = (2 * r + 2) * (2 * r + 1).choose r := (Nat.add_one_mul_choose_eq (2 * r + 1) r).symm
      _ = 2 * ((2 * r + 1).choose (r + 1) * (r + 1)) := by rw [← Nat.choose_symm_half r]; ring
      _ = 2 * ((2 * r + 1) * (2 * r).choose r) := by rw [← Nat.add_one_mul_choose_eq (2 * r) r]
  have hreal : ((2 * r + 2).choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
      2 * ((2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ)) := by exact_mod_cast hnat
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (2 * r) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [show (2 : ℝ) ^ (2 * r + 2) = 4 * (2 : ℝ) ^ (2 * r) by rw [pow_add]; norm_num; ring,
    show ((2 * r + 2 : ℕ) : ℝ) = 2 * ((r : ℝ) + 1) by push_cast; ring]
  field_simp [hr1, h2pow]
  linear_combination 2 * hreal

/-! ### Harmonic finite-sum building blocks and calculus helpers -/

private def altBinom (n m : ℕ) : ℝ := (-1 : ℝ) ^ m * (n.choose m : ℝ)

private def plainBinom (n m : ℕ) : ℝ := (n.choose m : ℝ)

private noncomputable def sumSinSq (n N : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Iic N,
    w m * (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * θ) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2)

private noncomputable def sumOneSubCosSq (n N : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Iic N,
    w m * ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * θ)) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2)

private noncomputable def sumCosDiv (n N : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Iic N,
    w m * (Real.cos (((n : ℝ) - 2 * (m : ℝ)) * θ) / ((n : ℝ) - 2 * (m : ℝ)))

private noncomputable def sumSinDiv (n N : ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Iic N,
    w m * (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * θ) / ((n : ℝ) - 2 * (m : ℝ)))

private lemma sumSinSq_zero (n N : ℕ) (w : ℕ → ℝ) : sumSinSq n N w 0 = 0 := by simp [sumSinSq]

private lemma sumOneSubCosSq_zero (n N : ℕ) (w : ℕ → ℝ) : sumOneSubCosSq n N w 0 = 0 := by
  simp [sumOneSubCosSq]

private lemma sumSinDiv_zero (n N : ℕ) (w : ℕ → ℝ) : sumSinDiv n N w 0 = 0 := by simp [sumSinDiv]

private lemma continuous_sumCosDiv (n N : ℕ) (w : ℕ → ℝ) : Continuous (sumCosDiv n N w) := by
  unfold sumCosDiv; fun_prop

private lemma continuous_sumSinDiv (n N : ℕ) (w : ℕ → ℝ) : Continuous (sumSinDiv n N w) := by
  unfold sumSinDiv; fun_prop

private lemma sub_two_mul_ne_zero {n N m : ℕ} (hN : 2 * N < n) (hm : m ∈ Finset.Iic N) :
    (n : ℝ) - 2 * (m : ℝ) ≠ 0 := by
  have hlt : 2 * (m : ℝ) < (n : ℝ) := by
    exact_mod_cast (by simp only [Finset.mem_Iic] at hm; omega : 2 * m < n)
  linarith

private lemma hasDerivAt_linear_freq (n m : ℕ) (θ : ℝ) :
    HasDerivAt (fun y ↦ ((n : ℝ) - 2 * (m : ℝ)) * y) ((n : ℝ) - 2 * (m : ℝ)) θ := by
  simpa using (hasDerivAt_id θ).const_mul ((n : ℝ) - 2 * (m : ℝ))

private lemma hasDerivAt_sumSinSq {n N : ℕ} (hN : 2 * N < n) (w : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (sumSinSq n N w) (sumCosDiv n N w θ) θ := by
  unfold sumSinSq sumCosDiv
  refine HasDerivAt.fun_sum fun m hm ↦ (HasDerivAt.congr_deriv
    ((hasDerivAt_linear_freq n m θ).sin.div_const (((n : ℝ) - 2 * (m : ℝ)) ^ 2)) ?_).const_mul _
  have hc := sub_two_mul_ne_zero hN hm
  field_simp [hc]

private lemma hasDerivAt_sumOneSubCosSq {n N : ℕ} (hN : 2 * N < n) (w : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (sumOneSubCosSq n N w) (sumSinDiv n N w θ) θ := by
  unfold sumOneSubCosSq sumSinDiv
  refine HasDerivAt.fun_sum fun m hm ↦ (HasDerivAt.congr_deriv
    (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_linear_freq n m θ).cos).div_const
      (((n : ℝ) - 2 * (m : ℝ)) ^ 2)) ?_).const_mul _
  have hc := sub_two_mul_ne_zero hN hm
  field_simp [hc]; ring

private lemma hasDerivAt_sumCosDiv {n N : ℕ} (hN : 2 * N < n) (w : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (sumCosDiv n N w)
      (-(∑ m ∈ Finset.Iic N, w m * Real.sin (((n : ℝ) - 2 * (m : ℝ)) * θ))) θ := by
  unfold sumCosDiv
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun m hm ↦ ?_
  have hc := sub_two_mul_ne_zero hN hm
  have hd : HasDerivAt
      (fun y ↦ Real.cos (((n : ℝ) - 2 * (m : ℝ)) * y) / ((n : ℝ) - 2 * (m : ℝ)))
      (-Real.sin (((n : ℝ) - 2 * (m : ℝ)) * θ)) θ := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_linear_freq n m θ).cos.div_const _) ?_
    field_simp [hc]
  simpa [mul_neg] using hd.const_mul (w m)

private lemma hasDerivAt_sumSinDiv {n N : ℕ} (hN : 2 * N < n) (w : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (sumSinDiv n N w)
      (∑ m ∈ Finset.Iic N, w m * Real.cos (((n : ℝ) - 2 * (m : ℝ)) * θ)) θ := by
  unfold sumSinDiv
  refine HasDerivAt.fun_sum fun m hm ↦ (HasDerivAt.congr_deriv
    ((hasDerivAt_linear_freq n m θ).sin.div_const _) ?_).const_mul _
  have hc := sub_two_mul_ne_zero hN hm
  field_simp [hc]

private lemma sub_eq_integral_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (a b : ℝ) :
    f b - f a = ∫ y in a..b, f' y :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hf y)
    (hf'.intervalIntegrable a b)).symm

private lemma eq_add_of_hasDerivAt {f g h f' g' h' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hg : ∀ y, HasDerivAt g (g' y) y)
    (hh : ∀ y, HasDerivAt h (h' y) y) (hf' : Continuous f')
    (heq : ∀ y, f' y = g' y + h' y) (h0 : f 0 = g 0 + h 0) (θ : ℝ) :
    f θ = g θ + h θ := by
  have h1 := sub_eq_integral_of_hasDerivAt hf hf' 0 θ
  have h2 := sub_eq_integral_of_hasDerivAt (fun y ↦ heq y ▸ (hg y).fun_add (hh y)) hf' 0 θ
  linarith

private lemma hasDerivAt_const_sin_pow {n : ℕ} (hn : 1 ≤ n) (c y : ℝ) :
    HasDerivAt (fun t ↦ c / (Real.pi * (n : ℝ) ^ 2) * Real.sin t ^ n)
      (c / (Real.pi * (n : ℝ)) * (Real.sin y ^ (n - 1) * Real.cos y)) y := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine HasDerivAt.congr_deriv
    (((Real.hasDerivAt_sin y).pow n).const_mul (c / (Real.pi * (n : ℝ) ^ 2))) ?_
  simp only [div_eq_mul_inv, mul_inv]
  have hcan : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ = (n : ℝ)⁻¹ := by field_simp [hn0]
  linear_combination c * Real.pi⁻¹ * (Real.sin y ^ (n - 1) * Real.cos y) * hcan

private lemma hasDerivAt_const_one_sub_cos_pow {n : ℕ} (hn : 1 ≤ n) (c y : ℝ) :
    HasDerivAt (fun t ↦ c / (Real.pi * (n : ℝ) ^ 2) * (1 - Real.cos t ^ n))
      (c / (Real.pi * (n : ℝ)) * (Real.cos y ^ (n - 1) * Real.sin y)) y := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine HasDerivAt.congr_deriv
    (((hasDerivAt_const y (1 : ℝ)).sub ((Real.hasDerivAt_cos y).pow n)).const_mul
      (c / (Real.pi * (n : ℝ) ^ 2))) ?_
  simp only [div_eq_mul_inv, mul_inv]
  have hcan : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ = (n : ℝ)⁻¹ := by field_simp [hn0]
  linear_combination c * Real.pi⁻¹ * (Real.cos y ^ (n - 1) * Real.sin y) * hcan

private lemma integral_sin_pow_rec {n : ℕ} (hn3 : 3 ≤ n) (a b : ℝ) :
    (∫ y in a..b, Real.sin y ^ n) =
      (Real.sin a ^ (n - 1) * Real.cos a - Real.sin b ^ (n - 1) * Real.cos b) / (n : ℝ) +
        ((n : ℝ) - 1) / (n : ℝ) * ∫ y in a..b, Real.sin y ^ (n - 2) := by
  have h := integral_sin_pow (a := a) (b := b) (n - 2)
  have hsub := Nat.cast_sub (R := ℝ) (by omega : 2 ≤ n)
  simpa only [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega,
    show ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) by rw [hsub]; push_cast; ring,
    show ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 by rw [hsub]; push_cast; ring] using h

private lemma integral_cos_pow_rec {n : ℕ} (hn3 : 3 ≤ n) (a b : ℝ) :
    (∫ y in a..b, Real.cos y ^ n) =
      (Real.cos b ^ (n - 1) * Real.sin b - Real.cos a ^ (n - 1) * Real.sin a) / (n : ℝ) +
        ((n : ℝ) - 1) / (n : ℝ) * ∫ y in a..b, Real.cos y ^ (n - 2) := by
  have h := integral_cos_pow (a := a) (b := b) (n - 2)
  have hsub := Nat.cast_sub (R := ℝ) (by omega : 2 ≤ n)
  simpa only [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega,
    show ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) by rw [hsub]; push_cast; ring,
    show ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 by rw [hsub]; push_cast; ring] using h

private lemma mul_sumSinDiv_eq_integral {n N : ℕ} (hN : 2 * N < n) (c : ℝ) (w : ℕ → ℝ)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hcos : ∀ y, c * ∑ m ∈ Finset.Iic N, w m * Real.cos (((n : ℝ) - 2 * (m : ℝ)) * y) = g y)
    (θ : ℝ) :
    c * sumSinDiv n N w θ = ∫ y in (0 : ℝ)..θ, g y := by
  have hd : ∀ y, HasDerivAt (fun t ↦ c * sumSinDiv n N w t) (g y) y := fun y ↦
    HasDerivAt.congr_deriv ((hasDerivAt_sumSinDiv hN w y).const_mul c) (hcos y)
  have hftc := sub_eq_integral_of_hasDerivAt hd hg 0 θ
  simpa [sumSinDiv_zero] using hftc

/-! ### Trigonometric values at half-integer multiples and reflections -/

private lemma cos_odd_mul_pi_div_two {j : ℕ} (hj : Odd j) :
    Real.cos ((j : ℝ) * (Real.pi / 2)) = 0 := by
  obtain ⟨r, rfl⟩ := hj
  rw [show ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi + Real.pi / 2 by
    push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

private lemma sin_odd_mul_pi_div_two {j : ℕ} (hj : Odd j) :
    Real.sin ((j : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ ((j - 1) / 2) := by
  obtain ⟨r, rfl⟩ := hj
  rw [show ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi + Real.pi / 2 by
    push_cast; ring, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi,
    show (2 * r + 1 - 1) / 2 = r by omega]

private lemma sin_odd_mul_one_sub_pi {j : ℕ} (hj : Odd j) (ρ : ℝ) :
    Real.sin ((j : ℝ) * (1 - ρ) * Real.pi) = Real.sin (ρ * (j : ℝ) * Real.pi) := by
  rw [show (j : ℝ) * (1 - ρ) * Real.pi = (j : ℝ) * Real.pi - ρ * (j : ℝ) * Real.pi by ring,
    Real.sin_nat_mul_pi_sub, hj.neg_one_pow]
  ring

private lemma cos_odd_mul_one_sub_pi {j : ℕ} (hj : Odd j) (ρ : ℝ) :
    Real.cos ((j : ℝ) * (1 - ρ) * Real.pi) = -Real.cos (ρ * (j : ℝ) * Real.pi) := by
  rw [show (j : ℝ) * (1 - ρ) * Real.pi = (j : ℝ) * Real.pi - ρ * (j : ℝ) * Real.pi by ring,
    Real.cos_nat_mul_pi_sub, hj.neg_one_pow]
  ring

private lemma odd_sub_two_mul_of_mem_Iic {n m : ℕ} (hn : Odd n) (hm : m ≤ (n - 1) / 2) :
    Odd (n - 2 * m) ∧ ((n : ℝ) - 2 * (m : ℝ)) = ((n - 2 * m : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := hn
  refine ⟨⟨k - m, by omega⟩, ?_⟩
  rw [Nat.cast_sub (by omega : 2 * m ≤ 2 * k + 1)]
  push_cast
  rfl

private lemma sumCosDiv_pi_div_two_of_odd {n : ℕ} (hn : Odd n) (w : ℕ → ℝ) :
    sumCosDiv n ((n - 1) / 2) w (Real.pi / 2) = 0 := by
  unfold sumCosDiv
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨hj, hcast⟩ := odd_sub_two_mul_of_mem_Iic hn (Finset.mem_Iic.mp hm)
  rw [hcast, cos_odd_mul_pi_div_two hj, zero_div, mul_zero]

/-! ### Group A: Order-2 recurrences for the explicit area formulas -/

private noncomputable def sinOddP (n : ℕ) (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((n - 1) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
    sumSinSq n ((n - 1) / 2) (altBinom n) θ

private noncomputable def sinOddQ (n : ℕ) (ρ θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((n + 1) / 2) * (ρ / (2 : ℝ) ^ ((n : ℤ) - 2)) *
    sumCosDiv n ((n - 1) / 2) (altBinom n) θ

private lemma sinAreaFormulaOdd_eq_add_PQ (n : ℕ) (ρ : ℝ) :
    sinAreaFormulaOdd n ρ = sinOddP n (ρ * Real.pi) + sinOddQ n ρ (ρ * Real.pi) := by
  rw [sinAreaFormulaOdd_def]; unfold sinOddP sinOddQ sumSinSq sumCosDiv altBinom
  congr 2 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;> rw [mul_assoc _ ρ Real.pi]

private lemma sinOdd_sumCosDiv_eq_integral {n : ℕ} (hn : Odd n) (θ : ℝ) :
    (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) * sumCosDiv n ((n - 1) / 2) (altBinom n) θ =
      ∫ y in θ..(Real.pi / 2), Real.sin y ^ n := by
  have hN : 2 * ((n - 1) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hd : ∀ y, HasDerivAt
      (fun t ↦ (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
        sumCosDiv n ((n - 1) / 2) (altBinom n) t) (-(Real.sin y ^ n)) y := fun y ↦ by
    refine HasDerivAt.congr_deriv ((hasDerivAt_sumCosDiv hN (altBinom n) y).const_mul _) ?_
    rw [sin_pow_eq_sum_odd hn y]; unfold altBinom; ring
  have hftc := sub_eq_integral_of_hasDerivAt hd (by fun_prop) θ (Real.pi / 2)
  rw [sumCosDiv_pi_div_two_of_odd hn, mul_zero, intervalIntegral.integral_neg] at hftc
  linarith

/-- Order-$2$ recurrence for `sinAreaFormulaOdd n ρ` when $n \ge 3$ is odd. -/
theorem sinAreaFormulaOdd_rec {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (ρ : ℝ) :
    sinAreaFormulaOdd n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * sinAreaFormulaOdd (n - 2) ρ +
        4 / (Real.pi * (n : ℝ) ^ 2) * Real.sin (ρ * Real.pi) ^ n -
        2 * ρ / (n : ℝ) * Real.sin (ρ * Real.pi) ^ (n - 1) * Real.cos (ρ * Real.pi) := by
  have hn2 : Odd (n - 2) := by obtain ⟨k, rfl⟩ := hn; exact ⟨k - 1, by omega⟩
  have hN : 2 * ((n - 1) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hN2 : 2 * ((n - 2 - 1) / 2) < n - 2 := by obtain ⟨k, rfl⟩ := hn; omega
  have hP' : ∀ {m : ℕ}, Odd m → ∀ y,
      (-1 : ℝ) ^ ((m - 1) / 2) / ((2 : ℝ) ^ ((m : ℤ) - 3) * Real.pi) *
          sumCosDiv m ((m - 1) / 2) (altBinom m) y =
        4 / Real.pi * ∫ t in y..(Real.pi / 2), Real.sin t ^ m := by
    intro m hm y
    have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
    rw [← sinOdd_sumCosDiv_eq_integral hm y, two_zpow_sub_three hm1]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hP : ∀ θ, sinOddP n θ = 4 / (Real.pi * (n : ℝ) ^ 2) * Real.sin θ ^ n +
      ((n : ℝ) - 1) / (n : ℝ) * sinOddP (n - 2) θ :=
    eq_add_of_hasDerivAt (fun y ↦ (hasDerivAt_sumSinSq hN (altBinom n) y).const_mul _)
      (hasDerivAt_const_sin_pow (by omega : 1 ≤ n) 4)
      (fun y ↦ ((hasDerivAt_sumSinSq hN2 (altBinom (n - 2)) y).const_mul _).const_mul _)
      ((continuous_sumCosDiv n ((n - 1) / 2) (altBinom n)).const_mul _)
      (fun y ↦ by
        rw [hP' hn y, hP' hn2 y, integral_sin_pow_rec hn3, Real.cos_pi_div_two]; ring)
      (by simp [sinOddP, sumSinSq_zero, zero_pow (by omega : n ≠ 0)])
  have hQ_eq : ∀ {m : ℕ}, Odd m → ∀ θ,
      sinOddQ m ρ θ = -(2 * ρ) * ∫ y in θ..(Real.pi / 2), Real.sin y ^ m := by
    intro m hm θ
    have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
    unfold sinOddQ
    rw [← sinOdd_sumCosDiv_eq_integral hm θ, neg_one_pow_odd_succ_half hm, two_zpow_sub_two hm1]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hQ : ∀ θ, sinOddQ n ρ θ =
      -(2 * ρ / (n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ) +
        ((n : ℝ) - 1) / (n : ℝ) * sinOddQ (n - 2) ρ θ := fun θ ↦ by
    rw [hQ_eq hn θ, hQ_eq hn2 θ, integral_sin_pow_rec hn3, Real.cos_pi_div_two]; ring
  rw [sinAreaFormulaOdd_eq_add_PQ n ρ, sinAreaFormulaOdd_eq_add_PQ (n - 2) ρ, hP (ρ * Real.pi),
    hQ (ρ * Real.pi)]; ring

private noncomputable def cosOddP (n : ℕ) (θ : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) * sumOneSubCosSq n ((n - 1) / 2) (plainBinom n) θ

private noncomputable def cosOddQ (n : ℕ) (ρ θ : ℝ) : ℝ :=
  -((2 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) * sumSinDiv n ((n - 1) / 2) (plainBinom n) θ)

private lemma cosAreaFormulaOdd_eq_add_PQ (n : ℕ) (ρ : ℝ) :
    cosAreaFormulaOdd n ρ = cosOddP n (ρ * Real.pi) + cosOddQ n ρ (ρ * Real.pi) := by
  rw [cosAreaFormulaOdd_def, sub_eq_add_neg]; unfold cosOddP cosOddQ sumOneSubCosSq sumSinDiv
  unfold plainBinom
  congr 2
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_assoc _ ρ Real.pi]
  · congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_assoc _ ρ Real.pi]

private lemma cosOdd_sumSinDiv_eq_integral {n : ℕ} (hn : Odd n) (θ : ℝ) :
    1 / (2 : ℝ) ^ (n - 1) * sumSinDiv n ((n - 1) / 2) (plainBinom n) θ =
      ∫ y in (0 : ℝ)..θ, Real.cos y ^ n := by
  have hN : 2 * ((n - 1) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  exact mul_sumSinDiv_eq_integral hN _ _ (by fun_prop)
    (fun y ↦ (cos_pow_eq_sum_odd hn y).symm) θ

/-- Order-$2$ recurrence for `cosAreaFormulaOdd n ρ` when $n \ge 3$ is odd. -/
theorem cosAreaFormulaOdd_rec {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (ρ : ℝ) :
    cosAreaFormulaOdd n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * cosAreaFormulaOdd (n - 2) ρ +
        4 / (Real.pi * (n : ℝ) ^ 2) * (1 - Real.cos (ρ * Real.pi) ^ n) -
        (2 * ρ - 1) / (n : ℝ) * Real.cos (ρ * Real.pi) ^ (n - 1) * Real.sin (ρ * Real.pi) := by
  have hn2 : Odd (n - 2) := by obtain ⟨k, rfl⟩ := hn; exact ⟨k - 1, by omega⟩
  have hN : 2 * ((n - 1) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hN2 : 2 * ((n - 2 - 1) / 2) < n - 2 := by obtain ⟨k, rfl⟩ := hn; omega
  have hP' : ∀ {m : ℕ}, Odd m → ∀ y,
      1 / ((2 : ℝ) ^ ((m : ℤ) - 3) * Real.pi) * sumSinDiv m ((m - 1) / 2) (plainBinom m) y =
        4 / Real.pi * ∫ t in (0 : ℝ)..y, Real.cos t ^ m := by
    intro m hm y
    have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
    rw [← cosOdd_sumSinDiv_eq_integral hm y, two_zpow_sub_three hm1]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hP : ∀ θ, cosOddP n θ = 4 / (Real.pi * (n : ℝ) ^ 2) * (1 - Real.cos θ ^ n) +
      ((n : ℝ) - 1) / (n : ℝ) * cosOddP (n - 2) θ :=
    eq_add_of_hasDerivAt (fun y ↦ (hasDerivAt_sumOneSubCosSq hN (plainBinom n) y).const_mul _)
      (hasDerivAt_const_one_sub_cos_pow (by omega : 1 ≤ n) 4)
      (fun y ↦ ((hasDerivAt_sumOneSubCosSq hN2 (plainBinom (n - 2)) y).const_mul _).const_mul _)
      ((continuous_sumSinDiv n ((n - 1) / 2) (plainBinom n)).const_mul _)
      (fun y ↦ by rw [hP' hn y, hP' hn2 y, integral_cos_pow_rec hn3, Real.sin_zero]; ring)
      (by simp [cosOddP, sumOneSubCosSq_zero])
  have hQ_eq : ∀ {m : ℕ}, Odd m → ∀ θ,
      cosOddQ m ρ θ = -(2 * ρ - 1) * ∫ y in (0 : ℝ)..θ, Real.cos y ^ m := by
    intro m hm θ
    have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
    unfold cosOddQ; rw [← cosOdd_sumSinDiv_eq_integral hm θ, two_zpow_sub_one hm1]; ring
  have hQ : ∀ θ, cosOddQ n ρ θ =
      -((2 * ρ - 1) / (n : ℝ) * Real.cos θ ^ (n - 1) * Real.sin θ) +
        ((n : ℝ) - 1) / (n : ℝ) * cosOddQ (n - 2) ρ θ := fun θ ↦ by
    rw [hQ_eq hn θ, hQ_eq hn2 θ, integral_cos_pow_rec hn3, Real.sin_zero]; ring
  rw [cosAreaFormulaOdd_eq_add_PQ n ρ, cosAreaFormulaOdd_eq_add_PQ (n - 2) ρ, hP (ρ * Real.pi),
    hQ (ρ * Real.pi)]; ring

private lemma integral_sin_pow_sub_central_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) (θ : ℝ) :
    (∫ y in (0 : ℝ)..θ, Real.sin y ^ n) - θ * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) =
      -(Real.sin θ ^ (n - 1) * Real.cos θ / (n : ℝ)) +
        ((n : ℝ) - 1) / (n : ℝ) *
          ((∫ y in (0 : ℝ)..θ, Real.sin y ^ (n - 2)) -
            θ * (((n - 2).choose ((n - 2) / 2) : ℝ) / (2 : ℝ) ^ (n - 2))) := by
  rw [integral_sin_pow_rec hn3 0 θ, choose_half_div_two_pow_rec hn hn3, Real.sin_zero,
    zero_pow (by omega : n - 1 ≠ 0)]; ring

private lemma integral_cos_pow_sub_central_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) (θ : ℝ) :
    (∫ y in (0 : ℝ)..θ, Real.cos y ^ n) - θ * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) =
      Real.cos θ ^ (n - 1) * Real.sin θ / (n : ℝ) +
        ((n : ℝ) - 1) / (n : ℝ) *
          ((∫ y in (0 : ℝ)..θ, Real.cos y ^ (n - 2)) -
            θ * (((n - 2).choose ((n - 2) / 2) : ℝ) / (2 : ℝ) ^ (n - 2))) := by
  rw [integral_cos_pow_rec hn3 0 θ, choose_half_div_two_pow_rec hn hn3, Real.sin_zero]; ring

private noncomputable def sinEvenH (n : ℕ) (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((n - 2) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
    sumOneSubCosSq n ((n - 2) / 2) (altBinom n) θ

private noncomputable def sinEvenK (n : ℕ) (ρ θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n / 2) * ((4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1)) *
    sumSinDiv n ((n - 2) / 2) (altBinom n) θ

private lemma sinAreaFormulaEven_eq_add_HK (n : ℕ) (ρ : ℝ) :
    sinAreaFormulaEven n ρ = sinEvenH n (ρ * Real.pi) + sinEvenK n ρ (ρ * Real.pi) := by
  rw [sinAreaFormulaEven_def]; unfold sinEvenH sinEvenK sumOneSubCosSq sumSinDiv altBinom
  congr 2 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;> rw [mul_assoc _ ρ Real.pi]

private lemma sinEven_sumSinDiv_eq_integral {n : ℕ} (hn₀ : 0 < n) (hn : Even n) (θ : ℝ) :
    (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n - 1) * sumSinDiv n ((n - 2) / 2) (altBinom n) θ =
      (∫ y in (0 : ℝ)..θ, Real.sin y ^ n) - θ * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) := by
  have hN : 2 * ((n - 2) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.sin y ^ n) volume 0 θ :=
    (by fun_prop : Continuous (fun y : ℝ ↦ Real.sin y ^ n)).intervalIntegrable 0 θ
  rw [mul_sumSinDiv_eq_integral
      (g := fun y ↦ Real.sin y ^ n - (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) hN _ _ (by fun_prop)
      (fun y ↦ by have h := sin_pow_eq_sum_even hn₀ hn y; unfold altBinom; linarith) θ,
    intervalIntegral.integral_sub hint (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Order-$2$ recurrence for `sinAreaFormulaEven n ρ` when $n \ge 3$ is even. -/
theorem sinAreaFormulaEven_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) (ρ : ℝ) :
    sinAreaFormulaEven n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * sinAreaFormulaEven (n - 2) ρ +
        8 / (Real.pi * (n : ℝ) ^ 2) * Real.sin (ρ * Real.pi) ^ n -
        (4 * ρ - 1) / (n : ℝ) * Real.sin (ρ * Real.pi) ^ (n - 1) * Real.cos (ρ * Real.pi) := by
  have hn₀ : 0 < n := by omega
  have hn2₀ : 0 < n - 2 := by omega
  have hn2 : Even (n - 2) := by obtain ⟨k, rfl⟩ := hn; exact ⟨k - 1, by omega⟩
  have hN : 2 * ((n - 2) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hN2 : 2 * ((n - 2 - 2) / 2) < n - 2 := by obtain ⟨k, rfl⟩ := hn; omega
  have hH' : ∀ {m : ℕ}, 0 < m → Even m → ∀ θ,
      (-1 : ℝ) ^ ((m - 2) / 2) / ((2 : ℝ) ^ ((m : ℤ) - 4) * Real.pi) *
          sumSinDiv m ((m - 2) / 2) (altBinom m) θ =
        -(8 / Real.pi) *
          ((∫ y in (0 : ℝ)..θ, Real.sin y ^ m) - θ * ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m)) := by
    intro m hm₀ hm θ
    rw [← sinEven_sumSinDiv_eq_integral hm₀ hm θ, neg_one_pow_even_pred_half hm₀ hm,
      two_zpow_sub_four (by omega : 1 ≤ m)]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hH : ∀ θ, sinEvenH n θ = 8 / (Real.pi * (n : ℝ) ^ 2) * Real.sin θ ^ n +
      ((n : ℝ) - 1) / (n : ℝ) * sinEvenH (n - 2) θ :=
    eq_add_of_hasDerivAt (fun y ↦ (hasDerivAt_sumOneSubCosSq hN (altBinom n) y).const_mul _)
      (hasDerivAt_const_sin_pow (by omega : 1 ≤ n) 8)
      (fun y ↦ ((hasDerivAt_sumOneSubCosSq hN2 (altBinom (n - 2)) y).const_mul _).const_mul _)
      ((continuous_sumSinDiv n ((n - 2) / 2) (altBinom n)).const_mul _)
      (fun y ↦ by
        rw [hH' hn₀ hn y, hH' hn2₀ hn2 y, integral_sin_pow_sub_central_rec hn hn3 y]; ring)
      (by simp [sinEvenH, sumOneSubCosSq_zero, zero_pow (by omega : n ≠ 0)])
  have hK_eq : ∀ {m : ℕ}, 0 < m → Even m → ∀ θ,
      sinEvenK m ρ θ = (4 * ρ - 1) *
        ((∫ y in (0 : ℝ)..θ, Real.sin y ^ m) - θ * ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m)) := by
    intro m hm₀ hm θ; unfold sinEvenK
    rw [← sinEven_sumSinDiv_eq_integral hm₀ hm θ, two_zpow_sub_one (by omega : 1 ≤ m)]; ring
  have hK : ∀ θ, sinEvenK n ρ θ =
      -((4 * ρ - 1) / (n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ) +
        ((n : ℝ) - 1) / (n : ℝ) * sinEvenK (n - 2) ρ θ := fun θ ↦ by
    rw [hK_eq hn₀ hn θ, hK_eq hn2₀ hn2 θ, integral_sin_pow_sub_central_rec hn hn3 θ]; ring
  rw [sinAreaFormulaEven_eq_add_HK n ρ, sinAreaFormulaEven_eq_add_HK (n - 2) ρ, hH (ρ * Real.pi),
    hK (ρ * Real.pi)]; ring

private noncomputable def cosEvenH (n : ℕ) (θ : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) * sumOneSubCosSq n ((n - 2) / 2) (plainBinom n) θ

private noncomputable def cosEvenK (n : ℕ) (ρ θ : ℝ) : ℝ :=
  -((4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) * sumSinDiv n ((n - 2) / 2) (plainBinom n) θ)

private lemma cosAreaFormulaEven_eq_add_HK (n : ℕ) (ρ : ℝ) :
    cosAreaFormulaEven n ρ = cosEvenH n (ρ * Real.pi) + cosEvenK n ρ (ρ * Real.pi) := by
  rw [cosAreaFormulaEven_def, sub_eq_add_neg]; unfold cosEvenH cosEvenK sumOneSubCosSq sumSinDiv
  unfold plainBinom
  congr 2
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_assoc _ ρ Real.pi]
  · congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_assoc _ ρ Real.pi]

private lemma cosEven_sumSinDiv_eq_integral {n : ℕ} (hn₀ : 0 < n) (hn : Even n) (θ : ℝ) :
    1 / (2 : ℝ) ^ (n - 1) * sumSinDiv n ((n - 2) / 2) (plainBinom n) θ =
      (∫ y in (0 : ℝ)..θ, Real.cos y ^ n) - θ * ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) := by
  have hN : 2 * ((n - 2) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.cos y ^ n) volume 0 θ :=
    (by fun_prop : Continuous (fun y : ℝ ↦ Real.cos y ^ n)).intervalIntegrable 0 θ
  rw [mul_sumSinDiv_eq_integral
      (g := fun y ↦ Real.cos y ^ n - (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) hN _ _ (by fun_prop)
      (fun y ↦ by have h := cos_pow_eq_sum_even hn₀ hn y; unfold plainBinom; linarith) θ,
    intervalIntegral.integral_sub hint (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Order-$2$ recurrence for `cosAreaFormulaEven n ρ` when $n \ge 3$ is even. -/
theorem cosAreaFormulaEven_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) (ρ : ℝ) :
    cosAreaFormulaEven n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * cosAreaFormulaEven (n - 2) ρ +
        8 / (Real.pi * (n : ℝ) ^ 2) * (1 - Real.cos (ρ * Real.pi) ^ n) -
        (4 * ρ - 1) / (n : ℝ) * Real.cos (ρ * Real.pi) ^ (n - 1) * Real.sin (ρ * Real.pi) := by
  have hn₀ : 0 < n := by omega
  have hn2₀ : 0 < n - 2 := by omega
  have hn2 : Even (n - 2) := by obtain ⟨k, rfl⟩ := hn; exact ⟨k - 1, by omega⟩
  have hN : 2 * ((n - 2) / 2) < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hN2 : 2 * ((n - 2 - 2) / 2) < n - 2 := by obtain ⟨k, rfl⟩ := hn; omega
  have hH' : ∀ {m : ℕ}, 0 < m → Even m → ∀ θ,
      1 / ((2 : ℝ) ^ ((m : ℤ) - 4) * Real.pi) * sumSinDiv m ((m - 2) / 2) (plainBinom m) θ =
        8 / Real.pi *
          ((∫ y in (0 : ℝ)..θ, Real.cos y ^ m) - θ * ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m)) := by
    intro m hm₀ hm θ
    rw [← cosEven_sumSinDiv_eq_integral hm₀ hm θ, two_zpow_sub_four (by omega : 1 ≤ m)]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hH : ∀ θ, cosEvenH n θ = 8 / (Real.pi * (n : ℝ) ^ 2) * (1 - Real.cos θ ^ n) +
      ((n : ℝ) - 1) / (n : ℝ) * cosEvenH (n - 2) θ :=
    eq_add_of_hasDerivAt (fun y ↦ (hasDerivAt_sumOneSubCosSq hN (plainBinom n) y).const_mul _)
      (hasDerivAt_const_one_sub_cos_pow (by omega : 1 ≤ n) 8)
      (fun y ↦ ((hasDerivAt_sumOneSubCosSq hN2 (plainBinom (n - 2)) y).const_mul _).const_mul _)
      ((continuous_sumSinDiv n ((n - 2) / 2) (plainBinom n)).const_mul _)
      (fun y ↦ by
        rw [hH' hn₀ hn y, hH' hn2₀ hn2 y, integral_cos_pow_sub_central_rec hn hn3 y]; ring)
      (by simp [cosEvenH, sumOneSubCosSq_zero])
  have hK_eq : ∀ {m : ℕ}, 0 < m → Even m → ∀ θ,
      cosEvenK m ρ θ = -(4 * ρ - 1) *
        ((∫ y in (0 : ℝ)..θ, Real.cos y ^ m) - θ * ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m)) := by
    intro m hm₀ hm θ; unfold cosEvenK
    rw [← cosEven_sumSinDiv_eq_integral hm₀ hm θ, two_zpow_sub_one (by omega : 1 ≤ m)]; ring
  have hK : ∀ θ, cosEvenK n ρ θ =
      -((4 * ρ - 1) / (n : ℝ) * Real.cos θ ^ (n - 1) * Real.sin θ) +
        ((n : ℝ) - 1) / (n : ℝ) * cosEvenK (n - 2) ρ θ := fun θ ↦ by
    rw [hK_eq hn₀ hn θ, hK_eq hn2₀ hn2 θ, integral_cos_pow_sub_central_rec hn hn3 θ]; ring
  rw [cosAreaFormulaEven_eq_add_HK n ρ, cosAreaFormulaEven_eq_add_HK (n - 2) ρ, hH (ρ * Real.pi),
    hK (ρ * Real.pi)]; ring

/-! ### Group B: Half-point evaluations, reflection matching, and modulo-4 sums -/

private lemma sinAreaFormulaOdd_one_half_eq_sum {n : ℕ} (hn : Odd n) :
    sinAreaFormulaOdd n (1 / 2) =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2 := by
  rw [sinAreaFormulaOdd_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ (n - 1) / 2 := Finset.mem_Iic.mp hm
  obtain ⟨hj, hcast⟩ := odd_sub_two_mul_of_mem_Iic hn hm_le
  rw [show ((n : ℝ) - 2 * (m : ℝ)) * (1 / 2) * Real.pi =
    ((n - 2 * m : ℕ) : ℝ) * (Real.pi / 2) by rw [hcast]; ring,
    sin_odd_mul_pi_div_two hj, cos_odd_mul_pi_div_two hj, zero_div, mul_zero, mul_zero, add_zero]
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1 - 2 * m - 1) / 2 = k - m by omega,
    show (2 * k + 1 - 1) / 2 = k by omega]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (k - m) = 1 := by
    rw [← pow_add, ← pow_add, show k + m + (k - m) = 2 * k by omega, pow_mul]; norm_num
  simp only [div_eq_mul_inv]
  linear_combination
    ((2 * k + 1).choose m : ℝ) *
      (((2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℤ) - 3) * Real.pi)⁻¹ *
        ((((2 * k + 1 : ℕ) : ℝ) - 2 * (m : ℝ)) ^ 2)⁻¹) * hsign

private lemma cosAreaFormulaOdd_one_half_eq_sum {n : ℕ} (hn : Odd n) :
    cosAreaFormulaOdd n (1 / 2) =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2 := by
  rw [cosAreaFormulaOdd_def, show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, zero_div, zero_mul,
    sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hj, hcast⟩ := odd_sub_two_mul_of_mem_Iic hn (Finset.mem_Iic.mp hm)
  rw [hcast, show ((n - 2 * m : ℕ) : ℝ) * (1 / 2) * Real.pi =
      ((n - 2 * m : ℕ) : ℝ) * (Real.pi / 2) by ring,
    cos_odd_mul_pi_div_two hj, sub_zero, mul_one_div]

/-- Algebraic identity matching the odd-$n$ asymptotic half-interval sine sum with
`sinAreaFormulaOdd n (1 / 2) - sinAreaFormulaOdd n (1 - ρ)`. -/
theorem sinHalfLimitOdd_eq_sub {n : ℕ} (hn : Odd n) (ρ : ℝ) :
    (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) *
            (4 / (Real.pi * ((n : ℝ) - 2 * (m : ℝ)) ^ 2) *
                ((-1 : ℝ) ^ ((n - 2 * m - 1) / 2) -
                  Real.sin (ρ * ((n : ℝ) - 2 * (m : ℝ)) * Real.pi)) -
              2 * (1 - ρ) / ((n : ℝ) - 2 * (m : ℝ)) *
                Real.cos (ρ * ((n : ℝ) - 2 * (m : ℝ)) * Real.pi)) =
      sinAreaFormulaOdd n (1 / 2) - sinAreaFormulaOdd n (1 - ρ) := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  rw [sinAreaFormulaOdd_def n (1 / 2), sinAreaFormulaOdd_def n (1 - ρ), two_zpow_sub_three hn1,
    two_zpow_sub_two hn1, neg_one_pow_odd_succ_half hn]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hj, hcast⟩ := odd_sub_two_mul_of_mem_Iic hn (Finset.mem_Iic.mp hm)
  rw [show ((n : ℝ) - 2 * (m : ℝ)) * (1 / 2) * Real.pi =
      ((n - 2 * m : ℕ) : ℝ) * (Real.pi / 2) by rw [hcast]; ring,
    sin_odd_mul_pi_div_two hj, cos_odd_mul_pi_div_two hj,
    show ((n : ℝ) - 2 * (m : ℝ)) * (1 - ρ) * Real.pi =
      ((n - 2 * m : ℕ) : ℝ) * (1 - ρ) * Real.pi by rw [hcast],
    sin_odd_mul_one_sub_pi hj ρ, cos_odd_mul_one_sub_pi hj ρ, ← hcast]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Algebraic identity matching the odd-$n$ asymptotic half-interval cosine sum with
`cosAreaFormulaOdd n (1 / 2) - cosAreaFormulaOdd n (1 - ρ)`. -/
theorem cosHalfLimitOdd_eq_sub {n : ℕ} (hn : Odd n) (ρ : ℝ) :
    1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) *
            (-(4 / (Real.pi * ((n : ℝ) - 2 * (m : ℝ)) ^ 2)) *
                Real.cos (ρ * ((n : ℝ) - 2 * (m : ℝ)) * Real.pi) +
              (1 - 2 * ρ) / ((n : ℝ) - 2 * (m : ℝ)) *
                Real.sin (ρ * ((n : ℝ) - 2 * (m : ℝ)) * Real.pi)) =
      cosAreaFormulaOdd n (1 / 2) - cosAreaFormulaOdd n (1 - ρ) := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  rw [cosAreaFormulaOdd_one_half_eq_sum hn, cosAreaFormulaOdd_def n (1 - ρ),
    two_zpow_sub_three hn1, two_zpow_sub_one hn1]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hj, hcast⟩ := odd_sub_two_mul_of_mem_Iic hn (Finset.mem_Iic.mp hm)
  rw [show ((n : ℝ) - 2 * (m : ℝ)) * (1 - ρ) * Real.pi =
      ((n - 2 * m : ℕ) : ℝ) * (1 - ρ) * Real.pi by rw [hcast],
    sin_odd_mul_one_sub_pi hj ρ, cos_odd_mul_one_sub_pi hj ρ, ← hcast]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- For every odd $n$, `sinAreaFormulaOdd n (1 / 2)` coincides with `cosAreaFormulaOdd n (1 / 2)`.
-/
theorem sinAreaFormulaOdd_one_half_eq_cosAreaFormulaOdd_one_half {n : ℕ} (hn : Odd n) :
    sinAreaFormulaOdd n (1 / 2) = cosAreaFormulaOdd n (1 / 2) := by
  rw [sinAreaFormulaOdd_one_half_eq_sum hn, cosAreaFormulaOdd_one_half_eq_sum hn]

private lemma sinAreaFormulaEven_one_half_eq_sum {n : ℕ} (hn₀ : 0 < n) (hn : Even n) :
    sinAreaFormulaEven n (1 / 2) =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (n.choose m : ℝ) *
            ((1 - (-1 : ℝ) ^ ((n - 2 * m) / 2)) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2) := by
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, sinAreaFormulaEven_def,
    show (2 * k + 2 - 2) / 2 = k by omega]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ k := Finset.mem_Iic.mp hm
  have harg : (((2 * k + 2 : ℕ) : ℝ) - 2 * (m : ℝ)) * (1 / 2) * Real.pi =
      ((k + 1 - m : ℕ) : ℝ) * Real.pi := by
    rw [Nat.cast_sub (by omega : m ≤ k + 1)]; push_cast; ring
  rw [harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_div, mul_zero, mul_zero, add_zero,
    show (2 * k + 2 - 2 * m) / 2 = k + 1 - m by omega]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ m * (1 - (-1 : ℝ) ^ (k + 1 - m)) =
      1 - (-1 : ℝ) ^ (k + 1 - m) := by
    rcases Nat.even_or_odd (k + m) with hkm | hkm
    · rw [← pow_add, hkm.neg_one_pow, one_mul]
    · obtain ⟨u, hu⟩ := hkm
      rw [Even.neg_one_pow (n := k + 1 - m) ⟨k - u, by omega⟩, sub_self, mul_zero]
  simp only [div_eq_mul_inv]
  linear_combination
    ((2 * k + 2).choose m : ℝ) *
      (((2 : ℝ) ^ (((2 * k + 2 : ℕ) : ℤ) - 4) * Real.pi)⁻¹ *
        ((((2 * k + 2 : ℕ) : ℝ) - 2 * (m : ℝ)) ^ 2)⁻¹) * hsign

private lemma cosAreaFormulaEven_one_half_eq_sum {n : ℕ} (hn₀ : 0 < n) (hn : Even n) :
    cosAreaFormulaEven n (1 / 2) =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (n.choose m : ℝ) *
            ((1 - (-1 : ℝ) ^ ((n - 2 * m) / 2)) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2) := by
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, cosAreaFormulaEven_def,
    show (2 * k + 2 - 2) / 2 = k by omega]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ k := Finset.mem_Iic.mp hm
  have harg : (((2 * k + 2 : ℕ) : ℝ) - 2 * (m : ℝ)) * (1 / 2) * Real.pi =
      ((k + 1 - m : ℕ) : ℝ) * Real.pi := by
    rw [Nat.cast_sub (by omega : m ≤ k + 1)]; push_cast; ring
  rw [harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_div, mul_zero, mul_zero, sub_zero,
    show (2 * k + 2 - 2 * m) / 2 = k + 1 - m by omega]

/-- For every positive even $n$, `sinAreaFormulaEven n (1 / 2)` coincides with
`cosAreaFormulaEven n (1 / 2)`. -/
theorem sinAreaFormulaEven_one_half_eq_cosAreaFormulaEven_one_half {n : ℕ} (hn₀ : 0 < n)
    (hn : Even n) :
    sinAreaFormulaEven n (1 / 2) = cosAreaFormulaEven n (1 / 2) := by
  rw [sinAreaFormulaEven_one_half_eq_sum hn₀ hn, cosAreaFormulaEven_one_half_eq_sum hn₀ hn]

/-- Explicit binomial sum for `2 * sinAreaFormulaOdd n (1 / 2)` when $n$ is odd. -/
theorem two_mul_sinAreaFormulaOdd_one_half {n : ℕ} (hn : Odd n) :
    2 * sinAreaFormulaOdd n (1 / 2) =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2 := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  rw [sinAreaFormulaOdd_one_half_eq_sum hn, two_zpow_sub_three hn1, two_zpow_sub_four hn1]; ring

private lemma sum_Iic_even_of_odd_eq_zero (q : ℕ) (g : ℕ → ℝ)
    (hodd : ∀ m' ≤ 2 * q, m' % 2 = 1 → g m' = 0) :
    ∑ m' ∈ Finset.Iic (2 * q), g m' = ∑ m ∈ Finset.Iic q, g (2 * m) := by
  induction q with
  | zero =>
    have h0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
    simp [h0]
  | succ q ih =>
    have h1 : Finset.Iic (2 * (q + 1)) =
        insert (2 * q + 2) (insert (2 * q + 1) (Finset.Iic (2 * q))) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have h2 : Finset.Iic (q + 1) = insert (q + 1) (Finset.Iic q) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      hodd (2 * q + 1) (by omega) (by omega), zero_add,
      ih (fun m' hm' ho ↦ hodd m' (by omega) ho), h2, Finset.sum_insert (by simp),
      show 2 * (q + 1) = 2 * q + 2 by omega]

private lemma sum_Iic_odd_of_even_eq_zero (q : ℕ) (g : ℕ → ℝ)
    (heven : ∀ m' ≤ 2 * q + 1, m' % 2 = 0 → g m' = 0) :
    ∑ m' ∈ Finset.Iic (2 * q + 1), g m' = ∑ m ∈ Finset.Iic q, g (2 * m + 1) := by
  induction q with
  | zero =>
    have h0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
    have h1 : Finset.Iic 1 = insert 1 ({0} : Finset ℕ) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [show 2 * 0 + 1 = 1 by omega, h1, Finset.sum_insert (by simp), Finset.sum_singleton,
      heven 0 (by omega) rfl, add_zero, h0, Finset.sum_singleton]
  | succ q ih =>
    have h1 : Finset.Iic (2 * (q + 1) + 1) =
        insert (2 * q + 3) (insert (2 * q + 2) (Finset.Iic (2 * q + 1))) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have h2 : Finset.Iic (q + 1) = insert (q + 1) (Finset.Iic q) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      heven (2 * q + 2) (by omega) (by omega), zero_add,
      ih (fun m' hm' he ↦ heven m' (by omega) he), h2, Finset.sum_insert (by simp),
      show 2 * (q + 1) + 1 = 2 * q + 3 by omega]

/-- Explicit binomial sum for `2 * sinAreaFormulaEven n (1 / 2)` when $n \equiv 2 \pmod{4}$. -/
theorem two_mul_sinAreaFormulaEven_one_half_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    2 * sinAreaFormulaEven n (1 / 2) =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 2) / 4),
          (n.choose (2 * m) : ℝ) / ((n : ℝ) / 2 - 2 * (m : ℝ)) ^ 2 := by
  have hn₀ : 0 < n := by omega
  have heven : Even n := ⟨2 * ((n - 2) / 4) + 1, by omega⟩
  rw [sinAreaFormulaEven_one_half_eq_sum hn₀ heven]
  set q := (n - 2) / 4
  rw [show (n - 2) / 2 = 2 * q by omega, sum_Iic_even_of_odd_eq_zero q]
  · rw [← mul_assoc, mul_comm 2 _, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ q := Finset.mem_Iic.mp hm
    rw [show (n - 2 * (2 * m)) / 2 = 2 * (q - m) + 1 by omega, Odd.neg_one_pow ⟨q - m, rfl⟩,
      sub_neg_eq_add, show (1 : ℝ) + 1 = 2 by norm_num, Nat.cast_mul, Nat.cast_ofNat,
      show ((n : ℝ) - 2 * (2 * (m : ℝ))) ^ 2 = 4 * ((n : ℝ) / 2 - 2 * (m : ℝ)) ^ 2 by ring,
      div_eq_mul_inv (2 : ℝ), mul_inv]; ring
  · intro m' hm' ho
    rw [show (n - 2 * m') / 2 = 2 * (q - m' / 2) by omega, pow_mul]; norm_num

/-- Explicit binomial sum for `2 * sinAreaFormulaEven n (1 / 2)` when $n > 0$ and
$n \equiv 0 \pmod{4}$. -/
theorem two_mul_sinAreaFormulaEven_one_half_mod_four_eq_zero {n : ℕ} (hn₀ : 0 < n)
    (hn : n % 4 = 0) :
    2 * sinAreaFormulaEven n (1 / 2) =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 4) / 4),
          (n.choose (2 * m + 1) : ℝ) / ((n : ℝ) / 2 - (2 * (m : ℝ) + 1)) ^ 2 := by
  have heven : Even n := ⟨2 * (((n - 4) / 4) + 1), by omega⟩
  rw [sinAreaFormulaEven_one_half_eq_sum hn₀ heven]
  set q := (n - 4) / 4
  rw [show (n - 2) / 2 = 2 * q + 1 by omega, sum_Iic_odd_of_even_eq_zero q]
  · rw [← mul_assoc, mul_comm 2 _, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ q := Finset.mem_Iic.mp hm
    rw [show (n - 2 * (2 * m + 1)) / 2 = 2 * (q - m) + 1 by omega, Odd.neg_one_pow ⟨q - m, rfl⟩,
      sub_neg_eq_add, show (1 : ℝ) + 1 = 2 by norm_num,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      show ((n : ℝ) - 2 * (2 * (m : ℝ) + 1)) ^ 2 =
        4 * ((n : ℝ) / 2 - (2 * (m : ℝ) + 1)) ^ 2 by ring,
      div_eq_mul_inv (2 : ℝ), mul_inv]; ring
  · intro m' hm' he
    rw [show (n - 2 * m') / 2 = 2 * (q + 1 - m' / 2) by omega, pow_mul]; norm_num

end Papers.arxiv_2607_24489

end
