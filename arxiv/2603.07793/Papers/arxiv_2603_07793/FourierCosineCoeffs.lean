module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, "A trigonometric approach to an
   identity by Ramanujan", arXiv:2603.07793, https://arxiv.org/abs/2603.07793. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cosine-Power Fourier Coefficients and Root-of-Unity Orthogonality

This module defines the even and odd cosine-power Fourier coefficients $a_{2m,p}$ and
$a_{2m+1,p}$ (including the literal odd-power formula from the source), proves $N$-th root-of-unity
orthogonality, and evaluates the $[0, 2\pi]$ Fourier integrals of $\cos^{2p}(\eta)$,
$\cos^{2p+1}(\eta)$, and $N$-point shifted averages.

## Main declarations

- `evenFourierCoeff`, `oddFourierCoeff`, `literalOddFourierCoeff`: the Fourier coefficients
  $a_{2m,p}$ and $a_{2m+1,p}$ (both repaired and literal source forms), together with unfolding
  and boundary lemmas.
- `sum_exp_rootOfUnity_eq`, `avg_exp_rootOfUnity_eq`: root-of-unity orthogonality indicator sum
  and average.
- `intervalIntegral_exp_int_mul_I`, `fourierExpCoeff_cos_even_pow`,
  `fourierExpCoeff_cos_even_pow_odd_freq`, `fourierCosCoeff_cos_even_pow`,
  `fourierCosCoeff_cos_even_pow_zero`, `fourierExpCoeff_cos_odd_pow`,
  `avg_fourierExpCoeff_shift_eq`, `avg_fourierExpCoeff_shift_eq_indicator`: Fourier integral
  identities over $[0, 2\pi]$.

## Source correspondence

Formalizes material from `main_arxiv.tex`, Section 4.2
(lines 248–312): Fourier coefficients, root-of-unity orthogonality, periodicity shift, and
Fourier integral evaluations.
-/

public section

namespace Papers.arxiv_2603_07793

/-! ### Fourier coefficients -/

/-- The cosine Fourier coefficient $a_{2m, p}$ for $\cos^{2p}(\theta)$. -/
noncomputable def evenFourierCoeff (p m : ℕ) : ℝ :=
  if m = 0 then (Nat.choose (2 * p) p : ℝ) / 2 ^ (2 * p)
  else (Nat.choose (2 * p) (p + m) : ℝ) / 2 ^ (2 * p - 1)

/-- Unfolding lemma for `evenFourierCoeff`. -/
theorem evenFourierCoeff_def (p m : ℕ) :
    evenFourierCoeff p m =
      if m = 0 then (Nat.choose (2 * p) p : ℝ) / 2 ^ (2 * p)
      else (Nat.choose (2 * p) (p + m) : ℝ) / 2 ^ (2 * p - 1) := by
  rw [evenFourierCoeff]

/-- Evaluation of `evenFourierCoeff` at `m = 0`. -/
@[simp]
theorem evenFourierCoeff_zero (p : ℕ) :
    evenFourierCoeff p 0 = (Nat.choose (2 * p) p : ℝ) / 2 ^ (2 * p) := by
  simp [evenFourierCoeff]

/-- Evaluation of `evenFourierCoeff` for nonzero index `m`. -/
theorem evenFourierCoeff_ne_zero (p : ℕ) {m : ℕ} (hm : m ≠ 0) :
    evenFourierCoeff p m = (Nat.choose (2 * p) (p + m) : ℝ) / 2 ^ (2 * p - 1) := by
  simp [evenFourierCoeff, hm]

/-- `evenFourierCoeff p m` vanishes whenever `p < m`. -/
@[simp]
theorem evenFourierCoeff_eq_zero_of_lt {p m : ℕ} (h : p < m) :
    evenFourierCoeff p m = 0 := by
  have hm : m ≠ 0 := by omega
  have hlt : 2 * p < p + m := by omega
  simp [evenFourierCoeff, hm, Nat.choose_eq_zero_of_lt hlt]

/-- The repaired cosine Fourier coefficient $a_{2m+1, p} = \binom{2p+1}{p-m} / 2^{2p}$
for $\cos^{2p+1}(\theta)$ when $0 \le m \le p$. -/
noncomputable def oddFourierCoeff (p m : ℕ) : ℝ :=
  (Nat.choose (2 * p + 1) (p - m) : ℝ) / 2 ^ (2 * p)

/-- Unfolding lemma for `oddFourierCoeff`. -/
theorem oddFourierCoeff_def (p m : ℕ) :
    oddFourierCoeff p m = (Nat.choose (2 * p + 1) (p - m) : ℝ) / 2 ^ (2 * p) := by
  rw [oddFourierCoeff]

/-- The literal odd-power formula $\binom{2p+1}{p-m} / 2^{2p+1}$ written in the source, which is
half the actual cosine Fourier coefficient `oddFourierCoeff p m`. -/
noncomputable def literalOddFourierCoeff (p m : ℕ) : ℝ :=
  (Nat.choose (2 * p + 1) (p - m) : ℝ) / 2 ^ (2 * p + 1)

/-- Unfolding lemma for `literalOddFourierCoeff`. -/
theorem literalOddFourierCoeff_def (p m : ℕ) :
    literalOddFourierCoeff p m = (Nat.choose (2 * p + 1) (p - m) : ℝ) / 2 ^ (2 * p + 1) := by
  rw [literalOddFourierCoeff]

/-- `literalOddFourierCoeff p m` equals `oddFourierCoeff p m / 2`. -/
theorem literalOddFourierCoeff_eq_half_oddFourierCoeff (p m : ℕ) :
    literalOddFourierCoeff p m = oddFourierCoeff p m / 2 := by
  simp only [literalOddFourierCoeff, oddFourierCoeff, pow_succ]
  ring

/-! ### Root-of-unity orthogonality -/

/-- Sum of $N$-th roots of unity: $\sum_{k=0}^{N-1} e^{2\pi i k n / N}$ equals $N$ when
$N \mid n$ and $0$ otherwise. -/
theorem sum_exp_rootOfUnity_eq {N : ℕ} (hN : 0 < N) (n : ℤ) :
    ∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * (k : ℂ) * (n : ℂ) / N * Complex.I) =
      if (N : ℤ) ∣ n then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * (n : ℂ) / N * Complex.I)
  have hsum :
      ∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * (k : ℂ) * (n : ℂ) / N * Complex.I) =
        ∑ k ∈ Finset.range N, ζ ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hdvd : (N : ℤ) ∣ n
  · rcases hdvd with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have harg :
          2 * (Real.pi : ℂ) * ((N : ℤ) * q : ℤ) / N * Complex.I =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    have hdvd' : (N : ℤ) ∣ (N : ℤ) * q := ⟨q, rfl⟩
    simp [hdvd', hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (n : ℂ) / N = m := by
        apply mul_right_cancel₀ h2piI
        calc
          ((n : ℂ) / N) * (2 * Real.pi * Complex.I) =
              2 * Real.pi * (n : ℂ) / N * Complex.I := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      have hcast : (n : ℂ) = ((N : ℤ) * m : ℤ) := by
        push_cast
        rw [← hdiv]
        field_simp [hN_ne]
      exact hdvd ⟨m, Int.cast_injective (α := ℂ) hcast⟩
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg :
          (N : ℂ) * (2 * Real.pi * (n : ℂ) / N * Complex.I) =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div]
    split_ifs; rfl

/-- Normalized average of $N$-th roots of unity: $\frac{1}{N} \sum_{k=0}^{N-1} e^{2\pi i k n / N}$
is $1$ when $N \mid n$ and $0$ otherwise. -/
theorem avg_exp_rootOfUnity_eq {N : ℕ} (hN : 0 < N) (n : ℤ) :
    ((N : ℂ)⁻¹) *
        ∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * (k : ℂ) * (n : ℂ) / N * Complex.I) =
      if (N : ℤ) ∣ n then 1 else 0 := by
  rw [sum_exp_rootOfUnity_eq hN n]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  · simp

/-! ### Fourier integrals and binomial cosine expansion -/

/-- Orthogonality of complex exponentials on $[0, 2\pi]$:
$\int_0^{2\pi} e^{i k \eta}\,d\eta$ equals $2\pi$ for $k = 0$ and $0$ otherwise. -/
theorem intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ η in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * (η : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hrew :
        (fun η : ℝ ↦ Complex.exp ((k : ℂ) * (η : ℂ) * Complex.I)) =
          fun η : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * (η : ℂ)) :=
      funext fun _ ↦ by ring_nf
    have h2pi : Complex.exp ((k : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hrew, integral_exp_mul_complex hc]
    simp [hk, h2pi]

private lemma ofReal_cos_pow_eq_sum (x : ℝ) (n : ℕ) :
    (Real.cos x : ℂ) ^ n =
      (1 / (2 : ℂ) ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) *
            Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.cos, div_eq_mul_one_div, mul_pow, mul_comm, one_div, inv_pow,
    ← one_div, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjz :
      Complex.exp ((x : ℂ) * Complex.I) ^ j * Complex.exp (-(x : ℂ) * Complex.I) ^ (n - j) =
        Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hsub : ((n - j : ℕ) : ℂ) = (n : ℂ) - (j : ℂ) := by rw [Nat.cast_sub hjn]
    push_cast
    rw [hsub]
    ring
  rw [hjz, mul_comm]

private lemma fourierExpCoeff_cos_pow (n : ℕ) (l : ℤ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi,
          ((Real.cos η : ℂ) ^ n) * Complex.exp (-((l : ℂ) * (η : ℂ) * Complex.I)) =
      (1 / (2 : ℂ) ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) * (if 2 * (j : ℤ) - (n : ℤ) - l = 0 then 1 else 0) := by
  have hint_rew :
      (fun η : ℝ ↦ ((Real.cos η : ℂ) ^ n) * Complex.exp (-((l : ℂ) * (η : ℂ) * Complex.I))) =
        fun η : ℝ ↦ (1 / (2 : ℂ) ^ n) *
          ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) *
            Complex.exp (((2 * (j : ℤ) - (n : ℤ) - l : ℤ) : ℂ) * (η : ℂ) * Complex.I) := by
    ext η
    rw [ofReal_cos_pow_eq_sum η n, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hint_rew, intervalIntegral.integral_const_mul]
  have hint_sum :
      ∫ η in (0 : ℝ)..2 * Real.pi,
          ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) *
            Complex.exp (((2 * (j : ℤ) - (n : ℤ) - l : ℤ) : ℂ) * (η : ℂ) * Complex.I) =
        ∑ j ∈ Finset.range (n + 1),
          ∫ η in (0 : ℝ)..2 * Real.pi, (Nat.choose n j : ℂ) *
            Complex.exp (((2 * (j : ℤ) - (n : ℤ) - l : ℤ) : ℂ) * (η : ℂ) * Complex.I) :=
    intervalIntegral.integral_finsetSum fun j _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [hint_sum, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_left_comm]
  congr 1
  split_ifs
  · exact inv_mul_cancel₀ hpi
  · simp

/-- Exponential Fourier coefficient of $\cos^{2p}(\eta)$ at even frequency $2m$:
$\frac{1}{2\pi} \int_0^{2\pi} \cos^{2p}(\eta) e^{-i 2m \eta}\,d\eta = \binom{2p}{p+m} / 2^{2p}$
for $m \le p$ and $0$ otherwise. -/
theorem fourierExpCoeff_cos_even_pow (p m : ℕ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi,
          ((Real.cos η : ℂ) ^ (2 * p)) * Complex.exp (-((2 * (m : ℂ)) * (η : ℂ) * Complex.I)) =
      if m ≤ p then (Nat.choose (2 * p) (p + m) : ℂ) / 2 ^ (2 * p) else 0 := by
  have hcast :
      (fun η : ℝ ↦
        ((Real.cos η : ℂ) ^ (2 * p)) * Complex.exp (-((2 * (m : ℂ)) * (η : ℂ) * Complex.I))) =
        fun η : ℝ ↦
          ((Real.cos η : ℂ) ^ (2 * p)) * Complex.exp (-(((2 * m : ℤ) : ℂ) * (η : ℂ) * Complex.I)) :=
    funext fun _ ↦ by push_cast; rfl
  rw [hcast, fourierExpCoeff_cos_pow (2 * p) (2 * m)]
  have hite :
      ∑ j ∈ Finset.range (2 * p + 1),
          (Nat.choose (2 * p) j : ℂ) *
            (if 2 * (j : ℤ) - ((2 * p : ℕ) : ℤ) - (2 * m : ℤ) = 0 then 1 else 0) =
        ∑ j ∈ Finset.range (2 * p + 1),
          if j = p + m then (Nat.choose (2 * p) j : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2 h2
    · have hj : j = p + m := by omega
      simp [hj]
    · exfalso; apply h2; omega
    · exfalso; apply h1; omega
    · simp
  rw [hite, Finset.sum_ite_eq']
  by_cases hmp : m ≤ p
  · have hmem : p + m ∈ Finset.range (2 * p + 1) := by simp only [Finset.mem_range]; omega
    simp [hmem, hmp]
    ring
  · have hnmem : p + m ∉ Finset.range (2 * p + 1) := by simp only [Finset.mem_range]; omega
    simp [hnmem, hmp]

/-- Exponential Fourier coefficients of $\cos^{2p}(\eta)$ vanish at odd integer frequencies. -/
theorem fourierExpCoeff_cos_even_pow_odd_freq (p : ℕ) {n : ℤ} (hn : Odd n) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi,
          ((Real.cos η : ℂ) ^ (2 * p)) * Complex.exp (-((n : ℂ) * (η : ℂ) * Complex.I)) = 0 := by
  rw [fourierExpCoeff_cos_pow (2 * p) n]
  have hzero :
      ∀ j ∈ Finset.range (2 * p + 1),
        (Nat.choose (2 * p) j : ℂ) *
          (if 2 * (j : ℤ) - ((2 * p : ℕ) : ℤ) - n = 0 then (1 : ℂ) else 0) = 0 := by
    intro j _
    split_ifs with h1
    · exfalso; rcases hn with ⟨k, rfl⟩; omega
    · simp
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- For $m \ne 0$, the cosine Fourier integral
$\frac{1}{\pi} \int_0^{2\pi} \cos^{2p}(\eta)\cos(2m\eta)\,d\eta$ equals `evenFourierCoeff p m`. -/
theorem fourierCosCoeff_cos_even_pow (p m : ℕ) (hm : m ≠ 0) :
    Real.pi⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi, Real.cos η ^ (2 * p) * Real.cos (2 * (m : ℝ) * η) =
      evenFourierCoeff p m := by
  have hint_c :
      IntervalIntegrable
        (fun η : ℝ ↦
          ((Real.cos η : ℂ) ^ (2 * p)) * Complex.exp (-((2 * (m : ℂ)) * (η : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hre := congrArg Complex.re (fourierExpCoeff_cos_even_pow p m)
  have hlhs_re :
      ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi,
          ((Real.cos η : ℂ) ^ (2 * p)) *
            Complex.exp (-((2 * (m : ℂ)) * (η : ℂ) * Complex.I))).re =
        (2 * Real.pi)⁻¹ *
          ∫ η in (0 : ℝ)..2 * Real.pi, Real.cos η ^ (2 * p) * Real.cos (2 * (m : ℝ) * η) := by
    have hc_re : ((2 * (Real.pi : ℂ))⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      ← intervalIntegral.intervalIntegral_re hint_c]
    congr 1
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    have hexp :
        Complex.exp (-((2 * (m : ℂ)) * (η : ℂ) * Complex.I)) =
          Complex.exp (((-(2 * (m : ℝ) * η) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, hexp, Complex.exp_mul_I, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Real.cos_neg]
  have hrhs_re :
      (if m ≤ p then (Nat.choose (2 * p) (p + m) : ℂ) / 2 ^ (2 * p) else 0).re =
        evenFourierCoeff p m / 2 := by
    rw [evenFourierCoeff_ne_zero p hm]
    split_ifs with hmp
    · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (fun hp0 ↦ by omega)
      have hpow : (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (2 * p - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hc :
          (Nat.choose (2 * p) (p + m) : ℂ) / 2 ^ (2 * p) =
            (((Nat.choose (2 * p) (p + m) : ℝ) / 2 ^ (2 * p) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_re, hpow]
      ring
    · have hlt : 2 * p < p + m := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hlhs_re, hrhs_re] at hre
  have hpi : 2 * (2 * Real.pi)⁻¹ = Real.pi⁻¹ := by field_simp [Real.pi_ne_zero]
  have htwo := congrArg (fun x : ℝ ↦ 2 * x) hre
  calc
    Real.pi⁻¹ * ∫ η in (0 : ℝ)..2 * Real.pi, Real.cos η ^ (2 * p) * Real.cos (2 * (m : ℝ) * η) =
        2 * ((2 * Real.pi)⁻¹ *
          ∫ η in (0 : ℝ)..2 * Real.pi, Real.cos η ^ (2 * p) * Real.cos (2 * (m : ℝ) * η)) := by
      rw [← mul_assoc, hpi]
    _ = 2 * (evenFourierCoeff p m / 2) := htwo
    _ = evenFourierCoeff p m := by ring

/-- Mean value of $\cos^{2p}(\eta)$ over $[0, 2\pi]$ equals `evenFourierCoeff p 0`. -/
theorem fourierCosCoeff_cos_even_pow_zero (p : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ η in (0 : ℝ)..2 * Real.pi, Real.cos η ^ (2 * p) =
      evenFourierCoeff p 0 := by
  have hre := congrArg Complex.re (fourierExpCoeff_cos_even_pow p 0)
  have hc_re : ((2 * (Real.pi : ℂ))⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hlhs :
      ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi,
          ((Real.cos η : ℂ) ^ (2 * p)) *
            Complex.exp (-((2 * ((0 : ℕ) : ℂ)) * (η : ℂ) * Complex.I))).re =
        (2 * Real.pi)⁻¹ * ∫ η in (0 : ℝ)..2 * Real.pi, Real.cos η ^ (2 * p) := by
    simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have hint_c0 :
        IntervalIntegrable (fun η : ℝ ↦ (Real.cos η : ℂ) ^ (2 * p))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    rw [hc_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      ← intervalIntegral.intervalIntegral_re hint_c0]
    congr 1
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs :
      (if (0 : ℕ) ≤ p then (Nat.choose (2 * p) (p + 0) : ℂ) / 2 ^ (2 * p) else 0).re =
        evenFourierCoeff p 0 := by
    split_ifs with h0
    · rw [add_zero, evenFourierCoeff_zero]
      have hcast :
          ((Nat.choose (2 * p) p : ℂ) / 2 ^ (2 * p)) =
            (((Nat.choose (2 * p) p : ℝ) / 2 ^ (2 * p) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    · exact absurd (Nat.zero_le p) h0
  rw [← hlhs, ← hrhs]
  exact hre

/-- Exponential Fourier coefficient of $\cos^{2p+1}(\eta)$ at odd frequency $2m + 1$:
$\frac{1}{2\pi} \int_0^{2\pi} \cos^{2p+1}(\eta) e^{-i(2m+1)\eta}\,d\eta =
\binom{2p+1}{p-m} / 2^{2p+1}$ for $m \le p$ and $0$ otherwise. -/
theorem fourierExpCoeff_cos_odd_pow (p m : ℕ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi,
          ((Real.cos η : ℂ) ^ (2 * p + 1)) *
            Complex.exp (-(((2 * m + 1 : ℕ) : ℂ) * (η : ℂ) * Complex.I)) =
      if m ≤ p then (Nat.choose (2 * p + 1) (p - m) : ℂ) / 2 ^ (2 * p + 1) else 0 := by
  have hcast :
      (fun η : ℝ ↦
        ((Real.cos η : ℂ) ^ (2 * p + 1)) *
          Complex.exp (-(((2 * m + 1 : ℕ) : ℂ) * (η : ℂ) * Complex.I))) =
        fun η : ℝ ↦
          ((Real.cos η : ℂ) ^ (2 * p + 1)) *
            Complex.exp (-((((2 * m + 1 : ℕ) : ℤ) : ℂ) * (η : ℂ) * Complex.I)) :=
    funext fun _ ↦ by push_cast; rfl
  rw [hcast, fourierExpCoeff_cos_pow (2 * p + 1) (2 * m + 1 : ℕ)]
  have hite :
      ∑ j ∈ Finset.range (2 * p + 1 + 1),
          (Nat.choose (2 * p + 1) j : ℂ) *
            (if 2 * (j : ℤ) - ((2 * p + 1 : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = 0 then 1 else 0) =
        ∑ j ∈ Finset.range (2 * p + 1 + 1),
          if j = p + m + 1 then (Nat.choose (2 * p + 1) j : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2 h2
    · have hj : j = p + m + 1 := by omega
      simp [hj]
    · exfalso; apply h2; omega
    · exfalso; apply h1; omega
    · simp
  rw [hite, Finset.sum_ite_eq']
  by_cases hmp : m ≤ p
  · have hmem : p + m + 1 ∈ Finset.range (2 * p + 1 + 1) := by
      simp only [Finset.mem_range]; omega
    have hsymm : Nat.choose (2 * p + 1) (p + m + 1) = Nat.choose (2 * p + 1) (p - m) :=
      Nat.choose_symm_of_eq_add (by omega)
    simp [hmem, hmp, hsymm]
    ring
  · have hnmem : p + m + 1 ∉ Finset.range (2 * p + 1 + 1) := by
      simp only [Finset.mem_range]; omega
    simp [hnmem, hmp]

/-- Periodicity shift identity: computing the $j$-th exponential Fourier coefficient of the
$N$-point cosine-power average via the change of variables $\eta = \theta + 2k\pi/N$ factors out
the root-of-unity average $\frac{1}{N} \sum_{k=0}^{N-1} e^{2\pi i k j / N}$. -/
theorem avg_fourierExpCoeff_shift_eq (n N : ℕ) (j : ℤ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
            (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n) *
            Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I)) =
      ((N : ℂ)⁻¹ *
        ∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * (k : ℂ) * (j : ℂ) / N * Complex.I)) *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ η in (0 : ℝ)..2 * Real.pi,
            ((Real.cos η : ℂ) ^ n) * Complex.exp (-((j : ℂ) * (η : ℂ) * Complex.I))) := by
  have hint_rew :
      (fun θ : ℝ ↦
        ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
          (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n) *
          Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I))) =
        fun θ : ℝ ↦ (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
          (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n *
            Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I)) := by
    ext θ; rw [mul_assoc, Finset.sum_mul]
  rw [hint_rew, intervalIntegral.integral_const_mul]
  have hint_sum :
      ∫ θ in (0 : ℝ)..2 * Real.pi,
          ∑ k ∈ Finset.range N,
            (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n *
              Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.range N,
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n *
              Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I)) :=
    intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [hint_sum]
  have hper :
      Function.Periodic
        (fun η : ℝ ↦ ((Real.cos η : ℂ) ^ n) * Complex.exp (-((j : ℂ) * (η : ℂ) * Complex.I)))
        (2 * Real.pi) := by
    intro η
    dsimp only
    have hexp :
        Complex.exp (-((j : ℂ) * ((η + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-((j : ℂ) * (η : ℂ) * Complex.I)) := by
      have harg :
          -((j : ℂ) * ((η + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            -((j : ℂ) * (η : ℂ) * Complex.I) + ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-j), mul_one]
    rw [Real.cos_add_two_pi, hexp]
  have hterm :
      ∀ k ∈ Finset.range N,
        ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n *
              Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I)) =
          Complex.exp (2 * Real.pi * (k : ℂ) * (j : ℂ) / N * Complex.I) *
            ∫ η in (0 : ℝ)..2 * Real.pi,
              ((Real.cos η : ℂ) ^ n) * Complex.exp (-((j : ℂ) * (η : ℂ) * Complex.I)) := by
    intro k _
    let c : ℝ := 2 * (k : ℝ) * Real.pi / N
    have hshift :
        (fun θ : ℝ ↦
          (Real.cos (θ + c) : ℂ) ^ n * Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I))) =
          fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (k : ℂ) * (j : ℂ) / N * Complex.I) *
            ((Real.cos (θ + c) : ℂ) ^ n *
              Complex.exp (-((j : ℂ) * ((θ + c : ℝ) : ℂ) * Complex.I))) := by
      ext θ
      have harg :
          2 * Real.pi * (k : ℂ) * (j : ℂ) / N * Complex.I +
              (-((j : ℂ) * ((θ + c : ℝ) : ℂ) * Complex.I)) =
            -((j : ℂ) * (θ : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [mul_left_comm, ← Complex.exp_add, harg]
    rw [hshift, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_right
      (fun η : ℝ ↦ ((Real.cos η : ℂ) ^ n) * Complex.exp (-((j : ℂ) * (η : ℂ) * Complex.I))) c,
      zero_add, add_comm (2 * Real.pi) c]
    simpa only [zero_add] using hper.intervalIntegral_add_eq c 0
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  ring

/-- Indicator form of `avg_fourierExpCoeff_shift_eq` for `0 < N`. -/
theorem avg_fourierExpCoeff_shift_eq_indicator (n : ℕ) {N : ℕ} (hN : 0 < N) (j : ℤ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
            (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n) *
            Complex.exp (-((j : ℂ) * (θ : ℂ) * Complex.I)) =
      (if (N : ℤ) ∣ j then (1 : ℂ) else 0) *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ η in (0 : ℝ)..2 * Real.pi,
            ((Real.cos η : ℂ) ^ n) * Complex.exp (-((j : ℂ) * (η : ℂ) * Complex.I))) := by
  rw [avg_fourierExpCoeff_shift_eq n N j, avg_exp_rootOfUnity_eq hN j]

end Papers.arxiv_2603_07793
