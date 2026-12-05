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

public import Papers.arxiv_2603_07793.FourierCosineCoeffs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Choose.Sum

/-!
# Trigonometric Power Sums and Fourier Linearization

This module develops the trigonometric power sums $f_n(\theta)$ and the general $N$-point
cosine-power Fourier linearization identities used to establish Ramanujan's identity and its
odd-power generalizations. Fourier coefficient definitions (`evenFourierCoeff`, `oddFourierCoeff`,
`literalOddFourierCoeff`), root-of-unity orthogonality, and $[0, 2\pi]$ Fourier integrals live in
`Papers.arxiv_2603_07793.FourierCosineCoeffs` and are re-exported here.

## Main declarations

- `trigPowerSum`: the 3-term cosine power sum $f_n(\theta) = \cos^n \theta +
  \cos^n(\theta - 2\pi/3) + \cos^n(\theta + 2\pi/3)$, together with low-degree evaluations and
  sum-over-3 representation.
- `avg_cos_even_pow_eq`, `avg_cos_odd_pow_eq`: general $N$-point cosine power linearization.
- `trigPowerSum_six`, `trigPowerSum_eight`, `trigPowerSum_ten`, `trigPowerSum_three`,
  `trigPowerSum_five`, `trigPowerSum_seven` and their pairwise difference formulas.

## Source correspondence

Formalizes material from `main_arxiv.tex`:
- Section 2 (lines 113–135): definition of $f_n(\theta)$, Lemma 2 for $f_6, f_8, f_{10}$, and
  product/square of differences.
- Section 3 (lines 141–169): odd-power specializations $f_3, f_5, f_7$ and their differences.
- Section 4.2 (lines 248–312): general $N$-point Proposition, root-of-unity sum, periodicity
  shift, and Fourier integral calculations.
-/

public section

namespace Papers.arxiv_2603_07793

/-! ### Three-term trigonometric power sums -/

/-- The symmetric 3-term cosine power sum
`cos θ ^ n + cos (θ - 2π / 3) ^ n + cos (θ + 2π / 3) ^ n`. -/
noncomputable def trigPowerSum (n : ℕ) (θ : ℝ) : ℝ :=
  Real.cos θ ^ n + Real.cos (θ - 2 * Real.pi / 3) ^ n + Real.cos (θ + 2 * Real.pi / 3) ^ n

/-- Unfolding lemma for `trigPowerSum`. -/
theorem trigPowerSum_def (n : ℕ) (θ : ℝ) :
    trigPowerSum n θ =
      Real.cos θ ^ n + Real.cos (θ - 2 * Real.pi / 3) ^ n + Real.cos (θ + 2 * Real.pi / 3) ^ n := by
  rw [trigPowerSum]

/-- At `n = 0`, `trigPowerSum 0 θ = 3`. -/
@[simp]
theorem trigPowerSum_zero (θ : ℝ) : trigPowerSum 0 θ = 3 := by
  simp only [trigPowerSum, pow_zero]
  norm_num

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- At `n = 1`, `trigPowerSum 1 θ = 0`. -/
@[simp]
theorem trigPowerSum_one (θ : ℝ) : trigPowerSum 1 θ = 0 := by
  simp only [trigPowerSum, pow_one, Real.cos_sub, Real.cos_add, cos_two_pi_div_three]
  ring

/-- At `n = 2`, `trigPowerSum 2 θ = 3 / 2`. -/
@[simp]
theorem trigPowerSum_two (θ : ℝ) : trigPowerSum 2 θ = 3 / 2 := by
  simp only [trigPowerSum, Real.cos_sub, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
  have h1 : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Expresses `trigPowerSum n θ` as a sum over `Finset.range 3` matching the general
$N$-point cosine power average at $N = 3$. -/
theorem trigPowerSum_eq_sum_range_three (n : ℕ) (θ : ℝ) :
    trigPowerSum n θ =
      ∑ k ∈ Finset.range 3, Real.cos (θ + 2 * (k : ℝ) * Real.pi / 3) ^ n := by
  simp only [trigPowerSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : θ + 2 * ((0 : ℕ) : ℝ) * Real.pi / 3 = θ := by ring
  have h1 : θ + 2 * ((1 : ℕ) : ℝ) * Real.pi / 3 = θ + 2 * Real.pi / 3 := by ring
  have h2 : θ + 2 * ((2 : ℕ) : ℝ) * Real.pi / 3 = (θ - 2 * Real.pi / 3) + 2 * Real.pi := by
    ring
  rw [h0, h1, h2, Real.cos_add_two_pi]
  ring

/-! ### General $N$-point cosine power linearization -/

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

private lemma avg_ofReal_cos_pow_eq (n : ℕ) {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n =
      (1 / (2 : ℂ) ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) *
            Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
            (if (N : ℤ) ∣ 2 * (j : ℤ) - (n : ℤ) then 1 else 0) := by
  have hsum :
      ∑ k ∈ Finset.range N, (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n =
        (1 / (2 : ℂ) ^ n) *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℂ) *
              Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
              ∑ k ∈ Finset.range N,
                Complex.exp (2 * Real.pi * (k : ℂ) *
                  ((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) / N * Complex.I) := by
    calc
      ∑ k ∈ Finset.range N, (Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) : ℂ) ^ n =
          ∑ k ∈ Finset.range N, (1 / (2 : ℂ) ^ n) *
            ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) *
              Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) *
                ((θ + 2 * (k : ℝ) * Real.pi / N : ℝ) : ℂ) * Complex.I) :=
        Finset.sum_congr rfl fun k _ ↦ ofReal_cos_pow_eq_sum _ n
      _ = (1 / (2 : ℂ) ^ n) *
            ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range N, (Nat.choose n j : ℂ) *
              Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) *
                ((θ + 2 * (k : ℝ) * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc
          (Nat.choose n j : ℂ) * Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) *
              ((θ + 2 * (k : ℝ) * Real.pi / N : ℝ) : ℂ) * Complex.I) =
            (Nat.choose n j : ℂ) * (Complex.exp (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) *
                (θ : ℂ) * Complex.I) * Complex.exp (2 * Real.pi * (k : ℂ) *
                ((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) / N * Complex.I)) := by
            congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
          _ = _ := by ring
  rw [hsum, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm]
  congr 1
  exact avg_exp_rootOfUnity_eq hN (2 * (j : ℤ) - (n : ℤ))

/-- General $N$-point even cosine-power linearization: for $N > 0$,
$\frac{1}{N} \sum_{k=0}^{N-1} \cos^{2p}(\theta + \frac{2k\pi}{N}) =
\sum_{0 \le m \le p,\, N \mid 2m} a_{2m, p} \cos(2m\theta)$. -/
theorem avg_cos_even_pow_eq (p : ℕ) {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) ^ (2 * p) =
      ∑ m ∈ (Finset.range (p + 1)).filter (fun m ↦ N ∣ 2 * m),
        evenFourierCoeff p m * Real.cos (2 * (m : ℝ) * θ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_pow]
  rw [avg_ofReal_cos_pow_eq (2 * p) hN θ]
  let f : ℕ → ℂ := fun j ↦
    (Nat.choose (2 * p) j : ℂ) *
      Complex.exp (((2 * (j : ℤ) - ((2 * p : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
      (if (N : ℤ) ∣ 2 * (j : ℤ) - ((2 * p : ℕ) : ℤ) then 1 else 0)
  have hsplit :
      ∑ j ∈ Finset.range (2 * p + 1), f j =
        f p + ∑ m ∈ Finset.range p, (f (p + (m + 1)) + f (p - (m + 1))) := by
    have h1 :
        ∑ j ∈ Finset.range (2 * p + 1), f j =
          ∑ j ∈ Finset.range (p + 1), f j + ∑ j ∈ Finset.Ico (p + 1) (2 * p + 1), f j := by
      simpa only [Finset.range_eq_Ico] using
        (Finset.sum_Ico_consecutive f (Nat.zero_le (p + 1)) (by omega : p + 1 ≤ 2 * p + 1)).symm
    have hlow : ∑ j ∈ Finset.range (p + 1), f j = ∑ j ∈ Finset.range p, f j + f p :=
      Finset.sum_range_succ f p
    have href : ∑ j ∈ Finset.range p, f j = ∑ m ∈ Finset.range p, f (p - (m + 1)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; omega
    have hhigh :
        ∑ j ∈ Finset.Ico (p + 1) (2 * p + 1), f j = ∑ m ∈ Finset.range p, f (p + (m + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * p + 1 - (p + 1) = p by omega]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; omega
    calc
      ∑ j ∈ Finset.range (2 * p + 1), f j =
          (∑ m ∈ Finset.range p, f (p - (m + 1)) + f p) +
            ∑ m ∈ Finset.range p, f (p + (m + 1)) := by
        rw [h1, hlow, href, hhigh]
      _ = f p + (∑ m ∈ Finset.range p, f (p + (m + 1)) +
            ∑ m ∈ Finset.range p, f (p - (m + 1))) := by ac_rfl
      _ = f p + ∑ m ∈ Finset.range p, (f (p + (m + 1)) + f (p - (m + 1))) := by
        rw [Finset.sum_add_distrib]
  have hmid :
      (1 / (2 : ℂ) ^ (2 * p)) * f p =
        (evenFourierCoeff p 0 : ℂ) * Complex.cos (2 * ((0 : ℕ) : ℂ) * (θ : ℂ)) := by
    simp [f, evenFourierCoeff_zero, one_div]
    ring
  have hpair :
      ∀ m ∈ Finset.range p,
        (1 / (2 : ℂ) ^ (2 * p)) * (f (p + (m + 1)) + f (p - (m + 1))) =
          if N ∣ 2 * (m + 1) then
            (evenFourierCoeff p (m + 1) : ℂ) * Complex.cos (2 * ((m + 1 : ℕ) : ℂ) * (θ : ℂ))
          else 0 := by
    intro m hm
    have hmp : m + 1 ≤ p := Finset.mem_range.mp hm
    have hpos :
        2 * ((p + (m + 1) : ℕ) : ℤ) - 2 * (p : ℤ) = (2 * (m + 1) : ℕ) := by omega
    have hneg :
        2 * ((p - (m + 1) : ℕ) : ℤ) - 2 * (p : ℤ) = -((2 * (m + 1) : ℕ) : ℤ) := by omega
    have hsymm : Nat.choose (2 * p) (p - (m + 1)) = Nat.choose (2 * p) (p + (m + 1)) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hdvd_pos :
        (N : ℤ) ∣ 2 * ((p + (m + 1) : ℕ) : ℤ) - 2 * (p : ℤ) ↔ N ∣ 2 * (m + 1) := by
      rw [hpos]; exact Int.natCast_dvd_natCast
    have hdvd_neg :
        (N : ℤ) ∣ 2 * ((p - (m + 1) : ℕ) : ℤ) - 2 * (p : ℤ) ↔ N ∣ 2 * (m + 1) := by
      rw [hneg, dvd_neg]; exact Int.natCast_dvd_natCast
    by_cases hdvd : N ∣ 2 * (m + 1)
    · have hp_ge : 1 ≤ 2 * p := by omega
      have hpow : (2 : ℂ) ^ (2 * p) = (2 : ℂ) ^ (2 * p - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hp_ge]
      have hf1 :
          f (p + (m + 1)) =
            (Nat.choose (2 * p) (p + (m + 1)) : ℂ) *
              Complex.exp (2 * ((m : ℂ) + 1) * (θ : ℂ) * Complex.I) := by
        dsimp [f]
        split_ifs with h1
        · rw [mul_one]; congr 2; push_cast; ring
        · exact absurd (hdvd_pos.mpr hdvd) h1
      have hf2 :
          f (p - (m + 1)) =
            (Nat.choose (2 * p) (p + (m + 1)) : ℂ) *
              Complex.exp (-(2 * ((m : ℂ) + 1) * (θ : ℂ)) * Complex.I) := by
        dsimp [f]
        split_ifs with h1
        · rw [mul_one, hsymm]; congr 2; rw [Nat.cast_sub hmp]; push_cast; ring
        · exact absurd (hdvd_neg.mpr hdvd) h1
      split_ifs
      rw [hf1, hf2, evenFourierCoeff_ne_zero p (Nat.succ_ne_zero m), Complex.cos, hpow]
      push_cast; ring
    · have hf1 : f (p + (m + 1)) = 0 := by
        dsimp [f]
        split_ifs with h1
        · exact absurd (hdvd_pos.mp h1) hdvd
        · exact mul_zero _
      have hf2 : f (p - (m + 1)) = 0 := by
        dsimp [f]
        split_ifs with h1
        · exact absurd (hdvd_neg.mp h1) hdvd
        · exact mul_zero _
      split_ifs
      rw [hf1, hf2, add_zero, mul_zero]
  change (1 / (2 : ℂ) ^ (2 * p)) * ∑ j ∈ Finset.range (2 * p + 1), f j = _
  rw [hsplit, mul_add, hmid, Finset.mul_sum, Finset.sum_congr rfl hpair,
    Finset.sum_filter, Finset.sum_range_succ']
  simp only [mul_zero, dvd_zero, ↓reduceIte, Complex.ofReal_cos,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, add_comm]

/-- General $N$-point odd cosine-power linearization: for $N > 0$,
$\frac{1}{N} \sum_{k=0}^{N-1} \cos^{2p+1}(\theta + \frac{2k\pi}{N}) =
\sum_{0 \le m \le p,\, N \mid 2m+1} a_{2m+1, p} \cos((2m+1)\theta)$. -/
theorem avg_cos_odd_pow_eq (p : ℕ) {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, Real.cos (θ + 2 * (k : ℝ) * Real.pi / N) ^ (2 * p + 1) =
      ∑ m ∈ (Finset.range (p + 1)).filter (fun m ↦ N ∣ 2 * m + 1),
        oddFourierCoeff p m * Real.cos ((2 * (m : ℝ) + 1) * θ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_pow]
  rw [avg_ofReal_cos_pow_eq (2 * p + 1) hN θ]
  let f : ℕ → ℂ := fun j ↦
    (Nat.choose (2 * p + 1) j : ℂ) *
      Complex.exp (((2 * (j : ℤ) - ((2 * p + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
      (if (N : ℤ) ∣ 2 * (j : ℤ) - ((2 * p + 1 : ℕ) : ℤ) then 1 else 0)
  have hsplit :
      ∑ j ∈ Finset.range (2 * p + 1 + 1), f j =
        ∑ m ∈ Finset.range (p + 1), (f (p + 1 + m) + f (p - m)) := by
    have h1 :
        ∑ j ∈ Finset.range (2 * p + 1 + 1), f j =
          ∑ j ∈ Finset.range (p + 1), f j +
            ∑ j ∈ Finset.Ico (p + 1) (2 * p + 1 + 1), f j := by
      simpa only [Finset.range_eq_Ico] using
        (Finset.sum_Ico_consecutive f (Nat.zero_le (p + 1)) (by omega : p + 1 ≤ 2 * p + 2)).symm
    have href : ∑ j ∈ Finset.range (p + 1), f j = ∑ m ∈ Finset.range (p + 1), f (p - m) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp
    have hhigh :
        ∑ j ∈ Finset.Ico (p + 1) (2 * p + 1 + 1), f j =
          ∑ m ∈ Finset.range (p + 1), f (p + 1 + m) := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * p + 1 + 1 - (p + 1) = p + 1 by omega]
    rw [h1, href, hhigh, add_comm, ← Finset.sum_add_distrib]
  have hpair :
      ∀ m ∈ Finset.range (p + 1),
        (1 / (2 : ℂ) ^ (2 * p + 1)) * (f (p + 1 + m) + f (p - m)) =
          if N ∣ 2 * m + 1 then
            (oddFourierCoeff p m : ℂ) * Complex.cos ((2 * (m : ℂ) + 1) * (θ : ℂ))
          else 0 := by
    intro m hm
    have hmp : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpos :
        2 * ((p + 1 + m : ℕ) : ℤ) - (2 * (p : ℤ) + 1) = (2 * m + 1 : ℕ) := by omega
    have hneg :
        2 * ((p - m : ℕ) : ℤ) - (2 * (p : ℤ) + 1) = -((2 * m + 1 : ℕ) : ℤ) := by omega
    have hsymm : Nat.choose (2 * p + 1) (p + 1 + m) = Nat.choose (2 * p + 1) (p - m) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hdvd_pos :
        (N : ℤ) ∣ 2 * ((p + 1 + m : ℕ) : ℤ) - (2 * (p : ℤ) + 1) ↔ N ∣ 2 * m + 1 := by
      rw [hpos]; exact Int.natCast_dvd_natCast
    have hdvd_neg :
        (N : ℤ) ∣ 2 * ((p - m : ℕ) : ℤ) - (2 * (p : ℤ) + 1) ↔ N ∣ 2 * m + 1 := by
      rw [hneg, dvd_neg]; exact Int.natCast_dvd_natCast
    by_cases hdvd : N ∣ 2 * m + 1
    · have hpow : (2 : ℂ) ^ (2 * p + 1) = (2 : ℂ) ^ (2 * p) * 2 := pow_succ _ _
      have hf1 :
          f (p + 1 + m) =
            (Nat.choose (2 * p + 1) (p - m) : ℂ) *
              Complex.exp ((2 * (m : ℂ) + 1) * (θ : ℂ) * Complex.I) := by
        dsimp [f]
        split_ifs with h1
        · rw [mul_one, hsymm]; congr 2; push_cast; ring
        · exact absurd (hdvd_pos.mpr hdvd) h1
      have hf2 :
          f (p - m) =
            (Nat.choose (2 * p + 1) (p - m) : ℂ) *
              Complex.exp (-(2 * (m : ℂ) + 1) * (θ : ℂ) * Complex.I) := by
        dsimp [f]
        split_ifs with h1
        · rw [mul_one]; congr 2; rw [Nat.cast_sub hmp]; push_cast; ring
        · exact absurd (hdvd_neg.mpr hdvd) h1
      split_ifs
      rw [hf1, hf2, oddFourierCoeff_def, Complex.cos, hpow]
      have hneg_arg :
          -(2 * (m : ℂ) + 1) * (θ : ℂ) * Complex.I =
            -((2 * (m : ℂ) + 1) * (θ : ℂ)) * Complex.I := by ring
      rw [hneg_arg]
      push_cast; ring
    · have hf1 : f (p + 1 + m) = 0 := by
        dsimp [f]
        split_ifs with h1
        · exact absurd (hdvd_pos.mp h1) hdvd
        · exact mul_zero _
      have hf2 : f (p - m) = 0 := by
        dsimp [f]
        split_ifs with h1
        · exact absurd (hdvd_neg.mp h1) hdvd
        · exact mul_zero _
      split_ifs
      rw [hf1, hf2, add_zero, mul_zero]
  change (1 / (2 : ℂ) ^ (2 * p + 1)) * ∑ j ∈ Finset.range (2 * p + 1 + 1), f j = _
  rw [hsplit, Finset.mul_sum, Finset.sum_congr rfl hpair, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> simp [Complex.ofReal_cos]

/-! ### $N = 3$ specializations and differences -/

private lemma trigPowerSum_even_eq (p : ℕ) (θ : ℝ) :
    trigPowerSum (2 * p) θ =
      3 * ∑ m ∈ Finset.range (p + 1),
        if 3 ∣ 2 * m then evenFourierCoeff p m * Real.cos (2 * (m : ℝ) * θ) else 0 := by
  rw [trigPowerSum_eq_sum_range_three]
  have havg :
      ((3 : ℝ)⁻¹) * ∑ k ∈ Finset.range 3, Real.cos (θ + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * p) =
        ∑ m ∈ (Finset.range (p + 1)).filter (fun m ↦ 3 ∣ 2 * m),
          evenFourierCoeff p m * Real.cos (2 * (m : ℝ) * θ) :=
    avg_cos_even_pow_eq p (by omega : 0 < 3) θ
  have h3 :
      ∑ k ∈ Finset.range 3, Real.cos (θ + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * p) =
        3 * (((3 : ℝ)⁻¹) *
          ∑ k ∈ Finset.range 3, Real.cos (θ + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * p)) := by ring
  rw [h3, havg, Finset.sum_filter]

private lemma trigPowerSum_odd_eq (p : ℕ) (θ : ℝ) :
    trigPowerSum (2 * p + 1) θ =
      3 * ∑ m ∈ Finset.range (p + 1),
        if 3 ∣ 2 * m + 1 then oddFourierCoeff p m * Real.cos ((2 * (m : ℝ) + 1) * θ) else 0 := by
  rw [trigPowerSum_eq_sum_range_three]
  have havg :
      ((3 : ℝ)⁻¹) * ∑ k ∈ Finset.range 3, Real.cos (θ + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * p + 1) =
        ∑ m ∈ (Finset.range (p + 1)).filter (fun m ↦ 3 ∣ 2 * m + 1),
          oddFourierCoeff p m * Real.cos ((2 * (m : ℝ) + 1) * θ) :=
    avg_cos_odd_pow_eq p (by omega : 0 < 3) θ
  have h3 :
      ∑ k ∈ Finset.range 3, Real.cos (θ + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * p + 1) =
        3 * (((3 : ℝ)⁻¹) *
          ∑ k ∈ Finset.range 3, Real.cos (θ + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * p + 1)) := by ring
  rw [h3, havg, Finset.sum_filter]

/-- Evaluation of $f_6(\theta)$. -/
theorem trigPowerSum_six (θ : ℝ) :
    trigPowerSum 6 θ = 3 / 32 * (10 + Real.cos (6 * θ)) := by
  change trigPowerSum (2 * 3) θ = _
  rw [trigPowerSum_even_eq 3 θ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    evenFourierCoeff_def]
  have hc0 : Nat.choose 6 3 = 20 := rfl
  have hc3 : Nat.choose 6 6 = 1 := rfl
  norm_num [hc0, hc3]
  ring

/-- Evaluation of $f_8(\theta)$. -/
theorem trigPowerSum_eight (θ : ℝ) :
    trigPowerSum 8 θ = 3 / 128 * (35 + 8 * Real.cos (6 * θ)) := by
  change trigPowerSum (2 * 4) θ = _
  rw [trigPowerSum_even_eq 4 θ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    evenFourierCoeff_def]
  have hc0 : Nat.choose 8 4 = 70 := rfl
  have hc3 : Nat.choose 8 7 = 8 := rfl
  norm_num [hc0, hc3]
  ring

/-- Evaluation of $f_{10}(\theta)$. -/
theorem trigPowerSum_ten (θ : ℝ) :
    trigPowerSum 10 θ = 27 / 512 * (14 + 5 * Real.cos (6 * θ)) := by
  change trigPowerSum (2 * 5) θ = _
  rw [trigPowerSum_even_eq 5 θ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    evenFourierCoeff_def]
  have hc0 : Nat.choose 10 5 = 252 := rfl
  have hc3 : Nat.choose 10 8 = 45 := rfl
  norm_num [hc0, hc3]
  ring

/-- Evaluation of $f_3(\theta)$. -/
theorem trigPowerSum_three (θ : ℝ) :
    trigPowerSum 3 θ = 3 / 4 * Real.cos (3 * θ) := by
  change trigPowerSum (2 * 1 + 1) θ = _
  rw [trigPowerSum_odd_eq 1 θ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    oddFourierCoeff_def]
  have hc1 : Nat.choose 3 0 = 1 := rfl
  norm_num [hc1]
  ring

/-- Evaluation of $f_5(\theta)$. -/
theorem trigPowerSum_five (θ : ℝ) :
    trigPowerSum 5 θ = 15 / 16 * Real.cos (3 * θ) := by
  change trigPowerSum (2 * 2 + 1) θ = _
  rw [trigPowerSum_odd_eq 2 θ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    oddFourierCoeff_def]
  have hc1 : Nat.choose 5 1 = 5 := rfl
  norm_num [hc1]
  ring

/-- Evaluation of $f_7(\theta)$. -/
theorem trigPowerSum_seven (θ : ℝ) :
    trigPowerSum 7 θ = 63 / 64 * Real.cos (3 * θ) := by
  change trigPowerSum (2 * 3 + 1) θ = _
  rw [trigPowerSum_odd_eq 3 θ]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    oddFourierCoeff_def]
  have hc1 : Nat.choose 7 2 = 21 := rfl
  norm_num [hc1]
  ring

/-- Product of differences `(f_6 θ₁ - f_6 θ₂) * (f_{10} θ₁ - f_{10} θ₂)`. -/
theorem trigPowerSum_diff_six_mul_ten (θ₁ θ₂ : ℝ) :
    (trigPowerSum 6 θ₁ - trigPowerSum 6 θ₂) * (trigPowerSum 10 θ₁ - trigPowerSum 10 θ₂) =
      405 / 16384 * (Real.cos (6 * θ₁) - Real.cos (6 * θ₂)) ^ 2 := by
  rw [trigPowerSum_six, trigPowerSum_six, trigPowerSum_ten, trigPowerSum_ten]
  ring

/-- Square of differences `(f_8 θ₁ - f_8 θ₂) ^ 2`. -/
theorem trigPowerSum_diff_eight_sq (θ₁ θ₂ : ℝ) :
    (trigPowerSum 8 θ₁ - trigPowerSum 8 θ₂) ^ 2 =
      9 / 256 * (Real.cos (6 * θ₁) - Real.cos (6 * θ₂)) ^ 2 := by
  rw [trigPowerSum_eight, trigPowerSum_eight]
  ring

/-- Difference `f_3 θ₁ - f_3 θ₂`. -/
theorem trigPowerSum_diff_three (θ₁ θ₂ : ℝ) :
    trigPowerSum 3 θ₁ - trigPowerSum 3 θ₂ = 3 / 4 * (Real.cos (3 * θ₁) - Real.cos (3 * θ₂)) := by
  rw [trigPowerSum_three, trigPowerSum_three]
  ring

/-- Difference `f_5 θ₁ - f_5 θ₂`. -/
theorem trigPowerSum_diff_five (θ₁ θ₂ : ℝ) :
    trigPowerSum 5 θ₁ - trigPowerSum 5 θ₂ = 15 / 16 * (Real.cos (3 * θ₁) - Real.cos (3 * θ₂)) := by
  rw [trigPowerSum_five, trigPowerSum_five]
  ring

/-- Difference `f_7 θ₁ - f_7 θ₂`. -/
theorem trigPowerSum_diff_seven (θ₁ θ₂ : ℝ) :
    trigPowerSum 7 θ₁ - trigPowerSum 7 θ₂ = 63 / 64 * (Real.cos (3 * θ₁) - Real.cos (3 * θ₂)) := by
  rw [trigPowerSum_seven, trigPowerSum_seven]
  ring

end Papers.arxiv_2603_07793
