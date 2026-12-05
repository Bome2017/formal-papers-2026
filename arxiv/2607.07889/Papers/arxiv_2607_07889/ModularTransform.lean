/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.Basic
public import PaperLib.NumberTheory.ModularForms.MordellIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier Self-Reciprocity, Modular Transformations, and the Mordell Integral

This module establishes the Fourier transform of the hyperbolic secant and of $g(z, t)$,
proves the modular transformation law $g(z, t) = \sqrt{2\pi/t}\,e^{-z^2/(2t)}\,
g(2\pi z/(it), 4\pi^2/t)$ (Proposition 2.2), bridges $g(z, t)$ to the canonical Mordell
integral `ModularForm.mordellIntegral` ($h(z; \tau)$ on `UpperHalfPlane`), recalls its
quasi-periodicity and evenness identities (Appendix A, Proposition A.1(1),(2),(4)), proves
its modular transformation identity (Proposition A.1(5)), and proves the equivalences between
Proposition A.1(1),(5) and `coshGaussianIntegral_rec` (Eq. (4)) and
`coshGaussianIntegral_modular` (Eq. (8)).

## Main declarations

- `Papers.arxiv_2607_07889.integral_cexp_mul_inv_cosh_pi`: Fourier transform
  $\int_{-\infty}^\infty e^{i y \omega} \cosh(\pi \omega)^{-1}\,d\omega = \cosh(y/2)^{-1}$.
- `Papers.arxiv_2607_07889.coshGaussianIntegral_eq_integral_inv_cosh_pi`: Inverse Fourier
  integral representation of $g(z, t)$ for all $z \in \mathbb{C}$ and $t > 0$.
- `Papers.arxiv_2607_07889.coshGaussianIntegral_modular`: Modular transformation law for
  $g(z, t)$ (Proposition 2.2, Eq. (8)).
- `Papers.arxiv_2607_07889.mordellIntegral_neg`: Evenness $h(-z; \tau) = h(z; \tau)$
  (Proposition A.1(4), recalled from `ModularForm.mordellIntegral_neg`).
- `Papers.arxiv_2607_07889.mordellIntegral_add_one`: First quasi-periodicity relation for
  `ModularForm.mordellIntegral` (Proposition A.1(1), recalled from
  `ModularForm.mordellIntegral_add_one`).
- `Papers.arxiv_2607_07889.mordellIntegral_add_tau`: Second quasi-periodicity relation for
  `ModularForm.mordellIntegral` (Proposition A.1(2), recalled from
  `ModularForm.mordellIntegral_add_tau`).
- `Papers.arxiv_2607_07889.coshGaussianIntegral_eq_mordellIntegral`: Bridge between
  $g(z, t)$ and `ModularForm.mordellIntegral` at $(z/t, 2\pi i / t)$ (Appendix A).
- `Papers.arxiv_2607_07889.coshGaussianIntegral_eq_mordellIntegral_imag`: Bridge between
  $g(z, t)$ and `ModularForm.mordellIntegral` at $(iz/(2\pi), it/(2\pi))$ (Section 3, Eq. (14)).
- `Papers.arxiv_2607_07889.mordellIntegral_modular` and
  `Papers.arxiv_2607_07889.mordellIntegral_modular_S`: Modular transformation of
  `ModularForm.mordellIntegral` (Proposition A.1(5)).
- `Papers.arxiv_2607_07889.mordellIntegral_add_one_imag_iff_coshGaussianIntegral_rec`:
  Equivalence between Proposition A.1(1) at $(z/t - 1/2, 2\pi i / t)$ and Eq. (4).
- `Papers.arxiv_2607_07889.mordellIntegral_modular_imag_iff_coshGaussianIntegral_modular`:
  Equivalence between Proposition A.1(5) at $(z/t, 2\pi i / t)$ and Eq. (8).

## Source correspondence

- `paperR1.tex`, Section 2 (Proposition 2.2, Eq. (8)),
  Section 3 (Eq. (14)), Appendix A (Proposition A.1, lines 1052–1094),
  and Appendix B (Proof of Proposition 2.2).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Mittag-Leffler Expansion and Fourier Transform of `1 / cosh` -/

/-- Upper bound $\cosh(x)^{-1} \le 2 e^{-|x|}$ for all real $x$. -/
lemma inv_cosh_le_two_exp_neg_abs (x : ℝ) : (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-|x|) := by
  have hc : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]
      linarith [Real.exp_pos x]
  have he : 0 < Real.exp |x| / 2 := by positivity
  calc
    (Real.cosh x)⁻¹ ≤ (Real.exp |x| / 2)⁻¹ := inv_anti₀ he hc
    _ = 2 * Real.exp (-|x|) := by rw [inv_div, Real.exp_neg]; ring

/-- Exponential decay bound $\|( \cosh(\pi \omega) )^{-1}\| \le 2 e^{-\pi |\omega|}$. -/
lemma norm_inv_cosh_pi_le (ω : ℝ) :
    ‖(Complex.cosh (Real.pi * (ω : ℂ)))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * |ω|) := by
  have hcast : Complex.cosh (Real.pi * (ω : ℂ)) = (Real.cosh (Real.pi * ω) : ℂ) := by
    push_cast; rfl
  rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  calc
    (Real.cosh (Real.pi * ω))⁻¹ ≤ 2 * Real.exp (-|Real.pi * ω|) :=
      inv_cosh_le_two_exp_neg_abs _
    _ = 2 * Real.exp (-Real.pi * |ω|) := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      ring_nf

/-- Trigonometric identity $\cot(\pi/4 - \theta) + \cot(\pi/4 + \theta) = 2 / \cos(2\theta)$. -/
private lemma cot_pi_div_four_sub_add_cot_add (θ : ℂ)
    (hs1 : Complex.sin (Real.pi / 4 - θ) ≠ 0) (hs2 : Complex.sin (Real.pi / 4 + θ) ≠ 0) :
    Complex.cot (Real.pi / 4 - θ) + Complex.cot (Real.pi / 4 + θ) =
      2 / Complex.cos (2 * θ) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, div_add_div _ _ hs1 hs2]
  have hnum :
      Complex.cos (Real.pi / 4 - θ) * Complex.sin (Real.pi / 4 + θ) +
        Complex.sin (Real.pi / 4 - θ) * Complex.cos (Real.pi / 4 + θ) = 1 := by
    have hadd := Complex.sin_add (Real.pi / 4 + θ) (Real.pi / 4 - θ)
    have hpi2 : (Real.pi : ℂ) / 4 + θ + (Real.pi / 4 - θ) = Real.pi / 2 := by ring
    rw [hpi2, Complex.sin_pi_div_two] at hadd
    calc
      Complex.cos (Real.pi / 4 - θ) * Complex.sin (Real.pi / 4 + θ) +
          Complex.sin (Real.pi / 4 - θ) * Complex.cos (Real.pi / 4 + θ)
        = Complex.sin (Real.pi / 4 + θ) * Complex.cos (Real.pi / 4 - θ) +
            Complex.cos (Real.pi / 4 + θ) * Complex.sin (Real.pi / 4 - θ) := by ring
      _ = 1 := hadd.symm
  have hden :
      Complex.sin (Real.pi / 4 - θ) * Complex.sin (Real.pi / 4 + θ) =
        Complex.cos (2 * θ) / 2 := by
    have h1 := Complex.cos_sub (Real.pi / 4 + θ) (Real.pi / 4 - θ)
    have h2 := Complex.cos_add (Real.pi / 4 + θ) (Real.pi / 4 - θ)
    have ha : (Real.pi : ℂ) / 4 + θ - (Real.pi / 4 - θ) = 2 * θ := by ring
    have hb : (Real.pi : ℂ) / 4 + θ + (Real.pi / 4 - θ) = Real.pi / 2 := by ring
    rw [ha] at h1
    rw [hb, Complex.cos_pi_div_two] at h2
    have h2' : Complex.cos (Real.pi / 4 + θ) * Complex.cos (Real.pi / 4 - θ) =
        Complex.sin (Real.pi / 4 + θ) * Complex.sin (Real.pi / 4 - θ) :=
      sub_eq_zero.mp h2.symm
    rw [h1, h2']
    ring
  rw [hnum, hden, div_div_eq_mul_div]
  ring

/-- Helper splitting a summable sequence into even- and odd-indexed pairs. -/
private lemma hasSum_even_odd_pairs {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    (f : ℕ → α) (L : α) (hf : HasSum f L) :
    HasSum (fun n : ℕ ↦ f (2 * n) + f (2 * n + 1)) L := by
  have h1 : Summable (fun n : ℕ ↦ f (2 * n)) :=
    hf.summable.comp_injective (fun a b h ↦ by omega)
  have h2 : Summable (fun n : ℕ ↦ f (2 * n + 1)) :=
    hf.summable.comp_injective (fun a b h ↦ by omega)
  have hsum_pair := h1.hasSum.add h2.hasSum
  rwa [← hf.unique (h1.hasSum.even_add_odd h2.hasSum)] at hsum_pair

/-- Telescoping relation between consecutive pairs `(2m, 2m+1)` and shifted pairs `(2n+1, 2n+2)`. -/
private lemma sum_even_pairs_eq_shifted_pairs {α : Type*} [AddCommGroup α] (a : ℕ → α) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (a (2 * m) + a (2 * m + 1))) =
      a 0 + (∑ n ∈ Finset.range N, (a (2 * n + 1) + a (2 * n + 2))) + a (2 * N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring_nf
    abel

/-- Paired partial-fraction expansion of $\cosh(y/2)^{-1}$ via Euler's cotangent series:
$$\frac{1}{\cosh(y/2)} = \sum_{m=0}^\infty \left(
\frac{4(4m+1)\pi}{(4m+1)^2\pi^2 + y^2} - \frac{4(4m+3)\pi}{(4m+3)^2\pi^2 + y^2}\right).$$ -/
private lemma tsum_inv_cosh_half_pairs (y : ℝ)
    (hs_pairs : Summable (fun m : ℕ ↦
      (((-1 : ℝ) ^ (2 * m) * (4 * (2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) /
        (((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ) +
      (((-1 : ℝ) ^ (2 * m + 1) * (4 * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) /
        (((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ))) :
    (∑' m : ℕ,
      ((((-1 : ℝ) ^ (2 * m) * (4 * (2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) /
        (((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ) +
      (((-1 : ℝ) ^ (2 * m + 1) * (4 * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) /
        (((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ))) =
      (Complex.cosh ((y : ℂ) / 2))⁻¹ := by
  let u : ℂ := I * (y : ℂ) / (4 * Real.pi)
  let z₁ : ℂ := (1 / 4 : ℂ) - u
  let z₂ : ℂ := (1 / 4 : ℂ) + u
  have hz₁ : z₁ ∈ integerComplement := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [z₁, u, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_re, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_add, sub_zero, Complex.intCast_re] at hre
    ring_nf at hre
    have h4n : (4 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (4 * (n : ℝ)) = 1)
    omega
  have hz₂ : z₂ ∈ integerComplement := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [z₂, u, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_re, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_add, sub_zero, Complex.intCast_re] at hre
    ring_nf at hre
    have h4n : (4 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (4 * (n : ℝ)) = 1)
    omega
  have hs₁ : HasSum (cotTerm z₁) (Real.pi * Complex.cot (Real.pi * z₁) - 1 / z₁) := by
    rw [cot_series_rep' hz₁]
    exact (summable_cotTerm hz₁).hasSum
  have hs₂ : HasSum (cotTerm z₂) (Real.pi * Complex.cot (Real.pi * z₂) - 1 / z₂) := by
    rw [cot_series_rep' hz₂]
    exact (summable_cotTerm hz₂).hasSum
  have hsum_c : HasSum (fun n : ℕ ↦ (cotTerm z₁ n + cotTerm z₂ n) / (2 * Real.pi))
      (((Real.pi * Complex.cot (Real.pi * z₁) - 1 / z₁) +
        (Real.pi * Complex.cot (Real.pi * z₂) - 1 / z₂)) / (2 * Real.pi)) :=
    (hs₁.add hs₂).div_const (2 * (Real.pi : ℂ))
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz₁0 : z₁ ≠ 0 := fun h ↦ hz₁ ⟨0, by simp [h]⟩
  have hz₂0 : z₂ ≠ 0 := fun h ↦ hz₂ ⟨0, by simp [h]⟩
  let a : ℕ → ℂ := fun k ↦
    (((-1 : ℝ) ^ k * (4 * (2 * (k : ℝ) + 1) * Real.pi) /
      (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ)
  have ha0 : a 0 = (1 / z₁ + 1 / z₂) / (2 * Real.pi) := by
    have hden : ((Real.pi : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < Real.pi ^ 2 + y ^ 2).ne'
    have hz₁_def : z₁ = 1 / 4 - I * (y : ℂ) / (4 * Real.pi) := rfl
    have hz₂_def : z₂ = 1 / 4 + I * (y : ℂ) / (4 * Real.pi) := rfl
    dsimp only [a]
    rw [hz₁_def, hz₂_def, div_add_div _ _
      (by rwa [← hz₁_def]) (by rwa [← hz₂_def])]
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_mul, pow_zero]
    push_cast
    field_simp [hpi0, hden]
    ring_nf
    simp [Complex.I_sq]
    field_simp [hden]
    ring
  have hcot_id :
      (Real.pi * Complex.cot (Real.pi * z₁) + Real.pi * Complex.cot (Real.pi * z₂)) /
        (2 * Real.pi) = (Complex.cosh ((y : ℂ) / 2))⁻¹ := by
    have hcos : Complex.cos (2 * (I * (y : ℂ) / 4)) ≠ 0 := by
      have : 2 * (I * (y : ℂ) / 4) = ((y / 2 : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.cos_mul_I, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hsin_prod : Complex.sin (Real.pi / 4 - I * (y : ℂ) / 4) *
        Complex.sin (Real.pi / 4 + I * (y : ℂ) / 4) =
        Complex.cos (2 * (I * (y : ℂ) / 4)) / 2 := by
      have c1 := Complex.cos_sub (Real.pi / 4 + I * (y : ℂ) / 4) (Real.pi / 4 - I * (y : ℂ) / 4)
      have c2 := Complex.cos_add (Real.pi / 4 + I * (y : ℂ) / 4) (Real.pi / 4 - I * (y : ℂ) / 4)
      have ha : (Real.pi : ℂ) / 4 + I * (y : ℂ) / 4 - (Real.pi / 4 - I * (y : ℂ) / 4) =
          2 * (I * (y : ℂ) / 4) := by ring
      have hb : (Real.pi : ℂ) / 4 + I * (y : ℂ) / 4 + (Real.pi / 4 - I * (y : ℂ) / 4) =
          Real.pi / 2 := by ring
      rw [ha] at c1
      rw [hb, Complex.cos_pi_div_two] at c2
      ring_nf at c1 c2 ⊢
      linear_combination -(1 / 2 : ℂ) * (c1 - c2)
    have hsin1 : Complex.sin (Real.pi / 4 - I * (y : ℂ) / 4) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsin_prod
      exact hcos (by linear_combination -2 * hsin_prod)
    have hsin2 : Complex.sin (Real.pi / 4 + I * (y : ℂ) / 4) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsin_prod
      exact hcos (by linear_combination -2 * hsin_prod)
    have hp1 : (Real.pi : ℂ) * z₁ = Real.pi / 4 - I * (y : ℂ) / 4 := by
      simp only [z₁, u]; field_simp [hpi0]
    have hp2 : (Real.pi : ℂ) * z₂ = Real.pi / 4 + I * (y : ℂ) / 4 := by
      simp only [z₂, u]; field_simp [hpi0]
    rw [hp1, hp2]
    have htrig := cot_pi_div_four_sub_add_cot_add (I * (y : ℂ) / 4) hsin1 hsin2
    have hcos_eq : Complex.cos (2 * (I * (y : ℂ) / 4)) = Complex.cosh ((y : ℂ) / 2) := by
      have : 2 * (I * (y : ℂ) / 4) = ((y : ℂ) / 2) * I := by ring
      rw [this, Complex.cos_mul_I]
    calc
      (Real.pi * Complex.cot (Real.pi / 4 - I * (y : ℂ) / 4) +
          Real.pi * Complex.cot (Real.pi / 4 + I * (y : ℂ) / 4)) / (2 * Real.pi)
        = (Complex.cot (Real.pi / 4 - I * (y : ℂ) / 4) +
            Complex.cot (Real.pi / 4 + I * (y : ℂ) / 4)) / 2 := by field_simp [hpi0]
      _ = (2 / Complex.cos (2 * (I * (y : ℂ) / 4))) / 2 := by rw [htrig]
      _ = (Complex.cosh ((y : ℂ) / 2))⁻¹ := by rw [hcos_eq]; field_simp
  have hterm_split : ∀ n : ℕ,
      (cotTerm z₁ n + cotTerm z₂ n) / (2 * Real.pi) = a (2 * n + 1) + a (2 * n + 2) := by
    intro n
    have hd1 : z₁ - ((n : ℂ) + 1) ≠ 0 :=
      fun h ↦ hz₁ ⟨n + 1, by push_cast; linear_combination -h⟩
    have hd2 : z₂ - ((n : ℂ) + 1) ≠ 0 :=
      fun h ↦ hz₂ ⟨n + 1, by push_cast; linear_combination -h⟩
    have hd3 : z₁ + ((n : ℂ) + 1) ≠ 0 :=
      fun h ↦ hz₁ ⟨-(n + 1), by push_cast; linear_combination -h⟩
    have hd4 : z₂ + ((n : ℂ) + 1) ≠ 0 :=
      fun h ↦ hz₂ ⟨-(n + 1), by push_cast; linear_combination -h⟩
    have ha1 :
        (1 / (z₁ - ((n : ℂ) + 1)) + 1 / (z₂ - ((n : ℂ) + 1))) / (2 * Real.pi) = a (2 * n + 1) := by
      rw [div_add_div _ _ hd1 hd2]
      simp only [a, z₁, z₂, u, pow_succ, pow_mul]
      push_cast
      field_simp
      ring_nf
      simp [Complex.I_sq]
    have ha2 :
        (1 / (z₁ + ((n : ℂ) + 1)) + 1 / (z₂ + ((n : ℂ) + 1))) / (2 * Real.pi) = a (2 * n + 2) := by
      rw [div_add_div _ _ hd3 hd4]
      simp only [a, z₁, z₂, u, pow_add, pow_mul, neg_one_sq, one_pow]
      push_cast
      field_simp
      ring_nf
      simp [Complex.I_sq]
    rw [cotTerm, cotTerm, ← ha1, ← ha2]
    ring
  have hsum_pairs : HasSum (fun n : ℕ ↦ a (2 * n + 1) + a (2 * n + 2))
      (((Real.pi * Complex.cot (Real.pi * z₁) - 1 / z₁) +
        (Real.pi * Complex.cot (Real.pi * z₂) - 1 / z₂)) / (2 * Real.pi)) := by
    simpa only [hterm_split] using hsum_c
  have hvanish_odd : Tendsto (fun N : ℕ ↦ a (2 * N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ (4 / Real.pi) * (1 / (2 * ((2 * N + 1 : ℕ) : ℝ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      have hp1 : 0 < 4 * (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi := by positivity
      have hp2 : 0 < ((2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2 := by positivity
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ((2 * N + 1 : ℕ) : ℝ) + 1),
        abs_of_pos Real.pi_pos, abs_of_pos hp2]
      have hden_ge : ((2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 ≤
          ((2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg y)
      calc
        4 * (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi /
            (((2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2)
          ≤ 4 * (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi /
              ((2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 :=
            div_le_div_of_nonneg_left hp1.le (by positivity) hden_ge
        _ = (4 / Real.pi) * (1 / (2 * ((2 * N + 1 : ℕ) : ℝ) + 1)) := by
            have hne : (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi ≠ 0 := by positivity
            field_simp [hne, Real.pi_ne_zero]
    · have h_inv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * ((2 * N + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have h_odd : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
          tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
        exact tendsto_atTop_add_const_right _ _
          ((tendsto_natCast_atTop_atTop.comp h_odd).const_mul_atTop two_pos)
      simpa using h_inv.const_mul (4 / Real.pi)
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (a (2 * m) + a (2 * m + 1)))
      atTop (𝓝 (∑' m : ℕ, (a (2 * m) + a (2 * m + 1)))) :=
    (hs_pairs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N : ℕ ↦
      a 0 + (∑ n ∈ Finset.range N, (a (2 * n + 1) + a (2 * n + 2))) + a (2 * N + 1))
      atTop (𝓝 (a 0 + (((Real.pi * Complex.cot (Real.pi * z₁) - 1 / z₁) +
        (Real.pi * Complex.cot (Real.pi * z₂) - 1 / z₂)) / (2 * Real.pi)) + 0)) :=
    (tendsto_const_nhds.add hsum_pairs.tendsto_sum_nat).add hvanish_odd
  have heq_seq :
      (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (a (2 * m) + a (2 * m + 1))) =
      (fun N : ℕ ↦
        a 0 + (∑ n ∈ Finset.range N, (a (2 * n + 1) + a (2 * n + 2))) + a (2 * N + 1)) := by
    ext N
    exact sum_even_pairs_eq_shifted_pairs a N
  rw [heq_seq] at ht1
  have huniq := tendsto_nhds_unique ht1 ht2
  rw [huniq, ha0, add_zero, ← hcot_id]
  ring

/-- Elementary half-line exponential Fourier integral:
$\int_0^\infty e^{-a \omega + i y \omega}\,d\omega = \frac{1}{a - i y}$
for $a > 0$, $y \in \mathbb{R}$. -/
private lemma integral_Ioi_cexp_neg_mul_add_I {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∫ ω in Ioi (0 : ℝ), Complex.exp ((-(a : ℂ) + I * (y : ℂ)) * (ω : ℂ))) =
      1 / ((a : ℂ) - I * (y : ℂ)) := by
  let c : ℂ := -(a : ℂ) + I * (y : ℂ)
  have hc_re : c.re < 0 := by simp [c, ha]
  have h := integral_exp_mul_complex_Ioi hc_re 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  have hc_eq : -c = (a : ℂ) - I * (y : ℂ) := by simp [c]; ring
  have hdiv : -1 / c = 1 / -c := by rw [neg_div, div_neg]
  rw [hdiv, hc_eq] at h
  exact h

/-- Symmetric exponential Fourier integral:
$\int_{-\infty}^\infty e^{-a |\omega| + i y \omega}\,d\omega = \frac{2a}{a^2 + y^2}$
for $a > 0$, $y \in \mathbb{R}$. -/
private lemma integral_cexp_neg_mul_abs_add_I {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∫ ω : ℝ, Complex.exp ((-(a : ℂ) * ((|ω| : ℝ) : ℂ)) + I * (y : ℂ) * (ω : ℂ))) =
      ((2 * a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have h1 := integral_Ioi_cexp_neg_mul_add_I ha y
  have h2 := integral_Ioi_cexp_neg_mul_add_I ha (-y)
  have hint_pos : IntegrableOn (fun ω : ℝ ↦
      Complex.exp ((-(a : ℂ) * ((|ω| : ℝ) : ℂ)) + I * (y : ℂ) * (ω : ℂ))) (Ioi 0) := by
    have hi := integrableOn_exp_mul_complex_Ioi
      (by simp [ha] : (-(a : ℂ) + I * (y : ℂ)).re < 0) 0
    refine hi.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hω)]
    push_cast; congr 1; ring
  have hint_neg : IntegrableOn (fun ω : ℝ ↦
      Complex.exp ((-(a : ℂ) * ((|ω| : ℝ) : ℂ)) + I * (y : ℂ) * (ω : ℂ))) (Iic 0) := by
    have hi := integrableOn_exp_mul_complex_Ioi
      (by simp [ha] : (-(a : ℂ) + I * (-y : ℝ)).re < 0) 0
    have hcomp : IntegrableOn (fun ω : ℝ ↦
        Complex.exp ((-(a : ℂ) + I * (-y : ℝ)) * ((-ω : ℝ) : ℂ))) (Iio 0) := by
      simpa using hi.comp_neg
    refine (hcomp.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun ω hω ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos (mem_Iic.mp hω)]
    push_cast; congr 1; ring
  rw [← setIntegral_univ, ← Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos]
  have h_ic : (∫ ω in Iic (0 : ℝ),
      Complex.exp ((-(a : ℂ) * ((|ω| : ℝ) : ℂ)) + I * (y : ℂ) * (ω : ℂ))) =
      1 / ((a : ℂ) + I * (y : ℂ)) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_neg_eq_self]
    have hae0 : ∀ᵐ ω : ℝ, ω ≠ 0 := by rw [ae_iff]; simp
    have hind : (fun ω : ℝ ↦ (Iic (0 : ℝ)).indicator (fun x : ℝ ↦
        Complex.exp ((-(a : ℂ) * ((|x| : ℝ) : ℂ)) + I * (y : ℂ) * (x : ℂ))) (-ω)) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun ω : ℝ ↦
          Complex.exp ((-(a : ℂ) + I * ((-y : ℝ) : ℂ)) * (ω : ℂ))) := by
      filter_upwards [hae0] with ω hω
      by_cases hpos : 0 < ω
      · have hmem1 : -ω ∈ Iic (0 : ℝ) := by simp [hpos.le]
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem (mem_Ioi.mpr hpos)]
        rw [abs_neg, abs_of_pos hpos]
        push_cast; congr 1; ring
      · have hle : ω ≤ 0 := le_of_not_gt hpos
        have hlt : ω < 0 := lt_of_le_of_ne hle hω
        have hnotmem1 : -ω ∉ Iic (0 : ℝ) := by simp [hlt]
        have hnotmem2 : ω ∉ Ioi (0 : ℝ) := by simp [hle]
        rw [Set.indicator_of_notMem hnotmem1, Set.indicator_of_notMem hnotmem2]
    rw [integral_congr_ae hind, integral_indicator measurableSet_Ioi, h2]
    push_cast; congr 1; ring
  have h_oi : (∫ ω in Ioi (0 : ℝ),
      Complex.exp ((-(a : ℂ) * ((|ω| : ℝ) : ℂ)) + I * (y : ℂ) * (ω : ℂ))) =
      1 / ((a : ℂ) - I * (y : ℂ)) := by
    have heq : EqOn (fun ω : ℝ ↦
          Complex.exp ((-(a : ℂ) * ((|ω| : ℝ) : ℂ)) + I * (y : ℂ) * (ω : ℂ)))
        (fun ω : ℝ ↦ Complex.exp ((-(a : ℂ) + I * (y : ℂ)) * (ω : ℂ))) (Ioi 0) := by
      intro ω hω
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hω)]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, h1]
  rw [h_ic, h_oi]
  have hd1 : (a : ℂ) + I * (y : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [ha.ne'] at this
  have hd2 : (a : ℂ) - I * (y : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [ha.ne'] at this
  have hd3 : ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < a ^ 2 + y ^ 2).ne'
  rw [div_add_div _ _ hd1 hd2]
  push_cast
  field_simp [hd1, hd2, hd3]
  linear_combination 2 * (a : ℂ) * (y : ℂ) ^ 2 * Complex.I_sq

/-- Self-reciprocity of the hyperbolic secant under Fourier transform:
$$\int_{-\infty}^\infty e^{i y \omega} \frac{1}{\cosh(\pi \omega)}\,d\omega =
\frac{1}{\cosh(y / 2)}.$$ -/
private def sechFourierTerm (y : ℝ) (k : ℕ) (ω : ℝ) : ℂ :=
  2 * (-1 : ℂ) ^ k * Complex.exp ((-(((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * ((|ω| : ℝ) : ℂ)) +
    I * (y : ℂ) * (ω : ℂ))

private def sechFourierPair (y : ℝ) (m : ℕ) (ω : ℝ) : ℂ :=
  sechFourierTerm y (2 * m) ω + sechFourierTerm y (2 * m + 1) ω

private lemma hasSum_sechFourierTerm (y : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    HasSum (fun k : ℕ ↦ sechFourierTerm y k ω)
      (Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) := by
  have hcosh_real : (Real.cosh (Real.pi * ω))⁻¹ =
      2 * Real.exp (-(Real.pi * |ω|)) * (1 + Real.exp (-2 * (Real.pi * |ω|)))⁻¹ := by
    rw [Real.cosh_eq]
    have habs_cosh : Real.exp (Real.pi * ω) + Real.exp (-(Real.pi * ω)) =
        Real.exp (Real.pi * |ω|) + Real.exp (-(Real.pi * |ω|)) := by
      rcases le_total 0 ω with hω0 | hω0
      · rw [abs_of_nonneg hω0]
      · rw [abs_of_nonpos hω0, mul_neg, neg_neg, add_comm]
    rw [habs_cosh]
    have he_pos : Real.exp (Real.pi * |ω|) ≠ 0 := (Real.exp_pos _).ne'
    have hden : 1 + Real.exp (-2 * (Real.pi * |ω|)) ≠ 0 := by positivity
    have hden2 : (Real.exp (Real.pi * |ω|) + Real.exp (-(Real.pi * |ω|))) / 2 ≠ 0 := by positivity
    have hexp2 : Real.exp (-2 * (Real.pi * |ω|)) = (Real.exp (Real.pi * |ω|))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    rw [Real.exp_neg, hexp2]
    field_simp [he_pos, hden, hden2]
  have hcosh_eq : (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ =
      2 * Complex.exp (-((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))) *
        (1 + Complex.exp (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))))⁻¹ := by
    have hcast : Complex.cosh (Real.pi * (ω : ℂ)) = (Real.cosh (Real.pi * ω) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_inv, hcosh_real]
    push_cast
    rfl
  have hgeom : HasSum (fun k : ℕ ↦ (-Complex.exp (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ)))) ^ k)
      (1 + Complex.exp (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))))⁻¹ := by
    have hnorm : ‖-Complex.exp (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ)))‖ < 1 := by
      rw [norm_neg, Complex.norm_exp]
      have hre : (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))).re = -2 * (Real.pi * |ω|) := by simp
      rw [hre, Real.exp_lt_one_iff]
      have : 0 < Real.pi * |ω| := mul_pos Real.pi_pos (abs_pos.mpr hω)
      linarith
    simpa [sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one hnorm
  have hmul := hgeom.mul_left
    (Complex.exp (I * (y : ℂ) * (ω : ℂ)) *
      (2 * Complex.exp (-((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ)))))
  rw [mul_assoc (Complex.exp _), ← hcosh_eq] at hmul
  refine hmul.congr_fun (fun k ↦ ?_)
  have hpow_neg : (-Complex.exp (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ)))) ^ k =
      (-1 : ℂ) ^ k * Complex.exp (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))) ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow_neg, ← Complex.exp_nat_mul]
  unfold sechFourierTerm
  have hcexp_eq :
      Complex.exp (I * (y : ℂ) * (ω : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))) *
        Complex.exp ((k : ℂ) * (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ)))) =
      Complex.exp ((-(((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * ((|ω| : ℝ) : ℂ)) +
        I * (y : ℂ) * (ω : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  symm
  calc
    Complex.exp (I * (y : ℂ) * (ω : ℂ)) *
        (2 * Complex.exp (-((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ)))) *
        ((-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ)))))
      = 2 * (-1 : ℂ) ^ k *
          (Complex.exp (I * (y : ℂ) * (ω : ℂ)) *
            Complex.exp (-((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))) *
            Complex.exp ((k : ℂ) * (-2 * ((Real.pi : ℂ) * ((|ω| : ℝ) : ℂ))))) := by ring
    _ = _ := by rw [hcexp_eq]

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ω : ℝ ↦ Real.exp (-a * ω)) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_complex_Ioi (by simp [ha] : (-(a : ℂ)).re < 0) 0).re
  simp only [RCLike.re_to_complex] at hi
  refine hi.congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have : (-(a : ℂ) * (ω : ℂ)).re = -a * ω := by simp
  rw [Complex.exp_re, this]
  simp

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ ↦ Real.exp (-a * |ω|)) := by
  have hpos : IntegrableOn (fun ω : ℝ ↦ Real.exp (-a * ω)) (Ioi 0) :=
    integrableOn_exp_neg_mul_Ioi ha
  have hneg : IntegrableOn (fun ω : ℝ ↦ Real.exp (-a * (-ω))) (Iic 0) := by
    have hcomp : IntegrableOn (fun ω : ℝ ↦ Real.exp (-a * (-ω))) (Iio 0) := by
      simpa using hpos.comp_neg
    exact hcomp.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  refine (hneg.congr_fun (fun ω hω ↦ ?_) measurableSet_Iic).union
    (hpos.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioi)
  · rw [abs_of_nonpos (mem_Iic.mp hω)]
  · rw [abs_of_pos (mem_Ioi.mp hω)]

private lemma integrable_exp_neg_mul_sq_add_linear {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 + b * x)) := by
  have hg : Integrable (fun x : ℝ ↦
      Real.exp (b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2)) :=
    ((integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))).const_mul _
  refine hg.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  field_simp [ha.ne']
  ring

private lemma sechFourierPair_eq (y : ℝ) (m : ℕ) (ω : ℝ) :
    sechFourierPair y m ω = Complex.exp (I * (y : ℂ) * (ω : ℂ)) *
      ((2 * Real.exp (-((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) * |ω|) -
        2 * Real.exp (-((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) * |ω|) : ℝ) : ℂ) := by
  simp only [sechFourierPair, sechFourierTerm, pow_succ, pow_mul]
  push_cast
  rw [Complex.exp_add, Complex.exp_add]
  ring_nf

private lemma sechFourierPair_diff_nonneg (m : ℕ) (ω : ℝ) :
    0 ≤ 2 * Real.exp (-((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) * |ω|) -
        2 * Real.exp (-((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) * |ω|) := by
  have hle : -((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) * |ω| ≤
      -((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) * |ω| := by
    push_cast
    nlinarith [Real.pi_pos, abs_nonneg ω]
  linarith [Real.exp_le_exp.mpr hle]

private lemma integrable_sechFourierTerm (y : ℝ) (k : ℕ) : Integrable (sechFourierTerm y k) := by
  refine ((integrable_exp_neg_mul_abs (by positivity :
      0 < (2 * (k : ℝ) + 1) * Real.pi)).const_mul 2).mono' (by unfold sechFourierTerm; fun_prop)
    (ae_of_all _ fun ω ↦ ?_)
  simp only [sechFourierTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_ofNat, Complex.norm_exp]
  have hre : ((-(((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * ((|ω| : ℝ) : ℂ)) +
      I * (y : ℂ) * (ω : ℂ)).re = -((2 * (k : ℝ) + 1) * Real.pi) * |ω| := by simp
  rw [hre]

private lemma integral_two_mul_exp_neg_odd_pi_abs (k : ℕ) :
    (∫ ω : ℝ, 2 * Real.exp (-((2 * (k : ℝ) + 1) * Real.pi) * |ω|)) =
      4 / ((2 * (k : ℝ) + 1) * Real.pi) := by
  have ha : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity
  have h0 := integral_cexp_neg_mul_abs_add_I ha 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sq] at h0
  have hcast :
      (∫ ω : ℝ, Complex.exp (-(((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * ((|ω| : ℝ) : ℂ))) =
        ((∫ ω : ℝ, Real.exp (-((2 * (k : ℝ) + 1) * Real.pi) * |ω|) : ℝ) : ℂ) := by
    change (∫ ω : ℝ, _) = RCLike.ofReal (∫ ω : ℝ, _)
    rw [← integral_ofReal]
    congr 1 with ω
    have hpt :
        Complex.exp (-(((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * ((|ω| : ℝ) : ℂ)) =
          ((Real.exp (-((2 * (k : ℝ) + 1) * Real.pi) * |ω|) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    exact hpt
  rw [hcast] at h0
  have hreal := Complex.ofReal_injective h0
  rw [integral_const_mul, hreal]
  field_simp [ha.ne']
  ring

private lemma summable_integral_norm_sechFourierPair (y : ℝ) :
    Summable (fun m : ℕ ↦ ∫ ω : ℝ, ‖sechFourierPair y m ω‖) := by
  refine Summable.of_nonneg_of_le (f := fun m : ℕ ↦ (3 / Real.pi) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 2))
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
  · have hnorm_eq : (fun ω : ℝ ↦ ‖sechFourierPair y m ω‖) = fun ω : ℝ ↦
        2 * Real.exp (-((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) * |ω|) -
          2 * Real.exp (-((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) * |ω|) := by
      ext ω
      have hphase : ‖Complex.exp (I * (y : ℂ) * (ω : ℂ))‖ = 1 := by
        have : I * (y : ℂ) * (ω : ℂ) = I * ((y * ω : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_exp_I_mul_ofReal]
      rw [sechFourierPair_eq, norm_mul, hphase, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (sechFourierPair_diff_nonneg m ω)]
    have he1 := (integrable_exp_neg_mul_abs (by positivity :
      0 < (2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi)).const_mul 2
    have he2 := (integrable_exp_neg_mul_abs (by positivity :
      0 < (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi)).const_mul 2
    rw [hnorm_eq, integral_sub he1 he2,
      integral_two_mul_exp_neg_odd_pi_abs (2 * m),
      integral_two_mul_exp_neg_odd_pi_abs (2 * m + 1)]
    have h1 : (2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi ≠ 0 := by positivity
    have h2 : (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi ≠ 0 := by positivity
    have hpos1 : 0 < (2 * ((2 * m : ℕ) : ℝ) + 1) * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi :=
      by positivity
    have hdiff :
        4 / ((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) -
          4 / ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) =
        8 / ((2 * ((2 * m : ℕ) : ℝ) + 1) * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) := by
      field_simp [h1, h2]
      push_cast; ring
    have hrhs : (3 / Real.pi) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 2) =
        3 / (((m : ℝ) + 1) ^ 2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
    rw [hdiff, hrhs, div_le_div_iff₀ hpos1 (by positivity)]
    push_cast at hpos1 ⊢
    nlinarith [Real.pi_pos, sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) Real.pi_pos.le]
  · have hs_inv_sq : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      have h2 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective 1)
      simpa [Function.comp_def, one_div] using h2
    exact hs_inv_sq.mul_left (3 / Real.pi)

theorem integral_cexp_mul_inv_cosh_pi (y : ℝ) :
    (∫ ω : ℝ, Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) =
      (Complex.cosh ((y : ℂ) / 2))⁻¹ := by
  have hpoint_g : ∀ ω : ℝ, ω ≠ 0 → HasSum (fun m : ℕ ↦ sechFourierPair y m ω)
      (Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) :=
    fun ω hω ↦ hasSum_even_odd_pairs (fun k ↦ sechFourierTerm y k ω) _ (hasSum_sechFourierTerm y hω)
  have hae_ne : ∀ᵐ ω : ℝ, ω ≠ 0 := by
    rw [ae_iff]
    simp
  have hae_eq : (fun ω : ℝ ↦
      Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) =ᵐ[volume]
      fun ω : ℝ ↦ ∑' m : ℕ, sechFourierPair y m ω := by
    filter_upwards [hae_ne] with ω hω
    exact (hpoint_g ω hω).tsum_eq.symm
  have hint_g : ∀ m : ℕ, Integrable (sechFourierPair y m) := fun m ↦
    (integrable_sechFourierTerm y (2 * m)).add (integrable_sechFourierTerm y (2 * m + 1))
  have hlint : (∑' m : ℕ, ∫⁻ ω : ℝ, ‖sechFourierPair y m ω‖ₑ) ≠ ⊤ := by
    have hcongr : (fun m : ℕ ↦ ∫⁻ ω : ℝ, ‖sechFourierPair y m ω‖ₑ) =
        fun m : ℕ ↦ ENNReal.ofReal (∫ ω : ℝ, ‖sechFourierPair y m ω‖) := by
      ext m
      exact (ofReal_integral_norm_eq_lintegral_eNorm (hint_g m)).symm
    rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (summable_integral_norm_sechFourierPair y)]
    exact ENNReal.ofReal_ne_top
  rw [integral_congr_ae hae_eq, integral_tsum (fun m ↦ (hint_g m).aestronglyMeasurable) hlint]
  have hint_f_val : ∀ k : ℕ,
      (∫ ω : ℝ, sechFourierTerm y k ω) =
        (((-1 : ℝ) ^ k * (4 * (2 * (k : ℝ) + 1) * Real.pi) /
          (((2 * (k : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro k
    have ha : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity
    simp only [sechFourierTerm, integral_const_mul, integral_cexp_neg_mul_abs_add_I ha y]
    push_cast
    field_simp [ha.ne']
    ring
  have hterm_g : ∀ m : ℕ,
      (∫ ω : ℝ, sechFourierPair y m ω) =
        ((((-1 : ℝ) ^ (2 * m) * (4 * (2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) /
          (((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ) +
          (((-1 : ℝ) ^ (2 * m + 1) * (4 * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) /
          (((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
    intro m
    unfold sechFourierPair
    rw [integral_add (integrable_sechFourierTerm y (2 * m))
      (integrable_sechFourierTerm y (2 * m + 1)), hint_f_val, hint_f_val]
  have hs_pairs : Summable (fun m : ℕ ↦
      (((-1 : ℝ) ^ (2 * m) * (4 * (2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) /
        (((2 * ((2 * m : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ) +
      (((-1 : ℝ) ^ (2 * m + 1) * (4 * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) /
        (((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) * Real.pi) ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
    have hs_int : Summable (fun m : ℕ ↦ ∫ ω : ℝ, sechFourierPair y m ω) :=
      Summable.of_norm ((summable_integral_norm_sechFourierPair y).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun m ↦ norm_integral_le_integral_norm _))
    simpa only [hterm_g] using hs_int
  simp_rw [hterm_g]
  exact tsum_inv_cosh_half_pairs y hs_pairs

/-! ### Inverse Fourier Representation and Modular Transformation of `g(z, t)` -/

/-- Inverse Fourier integral representation of $g(z, t)$ for all $z \in \mathbb{C}$ and $t > 0$:
$$g(z, t) = \int_{-\infty}^\infty
\frac{e^{-\frac{1}{2}\omega^2 t + i\omega z}}{\cosh(\pi \omega)}\,d\omega.$$ -/
theorem coshGaussianIntegral_eq_integral_inv_cosh_pi {t : ℝ} (ht : 0 < t) (z : ℂ) :
    coshGaussianIntegral z t =
      ∫ ω : ℝ, Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2 * t + I * (ω : ℂ) * z) *
        (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold coshGaussianIntegral
  have hrewrite : ∀ y : ℝ,
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹ =
        ∫ ω : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          (Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) := by
    intro y
    rw [integral_const_mul, integral_cexp_mul_inv_cosh_pi y]
  simp_rw [hrewrite]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((p.1 : ℂ) - z) ^ 2) *
        (Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ)) * (Complex.cosh (Real.pi * (p.2 : ℂ)))⁻¹))
      (volume.prod volume) := by
    have h1 : Integrable (fun y : ℝ ↦
        ‖((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)‖) :=
      (integrable_cexp_neg_sq_div ht z).norm
    have h2 : Integrable (fun ω : ℝ ↦ 2 * Real.exp (-Real.pi * |ω|)) :=
      (integrable_exp_neg_mul_abs Real.pi_pos).const_mul 2
    refine (h1.mul_prod h2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    have hphase : ‖Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
      have : I * (p.1 : ℂ) * (p.2 : ℂ) = I * ((p.1 * p.2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, norm_mul _ (Complex.cosh _)⁻¹, hphase, one_mul]
    exact mul_le_mul_of_nonneg_left (norm_inv_cosh_pi_le p.2) (norm_nonneg _)
  rw [integral_integral_swap hint_prod]
  congr 1 with ω
  have hpt : ∀ y : ℝ,
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) =
      (Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2 * t + I * (ω : ℂ) * z) *
        (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) *
      (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + I * (ω : ℂ) * t)) ^ 2)) := by
    intro y
    calc
      _ = (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ * ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            (Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
              Complex.exp (I * (y : ℂ) * (ω : ℂ))) := by ring
      _ = (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ * ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            (Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2 * t + I * (ω : ℂ) * z) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + I * (ω : ℂ) * t)) ^ 2)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            field_simp [ht0]
            ring_nf
            simp [Complex.I_sq]
      _ = _ := by ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_cexp_neg_sq_div_eq_one ht (z + I * (ω : ℂ) * t), mul_one]

/-- Modular transformation law for $g(z, t)$ (`\label{prop:1}`, `\label{Mordell5g}`):
$$g(z, t) = \sqrt{\frac{2\pi}{t}} e^{-\frac{1}{2t}z^2}
g\left(\frac{2\pi z}{i t}, \frac{4\pi^2}{t}\right).$$ -/
theorem coshGaussianIntegral_modular {t : ℝ} (ht : 0 < t) (z : ℂ) :
    coshGaussianIntegral z t =
      (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
        coshGaussianIntegral (2 * Real.pi * z / (I * t)) (4 * Real.pi ^ 2 / t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [coshGaussianIntegral_eq_integral_inv_cosh_pi ht z]
  have hscale :
      (∫ ω : ℝ, Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2 * t + I * (ω : ℂ) * z) *
        (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) =
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ u : ℝ, Complex.exp (-(1 / 2 : ℂ) * ((u : ℂ) / (2 * Real.pi)) ^ 2 * t -
          I * ((u : ℂ) / (2 * Real.pi)) * z) * (Complex.cosh ((u : ℂ) / 2))⁻¹ := by
    have hcomp := Measure.integral_comp_div (fun ω : ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2 * t + I * (ω : ℂ) * z) *
        (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) (-(2 * Real.pi))
    have habs : |-(2 * Real.pi)| = 2 * Real.pi := by
      rw [abs_neg, abs_of_pos (by positivity)]
    rw [habs, Complex.real_smul] at hcomp
    have hmul := congrArg (fun w : ℂ ↦ ((2 * Real.pi)⁻¹ : ℂ) * w) hcomp
    have hcancel : ((2 * Real.pi)⁻¹ : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [hpi0]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    rw [← hmul]
    congr 2
    ext u
    have hcosh_arg : Complex.cosh ((Real.pi : ℂ) * (((u / -(2 * Real.pi) : ℝ) : ℂ))) =
        Complex.cosh ((u : ℂ) / 2) := by
      have harg : (Real.pi : ℂ) * (((u / -(2 * Real.pi) : ℝ) : ℂ)) = -((u : ℂ) / 2) := by
        push_cast; field_simp [hpi0]
      rw [harg, Complex.cosh_neg]
    rw [hcosh_arg]
    congr 2
    push_cast
    ring
  rw [hscale]
  unfold coshGaussianIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1 with u
  have hsqrt_rel :
      ((2 * Real.pi)⁻¹ : ℂ) =
        (Real.sqrt (2 * Real.pi / t) : ℂ) *
          ((Real.sqrt (2 * Real.pi * (4 * Real.pi ^ 2 / t)))⁻¹ : ℂ) := by
    have hs2 : Real.sqrt (2 * Real.pi * (4 * Real.pi ^ 2 / t)) =
        2 * Real.pi * Real.sqrt (2 * Real.pi / t) := by
      have : 2 * Real.pi * (4 * Real.pi ^ 2 / t) = (2 * Real.pi) ^ 2 * (2 * Real.pi / t) := by
        ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hs2]
    push_cast
    have hsq0 : (Real.sqrt (2 * Real.pi / t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi0, hsq0]
  have hexp_sq :
      Complex.exp (-(1 / 2 : ℂ) * ((u : ℂ) / (2 * Real.pi)) ^ 2 * t -
        I * ((u : ℂ) / (2 * Real.pi)) * z) =
      Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
        Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
          ((u : ℂ) - 2 * Real.pi * z / (I * t)) ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [ht0, hpi0, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq, pow_three]
  calc
    ((2 * Real.pi)⁻¹ : ℂ) *
        (Complex.exp (-(1 / 2 : ℂ) * ((u : ℂ) / (2 * Real.pi)) ^ 2 * t -
          I * ((u : ℂ) / (2 * Real.pi)) * z) * (Complex.cosh ((u : ℂ) / 2))⁻¹)
      = ((Real.sqrt (2 * Real.pi / t) : ℂ) *
          ((Real.sqrt (2 * Real.pi * (4 * Real.pi ^ 2 / t)))⁻¹ : ℂ)) *
        (Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
            ((u : ℂ) - 2 * Real.pi * z / (I * t)) ^ 2) *
          (Complex.cosh ((u : ℂ) / 2))⁻¹) := by rw [hsqrt_rel, hexp_sq]
    _ = (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          (((Real.sqrt (2 * Real.pi * (4 * Real.pi ^ 2 / t)))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
              ((u : ℂ) - 2 * Real.pi * z / (I * t)) ^ 2) *
            (Complex.cosh ((u : ℂ) / 2))⁻¹) := by ring

/-! ### The Mordell Integral and Appendix A Functional Equations (`\label{sec:app.A}`) -/

section MordellIntegral

open scoped MatrixGroups

/-- Evenness of the Mordell integral in its first argument: $h(-z; \tau) = h(z; \tau)$
(`\label{Mordell4}`, Proposition A.1(4)). -/
theorem mordellIntegral_neg (z : ℂ) (τ : UpperHalfPlane) :
    ModularForm.mordellIntegral (-z) τ = ModularForm.mordellIntegral z τ :=
  ModularForm.mordellIntegral_neg z τ

/-- First quasi-periodicity relation for the Mordell integral (`\label{Mprop1}`,
Proposition A.1(1)):
$$h(z; \tau) + h(z + 1; \tau) =
\frac{2}{(-i\tau)^{1/2}} e^{\frac{\pi i}{\tau}(z + \frac{1}{2})^2}.$$ -/
theorem mordellIntegral_add_one (τ : UpperHalfPlane) (z : ℂ) :
    ModularForm.mordellIntegral z τ + ModularForm.mordellIntegral (z + 1) τ =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (Real.pi * I / (τ : ℂ) * (z + 1 / 2) ^ 2) :=
  ModularForm.mordellIntegral_add_one z τ

/-- Second quasi-periodicity relation for the Mordell integral (`\label{Mprop2}`,
Proposition A.1(2)):
$$h(z; \tau) + e^{-2\pi i z - \pi i \tau} h(z + \tau; \tau) =
2 e^{-\pi i z - \pi i \tau / 4}.$$ -/
theorem mordellIntegral_add_tau (τ : UpperHalfPlane) (z : ℂ) :
    ModularForm.mordellIntegral z τ +
        Complex.exp (-2 * Real.pi * I * z - Real.pi * I * (τ : ℂ)) *
          ModularForm.mordellIntegral (z + (τ : ℂ)) τ =
      2 * Complex.exp (-Real.pi * I * z - Real.pi * I * (τ : ℂ) / 4) :=
  ModularForm.mordellIntegral_add_tau z τ

/-- Bridge between $g(z, t)$ and the Mordell integral (`\label{g2h}`):
$$g(z, t) = \sqrt{\frac{2\pi}{t}} e^{-\frac{1}{2t}z^2}
h\left(\frac{z}{t}; \frac{2\pi i}{t}\right).$$ -/
theorem coshGaussianIntegral_eq_mordellIntegral {t : ℝ} (ht : 0 < t) (z : ℂ) :
    coshGaussianIntegral z t =
      (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
        ModularForm.mordellIntegral (z / t)
          ⟨I * (2 * Real.pi / t), by
            rw [show (2 * (Real.pi : ℂ) / (t : ℂ)) = ((2 * Real.pi / t : ℝ) : ℂ) by
                push_cast; rfl,
              Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, one_mul, zero_add]
            positivity⟩ := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [← ModularForm.mordellIntegral_neg (z / t)]
  rw [ModularForm.mordellIntegral_eq_complex_cosh]
  unfold coshGaussianIntegral
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦
    ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
      (Complex.cosh ((y : ℂ) / 2))⁻¹) (2 * Real.pi)
  rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul] at hcomp
  have hmul := congrArg (fun w : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * w) hcomp
  have hcancel : ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  rw [← hmul]
  simp_rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hsqrt_rel :
      ((2 * Real.pi : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) =
        (Real.sqrt (2 * Real.pi / t) : ℂ) := by
    have hs1 : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi / t) * t := by
      have : 2 * Real.pi * t = (2 * Real.pi / t) * t ^ 2 := by field_simp [ht.ne']
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
    rw [hs1]
    push_cast
    have hsq0 : (Real.sqrt (2 * Real.pi / t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq_eq : (Real.sqrt (2 * Real.pi / t) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) / (t : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi / t)
    calc
      2 * (Real.pi : ℂ) * ((Real.sqrt (2 * Real.pi / t) : ℂ) * (t : ℂ))⁻¹
        = (Real.sqrt (2 * Real.pi / t) : ℂ) ^ 2 * t *
            ((Real.sqrt (2 * Real.pi / t) : ℂ) * (t : ℂ))⁻¹ := by
              rw [hsq_eq]; field_simp [ht0]
      _ = (Real.sqrt (2 * Real.pi / t) : ℂ) := by
              field_simp [ht0, hsq0]
  have hexp_eq :
      Complex.exp (-(1 / (2 * (t : ℂ))) * (((2 * Real.pi * x : ℝ) : ℂ) - z) ^ 2) =
        Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          Complex.exp (Real.pi * I * (x : ℂ) ^ 2 * (I * (2 * Real.pi / t)) -
            2 * Real.pi * (x : ℂ) * (-(z / t))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [ht0]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hcosh_arg : Complex.cosh (((2 * Real.pi * x : ℝ) : ℂ) / 2) =
      Complex.cosh (Real.pi * (x : ℂ)) := by
    push_cast; congr 1; ring
  rw [hcosh_arg, hexp_eq]
  calc
    ((2 * Real.pi : ℝ) : ℂ) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          (Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
            Complex.exp (Real.pi * I * (x : ℂ) ^ 2 * (I * (2 * Real.pi / t)) -
              2 * Real.pi * (x : ℂ) * (-(z / t)))) *
          (Complex.cosh (Real.pi * (x : ℂ)))⁻¹)
      = (((2 * Real.pi : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ)) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          (Complex.exp (Real.pi * I * (x : ℂ) ^ 2 * (I * (2 * Real.pi / t)) -
            2 * Real.pi * (x : ℂ) * (-(z / t))) *
            (Complex.cosh (Real.pi * (x : ℂ)))⁻¹) := by ring
    _ = _ := by rw [hsqrt_rel, ← div_eq_mul_inv]

/-- Bridge between $g(z, t)$ and $h(iz/(2\pi); it/(2\pi))$ (`\label{g2hp}`):
$$g(z, t) = h\left(\frac{i z}{2\pi}; \frac{i t}{2\pi}\right).$$ -/
theorem coshGaussianIntegral_eq_mordellIntegral_imag {t : ℝ} (ht : 0 < t) (z : ℂ) :
    coshGaussianIntegral z t =
      ModularForm.mordellIntegral (I * z / (2 * Real.pi))
        ⟨I * t / (2 * Real.pi), by
          rw [show I * (t : ℂ) / (2 * (Real.pi : ℂ)) = I * ((t / (2 * Real.pi) : ℝ) : ℂ) by
              push_cast; ring,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, one_mul, zero_add]
          positivity⟩ := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [coshGaussianIntegral_modular ht z,
    coshGaussianIntegral_eq_mordellIntegral (by positivity : 0 < 4 * Real.pi ^ 2 / t)]
  have hs1 : Real.sqrt (2 * Real.pi / t) * Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (2 * Real.pi / t) * (2 * Real.pi / (4 * Real.pi ^ 2 / t)) = 1 := by
      field_simp [ht.ne', Real.pi_ne_zero]
      ring
    rw [this, Real.sqrt_one]
  have hs_c : (Real.sqrt (2 * Real.pi / t) : ℂ) *
      (Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) : ℂ) = 1 := by
    exact_mod_cast hs1
  have hexp_cancel :
      Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
        Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
          (2 * Real.pi * z / (I * t)) ^ 2) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -(1 / (2 * (t : ℂ))) * z ^ 2 +
        -(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) * (2 * Real.pi * z / (I * t)) ^ 2 = 0 := by
      push_cast
      field_simp [ht0, hpi0, Complex.I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
    rw [h0, Complex.exp_zero]
  have harg1 :
      (2 * Real.pi * z / (I * t)) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ) =
        -(I * z / (2 * Real.pi)) := by
    push_cast
    field_simp [ht0, hpi0, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  have harg2 : I * (2 * (Real.pi : ℂ) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ)) =
      I * (t : ℂ) / (2 * Real.pi) := by
    push_cast
    field_simp [ht0, hpi0]
    ring
  have hτ_eq :
      (⟨I * (2 * (Real.pi : ℂ) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ)), by
        rw [show (2 * (Real.pi : ℂ) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ)) =
            ((2 * Real.pi / (4 * Real.pi ^ 2 / t) : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul, zero_add]
        positivity⟩ : UpperHalfPlane) =
      ⟨I * (t : ℂ) / (2 * Real.pi), by
        rw [show I * (t : ℂ) / (2 * (Real.pi : ℂ)) = I * ((t / (2 * Real.pi) : ℝ) : ℂ) by
            push_cast; ring,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul, zero_add]
        positivity⟩ := UpperHalfPlane.ext harg2
  rw [harg1, hτ_eq]
  calc
    (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
        ((Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) : ℂ) *
          Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
            (2 * Real.pi * z / (I * t)) ^ 2) *
          ModularForm.mordellIntegral (-(I * z / (2 * Real.pi)))
            ⟨I * (t : ℂ) / (2 * Real.pi), _⟩)
      = ((Real.sqrt (2 * Real.pi / t) : ℂ) *
          (Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) : ℂ)) *
        (Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
            (2 * Real.pi * z / (I * t)) ^ 2)) *
        ModularForm.mordellIntegral (-(I * z / (2 * Real.pi)))
          ⟨I * (t : ℂ) / (2 * Real.pi), _⟩ := by ring
    _ = ModularForm.mordellIntegral (I * z / (2 * Real.pi))
          ⟨I * (t : ℂ) / (2 * Real.pi), _⟩ := by
        rw [hs_c, hexp_cancel, one_mul, one_mul, ModularForm.mordellIntegral_neg]

/-- Modular transformation of the Mordell integral (`\label{Mordell5}`, Proposition A.1(5)):
$$h\left(\frac{z}{\tau}; -\frac{1}{\tau}\right) =
(-i\tau)^{1/2} e^{-\pi i \frac{z^2}{\tau}} h(z; \tau).$$ -/
theorem mordellIntegral_modular (τ : UpperHalfPlane) (z : ℂ) :
    ModularForm.mordellIntegral (z / (τ : ℂ))
        ⟨-1 / (τ : ℂ), by
          rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
          exact div_pos τ.im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero τ))⟩ =
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi * I * z ^ 2 / (τ : ℂ)) *
        ModularForm.mordellIntegral z τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hIτ0 : -I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ0
  have hcpow0 : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hIτ0)
  have hinv_im : 0 < (-1 / (τ : ℂ)).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos τ.im_pos (Complex.normSq_pos.mpr hτ0)
  let τ' : UpperHalfPlane := ⟨-1 / (τ : ℂ), hinv_im⟩
  have hh_fubini : ModularForm.mordellIntegral z τ =
      ∫ ω : ℝ, (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ *
        ∫ x : ℝ, Complex.exp (I * (2 * Real.pi * (ω : ℂ) + 2 * Real.pi * I * z) * (x : ℂ)) *
          Complex.exp (-(-I * Real.pi * (τ : ℂ)) * (x : ℂ) ^ 2) := by
    rw [ModularForm.mordellIntegral_eq_complex_cosh]
    have hrew : ∀ x : ℝ,
        Complex.exp (Real.pi * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * Real.pi * (x : ℂ) * z) /
            Complex.cosh (Real.pi * (x : ℂ)) =
          ∫ ω : ℝ, Complex.exp (I * Real.pi * (τ : ℂ) * (x : ℂ) ^ 2 - 2 * Real.pi * z * (x : ℂ)) *
            (Complex.exp (I * ((2 * Real.pi * x : ℝ) : ℂ) * (ω : ℂ)) *
              (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) := by
      intro x
      rw [integral_const_mul, integral_cexp_mul_inv_cosh_pi (2 * Real.pi * x), div_eq_mul_inv]
      push_cast
      have harg1 : Real.pi * I * (x : ℂ) ^ 2 * (τ : ℂ) - 2 * Real.pi * (x : ℂ) * z =
          I * Real.pi * (τ : ℂ) * (x : ℂ) ^ 2 - 2 * Real.pi * z * (x : ℂ) := by ring
      have harg2 : (2 * (Real.pi : ℂ) * (x : ℂ)) / 2 = Real.pi * (x : ℂ) := by ring
      rw [harg1, harg2]
    simp_rw [hrew]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (I * Real.pi * (τ : ℂ) * (p.1 : ℂ) ^ 2 - 2 * Real.pi * z * (p.1 : ℂ)) *
          (Complex.exp (I * ((2 * Real.pi * p.1 : ℝ) : ℂ) * (p.2 : ℂ)) *
            (Complex.cosh (Real.pi * (p.2 : ℂ)))⁻¹))
        (volume.prod volume) := by
      have h1 : Integrable (fun x : ℝ ↦
          2 * Real.exp ((2 * Real.pi * (-z).re) * x) * Real.exp (-(Real.pi * τ.im) * x ^ 2)) := by
        have hquad : Integrable (fun x : ℝ ↦
            Real.exp (-(Real.pi * τ.im) * x ^ 2 + (2 * Real.pi * (-z).re) * x)) :=
          integrable_exp_neg_mul_sq_add_linear (mul_pos Real.pi_pos τ.im_pos) _
        refine (hquad.const_mul 2).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Real.exp_add]; ring
      have h2 : Integrable (fun ω : ℝ ↦ 2 * Real.exp (-Real.pi * |ω|)) :=
        (integrable_exp_neg_mul_abs Real.pi_pos).const_mul 2
      refine (h1.mul_prod h2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      have hphase : ‖Complex.exp (I * ((2 * Real.pi * p.1 : ℝ) : ℂ) * (p.2 : ℂ))‖ = 1 := by
        have : I * ((2 * Real.pi * p.1 : ℝ) : ℂ) * (p.2 : ℂ) =
            I * (((2 * Real.pi * p.1) * p.2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul, norm_mul _ (Complex.cosh _)⁻¹, hphase, one_mul, Complex.norm_exp]
      have hre : (I * Real.pi * (τ : ℂ) * (p.1 : ℂ) ^ 2 - 2 * Real.pi * z * (p.1 : ℂ)).re =
          -(Real.pi * τ.im) * p.1 ^ 2 + (2 * Real.pi * (-z).re) * p.1 := by
        simp [Complex.mul_re, sq]; ring
      rw [hre]
      have hle1 : Real.exp (-(Real.pi * τ.im) * p.1 ^ 2 + (2 * Real.pi * (-z).re) * p.1) ≤
          2 * Real.exp ((2 * Real.pi * (-z).re) * p.1) *
            Real.exp (-(Real.pi * τ.im) * p.1 ^ 2) := by
        rw [Real.exp_add]
        nlinarith [Real.exp_pos (-(Real.pi * τ.im) * p.1 ^ 2),
          Real.exp_pos ((2 * Real.pi * (-z).re) * p.1)]
      exact mul_le_mul hle1 (norm_inv_cosh_pi_le p.2) (norm_nonneg _) (by positivity)
    rw [integral_integral_swap hint_prod]
    congr 1 with ω
    rw [← integral_const_mul]
    congr 1 with x
    calc
      Complex.exp (I * Real.pi * (τ : ℂ) * (x : ℂ) ^ 2 - 2 * Real.pi * z * (x : ℂ)) *
          (Complex.exp (I * ((2 * Real.pi * x : ℝ) : ℂ) * (ω : ℂ)) *
            (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹)
        = (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ *
            (Complex.exp (I * Real.pi * (τ : ℂ) * (x : ℂ) ^ 2 - 2 * Real.pi * z * (x : ℂ)) *
              Complex.exp (I * ((2 * Real.pi * x : ℝ) : ℂ) * (ω : ℂ))) := by ring
      _ = (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ *
            (Complex.exp (I * (2 * Real.pi * (ω : ℂ) + 2 * Real.pi * I * z) * (x : ℂ)) *
              Complex.exp (-(-I * Real.pi * (τ : ℂ)) * (x : ℂ) ^ 2)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            push_cast
            ring_nf
            simp [Complex.I_sq]
            ring
  have hb : 0 < (-I * Real.pi * (τ : ℂ)).re := by
    have hre : (-I * Real.pi * (τ : ℂ)).re = Real.pi * τ.im := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_pos Real.pi_pos τ.im_pos
  have hpi_b : (Real.pi : ℂ) / (-I * Real.pi * (τ : ℂ)) = 1 / (-I * (τ : ℂ)) := by
    field_simp [hpi0, hτ0]
  have hcpow : (1 / (-I * (τ : ℂ))) ^ (1 / 2 : ℂ) = 1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [one_div, one_div, Complex.inv_cpow_eq_ite]
    split_ifs with harg
    · exfalso
      have hre : (-I * (τ : ℂ)).re = τ.im := by simp
      have harg_re := (Complex.arg_eq_pi_iff.mp harg).1
      linarith [τ.im_pos]
    · rw [one_div]
  have hh_eval : ModularForm.mordellIntegral z τ =
      (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * Complex.exp (Real.pi * I * z ^ 2 / (τ : ℂ)) *
        ModularForm.mordellIntegral (z / (τ : ℂ)) τ' := by
    rw [hh_fubini, ← ModularForm.mordellIntegral_neg (z / (τ : ℂ)) τ',
      ModularForm.mordellIntegral_eq_complex_cosh, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [fourierIntegral_gaussian hb, hpi_b, hcpow]
    have hexp_ω :
        Complex.exp (-(2 * Real.pi * (ω : ℂ) + 2 * Real.pi * I * z) ^ 2 /
          (4 * (-I * Real.pi * (τ : ℂ)))) =
        Complex.exp (Real.pi * I * z ^ 2 / (τ : ℂ)) *
          Complex.exp (Real.pi * I * (ω : ℂ) ^ 2 * (τ' : ℂ) -
            2 * Real.pi * (ω : ℂ) * (-(z / (τ : ℂ)))) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [τ']
      field_simp [hpi0, hτ0, Complex.I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
    rw [hexp_ω, div_eq_mul_inv]
    ring
  rw [hh_eval]
  have hexp_inv :
      Complex.exp (-Real.pi * I * z ^ 2 / (τ : ℂ)) *
        Complex.exp (Real.pi * I * z ^ 2 / (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -Real.pi * I * z ^ 2 / (τ : ℂ) + Real.pi * I * z ^ 2 / (τ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc
    ModularForm.mordellIntegral (z / (τ : ℂ)) τ'
      = ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
          (Complex.exp (-Real.pi * I * z ^ 2 / (τ : ℂ)) *
            Complex.exp (Real.pi * I * z ^ 2 / (τ : ℂ))) *
          ModularForm.mordellIntegral (z / (τ : ℂ)) τ' := by
          rw [mul_one_div_cancel hcpow0, hexp_inv, one_mul, one_mul]
    _ = _ := by ring

/-- Modular transformation of the Mordell integral in `ModularGroup.S • τ` form
(`\label{Mordell5}`, Proposition A.1(5)). -/
theorem mordellIntegral_modular_S (τ : UpperHalfPlane) (z : ℂ) :
    ModularForm.mordellIntegral (z / (τ : ℂ)) (ModularGroup.S • τ) =
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi * I * z ^ 2 / (τ : ℂ)) *
        ModularForm.mordellIntegral z τ := by
  have hS :
      ModularGroup.S • τ =
        ⟨-1 / (τ : ℂ), by
          rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
          exact div_pos τ.im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero τ))⟩ := by
    rw [UpperHalfPlane.modular_S_smul]
    apply UpperHalfPlane.ext
    dsimp only
    rw [inv_neg, neg_div, one_div]
  rw [hS]
  exact mordellIntegral_modular τ z

/-- Equivalence between Proposition A.1(1) (`\label{Mprop1}`) at
$(z/t - \frac{1}{2},\, 2\pi i / t)$ and the recursion relation (`\label{Mordell2g}`)
at $(z, t)$ (`paperR1.tex`, lines 1092–1094). -/
theorem mordellIntegral_add_one_imag_iff_coshGaussianIntegral_rec
    {t : ℝ} (ht : 0 < t) (z : ℂ) :
    let τ : UpperHalfPlane := ⟨I * (2 * Real.pi / t), by
      rw [show (2 * (Real.pi : ℂ) / (t : ℂ)) = ((2 * Real.pi / t : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      positivity⟩
    (ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2) τ +
        ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2 + 1) τ =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (Real.pi * I / (τ : ℂ) * (z / (t : ℂ) - 1 / 2 + 1 / 2) ^ 2)) ↔
    (Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t +
        Complex.exp ((1 / 2 : ℂ) * z) * coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t =
      2 * Complex.exp (-(1 / 8 : ℂ) * t)) := by
  intro τ
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let P : ℂ :=
    (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - (1 / 8 : ℂ) * t)
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hterm1 :
      Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t =
        P * ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2) τ := by
    rw [coshGaussianIntegral_eq_mordellIntegral ht (z - (1 / 2 : ℂ) * t)]
    have harg : (z - (1 / 2 : ℂ) * t) / (t : ℂ) = z / (t : ℂ) - 1 / 2 := by
      field_simp [ht0]
    have hexp :
        Complex.exp (-(1 / 2 : ℂ) * z) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * (z - (1 / 2 : ℂ) * t) ^ 2) =
          Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - (1 / 8 : ℂ) * t) := by
      rw [← Complex.exp_add]; congr 1; field_simp [ht0]; ring
    rw [harg]
    calc
      Complex.exp (-(1 / 2 : ℂ) * z) *
          ((Real.sqrt (2 * Real.pi / t) : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * (z - (1 / 2 : ℂ) * t) ^ 2) *
            ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2) τ)
        = (Real.sqrt (2 * Real.pi / t) : ℂ) *
            (Complex.exp (-(1 / 2 : ℂ) * z) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * (z - (1 / 2 : ℂ) * t) ^ 2)) *
            ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2) τ := by ring
      _ = P * ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2) τ := by rw [hexp]
  have hterm2 :
      Complex.exp ((1 / 2 : ℂ) * z) * coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t =
        P * ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2 + 1) τ := by
    rw [coshGaussianIntegral_eq_mordellIntegral ht (z + (1 / 2 : ℂ) * t)]
    have harg : (z + (1 / 2 : ℂ) * t) / (t : ℂ) = z / (t : ℂ) - 1 / 2 + 1 := by
      field_simp [ht0]; ring
    have hexp :
        Complex.exp ((1 / 2 : ℂ) * z) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * (z + (1 / 2 : ℂ) * t) ^ 2) =
          Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - (1 / 8 : ℂ) * t) := by
      rw [← Complex.exp_add]; congr 1; field_simp [ht0]; ring
    rw [harg]
    calc
      Complex.exp ((1 / 2 : ℂ) * z) *
          ((Real.sqrt (2 * Real.pi / t) : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * (z + (1 / 2 : ℂ) * t) ^ 2) *
            ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2 + 1) τ)
        = (Real.sqrt (2 * Real.pi / t) : ℂ) *
            (Complex.exp ((1 / 2 : ℂ) * z) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * (z + (1 / 2 : ℂ) * t) ^ 2)) *
            ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2 + 1) τ := by ring
      _ = P * ModularForm.mordellIntegral (z / (t : ℂ) - 1 / 2 + 1) τ := by rw [hexp]
  have hsqrt : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi / t) : ℂ) := by
    have hval : -I * (τ : ℂ) = ((2 * Real.pi / t : ℝ) : ℂ) := by
      dsimp only [τ]; push_cast; ring_nf; simp [Complex.I_sq]
    rw [hval, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / t), ← Real.sqrt_eq_rpow]
  have hrhs :
      P * ((2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
          Complex.exp (Real.pi * I / (τ : ℂ) * (z / (t : ℂ) - 1 / 2 + 1 / 2) ^ 2)) =
        2 * Complex.exp (-(1 / 8 : ℂ) * t) := by
    have hsq0 : (Real.sqrt (2 * Real.pi / t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_rhs :
        Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - (1 / 8 : ℂ) * t) *
            Complex.exp (Real.pi * I / (τ : ℂ) * (z / (t : ℂ) - 1 / 2 + 1 / 2) ^ 2) =
          Complex.exp (-(1 / 8 : ℂ) * t) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [τ]
      field_simp [ht0, hpi0, Complex.I_ne_zero]
      ring
    rw [hsqrt]
    calc
      P * ((2 / (Real.sqrt (2 * Real.pi / t) : ℂ)) *
          Complex.exp (Real.pi * I / (τ : ℂ) * (z / (t : ℂ) - 1 / 2 + 1 / 2) ^ 2))
        = 2 * ((Real.sqrt (2 * Real.pi / t) : ℂ) / (Real.sqrt (2 * Real.pi / t) : ℂ)) *
            (Complex.exp (-z ^ 2 / (2 * (t : ℂ)) - (1 / 8 : ℂ) * t) *
              Complex.exp (Real.pi * I / (τ : ℂ) * (z / (t : ℂ) - 1 / 2 + 1 / 2) ^ 2)) := by
            dsimp only [P]; ring
      _ = 2 * Complex.exp (-(1 / 8 : ℂ) * t) := by
            rw [div_self hsq0, hexp_rhs]; ring
  rw [hterm1, hterm2, ← mul_add, ← hrhs]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hP0 h⟩

/-- Equivalence between Proposition A.1(5) (`\label{Mordell5}`) at $(z/t,\, 2\pi i / t)$ and
the modular transformation law (`\label{Mordell5g}`) at $(z, t)$ (`paperR1.tex`,
lines 1092–1094). -/
theorem mordellIntegral_modular_imag_iff_coshGaussianIntegral_modular
    {t : ℝ} (ht : 0 < t) (z : ℂ) :
    let τ : UpperHalfPlane := ⟨I * (2 * Real.pi / t), by
      rw [show (2 * (Real.pi : ℂ) / (t : ℂ)) = ((2 * Real.pi / t : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      positivity⟩
    let τ' : UpperHalfPlane := ⟨-1 / (τ : ℂ), by
      rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
      exact div_pos τ.im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero τ))⟩
    (ModularForm.mordellIntegral ((z / (t : ℂ)) / (τ : ℂ)) τ' =
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi * I * (z / (t : ℂ)) ^ 2 / (τ : ℂ)) *
        ModularForm.mordellIntegral (z / (t : ℂ)) τ) ↔
    (coshGaussianIntegral z t =
      (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
        coshGaussianIntegral (2 * Real.pi * z / (I * t)) (4 * Real.pi ^ 2 / t)) := by
  intro τ τ'
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi / t) : ℂ) := by
    have hval : -I * (τ : ℂ) = ((2 * Real.pi / t : ℝ) : ℂ) := by
      dsimp only [τ]; push_cast; ring_nf; simp [Complex.I_sq]
    rw [hval, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / t), ← Real.sqrt_eq_rpow]
  have hexp_lhs :
      Complex.exp (-Real.pi * I * (z / (t : ℂ)) ^ 2 / (τ : ℂ)) =
        Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) := by
    congr 1; dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]
  have hlhs :
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi * I * (z / (t : ℂ)) ^ 2 / (τ : ℂ)) *
          ModularForm.mordellIntegral (z / (t : ℂ)) τ =
        coshGaussianIntegral z t := by
    rw [hsqrt, hexp_lhs, ← coshGaussianIntegral_eq_mordellIntegral ht z]
  have hrhs :
      (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          coshGaussianIntegral (2 * Real.pi * z / (I * t)) (4 * Real.pi ^ 2 / t) =
        ModularForm.mordellIntegral ((z / (t : ℂ)) / (τ : ℂ)) τ' := by
    rw [coshGaussianIntegral_eq_mordellIntegral (by positivity : 0 < 4 * Real.pi ^ 2 / t)]
    have hs1 : Real.sqrt (2 * Real.pi / t) *
        Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (2 * Real.pi / t) * (2 * Real.pi / (4 * Real.pi ^ 2 / t)) = 1 := by
        field_simp [ht.ne', Real.pi_ne_zero]; ring
      rw [this, Real.sqrt_one]
    have hs_c : (Real.sqrt (2 * Real.pi / t) : ℂ) *
        (Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) : ℂ) = 1 := by
      exact_mod_cast hs1
    have hexp_cancel :
        Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
            (2 * Real.pi * z / (I * t)) ^ 2) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -(1 / (2 * (t : ℂ))) * z ^ 2 +
          -(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
            (2 * Real.pi * z / (I * t)) ^ 2 = 0 := by
        push_cast; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
      rw [h0, Complex.exp_zero]
    have harg1 :
        (2 * Real.pi * z / (I * t)) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ) =
          (z / (t : ℂ)) / (τ : ℂ) := by
      dsimp only [τ]; push_cast; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring
    have harg2 : I * (2 * (Real.pi : ℂ) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ)) = (τ' : ℂ) := by
      dsimp only [τ', τ]; push_cast; field_simp [ht0, hpi0, Complex.I_ne_zero]
      ring_nf; simp [Complex.I_sq]
    have hτ_eq :
        (⟨I * (2 * (Real.pi : ℂ) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ)), by
          rw [show (2 * (Real.pi : ℂ) / ((4 * Real.pi ^ 2 / t : ℝ) : ℂ)) =
              ((2 * Real.pi / (4 * Real.pi ^ 2 / t) : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, one_mul, zero_add]
          positivity⟩ : UpperHalfPlane) = τ' := UpperHalfPlane.ext harg2
    rw [harg1, hτ_eq]
    calc
      (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          ((Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) : ℂ) *
            Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
              (2 * Real.pi * z / (I * t)) ^ 2) *
            ModularForm.mordellIntegral ((z / (t : ℂ)) / (τ : ℂ)) τ')
        = ((Real.sqrt (2 * Real.pi / t) : ℂ) *
            (Real.sqrt (2 * Real.pi / (4 * Real.pi ^ 2 / t)) : ℂ)) *
          (Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
            Complex.exp (-(1 / (2 * ((4 * Real.pi ^ 2 / t : ℝ) : ℂ))) *
              (2 * Real.pi * z / (I * t)) ^ 2)) *
          ModularForm.mordellIntegral ((z / (t : ℂ)) / (τ : ℂ)) τ' := by ring
      _ = ModularForm.mordellIntegral ((z / (t : ℂ)) / (τ : ℂ)) τ' := by
          rw [hs_c, hexp_cancel, one_mul, one_mul]
  rw [hlhs, hrhs]
  exact eq_comm

end MordellIntegral

end Papers.arxiv_2607_07889
