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

public import «Papers».arxiv_2607_07889.ModularTransform
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.Characteristics
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Whittaker–Watson Jacobi Theta Functions and Zero Loci

This module defines the Whittaker–Watson Jacobi theta functions $\vartheta_1, \vartheta_2,
\vartheta_4$ on top of Mathlib's canonical `jacobiTheta₂`, proves their Fourier series expansions,
half-period shift relation, Jacobi imaginary transformation (`\label{Jacobi4}`), bridges to
`ModularForm.jacobiTheta*` with exact `↔` zero-locus characterizations, real-axis nonvanishing and
imaginary-part lower bound $\pi \le |\mathrm{Im}(z)|$ for zeros of
$\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$, and the Gaussian–sech Fourier integral needed for
Poisson summation in `ThetaSeries.lean`.

## Main declarations

- `Papers.«arxiv-2607.07889».jacobiTheta1`, `jacobiTheta2`, `jacobiTheta4`: Whittaker–Watson
  Jacobi theta functions $\vartheta_j(w; \tau)$ defined via `jacobiTheta₂`.
- `Papers.«arxiv-2607.07889».jacobiTheta1_add_pi_div_two` and
  `Papers.«arxiv-2607.07889».jacobiTheta1_neg_left`: Half-period shift
  $\vartheta_1(w + \pi/2; \tau) = \vartheta_2(w; \tau)$ and oddness of $\vartheta_1(\cdot; \tau)$.
- `Papers.«arxiv-2607.07889».jacobiTheta4_eq_jacobiTheta01`,
  `Papers.«arxiv-2607.07889».jacobiTheta2_eq_jacobiTheta10`, and
  `Papers.«arxiv-2607.07889».jacobiTheta1_eq_neg_jacobiTheta11`: Bridges to
  `ModularForm.jacobiTheta01`, `ModularForm.jacobiTheta10`, and `ModularForm.jacobiTheta11`.
- `Papers.«arxiv-2607.07889».jacobiTheta4_imaginary_transform`: Jacobi imaginary transformation
  $\vartheta_4(iz/2; it/(2\pi)) = \sqrt{2\pi/t}\,e^{z^2/(2t)}\,\vartheta_2(\pi z/t; 2\pi i/t)$
  (`\label{Jacobi4}`).
- `Papers.«arxiv-2607.07889».jacobiTheta4_eq_zero_of_grid`,
  `Papers.«arxiv-2607.07889».jacobiTheta2_eq_zero_of_grid`,
  `Papers.«arxiv-2607.07889».jacobiTheta4_imag_half_eq_zero_iff`,
  `Papers.«arxiv-2607.07889».jacobiTheta2_imag_half_eq_zero_iff`, and
  `Papers.«arxiv-2607.07889».jacobiTheta1_pi_mul_eq_zero_iff`: Lattice zeros and exact `↔`
  zero-locus characterizations for $\vartheta_4(\frac{i}{2}z; \frac{it}{2\pi})$,
  $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$, and $\vartheta_1(v\pi; \frac{it}{2\pi})$.
- `Papers.«arxiv-2607.07889».jacobiTheta2_imag_half_ne_zero` and
  `Papers.«arxiv-2607.07889».jacobiTheta2_imag_half_zero_im_ge_pi`: Real-axis nonvanishing and
  imaginary-part bound $\pi \le |\mathrm{Im}(z)|$ for zeros of
  $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$.
- `Papers.«arxiv-2607.07889».fourierIntegral_coshGaussianIntegral_shift`: Exact Fourier transform
  of $x \mapsto g(z + x t, t)$.

## Source correspondence

- `paperR1.tex`, Section 3 (lines 284–308, 429–441) and
  Appendix B (`\label{sec:app.B}`, lines 1195–1244; `\label{4.5}`, `\label{theta4def}`,
  `\label{Jacobi4}`, `\label{theta2def}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Whittaker–Watson Jacobi Theta Functions -/

/-- The Whittaker–Watson Jacobi theta function $\vartheta_4(w; \tau)$ with nome
$q = e^{\pi i \tau}$:
$$\vartheta_4(w; \tau) = \sum_{n=-\infty}^\infty (-1)^n e^{\pi i \tau n^2 + 2 i n w}
= \theta\left(\frac{w}{\pi} + \frac{1}{2}, \tau\right).$$ -/
def jacobiTheta4 (w τ : ℂ) : ℂ :=
  jacobiTheta₂ (w / Real.pi + 1 / 2) τ

/-- The Whittaker–Watson Jacobi theta function $\vartheta_2(w; \tau)$ with nome
$q = e^{\pi i \tau}$:
$$\vartheta_2(w; \tau) = \sum_{n=-\infty}^\infty e^{\pi i \tau (n + \frac{1}{2})^2 + i(2n + 1)w}
= e^{\frac{\pi i \tau}{4} + i w}\,\theta\left(\frac{w}{\pi} + \frac{\tau}{2}, \tau\right).$$ -/
def jacobiTheta2 (w τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * I * τ / 4 + I * w) * jacobiTheta₂ (w / Real.pi + τ / 2) τ

/-- The Whittaker–Watson Jacobi theta function $\vartheta_1(w; \tau)$ with nome
$q = e^{\pi i \tau}$:
$$\vartheta_1(w; \tau) = -i \sum_{n=-\infty}^\infty (-1)^n
e^{\pi i \tau (n + \frac{1}{2})^2 + i(2n + 1)w}
= -i e^{\frac{\pi i \tau}{4} + i w}\,
\theta\left(\frac{w}{\pi} + \frac{\tau}{2} + \frac{1}{2}, \tau\right).$$ -/
def jacobiTheta1 (w τ : ℂ) : ℂ :=
  -I * Complex.exp (Real.pi * I * τ / 4 + I * w) *
    jacobiTheta₂ (w / Real.pi + τ / 2 + 1 / 2) τ

/-- Fourier series expansion of $\vartheta_4(w; \tau)$ (`\label{theta4def}`). -/
theorem jacobiTheta4_eq_tsum_int (w τ : ℂ) :
    jacobiTheta4 w τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (Real.pi * I * τ * (n : ℂ) ^ 2 + 2 * I * (n : ℂ) * w) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta4 jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  unfold jacobiTheta₂_term
  have hsign : Complex.exp ((n : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ n := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [← hsign, ← Complex.exp_add]
  congr 1
  field_simp [hpi0]
  ring

/-- Fourier series expansion of $\vartheta_2(w; \tau)$ (`\label{theta2def}`). -/
theorem jacobiTheta2_eq_tsum_int (w τ : ℂ) :
    jacobiTheta2 w τ =
      ∑' n : ℤ, Complex.exp (Real.pi * I * τ * ((n : ℂ) + 1 / 2) ^ 2 +
        I * (2 * (n : ℂ) + 1) * w) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta2 jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  field_simp [hpi0]
  ring

/-- Fourier series expansion of $\vartheta_1(w; \tau)$. -/
theorem jacobiTheta1_eq_tsum_int (w τ : ℂ) :
    jacobiTheta1 w τ =
      -I * ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (Real.pi * I * τ * ((n : ℂ) + 1 / 2) ^ 2 + I * (2 * (n : ℂ) + 1) * w) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta1 jacobiTheta₂
  rw [mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  unfold jacobiTheta₂_term
  have hsign : Complex.exp ((n : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ n := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [← hsign, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp [hpi0]
  ring

/-- Evenness of $\vartheta_4(w; \tau)$ in $w$. -/
theorem jacobiTheta4_neg_left (w τ : ℂ) : jacobiTheta4 (-w) τ = jacobiTheta4 w τ := by
  rw [jacobiTheta4_eq_tsum_int, jacobiTheta4_eq_tsum_int, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    rw [← inv_zpow, inv_neg, inv_one]
  simp only [Equiv.neg_apply, Int.cast_neg, neg_sq, zpow_neg, hinv]
  congr 2
  ring

/-- Evenness of $\vartheta_2(w; \tau)$ in $w$. -/
theorem jacobiTheta2_neg_left (w τ : ℂ) : jacobiTheta2 (-w) τ = jacobiTheta2 w τ := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n ↦ -n - 1
      invFun := fun n ↦ -n - 1
      left_inv := fun n ↦ by dsimp only; omega
      right_inv := fun n ↦ by dsimp only; omega }
  rw [jacobiTheta2_eq_tsum_int, jacobiTheta2_eq_tsum_int, ← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_neg, Int.cast_one]
  congr 1
  ring

/-- Half-period shift identity $\vartheta_1(w + \pi/2; \tau) = \vartheta_2(w; \tau)$
(Whittaker–Watson p. 464; Section 3, Eq. (19)). -/
theorem jacobiTheta1_add_pi_div_two (w τ : ℂ) :
    jacobiTheta1 (w + Real.pi / 2) τ = jacobiTheta2 w τ := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jacobiTheta1 jacobiTheta2
  have harg : (w + Real.pi / 2) / Real.pi + τ / 2 + 1 / 2 = (w / Real.pi + τ / 2) + 1 := by
    field_simp [hpi0]
    ring
  rw [harg, jacobiTheta₂_add_left]
  have hexp :
      -I * Complex.exp (Real.pi * I * τ / 4 + I * (w + Real.pi / 2)) =
        Complex.exp (Real.pi * I * τ / 4 + I * w) := by
    have hsplit : Real.pi * I * τ / 4 + I * (w + Real.pi / 2) =
        (Real.pi * I * τ / 4 + I * w) + Real.pi / 2 * I := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    ring_nf
    simp [Complex.I_sq]
  rw [hexp]

/-- Jacobi imaginary transformation (`\label{Jacobi4}`, Eq. (20)):
$$\vartheta_4\left(\frac{i z}{2}, \frac{i t}{2\pi}\right) =
\sqrt{\frac{2\pi}{t}} \exp\left(\frac{z^2}{2t}\right)
\vartheta_2\left(\frac{\pi z}{t}, \frac{2\pi i}{t}\right).$$ -/
theorem jacobiTheta4_imaginary_transform {t : ℝ} (ht : 0 < t) (z : ℂ) :
    jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) =
      (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (z ^ 2 / (2 * (t : ℂ))) *
        jacobiTheta2 (Real.pi * z / t) (I * (2 * Real.pi / t)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← jacobiTheta2_neg_left (Real.pi * z / t) (I * (2 * Real.pi / t))]
  unfold jacobiTheta4 jacobiTheta2
  rw [jacobiTheta₂_functional_equation]
  have hsqrt :
      1 / (-I * (I * (t : ℂ) / (2 * Real.pi))) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.pi / t) : ℂ) := by
    have harg : -I * (I * (t : ℂ) / (2 * Real.pi)) = ((t / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      field_simp [hpi0]
      ring_nf
      simp [Complex.I_sq]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, hhalf, ← Complex.ofReal_cpow (by positivity : 0 ≤ t / (2 * Real.pi)),
      ← Real.sqrt_eq_rpow, ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have htau_quot :
      -1 / (I * (t : ℂ) / (2 * Real.pi)) = I * (2 * Real.pi / t) := by
    field_simp [ht0, hpi0, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  have harg_quot :
      (I * z / 2 / Real.pi + 1 / 2) / (I * (t : ℂ) / (2 * Real.pi)) =
        -(-(Real.pi * z / t) / Real.pi + (I * (2 * Real.pi / t)) / 2) := by
    field_simp [ht0, hpi0, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  have hexp :
      Complex.exp (-Real.pi * I * (I * z / 2 / Real.pi + 1 / 2) ^ 2 /
        (I * (t : ℂ) / (2 * Real.pi))) =
      Complex.exp (z ^ 2 / (2 * (t : ℂ))) *
        Complex.exp (Real.pi * I * (I * (2 * Real.pi / t)) / 4 + I * (-(Real.pi * z / t))) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp [ht0, hpi0, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hsqrt, htau_quot, harg_quot, jacobiTheta₂_neg_left, hexp]
  ring

/-! ### Zero Loci and Nonvanishing Along the Real Axis -/

private lemma jacobiTheta₂_add_nat (w τ : ℂ) (k : ℕ) :
    jacobiTheta₂ (w + (k : ℂ)) τ = jacobiTheta₂ w τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : w + ((k + 1 : ℕ) : ℂ) = (w + (k : ℂ)) + 1 := by push_cast; ring
    rw [hsucc, jacobiTheta₂_add_left, ih]

private lemma jacobiTheta₂_add_int (w τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (w + (k : ℂ)) τ = jacobiTheta₂ w τ := by
  rcases k with k | k
  · exact jacobiTheta₂_add_nat w τ k
  · have h1 := jacobiTheta₂_add_nat (w + (Int.negSucc k : ℤ)) τ (k + 1)
    have harg : w + (Int.negSucc k : ℤ) + ((k + 1 : ℕ) : ℂ) = w := by
      simp [Int.negSucc_eq]; ring
    rw [harg] at h1
    exact h1.symm

private lemma jacobiTheta₂_add_nat_mul (w τ : ℂ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ jacobiTheta₂ (w + (k : ℂ) * τ) τ = c * jacobiTheta₂ w τ := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    have hsucc : w + ((k + 1 : ℕ) : ℂ) * τ = (w + (k : ℂ) * τ) + τ := by push_cast; ring
    rw [hsucc, jacobiTheta₂_add_left', hc]
    refine ⟨Complex.exp (-Real.pi * I * (τ + 2 * (w + (k : ℂ) * τ))) * c,
      mul_ne_zero (Complex.exp_ne_zero _) hc0, by ring⟩

private lemma jacobiTheta₂_add_int_mul (w τ : ℂ) (k : ℤ) :
    ∃ c : ℂ, jacobiTheta₂ (w + (k : ℂ) * τ) τ = c * jacobiTheta₂ w τ := by
  rcases k with k | k
  · obtain ⟨c, _, hc⟩ := jacobiTheta₂_add_nat_mul w τ k
    exact ⟨c, hc⟩
  · obtain ⟨c, hc0, hc⟩ := jacobiTheta₂_add_nat_mul (w + (Int.negSucc k : ℤ) * τ) τ (k + 1)
    have harg : w + (Int.negSucc k : ℤ) * τ + ((k + 1 : ℕ) : ℂ) * τ = w := by
      simp [Int.negSucc_eq]; ring
    rw [harg] at hc
    exact ⟨c⁻¹, by rw [hc, inv_mul_cancel_left₀ hc0]⟩

private lemma jacobiTheta₂_half_add_half_tau (τ : ℂ) :
    jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by
  have h1 := jacobiTheta₂_add_left' (1 / 2 - τ / 2) τ
  have ha1 : 1 / 2 - τ / 2 + τ = 1 / 2 + τ / 2 := by ring
  have ha2 : -Real.pi * I * (τ + 2 * (1 / 2 - τ / 2)) = -(Real.pi * I) := by ring
  rw [ha1, ha2, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one] at h1
  have h2 : jacobiTheta₂ (1 / 2 - τ / 2) τ = jacobiTheta₂ (1 / 2 + τ / 2) τ := by
    rw [← jacobiTheta₂_neg_left (1 / 2 - τ / 2) τ]
    have ha3 : -(1 / 2 - τ / 2) + 1 = 1 / 2 + τ / 2 := by ring
    rw [← ha3, jacobiTheta₂_add_left]
  rw [h2] at h1
  have htwo : (2 : ℂ) * jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Lattice zeros of $\vartheta_4(\frac{i}{2}z; \frac{it}{2\pi})$ at
$z_{m,n} = \frac{1}{2}t + 2\pi i m + n t$ for $(m, n) \in \mathbb{Z}^2$ (Section 3, line 285). -/
theorem jacobiTheta4_eq_zero_of_grid {t : ℝ} (ht : 0 < t) (m n : ℤ) :
    jacobiTheta4 (I * ((t : ℂ) / 2 + 2 * Real.pi * I * m + n * t) / 2)
      (I * (t : ℂ) / (2 * Real.pi)) = 0 := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  unfold jacobiTheta4
  have harg :
      I * ((t : ℂ) / 2 + 2 * Real.pi * I * m + n * t) / 2 / Real.pi + 1 / 2 =
        (1 / 2 + τ / 2) + ((n : ℂ) * τ + (-m : ℤ)) := by
    dsimp only [τ]
    push_cast
    field_simp [ht0, hpi0]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [harg, ← add_assoc, jacobiTheta₂_add_int]
  obtain ⟨c, hc⟩ := jacobiTheta₂_add_int_mul (1 / 2 + τ / 2) τ n
  rw [hc, jacobiTheta₂_half_add_half_tau, mul_zero]

/-- Lattice zeros of $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ at
$z_{m,n} = -i\pi + 2\pi i m + n t$ for $(m, n) \in \mathbb{Z}^2$ (Section 3, line 299). -/
theorem jacobiTheta2_eq_zero_of_grid {t : ℝ} (ht : 0 < t) (m n : ℤ) :
    jacobiTheta2 (I * (-I * Real.pi + 2 * Real.pi * I * m + n * t) / 2)
      (I * (t : ℂ) / (2 * Real.pi)) = 0 := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  unfold jacobiTheta2
  have harg :
      I * (-I * Real.pi + 2 * Real.pi * I * m + n * t) / 2 / Real.pi + τ / 2 =
        (1 / 2 + τ / 2) + ((n : ℂ) * τ + (-m : ℤ)) := by
    dsimp only [τ]
    push_cast
    field_simp [ht0, hpi0]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [harg, ← add_assoc, jacobiTheta₂_add_int]
  obtain ⟨c, hc⟩ := jacobiTheta₂_add_int_mul (1 / 2 + τ / 2) τ n
  rw [hc, jacobiTheta₂_half_add_half_tau, mul_zero, mul_zero]

/-- For every real $x \in \mathbb{R}$ and $t > 0$, $\vartheta_2(\frac{i}{2}x; \frac{it}{2\pi})$ is
strictly positive and in particular nonzero (Section 3, lines 300–307). -/
theorem jacobiTheta2_imag_half_ne_zero {t : ℝ} (ht : 0 < t) (x : ℝ) :
    jacobiTheta2 (I * (x : ℂ) / 2) (I * (t : ℂ) / (2 * Real.pi)) ≠ 0 := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [jacobiTheta2_eq_tsum_int]
  have hterm : ∀ n : ℤ,
      Complex.exp (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) * ((n : ℂ) + 1 / 2) ^ 2 +
        I * (2 * (n : ℂ) + 1) * (I * (x : ℂ) / 2)) =
      ((Real.exp (-t / 2 * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * x / 2) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hpi0]
    ring_nf
    simp [Complex.I_sq]
    ring
  simp_rw [hterm]
  have hpos_term : ∀ n : ℤ,
      0 < Real.exp (-t / 2 * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * x / 2) :=
    fun _ ↦ Real.exp_pos _
  have hsumm_c : Summable (fun n : ℤ ↦
      ((Real.exp (-t / 2 * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * x / 2) : ℝ) : ℂ)) := by
    have hτ : 0 < (I * (t : ℂ) / (2 * Real.pi)).im := by
      have hcast : I * (t : ℂ) / (2 * Real.pi) =
          ((t / (2 * Real.pi) : ℝ) : ℂ) * I := by push_cast; ring
      rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
      positivity
    have hs := ((summable_jacobiTheta₂_term_iff
      ((I * (x : ℂ) / 2) / Real.pi + (I * (t : ℂ) / (2 * Real.pi)) / 2)
      (I * (t : ℂ) / (2 * Real.pi))).mpr hτ).mul_left
      (Complex.exp (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 + I * (I * (x : ℂ) / 2)))
    refine hs.congr fun n ↦ ?_
    rw [← hterm n]
    unfold jacobiTheta₂_term
    rw [← Complex.exp_add]
    congr 1
    field_simp [hpi0]
    ring
  have hsumm_r : Summable (fun n : ℤ ↦
      Real.exp (-t / 2 * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * x / 2)) :=
    Complex.summable_ofReal.mp hsumm_c
  have htsum_pos : 0 < ∑' n : ℤ,
      Real.exp (-t / 2 * ((n : ℝ) + 1 / 2) ^ 2 - (2 * (n : ℝ) + 1) * x / 2) :=
    hsumm_r.tsum_pos (fun k ↦ (hpos_term k).le) 0 (hpos_term 0)
  rw [← Complex.ofReal_tsum]
  exact Complex.ofReal_ne_zero.mpr htsum_pos.ne'

/-! ### Poisson Summation and Theta-Series Expansions of `g(z, t)` (Proposition 3.1) -/

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ω : ℝ ↦ Real.exp (-a * ω)) (Ioi 0) := by
  have hi := (integrableOn_exp_mul_complex_Ioi (by simp [ha] : (-(a : ℂ)).re < 0) 0).re
  simp only [RCLike.re_to_complex] at hi
  refine hi.congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have : (-(a : ℂ) * (ω : ℂ)).re = -a * ω := by simp
  rw [Complex.exp_re, this]
  simp

lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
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

/-- Decay bound $\|g(z + x t, t)\| = O(|x|^{-2})$ for $|x| \ge 1$, used for Poisson summation. -/
lemma norm_coshGaussianIntegral_shift_le {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ |x| →
      ‖coshGaussianIntegral (z + (x : ℂ) * t) t‖ ≤ C * |x| ^ (-2 : ℝ) := by
  let M : ℝ := 4 * |z.re| / t + 2
  have hM : 0 < M := by positivity
  let E₀ : ℝ := Real.exp (z.im ^ 2 / (2 * t))
  let C₁ : ℝ := E₀ * (128 / t ^ 2)
  let C₂ : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ * E₀ * (64 / t) * (2 * Real.pi)
  refine ⟨max C₁ (max C₂ (E₀ * M ^ 2)), fun x hx1 ↦ ?_⟩
  have hx0 : 0 < |x| := lt_of_lt_of_le zero_lt_one hx1
  rw [Real.rpow_neg hx0.le, Real.rpow_two, ← div_eq_mul_inv]
  by_cases hbig : M ≤ |x|
  · let S : Set ℝ := Icc (-(|x| * t / 2)) (|x| * t / 2)
    have hS : MeasurableSet S := measurableSet_Icc
    have hint := integrable_coshGaussianIntegrand ht (z + (x : ℂ) * t)
    unfold coshGaussianIntegral
    rw [← integral_add_compl hS hint]
    have h_inner : ‖∫ y in S, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
        (Complex.cosh ((y : ℂ) / 2))⁻¹‖ ≤ (C₂ / 2) / |x| ^ 2 := by
      have hpt : ∀ y ∈ S, ‖((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹‖ ≤
          ((Real.sqrt (2 * Real.pi * t))⁻¹ * E₀ * ((32 / t) / |x| ^ 2)) *
            (Real.cosh (y / 2))⁻¹ := by
        intro y hy
        have hy_abs : |y| ≤ |x| * t / 2 := abs_le.mpr hy
        have hdist : |x| * t / 4 ≤ |y - (z.re + x * t)| := by
          have htri1 : |x * t| ≤ |y - (z.re + x * t)| + |y - z.re| := by
            have hsub : x * t = (y - z.re) - (y - (z.re + x * t)) := by ring
            calc
              |x * t| = |(y - z.re) - (y - (z.re + x * t))| := congrArg abs hsub
              _ ≤ |y - z.re| + |y - (z.re + x * t)| := abs_sub _ _
              _ = |y - (z.re + x * t)| + |y - z.re| := add_comm _ _
          have htri2 : |y - z.re| ≤ |y| + |z.re| := abs_sub _ _
          have hxt : |x * t| = |x| * t := by rw [abs_mul, abs_of_pos ht]
          have hz_bound : |z.re| ≤ |x| * t / 4 := by
            have h1 : 4 * |z.re| ≤ M * t := by
              dsimp only [M]; field_simp [ht.ne']; nlinarith [ht]
            have h2 : M * t ≤ |x| * t := mul_le_mul_of_nonneg_right hbig ht.le
            linarith
          linarith
        have hre : (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2).re =
            z.im ^ 2 / (2 * t) - (1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by
          simp [Complex.mul_re, sq]
          field_simp [ht.ne']
          ring
        have hsq_ge : (|x| * t / 4) ^ 2 ≤ (y - (z.re + x * t)) ^ 2 := by
          rw [← sq_abs (y - (z.re + x * t))]
          exact pow_le_pow_left₀ (by positivity) hdist 2
        have hexp_le : Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2) ≤
            (32 / t) / |x| ^ 2 := by
          have h1 : -(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 ≤ -((t / 32) * |x| ^ 2) := by
            have h2 : -(1 / (2 * t)) * (|x| * t / 4) ^ 2 = -((t / 32) * |x| ^ 2) := by
              field_simp [ht.ne']; ring
            nlinarith [show 0 < 1 / (2 * t) by positivity]
          have hu : 0 < (t / 32) * |x| ^ 2 := by positivity
          have hexp_u : (t / 32) * |x| ^ 2 ≤ Real.exp ((t / 32) * |x| ^ 2) := by
            linarith [Real.add_one_le_exp ((t / 32) * |x| ^ 2)]
          calc
            Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)
              ≤ Real.exp (-((t / 32) * |x| ^ 2)) := Real.exp_le_exp.mpr h1
            _ = (Real.exp ((t / 32) * |x| ^ 2))⁻¹ := Real.exp_neg _
            _ ≤ ((t / 32) * |x| ^ 2)⁻¹ := inv_anti₀ hu hexp_u
            _ = (32 / t) / |x| ^ 2 := by field_simp [ht.ne']
        have hcosh_eq : Complex.cosh ((y : ℂ) / 2) = (Real.cosh (y / 2) : ℂ) := by
          push_cast; rfl
        dsimp only [E₀]
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Complex.norm_exp, hre, Real.exp_sub,
          div_eq_mul_inv, ← Real.exp_neg, hcosh_eq, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.cosh_pos _).le]
        have hneg_arg : -(1 / (2 * t) * (y - (z.re + x * t)) ^ 2) =
            -(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by ring
        rw [hneg_arg]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_assoc ((Real.sqrt (2 * Real.pi * t))⁻¹)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (z.im ^ 2 / (2 * t))).le)
          (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi * t)))
      have hint_cosh : Integrable (fun y : ℝ ↦ (Real.cosh (y / 2))⁻¹) := by
        refine ((integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
          (by fun_prop) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        simpa [div_eq_mul_inv, mul_comm] using inv_cosh_le_two_exp_neg_abs (y / 2)
      have hcosh_int : (∫ y : ℝ, (Real.cosh (y / 2))⁻¹) = 2 * Real.pi := by
        have h0 := integral_cexp_mul_inv_cosh_pi 0
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
          zero_div, Complex.cosh_zero, inv_one] at h0
        have hcomp :=
          Measure.integral_comp_mul_left (fun y : ℝ ↦ (Real.cosh (y / 2))⁻¹) (2 * Real.pi)
        rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul] at hcomp
        have hcast :
            (∫ ω : ℝ, (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) =
              ((∫ ω : ℝ, (Real.cosh (Real.pi * ω))⁻¹ : ℝ) : ℂ) := by
          change (∫ ω : ℝ, _) = RCLike.ofReal (∫ ω : ℝ, _)
          rw [← integral_ofReal]
          congr 1 with ω
          change (Complex.cosh ((Real.pi : ℂ) * (ω : ℂ)))⁻¹ =
            Complex.ofReal (Real.cosh (Real.pi * ω))⁻¹
          rw [Complex.ofReal_inv, Complex.ofReal_cosh, Complex.ofReal_mul]
        rw [hcast] at h0
        have hpi_int := Complex.ofReal_injective h0
        have heq_f : (fun ω : ℝ ↦ (Real.cosh (2 * Real.pi * ω / 2))⁻¹) =
            (fun ω : ℝ ↦ (Real.cosh (Real.pi * ω))⁻¹) := by
          ext ω; congr 2; ring
        rw [heq_f, hpi_int] at hcomp
        have hmul := congrArg (fun r : ℝ ↦ (2 * Real.pi) * r) hcomp
        field_simp [Real.pi_ne_zero] at hmul
        simp only [one_div] at hmul
        linarith
      calc
        ‖∫ y in S, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹‖
          ≤ ∫ y in S, ‖((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
              (Complex.cosh ((y : ℂ) / 2))⁻¹‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in S, ((Real.sqrt (2 * Real.pi * t))⁻¹ * E₀ * ((32 / t) / |x| ^ 2)) *
              (Real.cosh (y / 2))⁻¹ :=
            setIntegral_mono_on hint.norm.integrableOn (hint_cosh.integrableOn.const_mul _)
              hS hpt
        _ ≤ ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ * E₀ * ((32 / t) / |x| ^ 2)) *
              (Real.cosh (y / 2))⁻¹ :=
            setIntegral_le_integral (hint_cosh.const_mul _)
              (ae_of_all _ fun _ ↦ by positivity)
        _ = (C₂ / 2) / |x| ^ 2 := by
            rw [integral_const_mul, hcosh_int]
            dsimp only [C₂]
            ring
    have h_outer : ‖∫ y in Sᶜ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
        (Complex.cosh ((y : ℂ) / 2))⁻¹‖ ≤ (C₁ / 2) / |x| ^ 2 := by
      have hv : 0 < |x| * t / 4 := by positivity
      have hexp_v : Real.exp (-(|x| * t / 4)) ≤ (32 / t ^ 2) / |x| ^ 2 := by
        have hsum : (|x| * t / 4) ^ 2 / 2 ≤ Real.exp (|x| * t / 4) := by
          have hs := Real.sum_le_exp_of_nonneg hv.le 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
          nlinarith [sq_nonneg (|x| * t / 4)]
        calc
          Real.exp (-(|x| * t / 4)) = (Real.exp (|x| * t / 4))⁻¹ := Real.exp_neg _
          _ ≤ ((|x| * t / 4) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hsum
          _ = (32 / t ^ 2) / |x| ^ 2 := by field_simp [ht.ne']; ring
      have hpt : ∀ y ∈ Sᶜ, ‖((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹‖ ≤
          (E₀ * ((64 / t ^ 2) / |x| ^ 2)) *
            ((Real.sqrt (2 * Real.pi * t))⁻¹ *
              Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) := by
        intro y hy
        have hpos_half : 0 ≤ |x| * t / 2 := by positivity
        have hy_gt : |x| * t / 2 < |y| := by
          rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h1 | h2
          · have hy_neg : y < 0 := by linarith
            rw [abs_of_neg hy_neg]
            linarith
          · have hy_pos : 0 < y := by linarith
            rw [abs_of_pos hy_pos]
            linarith
        have hre : (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2).re =
            z.im ^ 2 / (2 * t) - (1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by
          simp [Complex.mul_re, sq]
          field_simp [ht.ne']
          ring
        have hcosh_eq : Complex.cosh ((y : ℂ) / 2) = (Real.cosh (y / 2) : ℂ) := by
          push_cast; rfl
        have hcosh_le : (Real.cosh (y / 2))⁻¹ ≤ (64 / t ^ 2) / |x| ^ 2 := by
          calc
            (Real.cosh (y / 2))⁻¹ ≤ 2 * Real.exp (-|y / 2|) := inv_cosh_le_two_exp_neg_abs _
            _ ≤ 2 * Real.exp (-(|x| * t / 4)) := by
                apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) zero_le_two
                rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
                linarith
            _ ≤ 2 * ((32 / t ^ 2) / |x| ^ 2) := mul_le_mul_of_nonneg_left hexp_v zero_le_two
            _ = (64 / t ^ 2) / |x| ^ 2 := by ring
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Complex.norm_exp, hre, Real.exp_sub,
          div_eq_mul_inv, ← Real.exp_neg, hcosh_eq, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.cosh_pos _).le]
        have hneg_arg : -(1 / (2 * t) * (y - (z.re + x * t)) ^ 2) =
            -(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by ring
        rw [hneg_arg]
        calc
          (Real.sqrt (2 * Real.pi * t))⁻¹ *
              (E₀ * Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) *
              (Real.cosh (y / 2))⁻¹
            = (Real.cosh (y / 2))⁻¹ *
                (E₀ * ((Real.sqrt (2 * Real.pi * t))⁻¹ *
                  Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2))) := by ring
          _ ≤ ((64 / t ^ 2) / |x| ^ 2) *
                (E₀ * ((Real.sqrt (2 * Real.pi * t))⁻¹ *
                  Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2))) :=
              mul_le_mul_of_nonneg_right hcosh_le (by positivity)
          _ = _ := by ring
      have hint_g : Integrable (fun y : ℝ ↦
          (Real.sqrt (2 * Real.pi * t))⁻¹ *
            Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).comp_sub_right
          (z.re + x * t)).const_mul _
      have hg_one : (∫ y : ℝ, (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) = 1 := by
        rw [integral_sub_right_eq_self (fun y : ℝ ↦
          (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / (2 * t)) * y ^ 2)) (z.re + x * t)]
        have h0 := integral_cexp_neg_sq_div_eq_one ht 0
        have hcast :
            (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - 0) ^ 2)) =
              ((∫ y : ℝ, (Real.sqrt (2 * Real.pi * t))⁻¹ *
                Real.exp (-(1 / (2 * t)) * y ^ 2) : ℝ) : ℂ) := by
          change (∫ y : ℝ, _) = RCLike.ofReal (∫ y : ℝ, _)
          rw [← integral_ofReal]
          congr 1 with y
          change ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - 0) ^ 2) =
            Complex.ofReal ((Real.sqrt (2 * Real.pi * t))⁻¹ *
              Real.exp (-(1 / (2 * t)) * y ^ 2))
          rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
          congr 2
          push_cast
          field_simp [ht.ne']
          ring
        rw [hcast] at h0
        exact Complex.ofReal_injective h0
      calc
        ‖∫ y in Sᶜ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹‖
          ≤ ∫ y in Sᶜ, ‖((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
              (Complex.cosh ((y : ℂ) / 2))⁻¹‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in Sᶜ, (E₀ * ((64 / t ^ 2) / |x| ^ 2)) *
              ((Real.sqrt (2 * Real.pi * t))⁻¹ *
                Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) :=
            setIntegral_mono_on hint.norm.integrableOn (hint_g.integrableOn.const_mul _)
              hS.compl hpt
        _ ≤ ∫ y : ℝ, (E₀ * ((64 / t ^ 2) / |x| ^ 2)) *
              ((Real.sqrt (2 * Real.pi * t))⁻¹ *
                Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) :=
            setIntegral_le_integral (hint_g.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
        _ = (C₁ / 2) / |x| ^ 2 := by
            rw [integral_const_mul, hg_one]
            dsimp only [C₁]
            ring
    calc
      ‖(∫ y in S, _) + ∫ y in Sᶜ, _‖
        ≤ ‖∫ y in S, _‖ + ‖∫ y in Sᶜ, _‖ := norm_add_le _ _
      _ ≤ (C₂ / 2) / |x| ^ 2 + (C₁ / 2) / |x| ^ 2 := add_le_add h_inner h_outer
      _ = ((C₁ + C₂) / 2) / |x| ^ 2 := by ring
      _ ≤ max C₁ (max C₂ (E₀ * M ^ 2)) / |x| ^ 2 := by
          gcongr
          have h1 : C₁ ≤ max C₁ (max C₂ (E₀ * M ^ 2)) := le_max_left _ _
          have h2 : C₂ ≤ max C₁ (max C₂ (E₀ * M ^ 2)) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
  · push Not at hbig
    have hnorm_le : ‖coshGaussianIntegral (z + (x : ℂ) * t) t‖ ≤ E₀ := by
      unfold coshGaussianIntegral
      have hint_g : Integrable (fun y : ℝ ↦
          E₀ * ((Real.sqrt (2 * Real.pi * t))⁻¹ *
            Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2))) :=
        (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).comp_sub_right
          (z.re + x * t)).const_mul _).const_mul E₀
      have hg_one : (∫ y : ℝ, (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) = 1 := by
        rw [integral_sub_right_eq_self (fun y : ℝ ↦
          (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / (2 * t)) * y ^ 2)) (z.re + x * t)]
        have h0 := integral_cexp_neg_sq_div_eq_one ht 0
        have hcast :
            (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - 0) ^ 2)) =
              ((∫ y : ℝ, (Real.sqrt (2 * Real.pi * t))⁻¹ *
                Real.exp (-(1 / (2 * t)) * y ^ 2) : ℝ) : ℂ) := by
          change (∫ y : ℝ, _) = RCLike.ofReal (∫ y : ℝ, _)
          rw [← integral_ofReal]
          congr 1 with y
          change ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - 0) ^ 2) =
            Complex.ofReal ((Real.sqrt (2 * Real.pi * t))⁻¹ *
              Real.exp (-(1 / (2 * t)) * y ^ 2))
          rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
          congr 2
          push_cast
          field_simp [ht.ne']
          ring
        rw [hcast] at h0
        exact Complex.ofReal_injective h0
      calc
        ‖∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹‖
          ≤ ∫ y : ℝ, E₀ * ((Real.sqrt (2 * Real.pi * t))⁻¹ *
              Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) := by
            refine norm_integral_le_of_norm_le hint_g (ae_of_all _ fun y ↦ ?_)
            have hre : (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2).re =
                z.im ^ 2 / (2 * t) - (1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by
              simp [Complex.mul_re, sq]
              field_simp [ht.ne']
              ring
            rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Complex.norm_exp, hre, Real.exp_sub,
              div_eq_mul_inv, ← Real.exp_neg]
            have hneg_arg : -(1 / (2 * t) * (y - (z.re + x * t)) ^ 2) =
                -(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by ring
            rw [hneg_arg]
            calc
              (Real.sqrt (2 * Real.pi * t))⁻¹ *
                  (E₀ * Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) *
                  ‖(Complex.cosh ((y : ℂ) / 2))⁻¹‖
                ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ *
                    (E₀ * Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) * 1 :=
                  mul_le_mul_of_nonneg_left (inv_cosh_half_norm_le_one y) (by positivity)
              _ = _ := by ring
        _ = E₀ := by rw [integral_const_mul, hg_one, mul_one]
    have hsq_le : |x| ^ 2 ≤ M ^ 2 := by nlinarith [hx0]
    calc
      ‖coshGaussianIntegral (z + (x : ℂ) * t) t‖
        ≤ E₀ := hnorm_le
      _ ≤ (E₀ * M ^ 2) / |x| ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hx0)]
          nlinarith [show 0 < E₀ by positivity]
      _ ≤ max C₁ (max C₂ (E₀ * M ^ 2)) / |x| ^ 2 := by
          gcongr
          exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Fourier transform of $x \mapsto g(z + x t, t)$:
$$\int_{-\infty}^\infty e^{-2\pi i x \xi} g(z + x t, t)\,dx =
\frac{2\pi}{t} e^{\frac{2\pi i \xi z}{t} - \frac{2\pi^2 \xi^2}{t}}
\frac{1}{\cosh(2\pi^2 \xi / t)}.$$ -/
theorem fourierIntegral_coshGaussianIntegral_shift {t : ℝ} (ht : 0 < t) (z : ℂ) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) *
        coshGaussianIntegral (z + (x : ℂ) * t) t) =
      (2 * Real.pi / t) *
        Complex.exp (2 * Real.pi * I * (ξ : ℂ) * z / t - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 / t) *
        (Complex.cosh (2 * Real.pi ^ 2 * (ξ : ℂ) / t))⁻¹ := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold coshGaussianIntegral
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-2 * Real.pi * I * (p.1 : ℂ) * (ξ : ℂ)) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((p.2 : ℂ) - (z + (p.1 : ℂ) * t)) ^ 2) *
          (Complex.cosh ((p.2 : ℂ) / 2))⁻¹)) (volume.prod volume) := by
    let E₀ : ℝ := Real.exp (z.im ^ 2 / (2 * t))
    let f_dom : ℝ × ℝ → ℝ := fun p ↦
      (2 * E₀ * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-|p.2| / 2)) *
        Real.exp (-(1 / (2 * t)) * (p.2 - z.re - p.1 * t) ^ 2)
    have hf_dom : Integrable f_dom (volume.prod volume) := by
      rw [integrable_prod_iff' (by unfold f_dom; fun_prop)]
      refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · have hg : Integrable (fun x : ℝ ↦
            Real.exp (-(t / 2) * (x - (y - z.re) / t) ^ 2)) :=
          (integrable_exp_neg_mul_sq (by positivity : 0 < t / 2)).comp_sub_right _
        refine (hg.const_mul (2 * E₀ * (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-|y| / 2))).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [f_dom]
        congr 1
        congr 1
        field_simp [ht.ne']
        ring
      · have hint_x : ∀ y : ℝ, (∫ x : ℝ, f_dom (x, y)) =
            (2 * E₀ * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.sqrt (Real.pi / (t / 2))) *
              Real.exp (-|y| / 2) := by
          intro y
          dsimp only [f_dom]
          rw [integral_const_mul]
          have hsub : (∫ x : ℝ, Real.exp (-(1 / (2 * t)) * (y - z.re - x * t) ^ 2)) =
              ∫ x : ℝ, Real.exp (-(t / 2) * (x - (y - z.re) / t) ^ 2) := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            congr 1
            field_simp [ht.ne']
            ring
          rw [hsub, integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(t / 2) * x ^ 2))
            ((y - z.re) / t), integral_gaussian (t / 2)]
          ring
        have hnorm_eq : (fun y : ℝ ↦ ∫ x : ℝ, ‖f_dom (x, y)‖) = fun y : ℝ ↦
            (2 * E₀ * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.sqrt (Real.pi / (t / 2))) *
              Real.exp (-|y| / 2) := by
          ext y
          have hnn : (fun x : ℝ ↦ ‖f_dom (x, y)‖) = fun x : ℝ ↦ f_dom (x, y) := by
            ext x; exact Real.norm_of_nonneg (by dsimp only [f_dom, E₀]; positivity)
          rw [hnn, hint_x]
        rw [hnorm_eq]
        convert (integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 1 / 2)).const_mul
          (2 * E₀ * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.sqrt (Real.pi / (t / 2))) using 2
        congr 2
        ring
    refine hf_dom.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    have hphase : ‖Complex.exp (-2 * Real.pi * I * (p.1 : ℂ) * (ξ : ℂ))‖ = 1 := by
      have : -2 * Real.pi * I * (p.1 : ℂ) * (ξ : ℂ) = I * ((-2 * Real.pi * p.1 * ξ : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_exp_I_mul_ofReal]
    have hre : (-(1 / (2 * (t : ℂ))) * ((p.2 : ℂ) - (z + (p.1 : ℂ) * t)) ^ 2).re =
        z.im ^ 2 / (2 * t) - (1 / (2 * t)) * (p.2 - z.re - p.1 * t) ^ 2 := by
      simp [Complex.mul_re, sq]
      field_simp [ht.ne']
      ring
    have hcosh_eq : Complex.cosh ((p.2 : ℂ) / 2) = (Real.cosh (p.2 / 2) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, norm_mul, norm_mul, hphase, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_exp, hre, Real.exp_sub,
      div_eq_mul_inv, ← Real.exp_neg, hcosh_eq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hneg_arg : -(1 / (2 * t) * (p.2 - z.re - p.1 * t) ^ 2) =
        -(1 / (2 * t)) * (p.2 - z.re - p.1 * t) ^ 2 := by ring
    rw [hneg_arg]
    have hcosh_b : (Real.cosh (p.2 / 2))⁻¹ ≤ 2 * Real.exp (-|p.2| / 2) := by
      simpa [div_eq_mul_inv, mul_comm] using inv_cosh_le_two_exp_neg_abs (p.2 / 2)
    dsimp only [f_dom, E₀]
    calc
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
          (Real.exp (z.im ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * (p.2 - z.re - p.1 * t) ^ 2)) *
          (Real.cosh (p.2 / 2))⁻¹
        ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ *
            (Real.exp (z.im ^ 2 / (2 * t)) *
              Real.exp (-(1 / (2 * t)) * (p.2 - z.re - p.1 * t) ^ 2)) *
            (2 * Real.exp (-|p.2| / 2)) :=
          mul_le_mul_of_nonneg_left hcosh_b (by positivity)
      _ = _ := by ring
  have hmerge :
      (∫ x : ℝ, Complex.exp (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) *
        ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹) =
      ∫ x : ℝ, ∫ y : ℝ, Complex.exp (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [hmerge, integral_integral_swap hint_prod]
  have h_inner_y : ∀ y : ℝ,
      (∫ x : ℝ, Complex.exp (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹)) =
      (1 / (t : ℂ)) *
        Complex.exp (2 * Real.pi * I * (ξ : ℂ) * z / t - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 / t) *
        (Complex.exp (I * ((-2 * Real.pi * ξ / t : ℝ) : ℂ) * (y : ℂ)) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹) := by
    intro y
    have hpull :
        (∫ x : ℝ, Complex.exp (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹)) =
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (Complex.cosh ((y : ℂ) / 2))⁻¹) *
          ∫ x : ℝ, Complex.exp (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ) -
            (1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [sub_eq_add_neg (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ)), Complex.exp_add]
      ring_nf
    rw [hpull]
    have hcomp := Measure.integral_comp_mul_right (fun u : ℝ ↦
      Complex.exp (I * ((-2 * Real.pi * (ξ : ℂ) / t - I * ((y : ℂ) - z) / t)) * (u : ℂ)) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * (u : ℂ) ^ 2)) t
    rw [abs_inv, abs_of_pos ht, Complex.real_smul] at hcomp
    have hint_u :
        (∫ x : ℝ, Complex.exp (-2 * Real.pi * I * (x : ℂ) * (ξ : ℂ) -
          (1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2)) =
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          ∫ x : ℝ, Complex.exp (I * ((-2 * Real.pi * (ξ : ℂ) / t - I * ((y : ℂ) - z) / t)) *
            ((x * t : ℝ) : ℂ)) * Complex.exp (-(1 / (2 * (t : ℂ))) * ((x * t : ℝ) : ℂ) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [ht0]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hint_u, hcomp]
    have hb : 0 < (1 / (2 * (t : ℂ))).re := by
      have : (1 / (2 * (t : ℂ))).re = 1 / (2 * t) := by
        have hcast : 1 / (2 * (t : ℂ)) = ((1 / (2 * t) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      rw [this]
      positivity
    rw [fourierIntegral_gaussian hb]
    have hsqrt_cancel :
        ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          (((t⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / (1 / (2 * (t : ℂ)))) ^ (1 / 2 : ℂ)) =
        1 / (t : ℂ) := by
      have harg : (Real.pi : ℂ) / (1 / (2 * (t : ℂ))) = ((2 * Real.pi * t : ℝ) : ℂ) := by
        push_cast; field_simp [ht0]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, hhalf, ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi * t),
        ← Real.sqrt_eq_rpow]
      have hsq0 : ((Real.sqrt (2 * Real.pi * t) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      push_cast
      calc
        (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ * ((t : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi * t) : ℂ))
          = (t : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ *
              (Real.sqrt (2 * Real.pi * t) : ℂ)) := by ring
        _ = 1 / (t : ℂ) := by rw [inv_mul_cancel₀ hsq0, mul_one, one_div]
    have hexp_comb :
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          Complex.exp (-(-2 * Real.pi * (ξ : ℂ) / t - I * ((y : ℂ) - z) / t) ^ 2 /
            (4 * (1 / (2 * (t : ℂ))))) =
        Complex.exp (2 * Real.pi * I * (ξ : ℂ) * z / t - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 / t) *
          Complex.exp (I * ((-2 * Real.pi * ξ / t : ℝ) : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [ht0]
      norm_num
      ring_nf
      simp [Complex.I_sq]
    calc
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (Complex.cosh ((y : ℂ) / 2))⁻¹ *
          (Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
            (((t⁻¹ : ℝ) : ℂ) * (((Real.pi : ℂ) / (1 / (2 * (t : ℂ)))) ^ (1 / 2 : ℂ) *
              Complex.exp (-(-2 * Real.pi * (ξ : ℂ) / t - I * ((y : ℂ) - z) / t) ^ 2 /
                (4 * (1 / (2 * (t : ℂ))))))))
        = (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
              (((t⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / (1 / (2 * (t : ℂ)))) ^ (1 / 2 : ℂ))) *
            (Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
              Complex.exp (-(-2 * Real.pi * (ξ : ℂ) / t - I * ((y : ℂ) - z) / t) ^ 2 /
                (4 * (1 / (2 * (t : ℂ)))))) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹ := by ring
      _ = (1 / (t : ℂ)) *
            (Complex.exp (2 * Real.pi * I * (ξ : ℂ) * z / t -
                2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 / t) *
              Complex.exp (I * ((-2 * Real.pi * ξ / t : ℝ) : ℂ) * (y : ℂ))) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹ := by rw [hsqrt_cancel, hexp_comb]
      _ = _ := by ring
  simp_rw [h_inner_y]
  rw [integral_const_mul]
  have hcomp_y := Measure.integral_comp_mul_left (fun y : ℝ ↦
    Complex.exp (I * ((-2 * Real.pi * ξ / t : ℝ) : ℂ) * (y : ℂ)) *
      (Complex.cosh ((y : ℂ) / 2))⁻¹) (2 * Real.pi)
  rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul] at hcomp_y
  have hmul_y := congrArg (fun w : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * w) hcomp_y
  have hcancel_y : ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [← mul_assoc, hcancel_y, one_mul] at hmul_y
  rw [← hmul_y]
  have hsub_y :
      (∫ ω : ℝ, Complex.exp (I * ((-2 * Real.pi * ξ / t : ℝ) : ℂ) *
          ((2 * Real.pi * ω : ℝ) : ℂ)) *
        (Complex.cosh (((2 * Real.pi * ω : ℝ) : ℂ) / 2))⁻¹) =
      ∫ ω : ℝ, Complex.exp (I * ((-4 * Real.pi ^ 2 * ξ / t : ℝ) : ℂ) * (ω : ℂ)) *
        (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have he1 : I * ((-2 * Real.pi * ξ / t : ℝ) : ℂ) * ((2 * Real.pi * ω : ℝ) : ℂ) =
        I * ((-4 * Real.pi ^ 2 * ξ / t : ℝ) : ℂ) * (ω : ℂ) := by
      push_cast; ring
    have he2 : ((2 * Real.pi * ω : ℝ) : ℂ) / 2 = Real.pi * (ω : ℂ) := by
      push_cast; ring
    rw [he1, he2]
  rw [hsub_y, integral_cexp_mul_inv_cosh_pi (-4 * Real.pi ^ 2 * ξ / t)]
  have hcosh_arg : Complex.cosh (((-4 * Real.pi ^ 2 * ξ / t : ℝ) : ℂ) / 2) =
      Complex.cosh (2 * Real.pi ^ 2 * (ξ : ℂ) / t) := by
    have : ((-4 * Real.pi ^ 2 * ξ / t : ℝ) : ℂ) / 2 = -(2 * Real.pi ^ 2 * (ξ : ℂ) / t) := by
      push_cast; ring
    rw [this, Complex.cosh_neg]
  rw [hcosh_arg]
  push_cast
  ring

/-! ### Bridges to Characteristic Theta Functions and Exact Zero Loci -/

/-- Bridge between Whittaker–Watson $\vartheta_4(w; \tau)$ and `ModularForm.jacobiTheta01`:
$$\vartheta_4(w; \tau) = \vartheta_{01}(\tau, w / \pi).$$ -/
theorem jacobiTheta4_eq_jacobiTheta01 (w τ : ℂ) :
    jacobiTheta4 w τ = ModularForm.jacobiTheta01 τ (w / Real.pi) := rfl

/-- Bridge between Whittaker–Watson $\vartheta_2(w; \tau)$ and `ModularForm.jacobiTheta10`:
$$\vartheta_2(w; \tau) = \vartheta_{10}(\tau, w / \pi).$$ -/
theorem jacobiTheta2_eq_jacobiTheta10 (w τ : ℂ) :
    jacobiTheta2 w τ = ModularForm.jacobiTheta10 τ (w / Real.pi) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ModularForm.jacobiTheta10_def]
  unfold jacobiTheta2
  congr 2
  field_simp [hpi0]

/-- Bridge between Whittaker–Watson $\vartheta_1(w; \tau)$ and `ModularForm.jacobiTheta11`:
$$\vartheta_1(w; \tau) = -\vartheta_{11}(\tau, w / \pi).$$ -/
theorem jacobiTheta1_eq_neg_jacobiTheta11 (w τ : ℂ) :
    jacobiTheta1 w τ = -ModularForm.jacobiTheta11 τ (w / Real.pi) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ModularForm.jacobiTheta11_def]
  unfold jacobiTheta1
  have hsplit : Real.pi * I * τ / 4 + Real.pi * I * (w / Real.pi + 1 / 2) =
      (Real.pi * I * τ / 4 + I * w) + Real.pi / 2 * I := by
    field_simp [hpi0]
    ring
  rw [hsplit, Complex.exp_add (Real.pi * I * τ / 4 + I * w) (Real.pi / 2 * I),
    Complex.exp_pi_div_two_mul_I]
  ring

/-- Oddness of $\vartheta_1(w; \tau)$ in $w$. -/
theorem jacobiTheta1_neg_left (w τ : ℂ) :
    jacobiTheta1 (-w) τ = -jacobiTheta1 w τ := by
  rw [jacobiTheta1_eq_neg_jacobiTheta11, jacobiTheta1_eq_neg_jacobiTheta11,
    neg_div, ModularForm.jacobiTheta11_neg]

private lemma im_I_mul_div_two_pi_pos {t : ℝ} (ht : 0 < t) :
    0 < (I * (t : ℂ) / (2 * Real.pi)).im := by
  have hcast : I * (t : ℂ) / (2 * Real.pi) = ((t / (2 * Real.pi) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
  positivity

/-- Exact zero locus of $\vartheta_4(\frac{i}{2}z; \frac{it}{2\pi})$:
$$\vartheta_4\left(\frac{i}{2}z; \frac{it}{2\pi}\right) = 0 \iff
\exists m, n \in \mathbb{Z},\ z = \frac{t}{2} + 2\pi i m + n t.$$ -/
theorem jacobiTheta4_imag_half_eq_zero_iff {t : ℝ} (ht : 0 < t) (z : ℂ) :
    jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) = 0 ↔
      ∃ m n : ℤ, z = (t : ℂ) / 2 + 2 * Real.pi * I * m + n * t := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  have hτ : 0 < τ.im := im_I_mul_div_two_pi_pos ht
  change jacobiTheta4 (I * z / 2) τ = 0 ↔ _
  rw [jacobiTheta4_eq_jacobiTheta01, ModularForm.jacobiTheta01_eq_zero_iff hτ,
    PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨-b, a - 1, ?_⟩
    have hmul := congrArg (fun u : ℂ ↦ -2 * (Real.pi : ℂ) * I * u) hab
    dsimp only [τ] at hmul
    have h1 : -2 * (Real.pi : ℂ) * I * ((a : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + b) =
        (a : ℂ) * t - 2 * Real.pi * I * b := by
      field_simp [hpi0]
      ring_nf
      simp [Complex.I_sq]
    have h2 : -2 * (Real.pi : ℂ) * I *
        ((I * z / 2) / Real.pi + (I * (t : ℂ) / (2 * Real.pi)) / 2) = z + (t : ℂ) / 2 := by
      field_simp [hpi0]
      ring_nf
      simp [Complex.I_sq]
    rw [h1, h2] at hmul
    push_cast
    linear_combination -hmul
  · rintro ⟨m, n, rfl⟩
    refine ⟨n + 1, -m, ?_⟩
    dsimp only [τ]
    push_cast
    field_simp [hpi0]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- Exact zero locus of $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$:
$$\vartheta_2\left(\frac{i}{2}z; \frac{it}{2\pi}\right) = 0 \iff
\exists m, n \in \mathbb{Z},\ z = -i\pi + 2\pi i m + n t.$$ -/
theorem jacobiTheta2_imag_half_eq_zero_iff {t : ℝ} (ht : 0 < t) (z : ℂ) :
    jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) = 0 ↔
      ∃ m n : ℤ, z = -I * Real.pi + 2 * Real.pi * I * m + n * t := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  have hτ : 0 < τ.im := im_I_mul_div_two_pi_pos ht
  change jacobiTheta2 (I * z / 2) τ = 0 ↔ _
  rw [jacobiTheta2_eq_jacobiTheta10, ModularForm.jacobiTheta10_eq_zero_iff hτ,
    PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨1 - b, a, ?_⟩
    have hmul := congrArg (fun u : ℂ ↦ -2 * (Real.pi : ℂ) * I * u) hab
    dsimp only [τ] at hmul
    have h1 : -2 * (Real.pi : ℂ) * I * ((a : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + b) =
        (a : ℂ) * t - 2 * Real.pi * I * b := by
      field_simp [hpi0]
      ring_nf
      simp [Complex.I_sq]
    have h2 : -2 * (Real.pi : ℂ) * I * ((I * z / 2) / Real.pi + 1 / 2) = z - I * Real.pi := by
      field_simp [hpi0]
      ring_nf
      simp [Complex.I_sq]
    rw [h1, h2] at hmul
    push_cast
    linear_combination -hmul
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, 1 - m, ?_⟩
    dsimp only [τ]
    push_cast
    field_simp [hpi0]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- Exact zero locus of $\vartheta_1(v\pi; \frac{it}{2\pi})$:
$$\vartheta_1\left(v\pi; \frac{it}{2\pi}\right) = 0 \iff
\exists m, n \in \mathbb{Z},\ \pi v = m\pi + \frac{i n t}{2}.$$ -/
theorem jacobiTheta1_pi_mul_eq_zero_iff {t : ℝ} (ht : 0 < t) (v : ℂ) :
    jacobiTheta1 (v * Real.pi) (I * (t : ℂ) / (2 * Real.pi)) = 0 ↔
      ∃ m n : ℤ, Real.pi * v = m * Real.pi + I * n * t / 2 := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  have hτ : 0 < τ.im := im_I_mul_div_two_pi_pos ht
  change jacobiTheta1 (v * Real.pi) τ = 0 ↔ _
  rw [jacobiTheta1_eq_neg_jacobiTheta11, neg_eq_zero, mul_div_cancel_right₀ v hpi0,
    ModularForm.jacobiTheta11_eq_zero_iff hτ, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨b, a, ?_⟩
    have hmul := congrArg (fun u : ℂ ↦ (Real.pi : ℂ) * u) hab
    dsimp only [τ] at hmul
    have h1 : (Real.pi : ℂ) * ((a : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + b) =
        (b : ℂ) * Real.pi + I * (a : ℂ) * t / 2 := by
      field_simp [hpi0]
      ring
    rw [h1] at hmul
    exact hmul.symm
  · rintro ⟨m, n, hv⟩
    refine ⟨n, m, ?_⟩
    apply mul_left_cancel₀ hpi0
    dsimp only [τ]
    rw [hv]
    field_simp [hpi0]
    ring

/-- Every zero $z$ of $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ satisfies
$\pi \le |\mathrm{Im}(z)|$. -/
theorem jacobiTheta2_imag_half_zero_im_ge_pi {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) = 0) :
    Real.pi ≤ |z.im| := by
  obtain ⟨m, n, hz_eq⟩ := (jacobiTheta2_imag_half_eq_zero_iff ht z).mp hz
  have him : z.im = (2 * (m : ℝ) - 1) * Real.pi := by
    rw [hz_eq]
    simp
    ring
  have hodd : (1 : ℝ) ≤ |2 * (m : ℝ) - 1| := by
    rcases le_or_gt m 0 with hm | hm
    · have hm' : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [him, abs_mul, abs_of_pos Real.pi_pos]
  simpa using mul_le_mul_of_nonneg_right hodd Real.pi_pos.le

end Papers.arxiv_2607_07889
