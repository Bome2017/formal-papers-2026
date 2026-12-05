module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Timoteo Carletti,
   Kevin P. O'Keeffe, "Delay-induced multistability in one-dimensional swarmalators with common
   intrinsic frequency", arXiv:2609.36293 (v1), https://arxiv.org/abs/2609.36293. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36293.Model

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asynchronous State and Incoherence Lobes

This module formalizes Section IV.A (`Asynchronous state`, Eqs. (7)–(9)) and the asynchronous
frequency-scaling properties (Fig. 4 caption and Table I asynchronous benchmark) of Rommel Tchinda
Djeudjo, Timoteo Carletti, and K. P. O'Keeffe, *Delay-induced multistability in one-dimensional
swarmalators with common intrinsic frequency* (`arXiv:2609.36293v1`).

## Main declarations

* `asyncCharEq`, `IsAsyncActiveStable`, `asyncCharEq_conj`: the active-mode characteristic
  equation $\lambda + i\omega = \frac{K}{2} e^{-\lambda\tau}$ (Eq. (7)), linear active-mode
  stability, and complex-conjugate symmetry between the two first-harmonic sectors.
* `asyncNegStrip`, `isAsyncActiveStable_of_asyncNegStrip`, `asyncCharEq_negStrip_boundary`:
  exact negative-$K$ stability strip $0 \le \tau < \pi / (2\omega - K)$ (Eq. (8)) and its first
  Hopf crossing.
* `asyncLobe`, `asyncLobe_interval_nonempty`, `isAsyncActiveStable_of_asyncLobe`,
  `asyncCharEq_lobe_left_boundary`, `asyncCharEq_lobe_right_boundary`: exact positive-$K$
  incoherence lobes (Eq. (9)) and their Hopf boundary crossings.
* `not_isAsyncActiveStable_zero_delay_of_pos`, `not_isAsyncActiveStable_zero_freq_of_pos`,
  `asyncLobe_ceiling_strictMono_omega`, `asyncLobe_left_boundary_strictAnti_omega`,
  `asyncLobe_width_eq`, `isAsyncActiveStable_benchmark_lobe`: zero-delay and zero-frequency
  instability for $K > 0$, frequency monotonicity of lobe boundaries and ceilings, and verification
  at the Table I benchmark $(K, \omega, \tau) = (0.90, \pi / 2, 1.60)$.

## Source correspondence

* Section IV.A (`Asynchronous state`, Eqs. (7)–(9)), Table I, and Fig. 4 caption,
  `OKeeffeEtAl.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36293

open Complex Real

/-! ### Active-Mode Characteristic Equation (Eq. (7)) -/

/-- Active-mode characteristic equation (Eq. (7)):
$\lambda + i\omega = \frac{K}{2} e^{-\lambda\tau}$. -/
@[expose] def asyncCharEq (K ω τ : ℝ) (lam : ℂ) : Prop :=
  lam + Complex.I * (ω : ℂ) = ((K / 2 : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ))

theorem asyncCharEq_def (K ω τ : ℝ) (lam : ℂ) :
    asyncCharEq K ω τ lam =
      (lam + Complex.I * (ω : ℂ) = ((K / 2 : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ))) := rfl

@[simp]
theorem asyncCharEq_iff (K ω τ : ℝ) (lam : ℂ) :
    asyncCharEq K ω τ lam ↔
      lam + Complex.I * (ω : ℂ) = ((K / 2 : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ)) := Iff.rfl

/-- Active-mode linear stability of the asynchronous state: every characteristic root $\lambda$
of Eq. (7) lies strictly in the open left half-plane $\mathrm{Re}(\lambda) < 0$. -/
@[expose] def IsAsyncActiveStable (K ω τ : ℝ) : Prop :=
  ∀ lam : ℂ, asyncCharEq K ω τ lam → lam.re < 0

theorem isAsyncActiveStable_def (K ω τ : ℝ) :
    IsAsyncActiveStable K ω τ = (∀ lam : ℂ, asyncCharEq K ω τ lam → lam.re < 0) := rfl

theorem isAsyncActiveStable_iff (K ω τ : ℝ) :
    IsAsyncActiveStable K ω τ ↔ ∀ lam : ℂ, asyncCharEq K ω τ lam → lam.re < 0 := Iff.rfl

/-- Complex conjugation maps roots of the $+\omega$ first-harmonic sector (Eq. (7)) bijectively
onto roots of the $-\omega$ first-harmonic sector, preserving $\mathrm{Re}(\lambda)$. -/
theorem asyncCharEq_conj (K ω τ : ℝ) (lam : ℂ) :
    asyncCharEq K ω τ lam ↔ asyncCharEq K (-ω) τ (starRingEnd ℂ lam) := by
  simp only [asyncCharEq_iff]
  constructor
  · intro h
    have hconj := congr_arg (starRingEnd ℂ) h
    simp only [map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_conj] at hconj
    convert hconj using 2
    push_cast
    ring
  · intro h
    have hconj := congr_arg (starRingEnd ℂ) h
    simp only [map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_conj, starRingEnd_self_apply] at hconj
    convert hconj using 2
    push_cast
    ring

private lemma exp_neg_mul_re (lam : ℂ) (τ : ℝ) :
    (Complex.exp (-lam * (τ : ℂ))).re = Real.exp (-lam.re * τ) * Real.cos (lam.im * τ) := by
  rw [Complex.exp_re]
  have hre : (-lam * (τ : ℂ)).re = -lam.re * τ := by simp
  have him : (-lam * (τ : ℂ)).im = -(lam.im * τ) := by simp
  rw [hre, him, Real.cos_neg]

private lemma exp_neg_mul_im (lam : ℂ) (τ : ℝ) :
    (Complex.exp (-lam * (τ : ℂ))).im = -Real.exp (-lam.re * τ) * Real.sin (lam.im * τ) := by
  rw [Complex.exp_im]
  have hre : (-lam * (τ : ℂ)).re = -lam.re * τ := by simp
  have him : (-lam * (τ : ℂ)).im = -(lam.im * τ) := by simp
  rw [hre, him, Real.sin_neg]
  ring

private lemma asyncCharEq_re {K ω τ : ℝ} {lam : ℂ} (h : asyncCharEq K ω τ lam) :
    lam.re = (K / 2) * Real.exp (-lam.re * τ) * Real.cos (lam.im * τ) := by
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero,
    exp_neg_mul_re] at hre
  linarith

private lemma asyncCharEq_im {K ω τ : ℝ} {lam : ℂ} (h : asyncCharEq K ω τ lam) :
    lam.im + ω = -(K / 2) * Real.exp (-lam.re * τ) * Real.sin (lam.im * τ) := by
  have him := congr_arg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
    exp_neg_mul_im] at him
  linarith

private lemma asyncCharEq_of_re_im {K ω τ : ℝ} {lam : ℂ}
    (hre : lam.re = (K / 2) * Real.exp (-lam.re * τ) * Real.cos (lam.im * τ))
    (him : lam.im + ω = -(K / 2) * Real.exp (-lam.re * τ) * Real.sin (lam.im * τ)) :
    asyncCharEq K ω τ lam := by
  rw [asyncCharEq_iff]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero,
      exp_neg_mul_re]
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
      exp_neg_mul_im]
    linarith

private lemma abs_im_add_omega_le {K ω τ : ℝ} {lam : ℂ}
    (h : asyncCharEq K ω τ lam) (hα : 0 ≤ lam.re) (hτ : 0 ≤ τ) :
    |lam.im + ω| ≤ |K / 2| := by
  rw [asyncCharEq_im h]
  have hexp_pos : 0 < Real.exp (-lam.re * τ) := Real.exp_pos _
  have hexp_le : Real.exp (-lam.re * τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hsin_le : |Real.sin (lam.im * τ)| ≤ 1 := Real.abs_sin_le_one _
  calc
    |-(K / 2) * Real.exp (-lam.re * τ) * Real.sin (lam.im * τ)|
        = |K / 2| * Real.exp (-lam.re * τ) * |Real.sin (lam.im * τ)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hexp_pos]
    _ ≤ |K / 2| * 1 * 1 := by
          have h1 : |K / 2| * Real.exp (-lam.re * τ) ≤ |K / 2| * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
          exact mul_le_mul h1 hsin_le (abs_nonneg _) (by positivity)
    _ = |K / 2| := by ring

/-! ### Negative-$K$ Stability Strip (Eq. (8)) -/

/-- Negative-$K$ asynchronous stability strip (Eq. (8)):
$K < 0$ and $0 \le \tau < \pi / (2\omega - K)$. -/
@[expose] def asyncNegStrip (K ω τ : ℝ) : Prop :=
  K < 0 ∧ 0 ≤ τ ∧ τ < Real.pi / (2 * ω - K)

theorem asyncNegStrip_def (K ω τ : ℝ) :
    asyncNegStrip K ω τ = (K < 0 ∧ 0 ≤ τ ∧ τ < Real.pi / (2 * ω - K)) := rfl

@[simp]
theorem asyncNegStrip_iff (K ω τ : ℝ) :
    asyncNegStrip K ω τ ↔ K < 0 ∧ 0 ≤ τ ∧ τ < Real.pi / (2 * ω - K) := Iff.rfl

/-- For $\omega \ge 0$, the asynchronous state is active-mode linearly stable throughout the
negative-$K$ delay strip $K < 0$, $0 \le \tau < \pi / (2\omega - K)$ (Eq. (8)). -/
theorem isAsyncActiveStable_of_asyncNegStrip {K ω τ : ℝ} (hω : 0 ≤ ω)
    (hstrip : asyncNegStrip K ω τ) :
    IsAsyncActiveStable K ω τ := by
  obtain ⟨hK, hτ0, hτlt⟩ := hstrip
  have hden_pos : 0 < 2 * ω - K := by linarith
  intro lam hchar
  by_contra! hα
  have hcos_nonpos : Real.cos (lam.im * τ) ≤ 0 := by
    by_contra! hcos_pos
    have hexp_pos : 0 < Real.exp (-lam.re * τ) := Real.exp_pos _
    have hre := asyncCharEq_re hchar
    have hprod_neg : (K / 2) * Real.exp (-lam.re * τ) * Real.cos (lam.im * τ) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hexp_pos) hcos_pos
    linarith
  have habs_shift : |lam.im + ω| ≤ -K / 2 := by
    have hle := abs_im_add_omega_le hchar hα hτ0
    have habsK : |K / 2| = -K / 2 := by
      rw [abs_of_neg (by linarith)]
      ring
    linarith
  rw [abs_le] at habs_shift
  have hβ_abs : |lam.im| ≤ (2 * ω - K) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hprod_lt : |lam.im * τ| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg hτ0]
    have hhalf_pos : 0 < (2 * ω - K) / 2 := by linarith
    calc
      |lam.im| * τ ≤ ((2 * ω - K) / 2) * τ :=
        mul_le_mul_of_nonneg_right hβ_abs hτ0
      _ < ((2 * ω - K) / 2) * (Real.pi / (2 * ω - K)) :=
        mul_lt_mul_of_pos_left hτlt hhalf_pos
      _ = Real.pi / 2 := by
        field_simp [hden_pos.ne']
  rw [abs_lt] at hprod_lt
  have hcos_pos : 0 < Real.cos (lam.im * τ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hprod_lt.2⟩
  linarith

/-- At the right boundary $\tau = \pi / (2\omega - K)$ of the negative-$K$ strip,
$\lambda = i(-\omega + K / 2)$ is a purely imaginary Hopf root of Eq. (7). -/
theorem asyncCharEq_negStrip_boundary {K ω : ℝ} (hK : K < 0) (hω : 0 ≤ ω) :
    asyncCharEq K ω (Real.pi / (2 * ω - K)) (Complex.I * ((-ω + K / 2 : ℝ) : ℂ)) := by
  have hden_ne : 2 * ω - K ≠ 0 := by linarith
  have hre_lam : (Complex.I * ((-ω + K / 2 : ℝ) : ℂ)).re = 0 := by simp
  have him_lam : (Complex.I * ((-ω + K / 2 : ℝ) : ℂ)).im = -ω + K / 2 := by simp
  have hang : (-ω + K / 2) * (Real.pi / (2 * ω - K)) = -(Real.pi / 2) := by
    rw [← mul_div_assoc, div_eq_iff hden_ne]
    ring
  apply asyncCharEq_of_re_im
  · rw [hre_lam, him_lam, hang, Real.cos_neg, Real.cos_pi_div_two]
    ring
  · rw [hre_lam, him_lam, hang, Real.sin_neg, Real.sin_pi_div_two]
    simp [Real.exp_zero]

/-! ### Positive-$K$ Incoherence Lobes (Eq. (9)) -/

/-- The $m$-th positive-$K$ incoherence lobe (Eq. (9)):
$m \ge 1$, $0 < K < \omega / (2m - 1)$, and
$\frac{(4m - 3)\pi}{2\omega - K} < \tau < \frac{(4m - 1)\pi}{2\omega + K}$. -/
@[expose] def asyncLobe (m : ℕ) (K ω τ : ℝ) : Prop :=
  1 ≤ m ∧ 0 < K ∧ K < ω / (2 * (m : ℝ) - 1) ∧
    ((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K) < τ ∧
    τ < ((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K)

theorem asyncLobe_def (m : ℕ) (K ω τ : ℝ) :
    asyncLobe m K ω τ =
      (1 ≤ m ∧ 0 < K ∧ K < ω / (2 * (m : ℝ) - 1) ∧
        ((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K) < τ ∧
        τ < ((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K)) := rfl

@[simp]
theorem asyncLobe_iff (m : ℕ) (K ω τ : ℝ) :
    asyncLobe m K ω τ ↔
      1 ≤ m ∧ 0 < K ∧ K < ω / (2 * (m : ℝ) - 1) ∧
        ((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K) < τ ∧
        τ < ((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K) := Iff.rfl

private lemma asyncLobe_denominators_pos {m : ℕ} {K ω : ℝ}
    (hm : 1 ≤ m) (hK0 : 0 < K) (hKlt : K < ω / (2 * (m : ℝ) - 1)) :
    0 < 2 * (m : ℝ) - 1 ∧ (2 * (m : ℝ) - 1) * K < ω ∧
      0 < 2 * ω - K ∧ 0 < 2 * ω + K := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hodd_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hmul_lt : (2 * (m : ℝ) - 1) * K < ω := by
    rw [lt_div_iff₀ hodd_pos] at hKlt
    linarith
  have hK_le : K ≤ (2 * (m : ℝ) - 1) * K := by nlinarith
  refine ⟨hodd_pos, hmul_lt, by linarith, by linarith⟩

/-- Below the coupling ceiling $0 < K < \omega / (2m - 1)$, the $m$-th incoherence lobe delay
interval $\bigl(\frac{(4m - 3)\pi}{2\omega - K}, \frac{(4m - 1)\pi}{2\omega + K}\bigr)$ is
nonempty. -/
theorem asyncLobe_interval_nonempty {m : ℕ} {K ω : ℝ}
    (hm : 1 ≤ m) (_hω : 0 < ω) (hK0 : 0 < K) (hKlt : K < ω / (2 * (m : ℝ) - 1)) :
    ((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K) <
      ((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K) := by
  obtain ⟨_, hmul_lt, hsub_pos, hadd_pos⟩ := asyncLobe_denominators_pos hm hK0 hKlt
  rw [div_lt_div_iff₀ hsub_pos hadd_pos]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Inside every positive-$K$ incoherence lobe (Eq. (9)), the asynchronous state is
active-mode linearly stable. -/
theorem isAsyncActiveStable_of_asyncLobe {m : ℕ} {K ω τ : ℝ} (_hω : 0 < ω)
    (hlobe : asyncLobe m K ω τ) :
    IsAsyncActiveStable K ω τ := by
  obtain ⟨hm, hK0, hKlt, hτ_left, hτ_right⟩ := hlobe
  obtain ⟨_, _, hsub_pos, hadd_pos⟩ := asyncLobe_denominators_pos hm hK0 hKlt
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hleft_pos : 0 < ((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K) := by
    apply div_pos _ hsub_pos
    nlinarith
  have hτ_pos : 0 < τ := lt_trans hleft_pos hτ_left
  intro lam hchar
  by_contra! hα
  have hcos_nonneg : 0 ≤ Real.cos (lam.im * τ) := by
    by_contra! hcos_neg
    have hexp_pos : 0 < Real.exp (-lam.re * τ) := Real.exp_pos _
    have hre := asyncCharEq_re hchar
    have hprod_neg : (K / 2) * Real.exp (-lam.re * τ) * Real.cos (lam.im * τ) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) hexp_pos) hcos_neg
    linarith
  have habs_shift : |lam.im + ω| ≤ K / 2 := by
    have hle := abs_im_add_omega_le hchar hα hτ_pos.le
    have habsK : |K / 2| = K / 2 := abs_of_pos (by linarith)
    linarith
  rw [abs_le] at habs_shift
  have hnegβ_low : (2 * ω - K) / 2 ≤ -lam.im := by linarith
  have hnegβ_high : -lam.im ≤ (2 * ω + K) / 2 := by linarith
  have hprod_low : ((4 * (m : ℝ) - 3) / 2) * Real.pi < (-lam.im) * τ := by
    have hhalf_pos : 0 < (2 * ω - K) / 2 := by linarith
    calc
      ((4 * (m : ℝ) - 3) / 2) * Real.pi
          = ((2 * ω - K) / 2) * (((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K)) := by
            field_simp [hsub_pos.ne']
      _ < ((2 * ω - K) / 2) * τ :=
            mul_lt_mul_of_pos_left hτ_left hhalf_pos
      _ ≤ (-lam.im) * τ :=
            mul_le_mul_of_nonneg_right hnegβ_low hτ_pos.le
  have hprod_high : (-lam.im) * τ < ((4 * (m : ℝ) - 1) / 2) * Real.pi := by
    have hhalf_pos : 0 < (2 * ω + K) / 2 := by linarith
    calc
      (-lam.im) * τ ≤ ((2 * ω + K) / 2) * τ :=
            mul_le_mul_of_nonneg_right hnegβ_high hτ_pos.le
      _ < ((2 * ω + K) / 2) * (((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K)) :=
            mul_lt_mul_of_pos_left hτ_right hhalf_pos
      _ = ((4 * (m : ℝ) - 1) / 2) * Real.pi := by
            field_simp [hadd_pos.ne']
  have hshift_eq :
      Real.cos (lam.im * τ + (m : ℤ) * (2 * Real.pi)) = Real.cos (lam.im * τ) :=
    Real.cos_add_int_mul_two_pi (lam.im * τ) m
  have harg_low : -(Real.pi / 2) < lam.im * τ + (m : ℤ) * (2 * Real.pi) - Real.pi := by
    push_cast
    linarith
  have harg_high : lam.im * τ + (m : ℤ) * (2 * Real.pi) - Real.pi < Real.pi / 2 := by
    push_cast
    linarith
  have hcos_sub_pos :
      0 < Real.cos (lam.im * τ + (m : ℤ) * (2 * Real.pi) - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨harg_low, harg_high⟩
  rw [Real.cos_sub_pi, hshift_eq] at hcos_sub_pos
  linarith

/-- At the left boundary $\tau = \frac{(4m - 3)\pi}{2\omega - K}$ of the $m$-th incoherence lobe,
$\lambda = i(-\omega + K / 2)$ is a purely imaginary Hopf root of Eq. (7). -/
theorem asyncCharEq_lobe_left_boundary (m : ℕ) {K ω : ℝ} (hωK : 2 * ω - K ≠ 0) :
    asyncCharEq K ω (((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K))
      (Complex.I * ((-ω + K / 2 : ℝ) : ℂ)) := by
  have hre_lam : (Complex.I * ((-ω + K / 2 : ℝ) : ℂ)).re = 0 := by simp
  have him_lam : (Complex.I * ((-ω + K / 2 : ℝ) : ℂ)).im = -ω + K / 2 := by simp
  have hang :
      (-ω + K / 2) * (((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K)) =
        -(Real.pi / 2) + ((1 - (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← mul_div_assoc, div_eq_iff hωK]
    push_cast
    ring
  apply asyncCharEq_of_re_im
  · rw [hre_lam, him_lam, hang, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_div_two]
    ring
  · rw [hre_lam, him_lam, hang, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    simp [Real.exp_zero]

/-- At the right boundary $\tau = \frac{(4m - 1)\pi}{2\omega + K}$ of the $m$-th incoherence lobe,
$\lambda = i(-\omega - K / 2)$ is a purely imaginary Hopf root of Eq. (7). -/
theorem asyncCharEq_lobe_right_boundary (m : ℕ) {K ω : ℝ} (hωK : 2 * ω + K ≠ 0) :
    asyncCharEq K ω (((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K))
      (Complex.I * ((-ω - K / 2 : ℝ) : ℂ)) := by
  have hre_lam : (Complex.I * ((-ω - K / 2 : ℝ) : ℂ)).re = 0 := by simp
  have him_lam : (Complex.I * ((-ω - K / 2 : ℝ) : ℂ)).im = -ω - K / 2 := by simp
  have hang :
      (-ω - K / 2) * (((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K)) =
        Real.pi / 2 + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← mul_div_assoc, div_eq_iff hωK]
    push_cast
    ring
  apply asyncCharEq_of_re_im
  · rw [hre_lam, him_lam, hang, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
    ring
  · rw [hre_lam, him_lam, hang, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    simp [Real.exp_zero]
    ring

/-! ### Zero-Delay, Zero-Frequency, and $\omega$-Scaling Properties -/

/-- At zero delay $\tau = 0$, the asynchronous state is unstable for every $K > 0$, witnessed by
$\lambda = K / 2 - i\omega$ with $\mathrm{Re}(\lambda) = K / 2 > 0$. -/
theorem not_isAsyncActiveStable_zero_delay_of_pos {K : ℝ} (hK : 0 < K) (ω : ℝ) :
    ¬ IsAsyncActiveStable K ω 0 := by
  intro hstab
  let lam : ℂ := ((K / 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)
  have hchar : asyncCharEq K ω 0 lam := by
    rw [asyncCharEq_iff]
    simp [lam]
  have hre : lam.re = K / 2 := by
    simp [lam]
  have hlt := hstab lam hchar
  linarith

/-- At zero intrinsic frequency $\omega = 0$, the asynchronous state is unstable for every $K > 0$
and every delay $\tau \ge 0$, admitting a positive real root $\lambda = x > 0$. -/
theorem not_isAsyncActiveStable_zero_freq_of_pos {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) :
    ¬ IsAsyncActiveStable K 0 τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact not_isAsyncActiveStable_zero_delay_of_pos hK 0
  · intro hstab
    let f : ℝ → ℝ := fun x ↦ x - (K / 2) * Real.exp (-x * τ)
    have hf_cont : Continuous f := by
      dsimp [f]
      fun_prop
    have hf0 : f 0 ≤ 0 := by
      simp only [f, zero_sub, neg_zero, zero_mul, Real.exp_zero, mul_one]
      linarith
    have hfK : 0 ≤ f (K / 2) := by
      dsimp [f]
      have hexp_le : Real.exp (-(K / 2) * τ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      nlinarith
    have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f (K / 2)) := ⟨hf0, hfK⟩
    obtain ⟨x, _, hx_eq⟩ :=
      intermediate_value_Icc (by linarith : (0 : ℝ) ≤ K / 2) hf_cont.continuousOn hmem
    have hx_id : x = (K / 2) * Real.exp (-x * τ) := sub_eq_zero.mp hx_eq
    have hx_pos : 0 < x := by
      rw [hx_id]
      exact mul_pos (by linarith) (Real.exp_pos _)
    have hchar : asyncCharEq K 0 τ (x : ℂ) := by
      rw [asyncCharEq_iff]
      have hexp_c : Complex.exp (-(x : ℂ) * (τ : ℂ)) = ((Real.exp (-x * τ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      simp only [Complex.ofReal_zero, mul_zero, add_zero, hexp_c]
      exact_mod_cast hx_id
    have hlt := hstab (x : ℂ) hchar
    simp only [Complex.ofReal_re] at hlt
    linarith

/-- For each lobe index $m \ge 1$, the coupling ceiling $K_{\max}(m, \omega) = \omega / (2m - 1)$
is strictly increasing in $\omega$. -/
theorem asyncLobe_ceiling_strictMono_omega {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (fun ω : ℝ ↦ ω / (2 * (m : ℝ) - 1)) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
  intro ω₁ ω₂ hω
  exact div_lt_div_of_pos_right hω hden_pos

/-- For each lobe index $m \ge 1$ and fixed $K$, the left delay boundary
$\tau_{\mathrm{left}}(m, K, \omega) = \frac{(4m - 3)\pi}{2\omega - K}$ is strictly decreasing in
$\omega$ on the region $2\omega > K$. -/
theorem asyncLobe_left_boundary_strictAnti_omega {m : ℕ} (hm : 1 ≤ m) (K : ℝ) :
    StrictAntiOn (fun ω : ℝ ↦ ((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K))
      {ω : ℝ | K < 2 * ω} := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnum_pos : 0 < (4 * (m : ℝ) - 3) * Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  intro ω₁ hω₁ ω₂ hω₂ hlt
  change K < 2 * ω₁ at hω₁
  change K < 2 * ω₂ at hω₂
  exact div_lt_div_of_pos_left hnum_pos (by linarith) (by linarith)

/-- Exact delay width of the $m$-th positive-$K$ incoherence lobe:
$\frac{(4m - 1)\pi}{2\omega + K} - \frac{(4m - 3)\pi}{2\omega - K} =
\frac{2\pi(2\omega - (4m - 2)K)}{4\omega^2 - K^2}$. -/
theorem asyncLobe_width_eq (m : ℕ) {K ω : ℝ} (hωK_sub : 2 * ω - K ≠ 0) (hωK_add : 2 * ω + K ≠ 0) :
    ((4 * (m : ℝ) - 1) * Real.pi) / (2 * ω + K) -
      ((4 * (m : ℝ) - 3) * Real.pi) / (2 * ω - K) =
    (2 * Real.pi * (2 * ω - (4 * (m : ℝ) - 2) * K)) / (4 * ω ^ 2 - K ^ 2) := by
  have hdiff_ne : 4 * ω ^ 2 - K ^ 2 ≠ 0 := by
    have hfac : 4 * ω ^ 2 - K ^ 2 = (2 * ω - K) * (2 * ω + K) := by ring
    rw [hfac]
    exact mul_ne_zero hωK_sub hωK_add
  rw [div_sub_div _ _ hωK_add hωK_sub, div_eq_div_iff (mul_ne_zero hωK_add hωK_sub) hdiff_ne]
  ring

/-- Verification of active-mode asynchronous stability at the Table I benchmark point
$(K, \omega, \tau) = (0.90, \pi / 2, 1.60)$ inside the $m = 1$ incoherence lobe. -/
theorem isAsyncActiveStable_benchmark_lobe :
    IsAsyncActiveStable (9 / 10) (Real.pi / 2) (8 / 5) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hω : 0 < Real.pi / 2 := by linarith
  refine isAsyncActiveStable_of_asyncLobe (m := 1) hω ?_
  rw [asyncLobe_iff]
  refine ⟨le_rfl, by norm_num, ?_, ?_, ?_⟩
  · norm_num
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    norm_num
    linarith
  · rw [lt_div_iff₀ (by linarith)]
    norm_num
    linarith

/-- The sum-coordinate scalar order parameter of the asynchronous trajectory
$\xi_i(t) = \omega t + 2\pi i / N$ vanishes for all $N \ge 2$ and $t \in \mathbb{R}$. -/
@[simp]
theorem sumOrderParam_asyncTrajSum {N : ℕ} (hN : 2 ≤ N) (ω t : ℝ) :
    sumOrderParam N (asyncTrajSum N ω t) = 0 := by
  rw [sumOrderParam_def]
  have heq : asyncTrajSum N ω t = fun j ↦ uniformLattice N j + ω * t := by
    ext j
    simp [add_comm]
  rw [heq, Dynamics.kuramotoOrderParam_add_const, kuramotoOrderParam_uniformLattice hN]

/-- The difference-coordinate scalar order parameter of the asynchronous trajectory
$\eta_i(t) = -\omega t + 2\pi i / N$ vanishes for all $N \ge 2$ and $t \in \mathbb{R}$. -/
@[simp]
theorem diffOrderParam_asyncTrajDiff {N : ℕ} (hN : 2 ≤ N) (ω t : ℝ) :
    diffOrderParam N (asyncTrajDiff N ω t) = 0 := by
  rw [diffOrderParam_def]
  have heq : asyncTrajDiff N ω t = fun j ↦ uniformLattice N j + (-ω * t) := by
    ext j
    simp [add_comm]
  rw [heq, Dynamics.kuramotoOrderParam_add_const, kuramotoOrderParam_uniformLattice hN]

/-- The uniform drifting configuration $\xi_i(t) = \omega t + 2\pi i / N$,
$\eta_i(t) = -\omega t + 2\pi i / N$ is an exact global solution of the transformed delayed
swarmalator system (Eqs. (5)–(6)) for every $N \ge 2$ and all parameters $(J, K, \omega, \tau)$,
with vanishing order parameters $r(t) = s(t) = 0$. -/
theorem isTransformedDelayedSwarmalatorSol_async {N : ℕ} (hN : 2 ≤ N) (J K ω τ : ℝ) :
    IsTransformedDelayedSwarmalatorSol N J K ω τ (asyncTrajSum N ω) (asyncTrajDiff N ω) := by
  rw [isTransformedDelayedSwarmalatorSol_iff]
  intro t i
  have hmean_ξ : sumMeanField N (asyncTrajSum N ω (t - τ)) = 0 := by
    rw [sumMeanField_def]
    have heq : asyncTrajSum N ω (t - τ) = fun j ↦ uniformLattice N j + ω * (t - τ) := by
      ext j
      simp [add_comm]
    rw [heq, Dynamics.kuramotoMeanField_add_const, kuramotoMeanField_uniformLattice hN, mul_zero]
  have hmean_η : diffMeanField N (asyncTrajDiff N ω (t - τ)) = 0 := by
    rw [diffMeanField_def]
    have heq : asyncTrajDiff N ω (t - τ) = fun j ↦ uniformLattice N j + (-ω * (t - τ)) := by
      ext j
      simp [add_comm]
    rw [heq, Dynamics.kuramotoMeanField_add_const, kuramotoMeanField_uniformLattice hN, mul_zero]
  have hrhs_ξ : sumCoordRHS N J K ω τ (asyncTrajSum N ω) (asyncTrajDiff N ω) t i = ω := by
    rw [sumCoordRHS_eq_sum]
    have him1 :=
      im_exp_neg_mul_kuramotoMeanField N (asyncTrajSum N ω (t - τ)) (asyncTrajSum N ω t i)
    rw [← sumMeanField_def, hmean_ξ, mul_zero, Complex.zero_im] at him1
    have him2 :=
      im_exp_neg_mul_kuramotoMeanField N (asyncTrajDiff N ω (t - τ)) (asyncTrajDiff N ω t i)
    rw [← diffMeanField_def, hmean_η, mul_zero, Complex.zero_im] at him2
    have h1 :
        (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (asyncTrajSum N ω (t - τ) j - asyncTrajSum N ω t i) =
          0 := him1.symm
    have h2 :
        (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (asyncTrajDiff N ω (t - τ) j - asyncTrajDiff N ω t i) =
          0 := him2.symm
    simp only [div_eq_mul_inv]
    rw [mul_assoc K, h1, mul_zero, mul_assoc J, h2, mul_zero, add_zero, add_zero]
  have hrhs_η : diffCoordRHS N J K ω τ (asyncTrajSum N ω) (asyncTrajDiff N ω) t i = -ω := by
    rw [diffCoordRHS_eq_sum]
    have him1 :=
      im_exp_neg_mul_kuramotoMeanField N (asyncTrajSum N ω (t - τ)) (asyncTrajSum N ω t i)
    rw [← sumMeanField_def, hmean_ξ, mul_zero, Complex.zero_im] at him1
    have him2 :=
      im_exp_neg_mul_kuramotoMeanField N (asyncTrajDiff N ω (t - τ)) (asyncTrajDiff N ω t i)
    rw [← diffMeanField_def, hmean_η, mul_zero, Complex.zero_im] at him2
    have h1 :
        (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (asyncTrajSum N ω (t - τ) j - asyncTrajSum N ω t i) =
          0 := him1.symm
    have h2 :
        (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (asyncTrajDiff N ω (t - τ) j - asyncTrajDiff N ω t i) =
          0 := him2.symm
    simp only [div_eq_mul_inv]
    rw [mul_assoc J, h1, mul_zero, mul_assoc K, h2, mul_zero, add_zero, add_zero]
  rw [hrhs_ξ, hrhs_η]
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    simpa [asyncTrajSum_apply] using hlin.add_const (uniformLattice N i)
  · have hlin : HasDerivAt (fun s : ℝ ↦ -ω * s) (-ω) t := by
      simpa using (hasDerivAt_id t).const_mul (-ω)
    simpa [asyncTrajDiff_apply] using hlin.add_const (uniformLattice N i)

end Papers.arxiv_2609_36293
