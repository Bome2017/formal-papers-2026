module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bevelacqua, "From a Windowed Square
   Wave to the Hyperbolic Tangent, Even Zeta Values, and Dirichlet L-Values", arXiv:2607.15304
   (v1), https://arxiv.org/abs/2607.15304. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Windowed Square Wave and Frequency-Domain Evaluation (`arXiv:2607.15304`, Section 2)

This module defines the $1$-periodic zero-mean square wave $s(t)$, the exponentially decaying
signum window $\mathrm{sgn}(a, t)$, their delayed product
$p(a, d, t) = s(t - d)\mathrm{sgn}(a, t)$, and the Fourier-series / Fourier-transform
objects used in the frequency-domain evaluation of $\int_{-\infty}^{\infty} p(a, d, t)\,dt$.

## Main declarations

- `Papers.arxiv_2607_15304.squareWave`: $1$-periodic square wave $s(t) \in \{+1, -1\}$.
- `Papers.arxiv_2607_15304.decayingSignum`: exponentially tapered signum function
  $\mathrm{sgn}(a, t)$.
- `Papers.arxiv_2607_15304.windowedSquareWave`: windowed delayed square wave
  $p(a, d, t) = s(t - d)\mathrm{sgn}(a, t)$.
- `Papers.arxiv_2607_15304.squareWaveFourierCoeff`: Fourier coefficients $s_n$ of $s(t)$.
- `Papers.arxiv_2607_15304.decayingSignumFourier`: Fourier transform $\mathrm{SGN}(a, f)$
  of $\mathrm{sgn}(a, \cdot)$.
- `Papers.arxiv_2607_15304.squareWavePartialSum`: symmetric Fourier partial sums $s_N(t)$.
- `Papers.arxiv_2607_15304.tendsto_squareWavePartialSum_of_not_half_int`: pointwise convergence of
  $s_N(t)$ to $s(t)$ away from half-integers.
- `Papers.arxiv_2607_15304.norm_squareWavePartialSum_le`: uniform bound $\|s_N(t)\| \le 8$.
- `Papers.arxiv_2607_15304.integral_decayingSignum_mul_exp`: Fourier transform formula
  $\int_{-\infty}^{\infty} \mathrm{sgn}(a, t) e^{-2\pi i f t}\,dt = \mathrm{SGN}(a, f)$.
- `Papers.arxiv_2607_15304.tendsto_freq_sum_integral_windowedSquareWave`: frequency-domain
  symmetric partial-sum limit for $\int_{-\infty}^{\infty} p(a, d, t)\,dt$.

## Source correspondence (`main.tex`, `arXiv:2607.15304v1`)

- `\label{eq:s}`: `squareWave`, `squareWave_add_one`, `squareWave_of_mem_Ico_half`,
  `squareWave_of_mem_Ico_one`.
- `\label{eq:sgn}`: `decayingSignum`, `decayingSignum_of_nonneg`, `decayingSignum_of_neg`.
- `\label{eq:sqcoef}`: `squareWaveFourierCoeff`, `squareWaveFourierCoeff_odd`,
  `squareWaveFourierCoeff_even`.
- `\label{eq:sqn_def}`, `\label{eq:sgn_f}`: `decayingSignumFourier`,
  `integral_decayingSignum_mul_exp`.
- `\label{eq:partial}`, `\label{eq:dombound}`: `squareWavePartialSum`,
  `tendsto_squareWavePartialSum_of_not_half_int`, `norm_squareWavePartialSum_le`.
- `\label{eq:Pf}`, `\label{eq:p_a0}`:
  `tendsto_freq_sum_integral_windowedSquareWave`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15304

open Complex Filter MeasureTheory Set
open scoped Topology

section Definitions

/-- The $1$-periodic zero-mean square wave $s : \mathbb{R} \to \mathbb{R}$ equal to $+1$ when
$\{t\} < 1/2$ and $-1$ when $1/2 \le \{t\} < 1$. -/
noncomputable def squareWave (t : ℝ) : ℝ :=
  if Int.fract t < 1 / 2 then 1 else -1

/-- Definitional formula for `squareWave`. -/
theorem squareWave_def (t : ℝ) :
    squareWave t = if Int.fract t < 1 / 2 then 1 else -1 := by
  simp [squareWave]

/-- Periodicity of the square wave: $s(t + 1) = s(t)$. -/
@[simp, grind =]
theorem squareWave_add_one (t : ℝ) : squareWave (t + 1) = squareWave t := by
  simp [squareWave_def, Int.fract_add_one]

/-- Integer-shift periodicity of the square wave: $s(t + m) = s(t)$ for $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem squareWave_add_intCast (t : ℝ) (m : ℤ) : squareWave (t + m) = squareWave t := by
  simp [squareWave_def, Int.fract_add_intCast]

/-- On $[0, 1/2)$, the square wave takes the value $+1$. -/
theorem squareWave_of_mem_Ico_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    squareWave t = 1 := by
  rw [squareWave_def, Int.fract_eq_self.mpr ⟨ht0, by linarith⟩]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht1)

/-- On $[1/2, 1)$, the square wave takes the value $-1$. -/
theorem squareWave_of_mem_Ico_one {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    squareWave t = -1 := by
  rw [squareWave_def, Int.fract_eq_self.mpr ⟨by linarith, ht1⟩]
  exact ite_eq_right_iff.mpr fun hlt ↦ False.elim ((not_lt.mpr ht0) hlt)

/-- The square wave has constant modulus $|s(t)| = 1$. -/
@[simp, grind =]
theorem abs_squareWave (t : ℝ) : |squareWave t| = 1 := by
  rw [squareWave_def]
  split_ifs <;> norm_num

/-- Square of the square wave is identically $1$. -/
@[simp, grind =]
theorem squareWave_sq (t : ℝ) : squareWave t ^ 2 = 1 := by
  rw [squareWave_def]
  split_ifs <;> norm_num

/-- Odd symmetry of the square wave away from half-integers: if $\{t\} \ne 0$ and
$\{t\} \ne 1/2$, then $s(-t) = -s(t)$. -/
theorem squareWave_neg_of_fract_ne {t : ℝ} (h0 : Int.fract t ≠ 0) (hh : Int.fract t ≠ 1 / 2) :
    squareWave (-t) = -squareWave t := by
  have hfract : Int.fract (-t) = 1 - Int.fract t := Int.fract_neg h0
  rw [squareWave_def, squareWave_def, hfract]
  split_ifs with h1 h2
  · exfalso; linarith
  · norm_num
  · norm_num
  · exfalso
    have : Int.fract t = 1 / 2 := by linarith
    exact hh this

/-- The exponentially tapered signum function $\mathrm{sgn}(a, t)$, equal to $e^{-at}$ for
$t \ge 0$ and $-e^{at}$ for $t < 0$. -/
noncomputable def decayingSignum (a t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-a * t) else -Real.exp (a * t)

/-- Definitional formula for `decayingSignum`. -/
theorem decayingSignum_def (a t : ℝ) :
    decayingSignum a t = if 0 ≤ t then Real.exp (-a * t) else -Real.exp (a * t) := by
  simp [decayingSignum]

/-- On $t \ge 0$, `decayingSignum a t = Real.exp (-a * t)`. -/
@[simp]
theorem decayingSignum_of_nonneg {a t : ℝ} (ht : 0 ≤ t) :
    decayingSignum a t = Real.exp (-a * t) := by
  rw [decayingSignum_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

/-- On $t < 0$, `decayingSignum a t = -Real.exp (a * t)`. -/
@[simp]
theorem decayingSignum_of_neg {a t : ℝ} (ht : t < 0) :
    decayingSignum a t = -Real.exp (a * t) := by
  rw [decayingSignum_def]
  exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr ht) hle)

/-- Envelope bound $|\mathrm{sgn}(a, t)| = e^{-a|t|}$. -/
@[simp, grind =]
theorem abs_decayingSignum (a t : ℝ) :
    |decayingSignum a t| = Real.exp (-a * |t|) := by
  rw [decayingSignum_def]
  split_ifs with ht
  · rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg ht]
  · push Not at ht
    rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_neg ht]
    ring_nf

/-- The delayed windowed square wave $p(a, d, t) = s(t - d)\mathrm{sgn}(a, t)$. -/
noncomputable def windowedSquareWave (a d t : ℝ) : ℝ :=
  squareWave (t - d) * decayingSignum a t

/-- Definitional formula for `windowedSquareWave`. -/
theorem windowedSquareWave_def (a d t : ℝ) :
    windowedSquareWave a d t = squareWave (t - d) * decayingSignum a t := by
  simp [windowedSquareWave]

/-- Envelope bound $|p(a, d, t)| = e^{-a|t|}$. -/
@[simp, grind =]
theorem abs_windowedSquareWave (a d t : ℝ) :
    |windowedSquareWave a d t| = Real.exp (-a * |t|) := by
  rw [windowedSquareWave_def, abs_mul, abs_squareWave, one_mul, abs_decayingSignum]

/-- The $n$-th complex Fourier coefficient $s_n$ of the square wave $s(t)$, equal to
$\frac{2}{i \pi n}$ for odd $n \in \mathbb{Z}$ and $0$ for even $n \in \mathbb{Z}$. -/
noncomputable def squareWaveFourierCoeff (n : ℤ) : ℂ :=
  if Odd n then 2 / (I * (Real.pi : ℂ) * (n : ℂ)) else 0

/-- Definitional formula for `squareWaveFourierCoeff`. -/
theorem squareWaveFourierCoeff_def (n : ℤ) :
    squareWaveFourierCoeff n = if Odd n then 2 / (I * (Real.pi : ℂ) * (n : ℂ)) else 0 := by
  simp [squareWaveFourierCoeff]

/-- For odd $n \in \mathbb{Z}$, $s_n = \frac{2}{i \pi n}$. -/
@[simp]
theorem squareWaveFourierCoeff_odd {n : ℤ} (hn : Odd n) :
    squareWaveFourierCoeff n = 2 / (I * (Real.pi : ℂ) * (n : ℂ)) := by
  rw [squareWaveFourierCoeff_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hn)

/-- For even $n \in \mathbb{Z}$, $s_n = 0$. -/
@[simp]
theorem squareWaveFourierCoeff_even {n : ℤ} (hn : Even n) :
    squareWaveFourierCoeff n = 0 := by
  rw [squareWaveFourierCoeff_def]
  exact ite_eq_right_iff.mpr fun hodd ↦ False.elim ((Int.not_odd_iff_even.mpr hn) hodd)

/-- Closed-form engineering-convention Fourier transform $\mathrm{SGN}(a, f) =
\frac{-4\pi i f}{a^2 + 4\pi^2 f^2}$ of $\mathrm{sgn}(a, \cdot)$. -/
noncomputable def decayingSignumFourier (a f : ℝ) : ℂ :=
  (-4 * (Real.pi : ℂ) * I * (f : ℂ)) /
    ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (f : ℂ) ^ 2)

/-- Definitional formula for `decayingSignumFourier`. -/
theorem decayingSignumFourier_def (a f : ℝ) :
    decayingSignumFourier a f =
      (-4 * (Real.pi : ℂ) * I * (f : ℂ)) /
        ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (f : ℂ) ^ 2) := by
  simp [decayingSignumFourier]

/-- Symmetric Fourier partial sum $s_N(t) = \sum_{|n| \le N} s_n e^{2\pi i n t}$ of the
square wave. -/
noncomputable def squareWavePartialSum (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    squareWaveFourierCoeff n * Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (t : ℂ))

/-- Definitional formula for `squareWavePartialSum`. -/
theorem squareWavePartialSum_def (N : ℕ) (t : ℝ) :
    squareWavePartialSum N t =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        squareWaveFourierCoeff n * Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (t : ℂ)) := by
  simp [squareWavePartialSum]

end Definitions

section SquareWaveFourierSeries

private lemma exp_two_pi_I_mul_half (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * ((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ n := by
  have h1 : 2 * (Real.pi : ℂ) * I * (n : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      (n : ℂ) * ((Real.pi : ℂ) * I) := by
    push_cast
    ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma squareWavePartialSum_eq_lerch (N : ℕ) (t : ℝ) :
    squareWavePartialSum N t =
      2 * (Bernoulli.lerchFourierSymmSum N (t + 1 / 2) - Bernoulli.lerchFourierSymmSum N t) := by
  rw [squareWavePartialSum_def, Bernoulli.lerchFourierSymmSum_def,
    Bernoulli.lerchFourierSymmSum_def]
  have h0 : squareWaveFourierCoeff 0 *
      Complex.exp (2 * (Real.pi : ℂ) * I * ((0 : ℤ) : ℂ) * (t : ℂ)) = 0 := by
    simp
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_erase_add _ _ hmem0, h0, add_zero]
  rw [← mul_sub, ← mul_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.ne_of_mem_erase hn)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_shift :
      Complex.exp (2 * (Real.pi : ℂ) * I * (((n : ℝ) * (t + 1 / 2) : ℝ) : ℂ)) =
      (-1 : ℂ) ^ n * Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (t : ℂ)) := by
    have harg : 2 * (Real.pi : ℂ) * I * (((n : ℝ) * (t + 1 / 2) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * I * (n : ℂ) * ((1 / 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * I * (n : ℂ) * (t : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, exp_two_pi_I_mul_half]
  have hexp_base :
      Complex.exp (2 * (Real.pi : ℂ) * I * (((n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (t : ℂ)) := by
    push_cast
    ring_nf
  rcases Int.even_or_odd n with hev | hodd
  · rw [squareWaveFourierCoeff_even hev, zero_mul, hexp_shift, hexp_base, hev.neg_one_zpow]
    ring
  · rw [squareWaveFourierCoeff_odd hodd, hexp_shift, hexp_base, hodd.neg_one_zpow]
    field_simp [hpi, hn0, Complex.I_ne_zero]
    ring

private lemma squareWave_eq_periodicBernoulli_of_not_half_int {t : ℝ}
    (h0 : Int.fract t ≠ 0) (hh : Int.fract t ≠ 1 / 2) :
    (squareWave t : ℂ) =
      2 * ((Real.periodicBernoulli 1 (t + 1 / 2) : ℂ) -
        (Real.periodicBernoulli 1 t : ℂ)) := by
  have h_eq_fract : squareWave t = squareWave (Int.fract t) := by
    rw [squareWave_def, squareWave_def, Int.fract_fract]
  have hper1 : Real.periodicBernoulli 1 t = bernoulliFun 1 (Int.fract t) :=
    Real.periodicBernoulli_of_fract_ne_zero 1 h0
  have hfract_half : Int.fract (t + 1 / 2) ≠ 0 := by
    intro hzero
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp hzero
    have ht_eq : t = (m : ℝ) - 1 / 2 := by linarith
    have hf : Int.fract t = 1 / 2 := by
      rw [ht_eq, show (m : ℝ) - 1 / 2 = (1 / 2 : ℝ) + ((m - 1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    exact hh hf
  have hper2 : Real.periodicBernoulli 1 (t + 1 / 2) = bernoulliFun 1 (Int.fract (t + 1 / 2)) :=
    Real.periodicBernoulli_of_fract_ne_zero 1 hfract_half
  rw [hper1, hper2, bernoulliFun_one, bernoulliFun_one]
  norm_cast
  rw [h_eq_fract, squareWave_def, Int.fract_fract]
  have hf0 : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) h0.symm
  have hf1 : Int.fract t < 1 := Int.fract_lt_one t
  split_ifs with hlt
  · have hfh : Int.fract (t + 1 / 2) = Int.fract t + 1 / 2 := by
      conv_lhs => rw [← Int.fract_add_floor t]
      rw [show Int.fract t + (⌊t⌋ : ℝ) + 1 / 2 = (Int.fract t + 1 / 2) + (⌊t⌋ : ℝ) by ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfh]
    ring
  · have hge : 1 / 2 < Int.fract t := lt_of_le_of_ne (not_lt.mp hlt) hh.symm
    have hfh : Int.fract (t + 1 / 2) = Int.fract t - 1 / 2 := by
      conv_lhs => rw [← Int.fract_add_floor t]
      rw [show Int.fract t + (⌊t⌋ : ℝ) + 1 / 2 = (Int.fract t - 1 / 2) + ((⌊t⌋ + 1 : ℤ) : ℝ) by
          push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfh]
    ring

/-- Pointwise convergence of the symmetric Fourier partial sums $s_N(t)$ to $s(t)$ at every
continuity point $t \notin \frac{1}{2}\mathbb{Z}$. -/
theorem tendsto_squareWavePartialSum_of_not_half_int {t : ℝ}
    (h0 : Int.fract t ≠ 0) (hh : Int.fract t ≠ 1 / 2) :
    Filter.Tendsto (fun N : ℕ ↦ squareWavePartialSum N t) Filter.atTop
      (nhds (squareWave t : ℂ)) := by
  simp_rw [squareWavePartialSum_eq_lerch]
  rw [squareWave_eq_periodicBernoulli_of_not_half_int h0 hh]
  exact ((Bernoulli.tendsto_lerchFourierSymmSum (t + 1 / 2)).sub
    (Bernoulli.tendsto_lerchFourierSymmSum t)).const_mul 2

private lemma two_div_pi_mul_le_sin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    2 / Real.pi * θ ≤ Real.sin θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_contra hlt
  push Not at hlt
  let g : ℝ → ℝ := fun x ↦ Real.sin x - 2 / Real.pi * x
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ Real.pi / 2)) hg_cont.continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hghalf : g (Real.pi / 2) = 0 := by
    dsimp [g]
    rw [Real.sin_pi_div_two]
    field_simp [hpi.ne']
    ring
  have hgc_neg : g c < 0 := lt_of_le_of_lt (hc_min ⟨h0, h1⟩) (by dsimp [g]; linarith)
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hc_mem.1 ?_
    intro h0c
    rw [← h0c, hg0] at hgc_neg
    exact lt_irrefl 0 hgc_neg
  have hc_lt : c < Real.pi / 2 := by
    refine lt_of_le_of_ne hc_mem.2 ?_
    intro hhc
    rw [hhc, hghalf] at hgc_neg
    exact lt_irrefl 0 hgc_neg
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.cos x - 2 / Real.pi) x := fun x ↦
    (Real.hasDerivAt_sin x).sub
      (((hasDerivAt_id' x).const_mul (2 / Real.pi)).congr_deriv (mul_one _))
  have hloc_min : IsLocalMin g c :=
    hc_min.isLocalMin (Icc_mem_nhds hc_pos hc_lt)
  have hderiv_c : Real.cos c - 2 / Real.pi = 0 :=
    hloc_min.hasDerivAt_eq_zero (hg_deriv c)
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope g
    (fun x ↦ Real.cos x - 2 / Real.pi) hc_pos
    hg_cont.continuousOn (fun x _ ↦ hg_deriv x)
  have hcos_lt : Real.cos ξ < Real.cos c := by
    have hneg_slope : (g c - g 0) / (c - 0) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  have hcos_gt : Real.cos c < Real.cos ξ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hξ_mem.1.le (by linarith [Real.pi_pos]) hξ_mem.2
  linarith

private lemma abs_sum_sin_le_inv_two_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (n : ℕ) :
    |∑ m ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (m : ℝ) * x)| ≤ 1 / (2 * x) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have htel : 2 * Real.sin (Real.pi * x) *
      (∑ m ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (m : ℝ) * x)) =
      Real.cos (Real.pi * x) - Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih,
        show (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.pi * x =
          (2 * (n : ℝ) + 1) * Real.pi * x + 2 * Real.pi * x by push_cast; ring,
        show (2 * (n : ℝ) + 1) * Real.pi * x + 2 * Real.pi * x =
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x + Real.pi * x by push_cast; ring,
        show (2 * (n : ℝ) + 1) * Real.pi * x =
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x - Real.pi * x by push_cast; ring,
        Real.cos_sub, Real.cos_add]
      ring
  have hbound1 : 2 * Real.sin (Real.pi * x) *
      |∑ m ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (m : ℝ) * x)| ≤ 2 := by
    rw [← abs_of_pos (mul_pos two_pos hsin_pos), ← abs_mul, htel]
    calc |Real.cos (Real.pi * x) - Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x)|
      _ ≤ |Real.cos (Real.pi * x)| + |Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hjordan : 2 * x ≤ Real.sin (Real.pi * x) := by
    have h := two_div_pi_mul_le_sin (mul_nonneg Real.pi_pos.le hx0.le)
      (by nlinarith [Real.pi_pos])
    calc 2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.sin (Real.pi * x) := h
  have hsin_le : |∑ m ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (m : ℝ) * x)| ≤
      1 / Real.sin (Real.pi * x) := by
    rw [le_div_iff₀ hsin_pos]
    linarith [mul_comm (Real.sin (Real.pi * x))
      |∑ m ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (m : ℝ) * x)|]
  exact hsin_le.trans (one_div_le_one_div_of_le (by positivity) hjordan)

private lemma tel_inv_pi_diff (K M : ℕ) (hKM : K < M) :
    ∑ m ∈ Finset.Ioc K (M - 1),
      (1 / (Real.pi * (m : ℝ)) - 1 / (Real.pi * ((m + 1 : ℕ) : ℝ))) =
    1 / (Real.pi * ((K + 1 : ℕ) : ℝ)) - 1 / (Real.pi * (M : ℝ)) := by
  induction M, hKM using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hset : Finset.Ioc K m = insert m (Finset.Ioc K (m - 1)) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : m ∉ Finset.Ioc K (m - 1) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hset, Finset.sum_insert hnot, ih]
    ring

private lemma abs_sum_sin_div_pi_mul_le_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (M : ℕ) :
    |∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))| ≤ 2 := by
  let K : ℕ := min M ⌊1 / (2 * x)⌋₊
  have hK_le_M : K ≤ M := min_le_left _ _
  have hK_le_floor : K ≤ ⌊1 / (2 * x)⌋₊ := min_le_right _ _
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 K ∪ Finset.Ioc K M := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K M) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1
    simp only [Finset.mem_Ioc] at hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : |∑ m ∈ Finset.Icc 1 K, Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))| ≤
      1 := by
    calc |∑ m ∈ Finset.Icc 1 K, Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))|
      _ ≤ ∑ m ∈ Finset.Icc 1 K, |Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 K, 2 * x := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [abs_div, abs_of_pos (mul_pos Real.pi_pos hm_pos),
            div_le_iff₀ (mul_pos Real.pi_pos hm_pos)]
          calc |Real.sin (2 * Real.pi * (m : ℝ) * x)|
            _ ≤ |2 * Real.pi * (m : ℝ) * x| := Real.abs_sin_le_abs
            _ = 2 * x * (Real.pi * (m : ℝ)) := by
                rw [abs_of_pos (by positivity)]
                ring
      _ = (K : ℝ) * (2 * x) := by
          simp [Nat.card_Icc]
      _ ≤ (⌊1 / (2 * x)⌋₊ : ℝ) * (2 * x) := by
          gcongr
      _ ≤ (1 / (2 * x)) * (2 * x) := by
          gcongr
          exact Nat.floor_le (by positivity)
      _ = 1 := div_mul_cancel₀ 1 (by positivity)
  have htail : |∑ m ∈ Finset.Ioc K M, Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))| ≤
      1 := by
    rcases Nat.eq_or_lt_of_le hK_le_M with hKM | hKM
    · rw [hKM, Finset.Ioc_self, Finset.sum_empty, abs_zero]
      norm_num
    · have hK_eq : K = ⌊1 / (2 * x)⌋₊ := by
        dsimp [K] at hKM ⊢
        omega
      let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (j : ℝ) * x)
      have hS_bound : ∀ n : ℕ, |S n| ≤ 1 / (2 * x) := abs_sum_sin_le_inv_two_mul hx0 hx1
      have hterm : ∀ m ∈ Finset.Ioc K M,
          Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ)) =
            (S m - S (m - 1)) / (Real.pi * (m : ℝ)) := fun m hm ↦ by
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
        dsimp [S]
        have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : m ∉ Finset.Icc 1 (m - 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.sum_insert hnot]
        ring
      have hsum_parts :
          ∑ m ∈ Finset.Ioc K M, (S m - S (m - 1)) / (Real.pi * (m : ℝ)) =
            S M / (Real.pi * (M : ℝ)) - S K / (Real.pi * ((K + 1 : ℕ) : ℝ)) +
              ∑ m ∈ Finset.Ioc K (M - 1),
                S m * (1 / (Real.pi * (m : ℝ)) - 1 / (Real.pi * ((m + 1 : ℕ) : ℝ))) := by
        have h1 : ∑ m ∈ Finset.Ioc K M, S m / (Real.pi * (m : ℝ)) =
            S M / (Real.pi * (M : ℝ)) +
              ∑ m ∈ Finset.Ioc K (M - 1), S m / (Real.pi * (m : ℝ)) := by
          have hset : Finset.Ioc K M = insert M (Finset.Ioc K (M - 1)) := by
            ext j
            simp only [Finset.mem_Ioc, Finset.mem_insert]
            omega
          have hnot : M ∉ Finset.Ioc K (M - 1) := by
            simp only [Finset.mem_Ioc]
            omega
          rw [hset, Finset.sum_insert hnot]
        have h2 : ∑ m ∈ Finset.Ioc K M, S (m - 1) / (Real.pi * (m : ℝ)) =
            S K / (Real.pi * ((K + 1 : ℕ) : ℝ)) +
              ∑ m ∈ Finset.Ioc K (M - 1), S m / (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
          have hset : Finset.Ioc K M = insert (K + 1) (Finset.Ioc (K + 1) M) := by
            ext j
            simp only [Finset.mem_Ioc, Finset.mem_insert]
            omega
          have hnot : K + 1 ∉ Finset.Ioc (K + 1) M := by
            simp only [Finset.mem_Ioc]
            omega
          rw [hset, Finset.sum_insert hnot, Nat.add_sub_cancel]
          congr 1
          refine Finset.sum_nbij' (fun m ↦ m - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Ioc] at hm ⊢; omega
          · intro m hm; simp only [Finset.mem_Ioc] at hm ⊢; omega
          · intro m hm; simp only [Finset.mem_Ioc] at hm; omega
          · intro m _; omega
          · intro m hm; simp only [Finset.mem_Ioc] at hm
            rw [show m - 1 + 1 = m by omega]
        simp_rw [sub_div]
        rw [Finset.sum_sub_distrib, h1, h2]
        simp_rw [mul_sub, mul_one_div]
        rw [Finset.sum_sub_distrib]
        ring
      rw [Finset.sum_congr rfl hterm, hsum_parts]
      have hM_pos : (0 : ℝ) < Real.pi * (M : ℝ) := mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
      have hK1_pos : (0 : ℝ) < Real.pi * ((K + 1 : ℕ) : ℝ) :=
        mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
      have hsum_nonneg : ∀ m ∈ Finset.Ioc K (M - 1),
          0 ≤ 1 / (Real.pi * (m : ℝ)) - 1 / (Real.pi * ((m + 1 : ℕ) : ℝ)) := fun m hm ↦ by
        have hm0 : (0 : ℝ) < Real.pi * (m : ℝ) :=
          mul_pos Real.pi_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hm).1; omega))
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hm0 (by push_cast; nlinarith [Real.pi_pos])
      have hmain_bound :
          |S M / (Real.pi * (M : ℝ)) - S K / (Real.pi * ((K + 1 : ℕ) : ℝ)) +
            ∑ m ∈ Finset.Ioc K (M - 1),
              S m * (1 / (Real.pi * (m : ℝ)) - 1 / (Real.pi * ((m + 1 : ℕ) : ℝ)))| ≤
          1 / (Real.pi * x * ((K + 1 : ℕ) : ℝ)) := by
        calc |S M / (Real.pi * (M : ℝ)) - S K / (Real.pi * ((K + 1 : ℕ) : ℝ)) +
              ∑ m ∈ Finset.Ioc K (M - 1),
                S m * (1 / (Real.pi * (m : ℝ)) - 1 / (Real.pi * ((m + 1 : ℕ) : ℝ)))|
          _ ≤ (|S M / (Real.pi * (M : ℝ))| + |S K / (Real.pi * ((K + 1 : ℕ) : ℝ))|) +
              ∑ m ∈ Finset.Ioc K (M - 1),
                |S m * (1 / (Real.pi * (m : ℝ)) - 1 / (Real.pi * ((m + 1 : ℕ) : ℝ)))| :=
              (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ((1 / (2 * x)) / (Real.pi * (M : ℝ)) +
                (1 / (2 * x)) / (Real.pi * ((K + 1 : ℕ) : ℝ))) +
              ∑ m ∈ Finset.Ioc K (M - 1),
                (1 / (2 * x)) * (1 / (Real.pi * (m : ℝ)) - 1 / (Real.pi * ((m + 1 : ℕ) : ℝ))) := by
              refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun m hm ↦ ?_)
              · rw [abs_div, abs_of_pos hM_pos]
                exact div_le_div_of_nonneg_right (hS_bound M) hM_pos.le
              · rw [abs_div, abs_of_pos hK1_pos]
                exact div_le_div_of_nonneg_right (hS_bound K) hK1_pos.le
              · rw [abs_mul, abs_of_nonneg (hsum_nonneg m hm)]
                exact mul_le_mul_of_nonneg_right (hS_bound m) (hsum_nonneg m hm)
          _ = (1 / (2 * x)) * (2 / (Real.pi * ((K + 1 : ℕ) : ℝ))) := by
              rw [← Finset.mul_sum, tel_inv_pi_diff K M hKM]
              ring
          _ = 1 / (Real.pi * x * ((K + 1 : ℕ) : ℝ)) := by ring
      have hfloor_gt : 1 / (2 * x) < ((K + 1 : ℕ) : ℝ) := by
        rw [hK_eq]
        push_cast
        exact Nat.lt_floor_add_one (1 / (2 * x))
      have hfinal : 1 / (Real.pi * x * ((K + 1 : ℕ) : ℝ)) ≤ 1 := by
        have hdenom : 1 ≤ Real.pi * x * ((K + 1 : ℕ) : ℝ) := by
          have h1 : Real.pi / 2 ≤ Real.pi * x * ((K + 1 : ℕ) : ℝ) := by
            have := mul_lt_mul_of_pos_left hfloor_gt (mul_pos Real.pi_pos hx0)
            calc Real.pi / 2 = Real.pi * x * (1 / (2 * x)) := by field_simp [hx0.ne']
              _ ≤ Real.pi * x * ((K + 1 : ℕ) : ℝ) := this.le
          have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
          exact hpi2.trans h1
        exact div_le_one_of_le₀ hdenom (by positivity)
      exact hmain_bound.trans hfinal
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_sum_sin_div_pi_mul_le (M : ℕ) (x : ℝ) :
    |∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ))| ≤ 2 := by
  have hper : ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * x) / (Real.pi * (m : ℝ)) =
      ∑ m ∈ Finset.Icc 1 M,
        Real.sin (2 * Real.pi * (m : ℝ) * Int.fract x) / (Real.pi * (m : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← Int.fract_add_floor x]
    rw [show 2 * Real.pi * (m : ℝ) * (Int.fract x + (⌊x⌋ : ℝ)) =
      2 * Real.pi * (m : ℝ) * Int.fract x + ((m : ℤ) * ⌊x⌋ : ℤ) * (2 * Real.pi) by
        push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hper]
  set y : ℝ := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  rcases eq_or_lt_of_le hy0 with hyz | hypos
  · simp [← hyz]
  · rcases le_or_gt y (1 / 2) with hle | hgt
    · exact abs_sum_sin_div_pi_mul_le_of_Ioc hypos hle M
    · have hsymm :
          ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * y) / (Real.pi * (m : ℝ)) =
          -(∑ m ∈ Finset.Icc 1 M,
            Real.sin (2 * Real.pi * (m : ℝ) * (1 - y)) / (Real.pi * (m : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show 2 * Real.pi * (m : ℝ) * (1 - y) =
          ((m : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * (m : ℝ) * y by push_cast; ring,
          Real.sin_int_mul_two_pi_sub]
        ring
      rw [hsymm, abs_neg]
      exact abs_sum_sin_div_pi_mul_le_of_Ioc (by linarith) (by linarith) M

private lemma norm_lerchFourierSymmSum_le (M : ℕ) (x : ℝ) :
    ‖Bernoulli.lerchFourierSymmSum M x‖ ≤ 2 := by
  rw [Bernoulli.lerchFourierSymmSum_eq_sin_sum, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  exact abs_sum_sin_div_pi_mul_le M x

/-- Uniform boundedness of the symmetric Fourier partial sums of the square wave:
$\|s_N(t)\| \le 8$ for all $N \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem norm_squareWavePartialSum_le (N : ℕ) (t : ℝ) :
    ‖squareWavePartialSum N t‖ ≤ 8 := by
  rw [squareWavePartialSum_eq_lerch, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖Bernoulli.lerchFourierSymmSum N (t + 1 / 2) - Bernoulli.lerchFourierSymmSum N t‖
    _ ≤ 2 * (‖Bernoulli.lerchFourierSymmSum N (t + 1 / 2)‖ +
          ‖Bernoulli.lerchFourierSymmSum N t‖) := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ 2 * (2 + 2) := by
        gcongr
        · exact norm_lerchFourierSymmSum_le N (t + 1 / 2)
        · exact norm_lerchFourierSymmSum_le N t
    _ = 8 := by norm_num

end SquareWaveFourierSeries

section FrequencyDomain

private lemma integrableOn_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi (0 : ℝ)) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (1 / c) 0
    (fun b ↦ Continuous.integrableOn_Ioc (by fun_prop)) tendsto_id ?_
  have hval : ∀ b : ℝ, ∫ t in (0 : ℝ)..b, ‖Real.exp (-c * t)‖ =
      (1 - Real.exp (-c * b)) / c := fun b ↦ by
    have hnorm : ∀ t : ℝ, ‖Real.exp (-c * t)‖ = Real.exp (-c * t) := fun t ↦
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [hnorm]
    have hd : ∀ t ∈ uIcc (0 : ℝ) b,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-c * x) / c) (Real.exp (-c * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) t := by
        simpa using (hasDerivAt_id' t).const_mul (-c)
      exact (((Real.hasDerivAt_exp (-c * t)).comp t h1).neg.div_const c).congr_deriv
        (by field_simp [hc.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  simp_rw [hval]
  have hexp0 : Tendsto (fun b : ℝ ↦ Real.exp (-c * b)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)
  have hsub0 : Tendsto (fun b : ℝ ↦ (1 - Real.exp (-c * b)) / c) atTop (nhds ((1 - 0) / c)) :=
    (tendsto_const_nhds.sub hexp0).div_const c
  simpa using hsub0

private lemma integral_Ioi_exp_neg_mul_complex {c : ℂ} (hc : 0 < c.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-c * (t : ℂ))) = 1 / c := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_re] at hc
    exact lt_irrefl 0 hc
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Complex.exp (-c * (x : ℂ)) / c)
        (Complex.exp (-c * (t : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -c * (x : ℂ)) (-c) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c)
    have h2 := (Complex.hasDerivAt_exp _).comp t h1
    exact (h2.neg.div_const c).congr_deriv (by field_simp [hc0])
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ))) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' (f := fun t : ℝ ↦ Complex.exp (-c * (t : ℂ)))
      (g := fun t : ℝ ↦ Real.exp (-c.re * t))
      (integrableOn_exp_neg_mul_Ioi_zero hc)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    have hre : (-c * (t : ℂ)).re = -c.re * t := by simp [mul_re]
    rw [hre]
  have htend : Tendsto (fun x : ℝ ↦ -Complex.exp (-c * (x : ℂ)) / c) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ x : ℝ, ‖-Complex.exp (-c * (x : ℂ)) / c‖ = Real.exp (-c.re * x) / ‖c‖ :=
      fun x ↦ by
        rw [norm_div, norm_neg, Complex.norm_exp]
        have hre : (-c * (x : ℂ)).re = -c.re * x := by simp [mul_re]
        rw [hre]
    simp_rw [hnorm]
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-c.re * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
        tendsto_id)
    simpa using hexp0.div_const ‖c‖
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  ring

private lemma integral_Iic_exp_mul_complex {c : ℂ} (hc : 0 < c.re) :
    (∫ t in Iic (0 : ℝ), Complex.exp (c * (t : ℂ))) = 1 / c := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_re] at hc
    exact lt_irrefl 0 hc
  have hderiv : ∀ t ∈ Iic (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 := (Complex.hasDerivAt_exp _).comp t h1
    exact (h2.div_const c).congr_deriv (by field_simp [hc0])
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (Iic (0 : ℝ)) := by
    have hIoi : IntegrableOn (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ))) (Ioi (0 : ℝ)) := by
      refine Integrable.mono' (f := fun t : ℝ ↦ Complex.exp (-c * (t : ℂ)))
        (g := fun t : ℝ ↦ Real.exp (-c.re * t))
        (integrableOn_exp_neg_mul_Ioi_zero hc)
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      rw [Complex.norm_exp]
      have hre : (-c * (t : ℂ)).re = -c.re * t := by simp [mul_re]
      rw [hre]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (Homeomorph.neg ℝ).measurableEmbedding (s := Iic (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
      ext x; simp
    rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi] at hcomp
    refine hcomp.mp ?_
    refine hIoi.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [Function.comp_apply]
    congr 1
    push_cast
    ring
  have htend : Tendsto (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c) atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ)) / c‖ = Real.exp (c.re * x) / ‖c‖ :=
      fun x ↦ by
        rw [norm_div, Complex.norm_exp]
        have hre : (c * (x : ℂ)).re = c.re * x := by simp [mul_re]
        rw [hre]
    simp_rw [hnorm]
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (c.re * x)) atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hc tendsto_id)
    simpa using hexp0.div_const ‖c‖
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- Engineering-convention Fourier transform of the decaying signum window for $a > 0$:
$\int_{-\infty}^{\infty} \mathrm{sgn}(a, t) e^{-2\pi i f t}\,dt = \mathrm{SGN}(a, f)$. -/
theorem integral_decayingSignum_mul_exp {a : ℝ} (ha : 0 < a) (f : ℝ) :
    (∫ t : ℝ, (decayingSignum a t : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * I * (f : ℂ) * (t : ℂ))) =
      decayingSignumFourier a f := by
  let c₁ : ℂ := (a : ℂ) - 2 * (Real.pi : ℂ) * I * (f : ℂ)
  let c₂ : ℂ := (a : ℂ) + 2 * (Real.pi : ℂ) * I * (f : ℂ)
  have hc₁ : 0 < c₁.re := by simp [c₁, ha]
  have hc₂ : 0 < c₂.re := by simp [c₂, ha]
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at hc₁; exact lt_irrefl 0 hc₁
  have hc₂_ne : c₂ ≠ 0 := fun h ↦ by rw [h, zero_re] at hc₂; exact lt_irrefl 0 hc₂
  have hleft_eq :
      EqOn (fun t : ℝ ↦ (decayingSignum a t : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * (f : ℂ) * (t : ℂ)))
        (fun t : ℝ ↦ -Complex.exp (c₁ * (t : ℂ))) (Iio (0 : ℝ)) := by
    intro t ht
    dsimp only
    rw [decayingSignum_of_neg ht, ofReal_neg, ofReal_exp, neg_mul, ← Complex.exp_add]
    congr 2
    dsimp [c₁]
    push_cast
    ring
  have hright_eq :
      EqOn (fun t : ℝ ↦ (decayingSignum a t : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * (f : ℂ) * (t : ℂ)))
        (fun t : ℝ ↦ Complex.exp (-c₂ * (t : ℂ))) (Ioi (0 : ℝ)) := by
    intro t ht
    dsimp only
    rw [decayingSignum_of_nonneg (le_of_lt ht), ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [c₂]
    push_cast
    ring
  have hint_left_Iic :
      IntegrableOn (fun t : ℝ ↦ -Complex.exp (c₁ * (t : ℂ))) (Iic (0 : ℝ)) := by
    refine Integrable.neg ?_
    have hIoi : IntegrableOn (fun t : ℝ ↦ Complex.exp (-c₁ * (t : ℂ))) (Ioi (0 : ℝ)) := by
      refine Integrable.mono' (f := fun t : ℝ ↦ Complex.exp (-c₁ * (t : ℂ)))
        (g := fun t : ℝ ↦ Real.exp (-c₁.re * t))
        (integrableOn_exp_neg_mul_Ioi_zero hc₁)
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      rw [Complex.norm_exp]
      have hre : (-c₁ * (t : ℂ)).re = -c₁.re * t := by simp [mul_re]
      rw [hre]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun t : ℝ ↦ Complex.exp (c₁ * (t : ℂ)))
      (Homeomorph.neg ℝ).measurableEmbedding (s := Iic (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext x; simp
    rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi] at hcomp
    refine hcomp.mp ?_
    refine hIoi.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [Function.comp_apply]
    congr 1
    push_cast
    ring
  have hint_left :
      IntegrableOn (fun t : ℝ ↦ (decayingSignum a t : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * (f : ℂ) * (t : ℂ))) (Iic (0 : ℝ)) := by
    rw [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
    exact (hint_left_Iic.mono_set Iio_subset_Iic_self).congr_fun hleft_eq.symm measurableSet_Iio
  have hint_right_Ioi :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-c₂ * (t : ℂ))) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' (f := fun t : ℝ ↦ Complex.exp (-c₂ * (t : ℂ)))
      (g := fun t : ℝ ↦ Real.exp (-c₂.re * t))
      (integrableOn_exp_neg_mul_Ioi_zero hc₂)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    have hre : (-c₂ * (t : ℂ)).re = -c₂.re * t := by simp [mul_re]
    rw [hre]
  have hint_right :
      IntegrableOn (fun t : ℝ ↦ (decayingSignum a t : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * (f : ℂ) * (t : ℂ))) (Ioi (0 : ℝ)) :=
    hint_right_Ioi.congr_fun hright_eq.symm measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi hint_left hint_right,
    ← setIntegral_congr_set Iio_ae_eq_Iic,
    setIntegral_congr_fun measurableSet_Iio hleft_eq,
    setIntegral_congr_set Iio_ae_eq_Iic,
    integral_neg, integral_Iic_exp_mul_complex hc₁,
    setIntegral_congr_fun measurableSet_Ioi hright_eq, integral_Ioi_exp_neg_mul_complex hc₂,
    decayingSignumFourier_def, ← neg_div, div_add_div _ _ hc₁_ne hc₂_ne]
  have hprod : c₁ * c₂ = (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (f : ℂ) ^ 2 := by
    calc c₁ * c₂ = (a : ℂ) ^ 2 - 4 * (Real.pi : ℂ) ^ 2 * (I ^ 2) * (f : ℂ) ^ 2 := by
          dsimp [c₁, c₂]; ring
      _ = (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (f : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hprod]
  congr 1
  dsimp [c₁, c₂]
  ring

private lemma measurable_squareWave : Measurable squareWave := by
  have heq : squareWave = fun t : ℝ ↦ if t - (⌊t⌋ : ℝ) < 1 / 2 then 1 else -1 := by
    ext t
    rw [squareWave_def, Int.fract]
  rw [heq]
  have hfloor_int : Measurable (fun t : ℝ ↦ ⌊t⌋) :=
    Monotone.measurable fun _ _ h ↦ Int.floor_mono h
  have hfloor : Measurable (fun t : ℝ ↦ (⌊t⌋ : ℝ)) :=
    (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp hfloor_int
  exact Measurable.ite (measurableSet_lt (measurable_id.sub hfloor) measurable_const)
    measurable_const measurable_const

private lemma measurable_decayingSignum (a : ℝ) : Measurable (decayingSignum a) := by
  have heq : decayingSignum a =
      fun t : ℝ ↦ if 0 ≤ t then Real.exp (-a * t) else -Real.exp (a * t) := by
    ext t
    exact decayingSignum_def a t
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) (by fun_prop)

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun t : ℝ ↦ Real.exp (-a * |t|))
      (Homeomorph.neg ℝ).measurableEmbedding (s := Iic (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext x; simp
    rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi] at hcomp
    refine hcomp.mp ?_
    refine (integrableOn_exp_neg_mul_Ioi_zero ha).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp [Function.comp_apply]
    rw [abs_neg, abs_of_pos ht]
  · refine (integrableOn_exp_neg_mul_Ioi_zero ha).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos ht]

/-- Integrability of the windowed square wave $p(a, d, \cdot)$ on $\mathbb{R}$ for $a > 0$. -/
theorem integrable_windowedSquareWave {a : ℝ} (ha : 0 < a) (d : ℝ) :
    Integrable (windowedSquareWave a d) := by
  refine Integrable.mono' (f := windowedSquareWave a d) (integrable_exp_neg_mul_abs ha)
    ((measurable_squareWave.comp (measurable_id.sub_const d)).mul
      (measurable_decayingSignum a)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_windowedSquareWave]

private lemma integrable_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Frequency-domain symmetric-sum limit for the total integral of $p(a, d, t)$ when $a > 0$:
$\lim_{N \to \infty} \sum_{\substack{|n| \le N \\ n \text{ odd}}}
\frac{8 e^{-2\pi i n d}}{a^2 + 4\pi^2 n^2} = \int_{-\infty}^{\infty} p(a, d, t)\,dt$. -/
theorem tendsto_freq_sum_integral_windowedSquareWave {a : ℝ} (ha : 0 < a) (d : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if Odd n then
          (8 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (d : ℂ)) /
            ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2)
        else 0)
      Filter.atTop
      (nhds (∫ t : ℝ, (windowedSquareWave a d t : ℂ))) := by
  let F : ℕ → ℝ → ℂ := fun N t ↦ squareWavePartialSum N (t - d) * (decayingSignum a t : ℂ)
  let f : ℝ → ℂ := fun t ↦ (windowedSquareWave a d t : ℂ)
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) volume := fun N ↦ by
    dsimp [F, squareWavePartialSum]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_decayingSignum a)).aestronglyMeasurable
  have hbound_int : Integrable (fun t : ℝ ↦ 8 * Real.exp (-a * |t|)) :=
    (integrable_exp_neg_mul_abs ha).const_mul 8
  have hbound : ∀ N : ℕ, ∀ᵐ t : ℝ, ‖F N t‖ ≤ 8 * Real.exp (-a * |t|) := fun N ↦ by
    filter_upwards with t
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_decayingSignum]
    exact mul_le_mul_of_nonneg_right (norm_squareWavePartialSum_le N (t - d))
      (Real.exp_pos _).le
  have hae : ∀ᵐ t : ℝ, Tendsto (fun N : ℕ ↦ F N t) atTop (nhds (f t)) := by
    let S₁ : Set ℝ := {t : ℝ | Int.fract (t - d) = 0}
    let S₂ : Set ℝ := {t : ℝ | Int.fract (t - d) = 1 / 2}
    have hcount : (S₁ ∪ S₂).Countable := by
      have h1 : S₁ = Set.range (fun m : ℤ ↦ d + (m : ℝ)) := by
        ext t
        simp only [S₁, mem_ofPred_eq, Int.fract_eq_zero_iff, mem_range]
        constructor
        · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩
        · rintro ⟨m, rfl⟩; exact ⟨m, by ring⟩
      have h2 : S₂ = Set.range (fun m : ℤ ↦ d + 1 / 2 + (m : ℝ)) := by
        ext t
        simp only [S₂, mem_ofPred_eq, mem_range]
        constructor
        · intro hf
          refine ⟨⌊t - d⌋, ?_⟩
          have h := Int.fract_add_floor (t - d)
          linarith
        · rintro ⟨m, rfl⟩
          rw [show d + 1 / 2 + (m : ℝ) - d = (1 / 2 : ℝ) + (m : ℝ) by ring,
            Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
      rw [h1, h2]
      exact (Set.countable_range _).union (Set.countable_range _)
    filter_upwards [Set.Countable.ae_notMem hcount volume] with t ht
    have ht1 : Int.fract (t - d) ≠ 0 := fun h ↦ ht (Or.inl h)
    have ht2 : Int.fract (t - d) ≠ 1 / 2 := fun h ↦ ht (Or.inr h)
    dsimp [F, f, windowedSquareWave]
    rw [Complex.ofReal_mul]
    exact (tendsto_squareWavePartialSum_of_not_half_int ht1 ht2).mul_const _
  have hdct := tendsto_integral_of_dominated_convergence
    (fun t : ℝ ↦ 8 * Real.exp (-a * |t|)) hF_meas hbound_int hbound hae
  refine hdct.congr fun N ↦ ?_
  dsimp [F, squareWavePartialSum]
  have hterm_int : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Integrable (fun t : ℝ ↦
        (squareWaveFourierCoeff n *
          Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * ((t - d : ℝ) : ℂ))) *
        (decayingSignum a t : ℂ)) := fun n _ ↦ by
    refine Integrable.mono'
      (f := fun t : ℝ ↦
        (squareWaveFourierCoeff n *
          Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * ((t - d : ℝ) : ℂ))) *
        (decayingSignum a t : ℂ))
      (g := fun t : ℝ ↦ ‖squareWaveFourierCoeff n‖ * Real.exp (-a * |t|))
      ((integrable_exp_neg_mul_abs ha).const_mul _)
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_decayingSignum a)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_decayingSignum]
    have hexp1 : ‖Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * ((t - d : ℝ) : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * I * (n : ℂ) * ((t - d : ℝ) : ℂ) =
          ((2 * Real.pi * (n : ℝ) * (t - d) : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum_complex _ _ hterm_int]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hrewrite :
      (fun t : ℝ ↦
        (squareWaveFourierCoeff n *
          Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * ((t - d : ℝ) : ℂ))) *
        (decayingSignum a t : ℂ)) =
      (fun t : ℝ ↦
        (squareWaveFourierCoeff n *
          Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (d : ℂ))) *
        ((decayingSignum a t : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * ((-n : ℝ) : ℂ) * (t : ℂ)))) := by
    ext t
    have hexp_split :
        Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * ((t - d : ℝ) : ℂ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (d : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * ((-n : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_split]
    ring
  rw [hrewrite, integral_const_mul, integral_decayingSignum_mul_exp ha (-n : ℝ)]
  rcases Int.even_or_odd n with hev | hodd
  · rw [squareWaveFourierCoeff_even hev]
    have hnot : ¬Odd n := Int.not_odd_iff_even.mpr hev
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
    simp
  · rw [squareWaveFourierCoeff_odd hodd, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd)),
      decayingSignumFourier_def]
    have hn_ne0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn_ne0
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hden_eq : (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * ((-n : ℝ) : ℂ) ^ 2 =
        (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 := by
      push_cast
      ring
    rw [hden_eq]
    have hden_ne : (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 ≠ 0 := by
      have hre : 0 < ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2).re := by
        have : ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2).re =
            a ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by
          norm_cast
        rw [this]
        positivity
      intro h0
      rw [h0, zero_re] at hre
      exact lt_irrefl 0 hre
    push_cast
    field_simp [hpi_ne, hn_ne, Complex.I_ne_zero, hden_ne]
    ring

end FrequencyDomain

end Papers.arxiv_2607_15304
