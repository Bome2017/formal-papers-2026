/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Fourier.ExponentialKernel
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetric Quadratic Form and Vanishing Lemma on the Harmonic Bergman Space

Formalizes the finite and infinite symmetrized quadratic forms used in the proof of symbol
uniqueness for commuting analytic and co-analytic Toeplitz operators on $L_h^2(\mathbb{D})$:

1. **Weight sequences**: defines `quadWeightV` ($v_k$) and `quadWeightQ` ($q_k$), proves
   positivity, monotonicity, and `q_{min n k} / q_{max n k} = exp (-|log q_k - log q_n|)`.
2. **Finite quadratic form and Gram decomposition**: defines `quadFormSum` ($S_N$) and splits it
   as `quadFormTermOne + quadFormTermTwo` ($\mathrm{I}_1 + \mathrm{I}_2$). Using
   `Fourier.im_sum_mul_exp_neg_mul_abs_eq_zero` and `Fourier.re_sum_mul_exp_neg_mul_abs_nonneg`,
   shows `(quadFormTermTwo s c N).im = 0`, `0 ≤ (quadFormTermTwo s c N).re`, and
   `0 ≤ quadFormTermOne s c N ≤ (quadFormSum s c N).re`.
3. **Analytic vanishing theorem**: defines `quadFormSeries` ($F$) and `quadFormPartial` ($F_N$),
   deriving `S_N → 0`, `I_1 → 0`, uniform convergence $F_N \to F$ on $[0, 1]$, vanishing of $F$
   on $(0, 1)$ and $\mathbb{D}$, and `c (k + 1) = 0` for all `k`.

## Main declarations

* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightV`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightV_pos`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightQ`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightQ_pos`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightQ_mono`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightQ_min_div_max_eq_exp_neg_abs`.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSum`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermOne`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermTwo`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSum_eq_add`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermTwo_eq_integral`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermTwo_im_eq_zero`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermTwo_re_nonneg`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermOne_le_re_quadFormSum`.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSeries`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormPartial`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.tendsto_quadFormSum_zero`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.tendsto_quadFormTermOne_zero`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.tendstoUniformlyOn_quadFormPartial`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.integral_quadFormSeries_eq_zero`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSeries_eq_zero_of_mem_Ioo`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSeries_eq_zero_of_mem_ball`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.eq_zero_of_symm_quadratic_tsum_eq_zero`.

## Source correspondence

* `arXiv:2609.14635`
  `Commuting-analytic-and-coanalytic-Toeplitz-operators-on-the-harmonic-Bergman-space-v11.tex`
  (Section 3, lines 430–571): `\label{eq:qv}`, `\label{eq:integralrepresentation}`,
  `\label{eq:finitegram}`, and the vanishing argument for $F$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_14635.HarmonicBergmanToeplitz

/-! ### Weight Sequences `v` and `q` -/

section Weights

/-- Weight sequence $v_k = ((k + 1)(k + s + 1))^{-1}$ for a fixed integer parameter `s`. -/
def quadWeightV (s k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ))⁻¹

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightV`. -/
theorem quadWeightV_def (s k : ℕ) :
    quadWeightV s k = (((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ))⁻¹ :=
  rfl

/-- Every value of `quadWeightV s k` is strictly positive. -/
theorem quadWeightV_pos (s k : ℕ) : 0 < quadWeightV s k := by
  rw [quadWeightV_def]
  positivity

/-- Weight sequence $q_k = k(k + s)(k + 1)(k + s + 1)$ for a fixed integer parameter `s`. -/
def quadWeightQ (s k : ℕ) : ℝ :=
  (k : ℝ) * ((k + s : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadWeightQ`. -/
theorem quadWeightQ_def (s k : ℕ) :
    quadWeightQ s k =
      (k : ℝ) * ((k + s : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) :=
  rfl

@[simp]
theorem quadWeightQ_zero (s : ℕ) : quadWeightQ s 0 = 0 := by
  simp [quadWeightQ_def]

/-- For `1 ≤ k`, `quadWeightQ s k` is strictly positive. -/
theorem quadWeightQ_pos (s k : ℕ) (hk : 1 ≤ k) : 0 < quadWeightQ s k := by
  rw [quadWeightQ_def]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hk
  positivity

/-- `quadWeightQ s` is monotone on `ℕ`. -/
theorem quadWeightQ_mono (s : ℕ) : Monotone (quadWeightQ s) := by
  intro a b hab
  simp only [quadWeightQ_def]
  have h1 : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have h2 : ((a + s : ℕ) : ℝ) ≤ ((b + s : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right hab s)
  have h3 : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right hab 1)
  have h4 : ((a + s + 1 : ℕ) : ℝ) ≤ ((b + s + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right (Nat.add_le_add_right hab s) 1)
  gcongr

/-- Exponential-kernel identity for `q_{min n k} / q_{max n k}` when `1 ≤ n` and `1 ≤ k`. -/
theorem quadWeightQ_min_div_max_eq_exp_neg_abs (s : ℕ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    quadWeightQ s (min n k) / quadWeightQ s (max n k) =
      Real.exp (-|Real.log (quadWeightQ s k) - Real.log (quadWeightQ s n)|) := by
  have hqn : 0 < quadWeightQ s n := quadWeightQ_pos s n hn
  have hqk : 0 < quadWeightQ s k := quadWeightQ_pos s k hk
  rcases le_total n k with hnk | hkn
  · have hlog : Real.log (quadWeightQ s n) ≤ Real.log (quadWeightQ s k) :=
      Real.log_le_log hqn (quadWeightQ_mono s hnk)
    rw [min_eq_left hnk, max_eq_right hnk, abs_of_nonneg (sub_nonneg.mpr hlog), neg_sub,
      Real.exp_sub, Real.exp_log hqn, Real.exp_log hqk]
  · have hlog : Real.log (quadWeightQ s k) ≤ Real.log (quadWeightQ s n) :=
      Real.log_le_log hqk (quadWeightQ_mono s hkn)
    rw [min_eq_right hkn, max_eq_left hkn, abs_of_nonpos (sub_nonpos.mpr hlog), neg_neg,
      Real.exp_sub, Real.exp_log hqk, Real.exp_log hqn]

end Weights

/-! ### Finite Symmetrized Quadratic Form and Positive Definiteness -/

section FiniteQuadraticForm

/-- Finite symmetrized quadratic form
$\sum_{n,k=1}^N \frac{v_k v_n}{n + k + s + 1}
(1 + q_{\min\{n,k\}} / q_{\max\{n,k\}}) c_k \bar{c}_n$,
indexed over `0..N-1` via `n + 1` and `k + 1`. -/
def quadFormSum (s : ℕ) (c : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
    ((quadWeightV s (k + 1) * quadWeightV s (n + 1) /
        (((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ)) *
        (1 + quadWeightQ s (min (n + 1) (k + 1)) /
          quadWeightQ s (max (n + 1) (k + 1))) : ℝ) : ℂ) *
      (c (k + 1) * star (c (n + 1)))

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSum`. -/
theorem quadFormSum_def (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    quadFormSum s c N =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((quadWeightV s (k + 1) * quadWeightV s (n + 1) /
            (((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ)) *
            (1 + quadWeightQ s (min (n + 1) (k + 1)) /
              quadWeightQ s (max (n + 1) (k + 1))) : ℝ) : ℂ) *
          (c (k + 1) * star (c (n + 1))) :=
  rfl

@[simp]
theorem quadFormSum_zero (s : ℕ) (c : ℕ → ℂ) : quadFormSum s c 0 = 0 := by
  simp [quadFormSum_def]

/-- First nonnegative integral constituent $\mathrm{I}_1$ of `quadFormSum s c N`. -/
def quadFormTermOne (s : ℕ) (c : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..1,
    ‖∑ k ∈ Finset.range N, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)‖ ^ 2 *
      r ^ s

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermOne`. -/
theorem quadFormTermOne_def (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    quadFormTermOne s c N =
      ∫ r in (0 : ℝ)..1,
        ‖∑ k ∈ Finset.range N, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)‖ ^ 2 *
          r ^ s :=
  rfl

/-- `quadFormTermOne s c N` is nonnegative for every `s`, `c`, and `N`. -/
theorem quadFormTermOne_nonneg (s : ℕ) (c : ℕ → ℂ) (N : ℕ) : 0 ≤ quadFormTermOne s c N := by
  rw [quadFormTermOne_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ ?_
  exact mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 s)

private lemma intervalIntegral_pow_add_one (m : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ m = (((m + 1 : ℕ) : ℝ))⁻¹ := by
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_div]
  norm_cast

private lemma intervalIntegral_double_sum_const_mul_pow (a : ℕ → ℕ → ℂ) (s N : ℕ) :
    ∫ r in (0 : ℝ)..1,
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, a n k * (r : ℂ) ^ (n + 1 + (k + 1) + s) =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        a n k * (((((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_finsetSum
    (f := fun n r ↦ ∑ k ∈ Finset.range N, a n k * (r : ℂ) ^ (n + 1 + (k + 1) + s))
    (fun n _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum
    (f := fun k r ↦ a n k * (r : ℂ) ^ (n + 1 + (k + 1) + s))
    (fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hcast :
      (fun r : ℝ ↦ (r : ℂ) ^ (n + 1 + (k + 1) + s)) =
        fun r : ℝ ↦ ((r ^ (n + 1 + (k + 1) + s) : ℝ) : ℂ) := by
    ext r
    rw [Complex.ofReal_pow]
  rw [hcast, intervalIntegral.integral_ofReal, intervalIntegral_pow_add_one]

/-- Algebraic expansion of `(quadFormTermOne s c N : ℂ)` as a finite Hermitian double sum. -/
theorem quadFormTermOne_ofReal_eq (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    (quadFormTermOne s c N : ℂ) =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((quadWeightV s (k + 1) * quadWeightV s (n + 1) /
            (((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (c (k + 1) * star (c (n + 1))) := by
  rw [quadFormTermOne_def, ← intervalIntegral.integral_ofReal]
  have hpoint (r : ℝ) :
      ((‖∑ k ∈ Finset.range N, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)‖ ^ 2 *
          r ^ s : ℝ) : ℂ) =
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((quadWeightV s (k + 1) * quadWeightV s (n + 1) : ℝ) : ℂ) *
            (c (k + 1) * star (c (n + 1))) * (r : ℂ) ^ (n + 1 + (k + 1) + s) := by
    set S : ℂ :=
      ∑ k ∈ Finset.range N, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)
    have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, Complex.star_def]
    have hstar :
        star S =
          ∑ n ∈ Finset.range N,
            (quadWeightV s (n + 1) : ℂ) * star (c (n + 1)) * (r : ℂ) ^ (n + 1) := by
      dsimp only [S]
      simp only [map_sum, map_mul, map_pow, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.ofReal_mul, hsq, Complex.ofReal_pow, hstar]
    dsimp only [S]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [pow_add, pow_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral_double_sum_const_mul_pow]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- Second constituent $\mathrm{I}_2$ of `quadFormSum s c N`, carrying the kernel
$q_{\min\{n,k\}} / q_{\max\{n,k\}}$. -/
def quadFormTermTwo (s : ℕ) (c : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
    ((quadWeightV s (k + 1) * quadWeightV s (n + 1) /
        (((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ)) *
        (quadWeightQ s (min (n + 1) (k + 1)) /
          quadWeightQ s (max (n + 1) (k + 1))) : ℝ) : ℂ) *
      (c (k + 1) * star (c (n + 1)))

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormTermTwo`. -/
theorem quadFormTermTwo_def (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    quadFormTermTwo s c N =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((quadWeightV s (k + 1) * quadWeightV s (n + 1) /
            (((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ)) *
            (quadWeightQ s (min (n + 1) (k + 1)) /
              quadWeightQ s (max (n + 1) (k + 1))) : ℝ) : ℂ) *
          (c (k + 1) * star (c (n + 1))) :=
  rfl

/-- Decomposition $S_N = \mathrm{I}_1 + \mathrm{I}_2$ of the finite quadratic form. -/
theorem quadFormSum_eq_add (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    quadFormSum s c N = (quadFormTermOne s c N : ℂ) + quadFormTermTwo s c N := by
  rw [quadFormSum_def, quadFormTermOne_ofReal_eq, quadFormTermTwo_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- Interval integral representation of `quadFormTermTwo s c N` via the exponential kernel
`Real.exp (-|log (q_{k+1}) - log (q_{n+1})|)`. -/
theorem quadFormTermTwo_eq_integral (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    quadFormTermTwo s c N =
      ∫ r in (0 : ℝ)..1, (r : ℂ) ^ s *
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          star ((quadWeightV s (n + 1) : ℂ) * c (n + 1) * (r : ℂ) ^ (n + 1)) *
            ((quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)) *
            (Real.exp (-|Real.log (quadWeightQ s (k + 1)) -
              Real.log (quadWeightQ s (n + 1))|) : ℂ) := by
  have hpoint (r : ℝ) :
      (r : ℂ) ^ s *
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          star ((quadWeightV s (n + 1) : ℂ) * c (n + 1) * (r : ℂ) ^ (n + 1)) *
            ((quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)) *
            (Real.exp (-|Real.log (quadWeightQ s (k + 1)) -
              Real.log (quadWeightQ s (n + 1))|) : ℂ) =
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((quadWeightV s (k + 1) * quadWeightV s (n + 1) *
              Real.exp (-|Real.log (quadWeightQ s (k + 1)) -
                Real.log (quadWeightQ s (n + 1))|) : ℝ) : ℂ) *
            (c (k + 1) * star (c (n + 1))) * (r : ℂ) ^ (n + 1 + (k + 1) + s) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, Complex.star_def, Complex.conj_ofReal]
    push_cast
    rw [pow_add, pow_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral_double_sum_const_mul_pow, quadFormTermTwo_def]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quadWeightQ_min_div_max_eq_exp_neg_abs s (Nat.succ_pos n) (Nat.succ_pos k)]
  push_cast
  ring

private lemma quadFormTermTwo_integrand_eq_ofReal (s : ℕ) (c : ℕ → ℂ) (N : ℕ) (r : ℝ) :
    (r : ℂ) ^ s *
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          star ((quadWeightV s (n + 1) : ℂ) * c (n + 1) * (r : ℂ) ^ (n + 1)) *
            ((quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)) *
            (Real.exp (-|Real.log (quadWeightQ s (k + 1)) -
              Real.log (quadWeightQ s (n + 1))|) : ℂ) =
      ((r ^ s *
        (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          star ((quadWeightV s (n + 1) : ℂ) * c (n + 1) * (r : ℂ) ^ (n + 1)) *
            ((quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)) *
            (Real.exp (-|Real.log (quadWeightQ s (k + 1)) -
              Real.log (quadWeightQ s (n + 1))|) : ℂ)).re : ℝ) : ℂ) := by
  let x : ℕ → ℝ := fun k ↦ Real.log (quadWeightQ s (k + 1))
  let w : ℕ → ℂ := fun k ↦ (quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)
  let S : ℂ :=
    ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
      star (w n) * w k * (Real.exp (-|x k - x n|) : ℂ)
  change (r : ℂ) ^ s * S = ((r ^ s * S.re : ℝ) : ℂ)
  have him : S.im = 0 := by
    have h := Fourier.im_sum_mul_exp_neg_mul_abs_eq_zero (Finset.range N) x w zero_lt_one
    simpa only [one_mul] using h
  rw [← Complex.ofReal_pow]
  apply Complex.ext <;> simp [him]

/-- The imaginary part of `quadFormTermTwo s c N` vanishes identically. -/
theorem quadFormTermTwo_im_eq_zero (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    (quadFormTermTwo s c N).im = 0 := by
  rw [quadFormTermTwo_eq_integral]
  simp_rw [quadFormTermTwo_integrand_eq_ofReal]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- The real part of `quadFormTermTwo s c N` is nonnegative for all `s`, `c`, and `N`. -/
theorem quadFormTermTwo_re_nonneg (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    0 ≤ (quadFormTermTwo s c N).re := by
  rw [quadFormTermTwo_eq_integral]
  simp_rw [quadFormTermTwo_integrand_eq_ofReal]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  refine intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ ?_
  refine mul_nonneg (pow_nonneg hr.1 s) ?_
  let x : ℕ → ℝ := fun k ↦ Real.log (quadWeightQ s (k + 1))
  let w : ℕ → ℂ := fun k ↦ (quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)
  have hre := Fourier.re_sum_mul_exp_neg_mul_abs_nonneg (Finset.range N) x w zero_lt_one
  simpa only [one_mul] using hre

/-- The imaginary part of `quadFormSum s c N` vanishes identically. -/
theorem quadFormSum_im_eq_zero (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    (quadFormSum s c N).im = 0 := by
  rw [quadFormSum_eq_add, Complex.add_im, Complex.ofReal_im, quadFormTermTwo_im_eq_zero, add_zero]

/-- Positivity estimate $0 \le \mathrm{I}_1 \le \mathrm{Re}\,S_N$ for the finite
quadratic form. -/
theorem quadFormTermOne_le_re_quadFormSum (s : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    0 ≤ quadFormTermOne s c N ∧ quadFormTermOne s c N ≤ (quadFormSum s c N).re := by
  refine ⟨quadFormTermOne_nonneg s c N, ?_⟩
  rw [quadFormSum_eq_add, Complex.add_re, Complex.ofReal_re]
  exact le_add_of_nonneg_right (quadFormTermTwo_re_nonneg s c N)

end FiniteQuadraticForm

/-! ### Power Series `F` and Vanishing from `S_∞ = 0` -/

section Vanishing

/-- Analytic power series $F(z) = \sum_{k=0}^\infty v_{k+1} c_{k+1} z^{k+1}$ associated with
the weight parameter `s` and coefficient sequence `c`. -/
def quadFormSeries (s : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * z ^ (k + 1)

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormSeries`. -/
theorem quadFormSeries_def (s : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    quadFormSeries s c z = ∑' k : ℕ, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * z ^ (k + 1) :=
  rfl

/-- $N$-th partial sum $F_N(z) = \sum_{k=0}^{N-1} v_{k+1} c_{k+1} z^{k+1}$ of `quadFormSeries`. -/
def quadFormPartial (s : ℕ) (c : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * z ^ (k + 1)

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.quadFormPartial`. -/
theorem quadFormPartial_def (s : ℕ) (c : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    quadFormPartial s c N z =
      ∑ k ∈ Finset.range N, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * z ^ (k + 1) :=
  rfl

/-- Absolute summability of the double series defining $S_\infty$ under `ℓ¹` summability of
`v_{k+1} c_{k+1}`. -/
theorem summable_quadFormTerm (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖) :
    Summable fun p : ℕ × ℕ ↦
      ((quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1) /
          (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ)) *
          (1 + quadWeightQ s (min (p.1 + 1) (p.2 + 1)) /
            quadWeightQ s (max (p.1 + 1) (p.2 + 1))) : ℝ) : ℂ) *
        (c (p.2 + 1) * star (c (p.1 + 1))) := by
  let u : ℕ → ℝ := fun k ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖
  have hprod0 : Summable fun p : ℕ × ℕ ↦ u p.1 * u p.2 :=
    hsumm.mul_of_nonneg hsumm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : Summable fun p : ℕ × ℕ ↦ (2 : ℝ) * (u p.1 * u p.2) :=
    Summable.mul_left 2 hprod0
  refine hprod.of_norm_bounded fun p ↦ ?_
  have hden_ge : (1 : ℝ) ≤ ((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ p.1 + 1 + (p.2 + 1) + s + 1)
  have hden_inv_le : (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hden_ge
  have hqmax_pos : 0 < quadWeightQ s (max (p.1 + 1) (p.2 + 1)) :=
    quadWeightQ_pos s _ (le_trans (Nat.succ_pos _) (le_max_left _ _))
  have hq_nonneg : 0 ≤ quadWeightQ s (min (p.1 + 1) (p.2 + 1)) :=
    (quadWeightQ_pos s _ (le_trans (Nat.succ_pos _) (le_min (Nat.succ_pos _)
      (Nat.succ_pos _)))).le
  have hq_le :
      quadWeightQ s (min (p.1 + 1) (p.2 + 1)) / quadWeightQ s (max (p.1 + 1) (p.2 + 1)) ≤ 1 :=
    (div_le_one hqmax_pos).mpr (quadWeightQ_mono s min_le_max)
  have hvk : 0 ≤ quadWeightV s (p.2 + 1) := (quadWeightV_pos s _).le
  have hvn : 0 ≤ quadWeightV s (p.1 + 1) := (quadWeightV_pos s _).le
  set w : ℝ :=
    quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1) /
      (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ)) *
      (1 + quadWeightQ s (min (p.1 + 1) (p.2 + 1)) /
        quadWeightQ s (max (p.1 + 1) (p.2 + 1)))
  have hw_nonneg : 0 ≤ w := by positivity
  have hw_le : w ≤ 2 * (quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1)) := by
    calc w ≤ quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1) * 1 * 2 := by
          dsimp only [w]; rw [div_eq_mul_inv]; gcongr; linarith
      _ = 2 * (quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1)) := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nonneg, norm_mul, norm_star]
  calc
    w * (‖c (p.2 + 1)‖ * ‖c (p.1 + 1)‖)
      ≤ 2 * (quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1)) *
          (‖c (p.2 + 1)‖ * ‖c (p.1 + 1)‖) := by gcongr
    _ = 2 * (u p.1 * u p.2) := by
        simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvn,
          Real.norm_of_nonneg hvk]
        ring

/-- Convergence of `quadFormSum s c N` to `0` when the double series vanishes. -/
theorem tendsto_quadFormSum_zero (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖)
    (hzero :
      ∑' p : ℕ × ℕ,
        ((quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1) /
            (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ)) *
            (1 + quadWeightQ s (min (p.1 + 1) (p.2 + 1)) /
              quadWeightQ s (max (p.1 + 1) (p.2 + 1))) : ℝ) : ℂ) *
          (c (p.2 + 1) * star (c (p.1 + 1))) = 0) :
    Tendsto (fun N ↦ quadFormSum s c N) atTop (𝓝 0) := by
  have hsum := (summable_quadFormTerm s c hsumm).hasSum
  rw [hzero] at hsum
  have hbox : Tendsto (fun N : ℕ ↦ Finset.range N ×ˢ Finset.range N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro t
    refine ⟨t.sup (fun p ↦ max p.1 p.2 + 1), fun N hN p hp ↦ Finset.mem_product.mpr ?_⟩
    have hle : max p.1 p.2 + 1 ≤ N :=
      (Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2 + 1) hp).trans hN
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  refine (hsum.comp hbox).congr fun N ↦ ?_
  rw [Function.comp_apply, Finset.sum_product]
  rfl

/-- Convergence of `quadFormTermOne s c N` to `0` when the double series vanishes. -/
theorem tendsto_quadFormTermOne_zero (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖)
    (hzero :
      ∑' p : ℕ × ℕ,
        ((quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1) /
            (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ)) *
            (1 + quadWeightQ s (min (p.1 + 1) (p.2 + 1)) /
              quadWeightQ s (max (p.1 + 1) (p.2 + 1))) : ℝ) : ℂ) *
          (c (p.2 + 1) * star (c (p.1 + 1))) = 0) :
    Tendsto (fun N ↦ quadFormTermOne s c N) atTop (𝓝 0) := by
  have hre : Tendsto (fun N ↦ (quadFormSum s c N).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp (tendsto_quadFormSum_zero s c hsumm hzero)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hre
    (fun N ↦ (quadFormTermOne_le_re_quadFormSum s c N).1)
    (fun N ↦ (quadFormTermOne_le_re_quadFormSum s c N).2)

/-- Uniform convergence of the partial sums `quadFormPartial s c N` to `quadFormSeries s c` on
the closed unit disc `Metric.closedBall (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_quadFormPartial_closedBall (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖) :
    TendstoUniformlyOn (quadFormPartial s c) (quadFormSeries s c) atTop
      (Metric.closedBall (0 : ℂ) 1) := by
  refine tendstoUniformlyOn_tsum_nat hsumm fun k z hz ↦ ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- Uniform convergence of $F_N(r) \to F(r)$ on $[0, 1]$. -/
theorem tendstoUniformlyOn_quadFormPartial (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖) :
    TendstoUniformlyOn (fun N (r : ℝ) ↦ quadFormPartial s c N (r : ℂ))
      (fun r : ℝ ↦ quadFormSeries s c (r : ℂ)) atTop (Set.Icc (0 : ℝ) 1) := by
  have hsub :
      Set.Icc (0 : ℝ) 1 ⊆ (fun r : ℝ ↦ (r : ℂ)) ⁻¹' Metric.closedBall (0 : ℂ) 1 := by
    intro r hr
    rw [Set.mem_preimage, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  exact ((tendstoUniformlyOn_quadFormPartial_closedBall s c hsumm).comp
    (fun r : ℝ ↦ (r : ℂ))).mono hsub

/-- Continuity of `quadFormSeries s c` on the closed unit disc `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_quadFormSeries_closedBall (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖) :
    ContinuousOn (quadFormSeries s c) (Metric.closedBall (0 : ℂ) 1) := by
  refine (tendstoUniformlyOn_quadFormPartial_closedBall s c hsumm).continuousOn
    (Frequently.of_forall fun N ↦ ?_)
  change ContinuousOn (fun z ↦ quadFormPartial s c N z) (Metric.closedBall (0 : ℂ) 1)
  simp_rw [quadFormPartial_def]
  fun_prop

private noncomputable def quadFormCoeff (s : ℕ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => (quadWeightV s (k + 1) : ℂ) * c (k + 1)

private lemma hasFPowerSeriesOnBall_quadFormSeries (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖) :
    HasFPowerSeriesOnBall (quadFormSeries s c)
      (FormalMultilinearSeries.ofScalars ℂ (quadFormCoeff s c)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (quadFormCoeff s c)
  have hsumm_a : Summable fun n : ℕ ↦ ‖quadFormCoeff s c n‖ := (summable_nat_add_iff 1).mp hsumm
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable_norm (r := 1) ?_
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hsumm_a
  have h1 := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
  refine h1.congr fun z hz ↦ ?_
  change (∑' n : ℕ, p n fun _ ↦ z) = quadFormSeries s c z
  have hnorm_z : ‖z‖ ≤ 1 := by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hz
    exact hz.le
  have hsumm_p : Summable fun n ↦ p n fun _ ↦ z := by
    refine Summable.of_norm_bounded hsumm_a fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hnorm_z)
  rw [hsumm_p.tsum_eq_zero_add]
  simp [p, quadFormCoeff, quadFormSeries_def, mul_comm]

/-- Analyticity of `quadFormSeries s c` on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_quadFormSeries_ball (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖) :
    AnalyticOnNhd ℂ (quadFormSeries s c) (Metric.ball (0 : ℂ) 1) := by
  have hfps := hasFPowerSeriesOnBall_quadFormSeries s c hsumm
  simpa only [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] using hfps.analyticOnNhd

/-- Vanishing of the weighted $L^2$ integral $\int_0^1 |F(r)|^2 r^s\,dr = 0$ when
`quadFormTermOne s c N → 0`. -/
theorem integral_quadFormSeries_eq_zero (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖)
    (htend : Tendsto (fun N ↦ quadFormTermOne s c N) atTop (𝓝 0)) :
    ∫ r in (0 : ℝ)..1, ‖quadFormSeries s c (r : ℂ)‖ ^ 2 * r ^ s = 0 := by
  have hF_unif := tendstoUniformlyOn_quadFormPartial s c hsumm
  let M : ℝ := ∑' k : ℕ, ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖
  have hM_bound (N : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      ‖quadFormPartial s c N (r : ℂ)‖ ≤ M := by
    rw [quadFormPartial_def]
    calc
      ‖∑ k ∈ Finset.range N, (quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)‖
        ≤ ∑ k ∈ Finset.range N, ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1) * (r : ℂ) ^ (k + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)
      _ ≤ M := hsumm.sum_le_tsum (Finset.range N) fun k _ ↦ norm_nonneg _
  have htend_int :
      Tendsto (fun N ↦ quadFormTermOne s c N) atTop
        (𝓝 (∫ r in (0 : ℝ)..1, ‖quadFormSeries s c (r : ℂ)‖ ^ 2 * r ^ s)) := by
    simp_rw [quadFormTermOne_def]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2)
      (Eventually.of_forall fun N ↦ (Continuous.aestronglyMeasurable (by fun_prop)).restrict)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun r hr ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun r hr ↦ ?_)
    · rw [Set.uIoc_of_le zero_le_one] at hr
      have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
      have hr_pow : 0 ≤ r ^ s ∧ r ^ s ≤ 1 := ⟨pow_nonneg hrIcc.1 s, pow_le_one₀ hrIcc.1 hrIcc.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hr_pow.1)]
      calc
        ‖quadFormPartial s c N (r : ℂ)‖ ^ 2 * r ^ s
          ≤ M ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM_bound N r hrIcc) 2)
            hr_pow.2 hr_pow.1 (sq_nonneg _)
        _ = M ^ 2 := mul_one _
    · rw [Set.uIoc_of_le zero_le_one] at hr
      exact (((hF_unif.tendsto_at (Set.Ioc_subset_Icc_self hr)).norm.pow 2).mul_const (r ^ s))
  exact tendsto_nhds_unique htend_int htend

/-- Vanishing of `quadFormSeries s c` on `(0, 1)` from the vanishing of its weighted $L^2$
integral. -/
theorem quadFormSeries_eq_zero_of_mem_Ioo (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖)
    (hint : ∫ r in (0 : ℝ)..1, ‖quadFormSeries s c (r : ℂ)‖ ^ 2 * r ^ s = 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, quadFormSeries s c (r : ℂ) = 0 := by
  have hF_cont : ContinuousOn (fun r : ℝ ↦ quadFormSeries s c (r : ℂ)) (Set.Icc 0 1) := by
    refine (tendstoUniformlyOn_quadFormPartial s c hsumm).continuousOn
      (Frequently.of_forall fun N ↦ ?_)
    simp_rw [quadFormPartial_def]
    fun_prop
  have hg_cont : ContinuousOn (fun r : ℝ ↦ ‖quadFormSeries s c (r : ℂ)‖ ^ 2 * r ^ s)
      (Set.Icc 0 1) :=
    (hF_cont.norm.pow 2).mul (continuous_pow s).continuousOn
  have hae :
      (fun r : ℝ ↦ ‖quadFormSeries s c (r : ℂ)‖ ^ 2 * r ^ s) =ᵐ[volume.restrict (Set.Ioc 0 1)]
        0 := by
    refine (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one ?_
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)).mp hint
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun r hr ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le s)
  have hIoc :
      Set.EqOn (fun r : ℝ ↦ ‖quadFormSeries s c (r : ℂ)‖ ^ 2 * r ^ s) 0 (Set.Ioc 0 1) :=
    Measure.eqOn_Ioc_of_ae_eq volume hae (hg_cont.mono Set.Ioc_subset_Icc_self) continuousOn_const
  intro r hr
  have hprod : ‖quadFormSeries s c (r : ℂ)‖ ^ 2 * r ^ s = 0 := hIoc (Set.Ioo_subset_Ioc_self hr)
  rcases mul_eq_zero.mp hprod with hnorm | hrpow
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · exact absurd hrpow (pow_pos hr.1 s).ne'

/-- Vanishing of `quadFormSeries s c` on the open unit disc `Metric.ball (0 : ℂ) 1` from
vanishing on `(0, 1)`. -/
theorem quadFormSeries_eq_zero_of_mem_ball (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖)
    (hIoo : ∀ r ∈ Set.Ioo (0 : ℝ) 1, quadFormSeries s c (r : ℂ) = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, quadFormSeries s c z = 0 := by
  have han : AnalyticOnNhd ℂ (quadFormSeries s c) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_quadFormSeries_ball s c hsumm
  have htend : Tendsto (fun n : ℕ ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have ht : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp ht
  have hmem_clos : (0 : ℂ) ∈ closure ({z : ℂ | quadFormSeries s c z = 0} \ {(0 : ℂ)}) := by
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨?_, ?_⟩)
    · refine hIoo (n + 2 : ℝ)⁻¹ ⟨by positivity, ?_⟩
      rw [inv_lt_one_iff₀]
      right
      linarith
    · simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero, inv_eq_zero]
      positivity
  exact han.eqOn_zero_of_preconnected_of_mem_closure (convex_ball (0 : ℂ) 1).isPreconnected
    (Metric.mem_ball_self zero_lt_one) hmem_clos

/-- **Symmetrized quadratic form vanishing theorem**: if `v_{k+1} c_{k+1}` is `ℓ¹` summable and
the infinite symmetrized quadratic form vanishes, then `c (k + 1) = 0` for all `k : ℕ`. -/
theorem eq_zero_of_symm_quadratic_tsum_eq_zero (s : ℕ) (c : ℕ → ℂ)
    (hsumm : Summable fun k : ℕ ↦ ‖(quadWeightV s (k + 1) : ℂ) * c (k + 1)‖)
    (hzero :
      ∑' p : ℕ × ℕ,
        ((quadWeightV s (p.2 + 1) * quadWeightV s (p.1 + 1) /
            (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ)) *
            (1 + quadWeightQ s (min (p.1 + 1) (p.2 + 1)) /
              quadWeightQ s (max (p.1 + 1) (p.2 + 1))) : ℝ) : ℂ) *
          (c (p.2 + 1) * star (c (p.1 + 1))) = 0) :
    ∀ k : ℕ, c (k + 1) = 0 := by
  have htend := tendsto_quadFormTermOne_zero s c hsumm hzero
  have hint := integral_quadFormSeries_eq_zero s c hsumm htend
  have hIoo := quadFormSeries_eq_zero_of_mem_Ioo s c hsumm hint
  have hball := quadFormSeries_eq_zero_of_mem_ball s c hsumm hIoo
  have hfps := hasFPowerSeriesOnBall_quadFormSeries s c hsumm
  have hev : quadFormSeries s c =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact hball z hz
  have hp0 : FormalMultilinearSeries.ofScalars ℂ (quadFormCoeff s c) = 0 :=
    hfps.hasFPowerSeriesAt.eq_zero_of_eventually hev
  have ha0 : quadFormCoeff s c = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0
  intro k
  have hvc : (quadWeightV s (k + 1) : ℂ) * c (k + 1) = 0 := congrFun ha0 (k + 1)
  rcases mul_eq_zero.mp hvc with hv0 | hc0
  · exact absurd (Complex.ofReal_eq_zero.mp hv0) (quadWeightV_pos s (k + 1)).ne'
  · exact hc0

end Vanishing

end Papers.arxiv_2609_14635.HarmonicBergmanToeplitz

end
