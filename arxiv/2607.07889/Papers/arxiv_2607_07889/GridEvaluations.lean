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

public import «Papers».arxiv_2607_07889.Derivatives
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Exact Grid Evaluations for Higher-Order Logistic-Normal Integrals and Linear Interpolation Bound

This module formalizes the exact finite alternating Gaussian-sum evaluations on integer and
half-integer grids for the higher-order generalized logistic-normal integrals $\varphi_1$,
$\varphi_2$, and $\varphi_3$ in Section 4 (`\label{sec:4}`) of Pirjol (`arXiv:2607.07889v2`,
`paperR1.tex`), together with the quadratic linear-interpolation error bound used in the Section 6
numerical interpolation scheme.

## Main declarations

- `Papers.arxiv_2607_07889.genLogisticNormalIntegral_one_grid`,
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_one_neg_grid`, and explicit checks
  `genLogisticNormalIntegral_one_three_halves`, `genLogisticNormalIntegral_one_five_halves`,
  `genLogisticNormalIntegral_one_seven_halves`: Proposition 4.1 (`\label{prop:phi1}`).
- `Papers.arxiv_2607_07889.genLogisticNormalIntegral_two_grid`,
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_two_neg_grid`, and explicit checks
  `genLogisticNormalIntegral_two_one_mul`, `genLogisticNormalIntegral_two_two_mul`:
  repaired Proposition 4.3 (`\label{prop:phi2}`).
- `Papers.arxiv_2607_07889.genLogisticNormalIntegral_three_grid`,
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_three_neg_grid`, and explicit checks
  `genLogisticNormalIntegral_three_three_halves`,
  `genLogisticNormalIntegral_three_five_halves`: Proposition 4.4 (`\label{prop:phi3}`).
- `Papers.arxiv_2607_07889.linearInterp` and
  `Papers.arxiv_2607_07889.linearInterp_error_bound`: linear interpolation on $[a, b]$ and its
  $\frac{1}{8} M_2 (b - a)^2$ error bound (Section 6 footnote).

## Source correspondence

- `paperR1.tex`, Section 4 (`\label{prop:phi1}`, lines 540–554;
  `\label{prop:phi2}`, lines 626–643; `\label{prop:phi3}`, lines 646–662) and Section 6 footnote
  (lines 966–969).

## Source notes

- In Proposition 4.3 (`\label{prop:phi2}`, `paperR1.tex` lines 630 and 638), the printed formula
  includes a spurious factor $\frac{1}{2}$ before the sum for $k \ge 1$ and prints a minus sign
  instead of a plus sign in the negative-$k$ relation. Here we prove the exact repaired identities
  consistent with the shift recursion `\label{varphijrec}`, parity `\label{parity}`, and the
  explicit evaluations at $k = 1, 2$ on lines 642–643 (see `Papers/arxiv_2607_07889/README.md`
  and `Papers.arxiv_2607_07889.Errata`).
- In the remark following Proposition 4.4 (`paperR1.tex` line 661), the second term of
  $\varphi_3(\frac{5}{2}t, t)$ is printed as $3t^2(12 + 9t)e^{-t}$, whereas the exact evaluation
  from Proposition 4.4 is $\frac{3}{8}t^2(12 + 9t)e^{-2t}$, proved in
  `genLogisticNormalIntegral_three_five_halves`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07889

open Complex Real Set
open scoped BigOperators

/-! ### Proposition 4.1: Exact Grid Evaluations for $\varphi_1$ (`\label{prop:phi1}`) -/

/-- Exact evaluation of $\varphi_1((k + \frac{1}{2})t, t)$ for $k \in \mathbb{N}$ and $t > 0$
(Proposition 4.1, `\label{prop:phi1}`, `paperR1.tex` lines 540–547):
$$\varphi_1\Big((k + \tfrac{1}{2})t, t\Big) =
\sum_{j=0}^{k-1} (-1)^{k - j + 1} (j + \tfrac{1}{2}) t\,
e^{\frac{1}{2}(j - k)(j + k + 1)t}.$$ -/
theorem genLogisticNormalIntegral_one_grid {t : ℝ} (ht : 0 < t) (k : ℕ) :
    genLogisticNormalIntegral 1 (((k : ℂ) + 1 / 2) * (t : ℂ)) t =
      ∑ j ∈ Finset.range k,
        (-1 : ℂ) ^ (k - j + 1) * (((j : ℂ) + 1 / 2) * (t : ℂ)) *
          Complex.exp
            ((1 / 2 : ℂ) * ((j : ℂ) - (k : ℂ)) * ((j : ℂ) + (k : ℂ) + 1) * (t : ℂ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.sum_empty]
    exact genLogisticNormalIntegral_one_at_half_mul ht
  | succ k ih =>
    have harg : (((k + 1 : ℕ) : ℂ) + 1 / 2) * (t : ℂ) =
        (((k : ℂ) + 1 / 2) * (t : ℂ)) + (t : ℂ) := by push_cast; ring
    rw [harg, genLogisticNormalIntegral_rec 1 ht (((k : ℂ) + 1 / 2) * (t : ℂ)),
      gaussianMoment_one ht (((k : ℂ) + 1 / 2) * (t : ℂ)), ih]
    have hexp_pref : Complex.exp (-(((k : ℂ) + 1 / 2) * (t : ℂ)) - (1 / 2 : ℂ) * (t : ℂ)) =
        Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) := by congr 1; ring
    rw [hexp_pref, mul_sub, Finset.sum_range_succ, Finset.mul_sum]
    have hlast :
        Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) * (((k : ℂ) + 1 / 2) * (t : ℂ)) =
          (-1 : ℂ) ^ (k + 1 - k + 1) * (((k : ℂ) + 1 / 2) * (t : ℂ)) *
            Complex.exp
              ((1 / 2 : ℂ) * ((k : ℂ) - ((k + 1 : ℕ) : ℂ)) *
                ((k : ℂ) + ((k + 1 : ℕ) : ℂ) + 1) * (t : ℂ)) := by
      have hsub : k + 1 - k + 1 = 2 := by omega
      rw [hsub]
      have hexp_last :
          (1 / 2 : ℂ) * ((k : ℂ) - ((k + 1 : ℕ) : ℂ)) *
              ((k : ℂ) + ((k + 1 : ℕ) : ℂ) + 1) * (t : ℂ) =
            -((k : ℂ) + 1) * (t : ℂ) := by push_cast; ring
      rw [hexp_last]; ring
    have hsum :
        -(∑ j ∈ Finset.range k,
            Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
              ((-1 : ℂ) ^ (k - j + 1) * (((j : ℂ) + 1 / 2) * (t : ℂ)) *
                Complex.exp
                  ((1 / 2 : ℂ) * ((j : ℂ) - (k : ℂ)) * ((j : ℂ) + (k : ℂ) + 1) * (t : ℂ)))) =
          ∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ (k + 1 - j + 1) * (((j : ℂ) + 1 / 2) * (t : ℂ)) *
              Complex.exp
                ((1 / 2 : ℂ) * ((j : ℂ) - ((k + 1 : ℕ) : ℂ)) *
                  ((j : ℂ) + ((k + 1 : ℕ) : ℂ) + 1) * (t : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hpow : k + 1 - j + 1 = (k - j + 1) + 1 := by omega
      rw [hpow]
      have hexp_j :
          Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
              Complex.exp
                ((1 / 2 : ℂ) * ((j : ℂ) - (k : ℂ)) * ((j : ℂ) + (k : ℂ) + 1) * (t : ℂ)) =
            Complex.exp
              ((1 / 2 : ℂ) * ((j : ℂ) - ((k + 1 : ℕ) : ℂ)) *
                ((j : ℂ) + ((k + 1 : ℕ) : ℂ) + 1) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc -(Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
              ((-1 : ℂ) ^ (k - j + 1) * (((j : ℂ) + 1 / 2) * (t : ℂ)) *
                Complex.exp
                  ((1 / 2 : ℂ) * ((j : ℂ) - (k : ℂ)) * ((j : ℂ) + (k : ℂ) + 1) * (t : ℂ))))
          = (-1 : ℂ) ^ (k - j + 1) * (-1 : ℂ) * (((j : ℂ) + 1 / 2) * (t : ℂ)) *
              (Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
                Complex.exp
                  ((1 / 2 : ℂ) * ((j : ℂ) - (k : ℂ)) * ((j : ℂ) + (k : ℂ) + 1) * (t : ℂ))) := by
            ring
        _ = _ := by rw [hexp_j, ← pow_succ (-1 : ℂ) (k - j + 1)]
    linear_combination hlast + hsum

/-- Zero-index case of Proposition 4.1 (`\label{prop:phi1}`, `paperR1.tex` line 546):
$\varphi_1(\frac{1}{2}t, t) = 0$. -/
theorem genLogisticNormalIntegral_one_grid_zero {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 1 (((0 : ℕ) + 1 / 2 : ℂ) * (t : ℂ)) t = 0 := by
  simpa using genLogisticNormalIntegral_one_grid ht 0

/-- General odd-index half-integer grid reflection derived from `\label{parity}`:
for any odd $j$, $t > 0$, and $w \in \mathbb{C}$,
$\varphi_j((-w + \frac{1}{2})t, t) = -e^{w t} \varphi_j((w + \frac{1}{2})t, t)$. -/
private theorem genLogisticNormalIntegral_odd_neg_half_grid {j : ℕ} (hj : Odd j) {t : ℝ}
    (ht : 0 < t) (w : ℂ) :
    genLogisticNormalIntegral j ((-w + 1 / 2) * (t : ℂ)) t =
      -Complex.exp (w * (t : ℂ)) *
        genLogisticNormalIntegral j ((w + 1 / 2) * (t : ℂ)) t := by
  have h := genLogisticNormalIntegral_neg_odd_eq_exp_mul hj ht ((w - 1 / 2) * (t : ℂ))
  have h1 : -((w - 1 / 2) * (t : ℂ)) = (-w + 1 / 2) * (t : ℂ) := by ring
  have h2 : (w - 1 / 2) * (t : ℂ) + (1 / 2 : ℂ) * (t : ℂ) = w * (t : ℂ) := by ring
  have h3 : (w - 1 / 2) * (t : ℂ) + (t : ℂ) = (w + 1 / 2) * (t : ℂ) := by ring
  rw [h1, h2, h3] at h
  linear_combination h

/-- Negative-$k$ reflection identity of Proposition 4.1 (`\label{prop:phi1}`, `paperR1.tex`
line 550) for all integers $k \in \mathbb{Z}$ and $t > 0$:
$$\varphi_1\Big((-k + \tfrac{1}{2})t, t\Big) =
  -e^{kt}\varphi_1\Big((k + \tfrac{1}{2})t, t\Big).$$ -/
theorem genLogisticNormalIntegral_one_neg_grid {t : ℝ} (ht : 0 < t) (k : ℤ) :
    genLogisticNormalIntegral 1 ((-(k : ℂ) + 1 / 2) * (t : ℂ)) t =
      -Complex.exp ((k : ℂ) * (t : ℂ)) *
        genLogisticNormalIntegral 1 (((k : ℂ) + 1 / 2) * (t : ℂ)) t :=
  genLogisticNormalIntegral_odd_neg_half_grid ⟨0, rfl⟩ ht (k : ℂ)

/-- Natural-number specialization of the negative-$k$ reflection identity of Proposition 4.1
(`\label{prop:phi1}`, `paperR1.tex` line 550). -/
theorem genLogisticNormalIntegral_one_neg_grid_nat {t : ℝ} (ht : 0 < t) (k : ℕ) :
    genLogisticNormalIntegral 1 ((-(k : ℂ) + 1 / 2) * (t : ℂ)) t =
      -Complex.exp ((k : ℂ) * (t : ℂ)) *
        genLogisticNormalIntegral 1 (((k : ℂ) + 1 / 2) * (t : ℂ)) t :=
  genLogisticNormalIntegral_odd_neg_half_grid ⟨0, rfl⟩ ht (k : ℂ)

/-- Explicit evaluation from Proposition 4.1 (`paperR1.tex` line 554, $k = 1$):
$\varphi_1(\frac{3}{2}t, t) = \frac{1}{2} t e^{-t}$. -/
theorem genLogisticNormalIntegral_one_three_halves {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 1 ((3 / 2 : ℂ) * (t : ℂ)) t =
      (1 / 2 : ℂ) * (t : ℂ) * Complex.exp (-(t : ℂ)) := by
  have h := genLogisticNormalIntegral_one_grid ht 1
  have harg : (((1 : ℕ) : ℂ) + 1 / 2) * (t : ℂ) = (3 / 2 : ℂ) * (t : ℂ) := by norm_num
  rw [harg] at h
  rw [h, Finset.sum_range_one]
  have hexp : (1 / 2 : ℂ) * ((0 : ℂ) - 1) * ((0 : ℂ) + 1 + 1) * (t : ℂ) = -(t : ℂ) := by ring
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_zero, hexp]
  ring

/-- Explicit evaluation from Proposition 4.1 (`paperR1.tex` line 554, $k = 2$):
$\varphi_1(\frac{5}{2}t, t) = \frac{3}{2} t e^{-2t} - \frac{1}{2} t e^{-3t}$. -/
theorem genLogisticNormalIntegral_one_five_halves {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 1 ((5 / 2 : ℂ) * (t : ℂ)) t =
      (3 / 2 : ℂ) * (t : ℂ) * Complex.exp (-2 * (t : ℂ)) -
        (1 / 2 : ℂ) * (t : ℂ) * Complex.exp (-3 * (t : ℂ)) := by
  have h := genLogisticNormalIntegral_one_grid ht 2
  have harg : (((2 : ℕ) : ℂ) + 1 / 2) * (t : ℂ) = (5 / 2 : ℂ) * (t : ℂ) := by norm_num
  rw [harg] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  have he0 : (1 / 2 : ℂ) * ((0 : ℂ) - 2) * ((0 : ℂ) + 2 + 1) * (t : ℂ) = -3 * (t : ℂ) := by ring
  have he1 : (1 / 2 : ℂ) * ((1 : ℂ) - 2) * ((1 : ℂ) + 2 + 1) * (t : ℂ) = -2 * (t : ℂ) := by ring
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, he0, he1]
  ring

/-- Explicit evaluation from Proposition 4.1 (`paperR1.tex` line 554, $k = 3$):
$\varphi_1(\frac{7}{2}t, t) = \frac{5}{2} t e^{-3t} - \frac{3}{2} t e^{-5t} + \frac{1}{2} t
e^{-6t}$.
-/
theorem genLogisticNormalIntegral_one_seven_halves {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 1 ((7 / 2 : ℂ) * (t : ℂ)) t =
      (5 / 2 : ℂ) * (t : ℂ) * Complex.exp (-3 * (t : ℂ)) -
        (3 / 2 : ℂ) * (t : ℂ) * Complex.exp (-5 * (t : ℂ)) +
        (1 / 2 : ℂ) * (t : ℂ) * Complex.exp (-6 * (t : ℂ)) := by
  have h := genLogisticNormalIntegral_one_grid ht 3
  have harg : (((3 : ℕ) : ℂ) + 1 / 2) * (t : ℂ) = (7 / 2 : ℂ) * (t : ℂ) := by norm_num
  rw [harg] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have he0 : (1 / 2 : ℂ) * ((0 : ℂ) - 3) * ((0 : ℂ) + 3 + 1) * (t : ℂ) = -6 * (t : ℂ) := by ring
  have he1 : (1 / 2 : ℂ) * ((1 : ℂ) - 3) * ((1 : ℂ) + 3 + 1) * (t : ℂ) = -5 * (t : ℂ) := by ring
  have he2 : (1 / 2 : ℂ) * ((2 : ℂ) - 3) * ((2 : ℂ) + 3 + 1) * (t : ℂ) = -3 * (t : ℂ) := by ring
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, he0, he1, he2]
  ring

/-! ### Proposition 4.3: Repaired Exact Grid Evaluations for $\varphi_2$ (`\label{prop:phi2}`) -/

/-- Repaired exact evaluation of $\varphi_2(k t, t)$ for $k \in \mathbb{N}$ and $t > 0$
(Proposition 4.3, `\label{prop:phi2}`, `paperR1.tex` lines 626–634):
$$\varphi_2(kt, t) = (-1)^k e^{-\frac{1}{2}k^2 t}\left(\frac{1}{2}t -
\sum_{j=0}^{k-1} (-1)^j t(1 + j^2 t) e^{\frac{1}{2}j^2 t}\right).$$
Note: `paperR1.tex` line 630 prints a spurious factor $\frac{1}{2}$ before the sum; omitting it
recovers the exact identity consistent with `\label{varphijrec}` and lines 642–643 (see
`Papers/arxiv_2607_07889/README.md` and `Papers.arxiv_2607_07889.Errata`). -/
theorem genLogisticNormalIntegral_two_grid {t : ℝ} (ht : 0 < t) (k : ℕ) :
    genLogisticNormalIntegral 2 ((k : ℂ) * (t : ℂ)) t =
      (-1 : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) *
        ((1 / 2 : ℂ) * (t : ℂ) -
          ∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ j * (t : ℂ) * (1 + (j : ℂ) ^ 2 * (t : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (j : ℂ) ^ 2 * (t : ℂ))) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Complex.exp_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [genLogisticNormalIntegral_two_at_zero ht]
    ring
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℂ) * (t : ℂ) = (k : ℂ) * (t : ℂ) + (t : ℂ) := by push_cast; ring
    rw [harg, genLogisticNormalIntegral_rec 2 ht ((k : ℂ) * (t : ℂ)),
      gaussianMoment_two ht ((k : ℂ) * (t : ℂ)), ih, Finset.sum_range_succ]
    have hexp_step :
        Complex.exp (-((k : ℂ) * (t : ℂ)) - (1 / 2 : ℂ) * (t : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) =
          Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_cancel :
        Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ)) *
            Complex.exp ((1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) =
          Complex.exp (-((k : ℂ) * (t : ℂ)) - (1 / 2 : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k = -1 := by
      rw [← pow_add]
      have hodd : Odd (k + 1 + k) := ⟨k, by omega⟩
      exact hodd.neg_one_pow
    have hpoly : ((k : ℂ) * (t : ℂ)) ^ 2 + (t : ℂ) = (t : ℂ) * (1 + (k : ℂ) ^ 2 * (t : ℂ)) := by
      ring
    rw [hpoly]
    set S := ∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ j * (t : ℂ) * (1 + (j : ℂ) ^ 2 * (t : ℂ)) *
        Complex.exp ((1 / 2 : ℂ) * (j : ℂ) ^ 2 * (t : ℂ))
    calc Complex.exp (-((k : ℂ) * (t : ℂ)) - (1 / 2 : ℂ) * (t : ℂ)) *
          ((t : ℂ) * (1 + (k : ℂ) ^ 2 * (t : ℂ)) -
            (-1 : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) *
              ((1 / 2 : ℂ) * (t : ℂ) - S))
        = Complex.exp (-((k : ℂ) * (t : ℂ)) - (1 / 2 : ℂ) * (t : ℂ)) *
            ((t : ℂ) * (1 + (k : ℂ) ^ 2 * (t : ℂ))) -
          (-1 : ℂ) ^ k *
            (Complex.exp (-((k : ℂ) * (t : ℂ)) - (1 / 2 : ℂ) * (t : ℂ)) *
              Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ))) *
            ((1 / 2 : ℂ) * (t : ℂ) - S) := by ring
      _ = (Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ)) *
            Complex.exp ((1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ))) *
            ((t : ℂ) * (1 + (k : ℂ) ^ 2 * (t : ℂ))) -
          (-1 : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ)) *
            ((1 / 2 : ℂ) * (t : ℂ) - S) := by rw [hexp_step, hexp_cancel]
      _ = -((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) *
            (Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ))) *
            ((t : ℂ) * (1 + (k : ℂ) ^ 2 * (t : ℂ))) +
          (-1 : ℂ) ^ (k + 1) * Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ)) *
            ((1 / 2 : ℂ) * (t : ℂ) - S) := by rw [hsign, pow_succ]; ring
      _ = (-1 : ℂ) ^ (k + 1) * Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ)) *
            ((1 / 2 : ℂ) * (t : ℂ) -
              (S + (-1 : ℂ) ^ k * (t : ℂ) * (1 + (k : ℂ) ^ 2 * (t : ℂ)) *
                Complex.exp ((1 / 2 : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)))) := by ring

/-- Zero-index case of Proposition 4.3 (`\label{prop:phi2}`, `paperR1.tex` line 633):
$\varphi_2(0, t) = \frac{1}{2}t$. -/
theorem genLogisticNormalIntegral_two_grid_zero {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 2 ((0 : ℕ) * (t : ℂ)) t = (t : ℂ) / 2 := by
  simpa using genLogisticNormalIntegral_two_at_zero ht

/-- Repaired negative-$k$ reflection identity of Proposition 4.3 (`\label{prop:phi2}`,
`paperR1.tex` line 638) for all integers $k \in \mathbb{Z}$ and $t > 0$:
$$\varphi_2(-kt, t) = e^{(k + \frac{1}{2})t}\varphi_2((k + 1)t, t).$$
Note: `paperR1.tex` line 638 prints a leading minus sign, whereas even parity `\label{parity}`
gives a plus sign (see `Papers/arxiv-2607.07889/README.md` and
`Papers.«arxiv-2607.07889».Errata`). -/
theorem genLogisticNormalIntegral_two_neg_grid {t : ℝ} (ht : 0 < t) (k : ℤ) :
    genLogisticNormalIntegral 2 (-(k : ℂ) * (t : ℂ)) t =
      Complex.exp (((k : ℂ) + 1 / 2) * (t : ℂ)) *
        genLogisticNormalIntegral 2 (((k : ℂ) + 1) * (t : ℂ)) t := by
  have h := genLogisticNormalIntegral_neg_even_eq_exp_mul ⟨1, rfl⟩ ht ((k : ℂ) * (t : ℂ))
  have h1 : -((k : ℂ) * (t : ℂ)) = -(k : ℂ) * (t : ℂ) := by ring
  have h2 : (k : ℂ) * (t : ℂ) + (1 / 2 : ℂ) * (t : ℂ) = ((k : ℂ) + 1 / 2) * (t : ℂ) := by ring
  have h3 : (k : ℂ) * (t : ℂ) + (t : ℂ) = ((k : ℂ) + 1) * (t : ℂ) := by ring
  rw [h1, h2, h3] at h
  exact h

/-- Natural-number specialization of the repaired negative-$k$ reflection identity of
Proposition 4.3 (`\label{prop:phi2}`, `paperR1.tex` line 638). -/
theorem genLogisticNormalIntegral_two_neg_grid_nat {t : ℝ} (ht : 0 < t) (k : ℕ) :
    genLogisticNormalIntegral 2 (-(k : ℂ) * (t : ℂ)) t =
      Complex.exp (((k : ℂ) + 1 / 2) * (t : ℂ)) *
        genLogisticNormalIntegral 2 (((k : ℂ) + 1) * (t : ℂ)) t := by
  simpa using genLogisticNormalIntegral_two_neg_grid ht (k : ℤ)

/-- Explicit evaluation from Proposition 4.3 (`paperR1.tex` line 642, $k = 1$):
$\varphi_2(t, t) = \frac{1}{2} t e^{-\frac{1}{2}t}$. -/
theorem genLogisticNormalIntegral_two_one_mul {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 2 (t : ℂ) t =
      (1 / 2 : ℂ) * (t : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) := by
  have h := genLogisticNormalIntegral_two_grid ht 1
  simp only [Nat.cast_one, one_mul, pow_one, one_pow, mul_one, Finset.sum_range_one,
    Nat.cast_zero, pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero, mul_zero, Complex.exp_zero] at h
  rw [h]; ring

/-- Explicit evaluation from Proposition 4.3 (`paperR1.tex` line 643, $k = 2$):
$\varphi_2(2t, t) = t(1 + t)e^{-\frac{3}{2}t} - \frac{1}{2}t e^{-2t}$. -/
theorem genLogisticNormalIntegral_two_two_mul {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 2 (2 * (t : ℂ)) t =
      (t : ℂ) * (1 + (t : ℂ)) * Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) -
        (1 / 2 : ℂ) * (t : ℂ) * Complex.exp (-2 * (t : ℂ)) := by
  have h := genLogisticNormalIntegral_two_grid ht 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have he2 : -(1 / 2 : ℂ) * ((2 : ℕ) : ℂ) ^ 2 * (t : ℂ) = -2 * (t : ℂ) := by norm_num
  have he1 :
      Complex.exp (-2 * (t : ℂ)) * Complex.exp ((1 / 2 : ℂ) * (t : ℂ)) =
        Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [he2] at h
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, one_pow, one_mul,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    mul_zero, Complex.exp_zero] at h
  rw [h]
  linear_combination (t : ℂ) * (1 + (t : ℂ)) * he1

/-! ### Proposition 4.4: Exact Grid Evaluations for $\varphi_3$ (`\label{prop:phi3}`) -/

/-- Exact evaluation of $\varphi_3((k + \frac{1}{2})t, t)$ for $k \in \mathbb{N}$ and $t > 0$
(Proposition 4.4, `\label{prop:phi3}`, `paperR1.tex` lines 646–653):
$$\varphi_3\Big((k + \tfrac{1}{2})t, t\Big) = \frac{1}{8}(-1)^{k+1}e^{-\frac{1}{2}k(k+1)t}
\sum_{j=0}^{k-1} (-1)^j t^2 (1 + 2j)\bigl(12 + t + 4tj(j + 1)\bigr)e^{\frac{1}{2}j(j+1)t}.$$ -/
theorem genLogisticNormalIntegral_three_grid {t : ℝ} (ht : 0 < t) (k : ℕ) :
    genLogisticNormalIntegral 3 (((k : ℂ) + 1 / 2) * (t : ℂ)) t =
      (1 / 8 : ℂ) * (-1 : ℂ) ^ (k + 1) *
        Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ)) *
        ∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ j * (t : ℂ) ^ 2 * (1 + 2 * (j : ℂ)) *
            (12 + (t : ℂ) + 4 * (t : ℂ) * (j : ℂ) * ((j : ℂ) + 1)) *
            Complex.exp ((1 / 2 : ℂ) * (j : ℂ) * ((j : ℂ) + 1) * (t : ℂ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact genLogisticNormalIntegral_three_at_half_mul ht
  | succ k ih =>
    have harg : (((k + 1 : ℕ) : ℂ) + 1 / 2) * (t : ℂ) =
        (((k : ℂ) + 1 / 2) * (t : ℂ)) + (t : ℂ) := by push_cast; ring
    rw [harg, genLogisticNormalIntegral_rec 3 ht (((k : ℂ) + 1 / 2) * (t : ℂ)),
      gaussianMoment_three ht (((k : ℂ) + 1 / 2) * (t : ℂ)), ih, Finset.sum_range_succ]
    have hexp_pref : Complex.exp (-(((k : ℂ) + 1 / 2) * (t : ℂ)) - (1 / 2 : ℂ) * (t : ℂ)) =
        Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) := by congr 1; ring
    have hexp_step :
        Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ)) =
          Complex.exp
            (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + 1) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_cancel :
        Complex.exp
            (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + 1) * (t : ℂ)) *
            Complex.exp ((1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ)) =
          Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsign : (-1 : ℂ) ^ (k + 1 + 1) * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add]
      have heven : Even (k + 1 + 1 + k) := ⟨k + 1, by omega⟩
      exact heven.neg_one_pow
    have hpoly :
        (((k : ℂ) + 1 / 2) * (t : ℂ)) ^ 3 +
            3 * (((k : ℂ) + 1 / 2) * (t : ℂ)) * (t : ℂ) =
          (1 / 8 : ℂ) * (t : ℂ) ^ 2 * (1 + 2 * (k : ℂ)) *
            (12 + (t : ℂ) + 4 * (t : ℂ) * (k : ℂ) * ((k : ℂ) + 1)) := by ring
    rw [hexp_pref, hpoly]
    set S := ∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ j * (t : ℂ) ^ 2 * (1 + 2 * (j : ℂ)) *
        (12 + (t : ℂ) + 4 * (t : ℂ) * (j : ℂ) * ((j : ℂ) + 1)) *
        Complex.exp ((1 / 2 : ℂ) * (j : ℂ) * ((j : ℂ) + 1) * (t : ℂ))
    set E := Complex.exp (-(1 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + 1) * (t : ℂ))
    calc Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
          ((1 / 8 : ℂ) * (t : ℂ) ^ 2 * (1 + 2 * (k : ℂ)) *
              (12 + (t : ℂ) + 4 * (t : ℂ) * (k : ℂ) * ((k : ℂ) + 1)) -
            (1 / 8 : ℂ) * (-1 : ℂ) ^ (k + 1) *
              Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ)) * S)
        = (1 / 8 : ℂ) * Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
            ((t : ℂ) ^ 2 * (1 + 2 * (k : ℂ)) *
              (12 + (t : ℂ) + 4 * (t : ℂ) * (k : ℂ) * ((k : ℂ) + 1))) -
          (1 / 8 : ℂ) * (-1 : ℂ) ^ (k + 1) *
            (Complex.exp (-((k : ℂ) + 1) * (t : ℂ)) *
              Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ))) * S := by ring
      _ = (1 / 8 : ℂ) * (E * Complex.exp ((1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ))) *
            ((t : ℂ) ^ 2 * (1 + 2 * (k : ℂ)) *
              (12 + (t : ℂ) + 4 * (t : ℂ) * (k : ℂ) * ((k : ℂ) + 1))) -
          (1 / 8 : ℂ) * (-1 : ℂ) ^ (k + 1) * E * S := by rw [hexp_step, hexp_cancel]
      _ = (1 / 8 : ℂ) * ((-1 : ℂ) ^ (k + 1 + 1) * (-1 : ℂ) ^ k) *
            (E * Complex.exp ((1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ))) *
            ((t : ℂ) ^ 2 * (1 + 2 * (k : ℂ)) *
              (12 + (t : ℂ) + 4 * (t : ℂ) * (k : ℂ) * ((k : ℂ) + 1))) +
          (1 / 8 : ℂ) * (-1 : ℂ) ^ (k + 1 + 1) * E * S := by rw [hsign, pow_succ]; ring
      _ = (1 / 8 : ℂ) * (-1 : ℂ) ^ (k + 1 + 1) * E *
            (S + (-1 : ℂ) ^ k * (t : ℂ) ^ 2 * (1 + 2 * (k : ℂ)) *
              (12 + (t : ℂ) + 4 * (t : ℂ) * (k : ℂ) * ((k : ℂ) + 1)) *
              Complex.exp ((1 / 2 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) * (t : ℂ))) := by ring

/-- Zero-index case of Proposition 4.4 (`\label{prop:phi3}`, `paperR1.tex` line 652):
$\varphi_3(\frac{1}{2}t, t) = 0$. -/
theorem genLogisticNormalIntegral_three_grid_zero {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 3 (((0 : ℕ) + 1 / 2 : ℂ) * (t : ℂ)) t = 0 := by
  simpa using genLogisticNormalIntegral_three_grid ht 0

/-- Negative-$k$ reflection identity of Proposition 4.4 (`\label{prop:phi3}`, `paperR1.tex`
line 656) for all integers $k \in \mathbb{Z}$ and $t > 0$:
$$\varphi_3\Big((-k + \tfrac{1}{2})t, t\Big) =
  -e^{kt}\varphi_3\Big((k + \tfrac{1}{2})t, t\Big).$$ -/
theorem genLogisticNormalIntegral_three_neg_grid {t : ℝ} (ht : 0 < t) (k : ℤ) :
    genLogisticNormalIntegral 3 ((-(k : ℂ) + 1 / 2) * (t : ℂ)) t =
      -Complex.exp ((k : ℂ) * (t : ℂ)) *
        genLogisticNormalIntegral 3 (((k : ℂ) + 1 / 2) * (t : ℂ)) t :=
  genLogisticNormalIntegral_odd_neg_half_grid ⟨1, rfl⟩ ht (k : ℂ)

/-- Natural-number specialization of the negative-$k$ reflection identity of Proposition 4.4
(`\label{prop:phi3}`, `paperR1.tex` line 656). -/
theorem genLogisticNormalIntegral_three_neg_grid_nat {t : ℝ} (ht : 0 < t) (k : ℕ) :
    genLogisticNormalIntegral 3 ((-(k : ℂ) + 1 / 2) * (t : ℂ)) t =
      -Complex.exp ((k : ℂ) * (t : ℂ)) *
        genLogisticNormalIntegral 3 (((k : ℂ) + 1 / 2) * (t : ℂ)) t :=
  genLogisticNormalIntegral_odd_neg_half_grid ⟨1, rfl⟩ ht (k : ℂ)

/-- Explicit evaluation from Proposition 4.4 (`paperR1.tex` line 660, $k = 1$):
$\varphi_3(\frac{3}{2}t, t) = \frac{1}{8} t^2 e^{-t} (t + 12)$. -/
theorem genLogisticNormalIntegral_three_three_halves {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 3 ((3 / 2 : ℂ) * (t : ℂ)) t =
      (1 / 8 : ℂ) * (t : ℂ) ^ 2 * Complex.exp (-(t : ℂ)) * ((t : ℂ) + 12) := by
  have h := genLogisticNormalIntegral_three_grid ht 1
  have harg : (((1 : ℕ) : ℂ) + 1 / 2) * (t : ℂ) = (3 / 2 : ℂ) * (t : ℂ) := by norm_num
  rw [harg] at h
  rw [h, Finset.sum_range_one]
  have he1 : -(1 / 2 : ℂ) * ((1 : ℂ) + 1) * (t : ℂ) = -(t : ℂ) := by ring
  simp only [Nat.cast_one, Nat.cast_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero,
    Complex.exp_zero, mul_one, he1]
  ring

/-- Exact evaluation from Proposition 4.4 at $k = 2$:
$\varphi_3(\frac{5}{2}t, t) = -\frac{1}{8}t^2(12 + t)e^{-3t} + \frac{3}{8}t^2(12 + 9t)e^{-2t}$.
Note: the remark at `paperR1.tex` line 661 prints the second term as $3t^2(12 + 9t)e^{-t}$,
omitting the factor $\frac{1}{8}$ and writing $e^{-t}$ instead of $e^{-2t}$ (see
`Papers/arxiv-2607.07889/README.md` and `Papers.«arxiv-2607.07889».Errata`). -/
theorem genLogisticNormalIntegral_three_five_halves {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 3 ((5 / 2 : ℂ) * (t : ℂ)) t =
      -(1 / 8 : ℂ) * (t : ℂ) ^ 2 * (12 + (t : ℂ)) * Complex.exp (-3 * (t : ℂ)) +
        (3 / 8 : ℂ) * (t : ℂ) ^ 2 * (12 + 9 * (t : ℂ)) * Complex.exp (-2 * (t : ℂ)) := by
  have h := genLogisticNormalIntegral_three_grid ht 2
  have harg : (((2 : ℕ) : ℂ) + 1 / 2) * (t : ℂ) = (5 / 2 : ℂ) * (t : ℂ) := by norm_num
  rw [harg] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  have he3 : -(1 / 2 : ℂ) * (2 : ℂ) * ((2 : ℂ) + 1) * (t : ℂ) = -3 * (t : ℂ) := by ring
  have he1 : (1 / 2 : ℂ) * ((1 : ℂ) + 1) * (t : ℂ) = (t : ℂ) := by ring
  have he2 : Complex.exp (-3 * (t : ℂ)) * Complex.exp (t : ℂ) = Complex.exp (-2 * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, one_mul, mul_zero,
    zero_mul, add_zero, Complex.exp_zero, mul_one, he3, he1]
  linear_combination (3 / 8 : ℂ) * (t : ℂ) ^ 2 * (12 + 9 * (t : ℂ)) * he2

/-! ### Section 6 Footnote: Linear Interpolation Error Bound (`paperR1.tex` lines 966–969) -/

/-- Linear interpolation $\bar{f}(x)$ of a real function $f$ from its values at the endpoints
$a$ and $b$:
$$\bar{f}(x) = f(a) + \frac{f(b) - f(a)}{b - a}(x - a).$$ -/
@[expose] def linearInterp (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  f a + (f b - f a) / (b - a) * (x - a)

/-- Function-level unfolding of `linearInterp`. -/
theorem linearInterp_def (f : ℝ → ℝ) (a b : ℝ) :
    linearInterp f a b = fun x ↦ f a + (f b - f a) / (b - a) * (x - a) := rfl

/-- Linear interpolation agrees with $f$ at the left endpoint $a$. -/
@[simp] theorem linearInterp_left (f : ℝ → ℝ) (a b : ℝ) : linearInterp f a b a = f a := by
  simp [linearInterp]

/-- Linear interpolation agrees with $f$ at the right endpoint $b$ whenever $a \ne b$. -/
@[simp] theorem linearInterp_right (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    linearInterp f a b b = f b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [linearInterp, div_mul_cancel₀ _ hba, add_sub_cancel]

/-- Quadratic error bound for linear interpolation (`paperR1.tex` Section 6 footnote, lines
966–969): if $f$ is continuous on $[a, b]$ and twice differentiable on $(a, b)$ with
$|f''(y)| \le M_2$ for all $y \in (a, b)$, then for every $x \in [a, b]$,
$$|\bar{f}(x) - f(x)| \le \frac{1}{8} M_2 (b - a)^2.$$ -/
theorem linearInterp_error_bound {f f' f'' : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ y ∈ Set.Ioo a b, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Ioo a b, HasDerivAt f' (f'' y) y)
    (hM₂ : ∀ y ∈ Set.Ioo a b, |f'' y| ≤ M₂)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |linearInterp f a b x - f x| ≤ (1 / 8 : ℝ) * M₂ * (b - a) ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ := by
    have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    exact (abs_nonneg (f'' ((a + b) / 2))).trans (hM₂ _ hm)
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [linearInterp_left, sub_self, abs_zero]
    positivity
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · rw [linearInterp_right f hab.ne, sub_self, abs_zero]
    positivity
  let C : ℝ := (f x - linearInterp f a b x) / ((x - a) * (x - b))
  let g : ℝ → ℝ := fun y ↦ f y - linearInterp f a b y - C * (y - a) * (y - b)
  let g' : ℝ → ℝ := fun y ↦ f' y - (f b - f a) / (b - a) - C * (2 * y - a - b)
  have hga : g a = 0 := by simp [g]
  have hgb : g b = 0 := by simp [g, linearInterp_right f hab.ne]
  have hgx : g x = 0 := by
    have hden : (x - a) * (x - b) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    dsimp only [g, C]
    have hmul : (f x - linearInterp f a b x) / ((x - a) * (x - b)) * (x - a) * (x - b) =
        f x - linearInterp f a b x := by
      rw [mul_assoc, div_mul_cancel₀ _ hden]
    linarith
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine (hf_cont.sub ?_).sub ?_
    · exact (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (continuous_id.sub continuous_const)).continuousOn
  have hg_deriv : ∀ y ∈ Set.Ioo a b, HasDerivAt g (g' y) y := by
    intro y hy
    have hlin : HasDerivAt (linearInterp f a b) ((f b - f a) / (b - a)) y := by
      rw [linearInterp_def]
      have h1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 y := (hasDerivAt_id y).sub_const a
      simpa only [mul_one] using (h1.const_mul ((f b - f a) / (b - a))).const_add (f a)
    have hquad : HasDerivAt (fun u : ℝ ↦ C * (u - a) * (u - b)) (C * (2 * y - a - b)) y := by
      have h1 : HasDerivAt (fun u : ℝ ↦ C * (u - a)) C y := by
        simpa using ((hasDerivAt_id y).sub_const a).const_mul C
      have h2 : HasDerivAt (fun u : ℝ ↦ u - b) 1 y := (hasDerivAt_id y).sub_const b
      convert h1.mul h2 using 1
      ring
    exact ((hf' y hy).sub hlin).sub hquad
  obtain ⟨c₁, hc₁, hgc₁⟩ := exists_hasDerivAt_eq_zero hax
    (hg_cont.mono (Set.Icc_subset_Icc_right hxb.le)) (by rw [hga, hgx])
    (fun y hy ↦ hg_deriv y ⟨hy.1, hy.2.trans hxb⟩)
  obtain ⟨c₂, hc₂, hgc₂⟩ := exists_hasDerivAt_eq_zero hxb
    (hg_cont.mono (Set.Icc_subset_Icc_left hax.le)) (by rw [hgx, hgb])
    (fun y hy ↦ hg_deriv y ⟨hax.trans hy.1, hy.2⟩)
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hg'_deriv : ∀ y ∈ Set.Ioo a b, HasDerivAt g' (f'' y - 2 * C) y := by
    intro y hy
    have h1 : HasDerivAt (fun u : ℝ ↦ C * (2 * u - a - b)) (2 * C) y := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - a - b) 2 y := by
        simpa using (((hasDerivAt_id y).const_mul 2).sub_const a).sub_const b
      convert hlin.const_mul C using 1
      ring
    exact ((hf'' y hy).sub_const ((f b - f a) / (b - a))).sub h1
  have hg'_cont : ContinuousOn g' (Set.Icc c₁ c₂) := fun y hy ↦
    (hg'_deriv y ⟨hc₁.1.trans_le hy.1, hy.2.trans_lt hc₂.2⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_zero hc₁₂ hg'_cont (by rw [hgc₁, hgc₂])
    (fun y hy ↦ hg'_deriv y ⟨hc₁.1.trans hy.1, hy.2.trans hc₂.2⟩)
  have hξ_mem : ξ ∈ Set.Ioo a b := ⟨hc₁.1.trans hξ.1, hξ.2.trans hc₂.2⟩
  have hC : C = f'' ξ / 2 := by linarith
  have herr : linearInterp f a b x - f x = (f'' ξ / 2) * ((x - a) * (b - x)) := by
    have hden : (x - a) * (x - b) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have hCdef : f x - linearInterp f a b x = C * ((x - a) * (x - b)) := by
      dsimp only [C]
      rw [div_mul_cancel₀ _ hden]
    rw [hC] at hCdef
    linarith
  have hprod_nonneg : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith) (by linarith)
  have hprod_le : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((x - a) - (b - x))]
  rw [herr, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg hprod_nonneg]
  calc |f'' ξ| / 2 * ((x - a) * (b - x))
      ≤ M₂ / 2 * ((b - a) ^ 2 / 4) := by
        exact mul_le_mul (div_le_div_of_nonneg_right (hM₂ ξ hξ_mem) (by norm_num))
          hprod_le hprod_nonneg (by positivity)
    _ = (1 / 8 : ℝ) * M₂ * (b - a) ^ 2 := by ring

end Papers.arxiv_2607_07889
