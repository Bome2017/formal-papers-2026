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

public import «Papers».arxiv_2607_07889.ThetaSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Symmetric Series Truncations, Trapezoidal Quadrature, and Recursion Error Bounds

This module formalizes Section 6 (`\label{sec:6}`) and Appendix C (`\label{sec:C}`) of Pirjol
(2026):

1. **Symmetric finite truncations** (Definition 6.1, `\label{def:trunc}`, `\label{PoissonTheta4N}`,
   `\label{PoissonTheta2N}`) of the two Poisson-resummed theta series for $g(z, t)$, together
   with proofs that every truncated sum preserves the evenness $z \mapsto -z$ of the infinite
   series (Eqs. 47–49).
2. **Trapezoidal quadrature benchmark** (Eq. (50), `\label{Trapez}`): finite and infinite
   trapezoidal rules for $g(z, t)$ with repaired denominator $\cosh(h k / 2)$, summability, the
   exact Poisson-summation exponential error bound in $(t, h)$, its specializations to $h = 1/10$,
   $t > 1$ ($\le 10^{-42}$ and $\le 10^{-50}$), and the finite-truncation error bound.
3. **Bidirectional error propagation under recursion** (Proposition 6.1, `\label{properr}`,
   `\label{errbound}`): forward and backward two-term recursions (`\label{Mordell2g}`), the
   bidirectional extension `primitiveCellExtension` from $[-t/2, t/2]$ to all $z \in \mathbb{R}$,
   exactness and `sSup` / uniform error bounds
   $|\Delta g(z, t)| \le \min(\varepsilon e^{-\frac{1}{2t}z^2 + \frac{1}{8}t}, \varepsilon)$,
   and the general theorem `mordell2g_extension_error_bound` for any solution of Eq. (`Mordell2g`).
4. **Algorithm 1** (`\label{alg:1}`, `\label{LNalgo}`, Appendix C): exactness when fed exact
   primitive-cell values and the global uniform/Gaussian tail error bound.

## Main declarations

- `Papers.«arxiv-2607.07889».truncatedTheta4Sum1`, `truncatedTheta4Sum2`,
  `coshGaussianIntegralApproxTheta4`, `truncatedTheta4Sum1_neg`, `truncatedTheta4Sum2_neg`,
  `truncatedTheta4Sum2_eq_cos`: Definition 6.1(i) (`\label{PoissonTheta4N}`).
- `Papers.«arxiv-2607.07889».truncatedTheta2Sum3`, `truncatedTheta2Sum4`,
  `coshGaussianIntegralApproxTheta2`, `truncatedTheta2Sum3_neg`, `truncatedTheta2Sum3_eq_cos`,
  `truncatedTheta2Sum4_neg`: Definition 6.1(ii) (`\label{PoissonTheta2N}`).
- `Papers.«arxiv-2607.07889».coshGaussianIntegralTrapezoidalTerm`,
  `coshGaussianIntegralTrapezoidal`, `coshGaussianIntegralTrapezoidalInf`,
  `coshGaussianIntegralRealTrapezoidalTerm`, `coshGaussianIntegralRealTrapezoidal`,
  `coshGaussianIntegralRealTrapezoidalInf`, `summable_coshGaussianIntegralTrapezoidalTerm`,
  `summable_coshGaussianIntegralRealTrapezoidalTerm`,
  `coshGaussianIntegralReal_trapezoidalInf_error_le`,
  `coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth`,
  `coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth_tight`, and
  `coshGaussianIntegralReal_trapezoidal_error_bound`: Eq. (50) (`\label{Trapez}`).
- `Papers.«arxiv-2607.07889».forwardRecursionSteps`, `forwardRecursionSteps_eq_exact`,
  `forwardRecursionSteps_error_identity`, `forwardRecursionSteps_error_bound`,
  `forwardRecursionSteps_error_le_initial`, `backwardRecursionSteps`,
  `backwardRecursionSteps_eq_exact`, `backwardRecursionSteps_error_identity`,
  `backwardRecursionSteps_error_bound`, `backwardRecursionSteps_error_le_initial`,
  `primitiveCellReduce`, `primitiveCellExtension`, `primitiveCellExtension_eq_of_mem`,
  `primitiveCellExtension_eq_of_exact`, `primitiveCellExtension_error_bound`,
  `primitiveCellExtension_error_bound_sSup`, `mordell2g_eq_primitiveCellExtension`, and
  `mordell2g_extension_error_bound`: Proposition 6.1 (`\label{properr}`, `\label{errbound}`).
- `Papers.«arxiv-2607.07889».coshGaussianIntegralAlgorithm`,
  `coshGaussianIntegralAlgorithm_eq_of_exact`, and
  `coshGaussianIntegralAlgorithm_error_bound`: Appendix C Algorithm 1
  (`\label{alg:1}`, `\label{LNalgo}`).

## Source correspondence

- `paperR1.tex`, Section 6 (`\label{sec:6}`, `\label{def:trunc}`,
  `\label{PoissonTheta4N}`, `\label{PoissonTheta2N}`, `\label{Trapez}`, `\label{properr}`,
  `\label{errbound}`, lines 773–895) and Appendix C (`\label{sec:C}`, `\label{alg:1}`,
  `\label{LNalgo}`, lines 1250–1295).

## Source notes

- In Definition 6.1(i) (line 785), the numerator of the second truncated sum $S_2(z, q_1; N)$ is
  printed as $q^{n^2 + n}$ while the denominator has $1 + q_1^{2n}$; matching Eq.
  (`\label{PoissonTheta4}`), `truncatedTheta4Sum2` uses $q_1 = e^{-2\pi^2/t}$ in both numerator
  and denominator.
- In Section 6, Eq. (50) (`\label{Trapez}`, lines 849–855), the integrand denominator is printed as
  $\cosh(h k z / 2)$ rather than $\cosh(h k / 2)$, and the $h$-only bound $|E(h)| \le 10^{-42}$
  at $h = 0.1$, $t > 1$ governs the infinite trapezoidal rule $\sum_{k=-\infty}^\infty$
  (`coshGaussianIntegralRealTrapezoidalInf`), whereas the finite truncation $\sum_{k=-N_q}^{N_q}$
  (`coshGaussianIntegralRealTrapezoidal`) incurs an additional omitted-tail error over
  $|k| > N_q$. See `Papers/arxiv-2607.07889/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology FourierTransform

/-! ### Definition 6.1: Symmetric Truncations of the Poisson Theta Series -/

/-- The first truncated sum in Definition 6.1(i) (`\label{def:trunc}`):
$$S_1(z, q; N) := \sum_{n=-(N-1)}^N (-1)^n e^{(n - \frac{1}{2})z}
\frac{q^{n^2 - \frac{1}{4}}}{1 - q^{2n - 1}}, \qquad q = e^{-\frac{1}{2}t}.$$ -/
def truncatedTheta4Sum1 (z : ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
    (-1 : ℂ) ^ n * Complex.exp (((n : ℂ) - 1 / 2) * z) *
      (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 - 1 / 4)) /
        (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ) - 1))))

/-- The second truncated sum in Definition 6.1(i) (`\label{def:trunc}`):
$$S_2(z, q_1; N) := \sum_{n=-N}^N \exp\left(\frac{2\pi i n z}{t}\right)
\frac{q_1^{n^2 + n}}{1 + q_1^{2n}}, \qquad q_1 = e^{-\frac{2\pi^2}{t}}.$$ -/
def truncatedTheta4Sum2 (z : ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    Complex.exp (2 * Real.pi * I * (n : ℂ) * z / (t : ℂ)) *
      (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
        (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))

/-- Truncated $\vartheta_4$-series approximation $g_N^{(4)}(z, t)$ defined by
$$\vartheta_4\left(\frac{i}{2}z, \frac{it}{2\pi}\right) g_N^{(4)}(z, t)
= 2 S_1(z, q; N) + \frac{4\pi}{t} S_2(z, q_1; N)$$
(Definition 6.1(i), `\label{PoissonTheta4N}`). -/
def coshGaussianIntegralApproxTheta4 (z : ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  (2 * truncatedTheta4Sum1 z t N +
      (4 * Real.pi / (t : ℂ)) * truncatedTheta4Sum2 z t N) /
    jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi))

/-- The first truncated sum in Definition 6.1(ii) (`\label{def:trunc}`):
$$S_3(z, q_1; N) := \sum_{n=-(N-1)}^N (-1)^n e^{-\frac{2\pi i}{t}(n - \frac{1}{2})z}
\frac{q_1^{n^2 - \frac{1}{4}}}{1 - q_1^{2n - 1}}, \qquad q_1 = e^{-\frac{2\pi^2}{t}}.$$ -/
def truncatedTheta2Sum3 (z : ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
    (-1 : ℂ) ^ n *
      Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
      (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
        (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))

/-- The second truncated sum in Definition 6.1(ii) (`\label{def:trunc}`):
$$S_4(z, q; N) := \sum_{n=-N}^N e^{nz} \frac{q^{n^2 + n}}{1 + q^{2n}},
\qquad q = e^{-\frac{1}{2}t}.$$ -/
def truncatedTheta2Sum4 (z : ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    Complex.exp ((n : ℂ) * z) *
      (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
        (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))

/-- Truncated $\vartheta_2$-series approximation $g_N^{(2)}(z, t)$ defined by
$$\vartheta_2\left(\frac{i}{2}z, \frac{it}{2\pi}\right) g_N^{(2)}(z, t)
= \frac{4\pi}{t} S_3(z, q_1; N) + 2 S_4(z, q; N)$$
(Definition 6.1(ii), `\label{PoissonTheta2N}`). -/
def coshGaussianIntegralApproxTheta2 (z : ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ((4 * Real.pi / (t : ℂ)) * truncatedTheta2Sum3 z t N +
      2 * truncatedTheta2Sum4 z t N) /
    jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi))

/-! ### Evenness and Cosine Representations of the Truncated Sums -/

private lemma zpow_neg_one_one_sub (m : ℤ) :
    (-1 : ℂ) ^ (1 - m) = -((-1 : ℂ) ^ m) := by
  have h1 : (1 - m : ℤ) = 1 + (-m) := by ring
  have hinv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
    rw [← inv_zpow, inv_neg, inv_one]
  rw [h1, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, zpow_neg, hinv]
  ring

private lemma ratio_odd_one_sub (a : ℂ) (m : ℤ) :
    Complex.exp (a * ((1 - (m : ℂ)) ^ 2 - 1 / 4)) /
        (1 - Complex.exp (a * (1 - 2 * (m : ℂ)))) =
      -(Complex.exp (a * ((m : ℂ) ^ 2 - 1 / 4)) /
        (1 - Complex.exp (a * (2 * (m : ℂ) - 1)))) := by
  have hstep : Complex.exp (a * ((1 - (m : ℂ)) ^ 2 - 1 / 4)) =
      Complex.exp (a * ((m : ℂ) ^ 2 - 1 / 4)) * Complex.exp (a * (1 - 2 * (m : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hmul : Complex.exp (a * (1 - 2 * (m : ℂ))) *
      Complex.exp (a * (2 * (m : ℂ) - 1)) = 1 := by
    rw [← Complex.exp_add, show a * (1 - 2 * (m : ℂ)) + a * (2 * (m : ℂ) - 1) = 0 by ring,
      Complex.exp_zero]
  have hden : 1 - Complex.exp (a * (1 - 2 * (m : ℂ))) =
      -Complex.exp (a * (1 - 2 * (m : ℂ))) * (1 - Complex.exp (a * (2 * (m : ℂ) - 1))) := by
    linear_combination -hmul
  rw [hstep, hden]; field_simp [Complex.exp_ne_zero (a * (1 - 2 * (m : ℂ)))]

private lemma ratio_even_neg (a : ℂ) (n : ℤ) :
    Complex.exp (a * ((-(n : ℂ)) ^ 2 + -(n : ℂ))) /
        (1 + Complex.exp (a * (2 * (-(n : ℂ))))) =
      Complex.exp (a * ((n : ℂ) ^ 2 + (n : ℂ))) /
        (1 + Complex.exp (a * (2 * (n : ℂ)))) := by
  have hnum : Complex.exp (a * ((n : ℂ) ^ 2 + (n : ℂ))) =
      Complex.exp (a * ((-(n : ℂ)) ^ 2 + -(n : ℂ))) * Complex.exp (a * (2 * (n : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hmul : Complex.exp (a * (2 * (n : ℂ))) *
      Complex.exp (a * (2 * (-(n : ℂ)))) = 1 := by
    rw [← Complex.exp_add, show a * (2 * (n : ℂ)) + a * (2 * (-(n : ℂ))) = 0 by ring,
      Complex.exp_zero]
  have hden : 1 + Complex.exp (a * (2 * (n : ℂ))) =
      Complex.exp (a * (2 * (n : ℂ))) * (1 + Complex.exp (a * (2 * (-(n : ℂ))))) := by
    linear_combination -hmul
  rw [hnum, hden]; field_simp [Complex.exp_ne_zero (a * (2 * (n : ℂ)))]

/-- Evenness $S_1(-z, q; N) = S_1(z, q; N)$ via the involution $m = 1 - n$
(Section 6, Eq. (48)). -/
theorem truncatedTheta4Sum1_neg (z : ℂ) (t : ℝ) (N : ℕ) :
    truncatedTheta4Sum1 (-z) t N = truncatedTheta4Sum1 z t N := by
  unfold truncatedTheta4Sum1
  refine Finset.sum_bij (fun n _ ↦ 1 - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    have harg : (((n : ℂ) - 1 / 2) * (-z)) = ((1 - (n : ℂ)) - 1 / 2) * z := by ring
    have hratio := ratio_odd_one_sub (-(1 / 2 : ℂ) * (t : ℂ)) n
    have hrat_arg :
        -(1 / 2 : ℂ) * (t : ℂ) * (2 * (1 - (n : ℂ)) - 1) =
          -(1 / 2 : ℂ) * (t : ℂ) * (1 - 2 * (n : ℂ)) := by ring
    push_cast
    rw [harg, zpow_neg_one_one_sub, hrat_arg, hratio]
    ring

/-- Evenness $S_2(-z, q_1; N) = S_2(z, q_1; N)$ via $n \mapsto -n$ (Section 6, Eq. (47)). -/
theorem truncatedTheta4Sum2_neg (z : ℂ) (t : ℝ) (N : ℕ) :
    truncatedTheta4Sum2 (-z) t N = truncatedTheta4Sum2 z t N := by
  unfold truncatedTheta4Sum2
  refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨-m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    have harg : 2 * Real.pi * I * (n : ℂ) * (-z) / (t : ℂ) =
        2 * Real.pi * I * (-(n : ℂ)) * z / (t : ℂ) := by ring
    have hratio := ratio_even_neg (-(2 * Real.pi ^ 2 / (t : ℂ))) n
    push_cast
    rw [harg, hratio]

/-- Cosine representation of $S_2(z, q_1; N)$ (Definition 6.1(i), Eq. (47)):
$$S_2(z, q_1; N) = \sum_{n=-N}^N \cos\left(\frac{2\pi n z}{t}\right)
\frac{q_1^{n^2 + n}}{1 + q_1^{2n}}.$$ -/
theorem truncatedTheta4Sum2_eq_cos (z : ℂ) (t : ℝ) (N : ℕ) :
    truncatedTheta4Sum2 z t N =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.cos (2 * Real.pi * (n : ℂ) * z / (t : ℂ)) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))) := by
  have hhalf :
      (2 : ℂ) * truncatedTheta4Sum2 z t N =
        truncatedTheta4Sum2 z t N + truncatedTheta4Sum2 (-z) t N := by
    rw [truncatedTheta4Sum2_neg, two_mul]
  have hsum :
      truncatedTheta4Sum2 z t N + truncatedTheta4Sum2 (-z) t N =
        2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.cos (2 * Real.pi * (n : ℂ) * z / (t : ℂ)) *
            (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
              (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))) := by
    unfold truncatedTheta4Sum2
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.cos]
    have he1 : 2 * Real.pi * I * (n : ℂ) * z / (t : ℂ) =
        2 * Real.pi * (n : ℂ) * z / (t : ℂ) * I := by ring
    have he2 : 2 * Real.pi * I * (n : ℂ) * (-z) / (t : ℂ) =
        -(2 * Real.pi * (n : ℂ) * z / (t : ℂ) * I) := by ring
    rw [he1, he2]
    field_simp
  have heq : (2 : ℂ) * truncatedTheta4Sum2 z t N = (2 : ℂ) * _ := hhalf.trans hsum
  exact (mul_eq_mul_left_iff.mp heq).resolve_right two_ne_zero

/-- Evenness $S_3(-z, q_1; N) = S_3(z, q_1; N)$ via the involution $m = 1 - n$
(Section 6, Eq. (49)). -/
theorem truncatedTheta2Sum3_neg (z : ℂ) (t : ℝ) (N : ℕ) :
    truncatedTheta2Sum3 (-z) t N = truncatedTheta2Sum3 z t N := by
  unfold truncatedTheta2Sum3
  refine Finset.sum_bij (fun n _ ↦ 1 - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    have harg : -2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * (-z) =
        -2 * Real.pi * I / (t : ℂ) * ((1 - (n : ℂ)) - 1 / 2) * z := by ring
    have hratio := ratio_odd_one_sub (-(2 * Real.pi ^ 2 / (t : ℂ))) n
    have hrat_arg :
        -(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (1 - (n : ℂ)) - 1) =
          -(2 * Real.pi ^ 2 / (t : ℂ)) * (1 - 2 * (n : ℂ)) := by ring
    push_cast
    rw [harg, zpow_neg_one_one_sub, hrat_arg, hratio]
    ring

/-- Cosine representation of $S_3(z, q_1; N)$ (Definition 6.1(ii), Eq. (49)):
$$S_3(z, q_1; N) = \sum_{n=-(N-1)}^N (-1)^n \cos\left(\frac{2\pi}{t}(n - \frac{1}{2})z\right)
\frac{q_1^{n^2 - \frac{1}{4}}}{1 - q_1^{2n - 1}}.$$ -/
theorem truncatedTheta2Sum3_eq_cos (z : ℂ) (t : ℝ) (N : ℕ) :
    truncatedTheta2Sum3 z t N =
      ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
        (-1 : ℂ) ^ n *
          Complex.cos (2 * Real.pi / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1)))) := by
  have hhalf :
      (2 : ℂ) * truncatedTheta2Sum3 z t N =
        truncatedTheta2Sum3 z t N + truncatedTheta2Sum3 (-z) t N := by
    rw [truncatedTheta2Sum3_neg, two_mul]
  have hsum :
      truncatedTheta2Sum3 z t N + truncatedTheta2Sum3 (-z) t N =
        2 * ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
          (-1 : ℂ) ^ n *
            Complex.cos (2 * Real.pi / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
            (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
              (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1)))) := by
    unfold truncatedTheta2Sum3
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.cos]
    have he1 : -2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z =
        -(2 * Real.pi / (t : ℂ) * ((n : ℂ) - 1 / 2) * z * I) := by ring
    have he2 : -2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * (-z) =
        2 * Real.pi / (t : ℂ) * ((n : ℂ) - 1 / 2) * z * I := by ring
    rw [he1, he2]
    field_simp
    ring
  have heq : (2 : ℂ) * truncatedTheta2Sum3 z t N = (2 : ℂ) * _ := hhalf.trans hsum
  exact (mul_eq_mul_left_iff.mp heq).resolve_right two_ne_zero

/-- Evenness $S_4(-z, q; N) = S_4(z, q; N)$ via $n \mapsto -n$ (Section 6, Eq. (49)). -/
theorem truncatedTheta2Sum4_neg (z : ℂ) (t : ℝ) (N : ℕ) :
    truncatedTheta2Sum4 (-z) t N = truncatedTheta2Sum4 z t N := by
  unfold truncatedTheta2Sum4
  refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨-m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    have harg : (n : ℂ) * (-z) = -(n : ℂ) * z := by ring
    have hratio := ratio_even_neg (-(1 / 2 : ℂ) * (t : ℂ)) n
    push_cast
    rw [harg, hratio]

/-! ### Eq. (50) (`\label{Trapez}`): Trapezoidal Quadrature and Exponential Error Bounds -/

/-- The $k$-th term of the trapezoidal quadrature rule for $g(z, t)$ with step $h$
(Section 6, Eq. (50), `\label{Trapez}`, with repaired denominator $\cosh(h k / 2)$):
$$T_k(z, t, h) := \frac{h}{\sqrt{2\pi t}} e^{-\frac{1}{2t}(z - h k)^2}
\frac{1}{\cosh(h k / 2)}.$$ -/
def coshGaussianIntegralTrapezoidalTerm (z : ℂ) (t h : ℝ) (k : ℤ) : ℂ :=
  (h : ℂ) * ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    Complex.exp (-(1 / (2 * (t : ℂ))) * (z - (h : ℂ) * (k : ℂ)) ^ 2) *
    (Complex.cosh ((h : ℂ) * (k : ℂ) / 2))⁻¹

/-- Finite trapezoidal quadrature approximation (`\label{Trapez}`, Eq. (50)) over
$k \in \{-N_q, \dots, N_q\}$:
$$g_{T, N_q}(z, t, h) := \sum_{k=-N_q}^{N_q} T_k(z, t, h).$$ -/
def coshGaussianIntegralTrapezoidal (z : ℂ) (t h : ℝ) (Nq : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(Nq : ℤ)) (Nq : ℤ), coshGaussianIntegralTrapezoidalTerm z t h k

/-- Infinite trapezoidal quadrature approximation over $k \in \mathbb{Z}$:
$$g_{T, \infty}(z, t, h) := \sum_{k=-\infty}^\infty T_k(z, t, h).$$ -/
def coshGaussianIntegralTrapezoidalInf (z : ℂ) (t h : ℝ) : ℂ :=
  ∑' k : ℤ, coshGaussianIntegralTrapezoidalTerm z t h k

/-- Real-argument $k$-th term of the trapezoidal quadrature rule (`\label{Trapez}`, Eq. (50)). -/
def coshGaussianIntegralRealTrapezoidalTerm (x t h : ℝ) (k : ℤ) : ℝ :=
  h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
    Real.exp (-(1 / (2 * t)) * (x - h * (k : ℝ)) ^ 2) *
    (Real.cosh (h * (k : ℝ) / 2))⁻¹

/-- Real-argument finite trapezoidal quadrature approximation $g_{T, N_q}(x, t, h)$. -/
def coshGaussianIntegralRealTrapezoidal (x t h : ℝ) (Nq : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(Nq : ℤ)) (Nq : ℤ), coshGaussianIntegralRealTrapezoidalTerm x t h k

/-- Real-argument infinite trapezoidal quadrature approximation $g_{T, \infty}(x, t, h)$. -/
def coshGaussianIntegralRealTrapezoidalInf (x t h : ℝ) : ℝ :=
  ∑' k : ℤ, coshGaussianIntegralRealTrapezoidalTerm x t h k

/-- Real-argument cast for `coshGaussianIntegralTrapezoidalTerm`. -/
theorem coshGaussianIntegralTrapezoidalTerm_ofReal (x t h : ℝ) (k : ℤ) :
    coshGaussianIntegralTrapezoidalTerm (x : ℂ) t h k =
      (coshGaussianIntegralRealTrapezoidalTerm x t h k : ℂ) := by
  unfold coshGaussianIntegralTrapezoidalTerm coshGaussianIntegralRealTrapezoidalTerm
  push_cast
  rfl

/-- Real-argument cast for `coshGaussianIntegralTrapezoidal`. -/
theorem coshGaussianIntegralTrapezoidal_ofReal (x t h : ℝ) (Nq : ℕ) :
    coshGaussianIntegralTrapezoidal (x : ℂ) t h Nq =
      (coshGaussianIntegralRealTrapezoidal x t h Nq : ℂ) := by
  unfold coshGaussianIntegralTrapezoidal coshGaussianIntegralRealTrapezoidal
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact coshGaussianIntegralTrapezoidalTerm_ofReal x t h k

/-- Real-argument cast for `coshGaussianIntegralTrapezoidalInf`. -/
theorem coshGaussianIntegralTrapezoidalInf_ofReal (x t h : ℝ) :
    coshGaussianIntegralTrapezoidalInf (x : ℂ) t h =
      (coshGaussianIntegralRealTrapezoidalInf x t h : ℂ) := by
  unfold coshGaussianIntegralTrapezoidalInf coshGaussianIntegralRealTrapezoidalInf
  simp_rw [coshGaussianIntegralTrapezoidalTerm_ofReal]
  exact (Complex.ofReal_tsum _).symm

/-- Nonnegativity of real trapezoidal quadrature terms for $h \ge 0$. -/
lemma coshGaussianIntegralRealTrapezoidalTerm_nonneg (x t : ℝ) {h : ℝ} (hh : 0 ≤ h) (k : ℤ) :
    0 ≤ coshGaussianIntegralRealTrapezoidalTerm x t h k := by
  unfold coshGaussianIntegralRealTrapezoidalTerm
  have hs : 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by positivity
  have he : 0 ≤ Real.exp (-(1 / (2 * t)) * (x - h * (k : ℝ)) ^ 2) := (Real.exp_pos _).le
  have hc : 0 ≤ (Real.cosh (h * (k : ℝ) / 2))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg hh hs) he) hc

private lemma abs_intCast_eq_natAbs (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rcases k with n | n
  · simp
  · simp only [Int.cast_negSucc, Int.natAbs_negSucc]
    rw [abs_neg, abs_of_pos (by positivity)]

private lemma summable_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ ↦ r ^ k.natAbs) := by
  have hnat : Summable (fun n : ℕ ↦ r ^ (n : ℤ).natAbs) := by
    simpa using summable_geometric_of_lt_one hr0 hr1
  have hneg : Summable (fun n : ℕ ↦ r ^ (-(n : ℤ)).natAbs) := by
    simpa using summable_geometric_of_lt_one hr0 hr1
  exact Summable.of_nat_of_neg hnat hneg

/-- Absolute summability of the complex trapezoidal quadrature series for all $z \in \mathbb{C}$
and $t, h \in \mathbb{R}$. -/
theorem summable_coshGaussianIntegralTrapezoidalTerm (z : ℂ) (t h : ℝ) :
    Summable (coshGaussianIntegralTrapezoidalTerm z t h) := by
  by_cases ht : t ≤ 0
  · have hzero : coshGaussianIntegralTrapezoidalTerm z t h = 0 := by
      ext k
      unfold coshGaussianIntegralTrapezoidalTerm
      have hsq : Real.sqrt (2 * Real.pi * t) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
      simp [hsq]
    rw [hzero]
    exact summable_zero
  · push Not at ht
    by_cases hh : h = 0
    · subst hh
      have hzero : coshGaussianIntegralTrapezoidalTerm z t 0 = 0 := by
        ext k
        simp [coshGaussianIntegralTrapezoidalTerm]
      rw [hzero]
      exact summable_zero
    · have hh_pos : 0 < |h| / 2 := div_pos (abs_pos.mpr hh) two_pos
      let r : ℝ := Real.exp (-(|h| / 2))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      let C : ℝ := 2 * |h| * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (z.im ^ 2 / (2 * t))
      refine ((summable_pow_natAbs hr0 hr1).mul_left C).of_norm_bounded fun k ↦ ?_
      unfold coshGaussianIntegralTrapezoidalTerm
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hexp_sq :
          ‖Complex.exp (-(1 / (2 * (t : ℂ))) * (z - (h : ℂ) * (k : ℂ)) ^ 2)‖ ≤
            Real.exp (z.im ^ 2 / (2 * t)) := by
        have heq : (z - (h : ℂ) * (k : ℂ)) ^ 2 = (((h * (k : ℝ) : ℝ) : ℂ) - z) ^ 2 := by
          push_cast; ring
        rw [heq, norm_cexp_neg_sq_div ht]
        have hle1 : Real.exp (-(1 / (2 * t)) * (h * (k : ℝ) - z.re) ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [show 0 < 1 / (2 * t) by positivity, sq_nonneg (h * (k : ℝ) - z.re)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hle1
      have hcosh : ‖(Complex.cosh ((h : ℂ) * (k : ℂ) / 2))⁻¹‖ ≤ 2 * r ^ k.natAbs := by
        have hcast : Complex.cosh ((h : ℂ) * (k : ℂ) / 2) =
            (Real.cosh (h * (k : ℝ) / 2) : ℂ) := by
          push_cast; rfl
        rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
        calc (Real.cosh (h * (k : ℝ) / 2))⁻¹
            ≤ 2 * Real.exp (-|h * (k : ℝ) / 2|) := inv_cosh_le_two_exp_neg_abs _
          _ = 2 * r ^ k.natAbs := by
              congr 1
              dsimp only [r]
              rw [← Real.exp_nat_mul]
              congr 1
              rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_intCast_eq_natAbs]
              ring
      calc |h| * (Real.sqrt (2 * Real.pi * t))⁻¹ *
              ‖Complex.exp (-(1 / (2 * (t : ℂ))) * (z - (h : ℂ) * (k : ℂ)) ^ 2)‖ *
              ‖(Complex.cosh ((h : ℂ) * (k : ℂ) / 2))⁻¹‖
          ≤ |h| * (Real.sqrt (2 * Real.pi * t))⁻¹ *
              Real.exp (z.im ^ 2 / (2 * t)) * (2 * r ^ k.natAbs) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_sq (by positivity))
                hcosh (norm_nonneg _) (by positivity)
        _ = C * r ^ k.natAbs := by dsimp only [C]; ring

/-- Absolute summability of the real trapezoidal quadrature series for all
$x, t, h \in \mathbb{R}$. -/
theorem summable_coshGaussianIntegralRealTrapezoidalTerm (x t h : ℝ) :
    Summable (coshGaussianIntegralRealTrapezoidalTerm x t h) := by
  have hs := Complex.reCLM.summable (summable_coshGaussianIntegralTrapezoidalTerm (x : ℂ) t h)
  refine hs.congr fun k ↦ ?_
  rw [coshGaussianIntegralTrapezoidalTerm_ofReal, Complex.reCLM_apply, Complex.ofReal_re]

private def trapezPhi (x t h : ℝ) (u : ℝ) : ℂ :=
  (h : ℂ) * ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (h : ℂ) * (u : ℂ)) ^ 2) *
    (Complex.cosh ((h : ℂ) * (u : ℂ) / 2))⁻¹

private lemma exp_neg_mul_abs_le_inv_sq {a u : ℝ} (ha : 0 < a) (hu : u ≠ 0) :
    Real.exp (-a * |u|) ≤ (2 / a ^ 2) * |u| ^ (-2 : ℝ) := by
  have hu0 : 0 < |u| := abs_pos.mpr hu
  have hsum : (a * |u|) ^ 2 / 2 ≤ Real.exp (a * |u|) := by
    have hs := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hu0.le) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    nlinarith [sq_nonneg (a * |u|)]
  have hneg : -a * |u| = -(a * |u|) := by ring
  rw [hneg, Real.exp_neg, Real.rpow_neg hu0.le, Real.rpow_two]
  calc (Real.exp (a * |u|))⁻¹
      ≤ ((a * |u|) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hsum
    _ = (2 / a ^ 2) * (|u| ^ 2)⁻¹ := by field_simp [ha.ne', hu0.ne']

private lemma continuous_trapezPhi (x t h : ℝ) : Continuous (trapezPhi x t h) := by
  unfold trapezPhi
  refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun u ↦ ?_)
  have hcast : Complex.cosh ((h : ℂ) * (u : ℂ) / 2) = (Real.cosh (h * u / 2) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

private lemma eventually_cocompact_one_le_abs : ∀ᶠ u : ℝ in cocompact ℝ, 1 ≤ |u| := by
  refine Filter.mem_of_superset (Filter.mem_cocompact.mpr
    ⟨Metric.closedBall (0 : ℝ) 1, isCompact_closedBall (0 : ℝ) 1, fun _ hx ↦ hx⟩) fun u hu ↦ ?_
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu
  exact le_of_not_ge hu

private lemma trapezPhi_isBigO {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (x : ℝ) :
    (trapezPhi x t h) =O[cocompact ℝ] fun u : ℝ ↦ |u| ^ (-2 : ℝ) := by
  let C : ℝ := 2 * h * (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 / (h / 2) ^ 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_cocompact_one_le_abs.mono fun u hu ↦ ?_⟩
  have hu0 : u ≠ 0 := by intro h0; rw [h0, abs_zero] at hu; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
  unfold trapezPhi
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hh.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp_le :
      ‖Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (h : ℂ) * (u : ℂ)) ^ 2)‖ ≤ 1 := by
    have hcast : Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (h : ℂ) * (u : ℂ)) ^ 2) =
        ((Real.exp (-(1 / (2 * t)) * (x - h * u) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [show 0 < 1 / (2 * t) by positivity, sq_nonneg (x - h * u)]
  have hcosh_le :
      ‖(Complex.cosh ((h : ℂ) * (u : ℂ) / 2))⁻¹‖ ≤ 2 * (2 / (h / 2) ^ 2) * |u| ^ (-2 : ℝ) := by
    have hcast : Complex.cosh ((h : ℂ) * (u : ℂ) / 2) = (Real.cosh (h * u / 2) : ℂ) := by
      push_cast; rfl
    rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
    calc (Real.cosh (h * u / 2))⁻¹
        ≤ 2 * Real.exp (-|h * u / 2|) := inv_cosh_le_two_exp_neg_abs _
      _ = 2 * Real.exp (-(h / 2) * |u|) := by
          congr 2; rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
      _ ≤ 2 * ((2 / (h / 2) ^ 2) * |u| ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_abs_le_inv_sq (half_pos hh) hu0) zero_le_two
      _ = 2 * (2 / (h / 2) ^ 2) * |u| ^ (-2 : ℝ) := by ring
  calc h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
          ‖Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (h : ℂ) * (u : ℂ)) ^ 2)‖ *
          ‖(Complex.cosh ((h : ℂ) * (u : ℂ) / 2))⁻¹‖
      ≤ h * (Real.sqrt (2 * Real.pi * t))⁻¹ * 1 *
          (2 * (2 / (h / 2) ^ 2) * |u| ^ (-2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          hcosh_le (norm_nonneg _) (by positivity)
    _ = C * |u| ^ (-2 : ℝ) := by dsimp only [C]; ring

private lemma fourierIntegral_trapezPhi_eq_y {t h : ℝ} (hh : 0 < h) (x ξ : ℝ) :
    𝓕 (trapezPhi x t h) ξ =
      ∫ y : ℝ, Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (y : ℂ) / (h : ℂ)) *
        ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2) *
        (Complex.cosh ((y : ℂ) / 2))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]; simp only [smul_eq_mul]
  let g_y : ℝ → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (y : ℂ) / (h : ℂ)) *
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2) *
      (Complex.cosh ((y : ℂ) / 2))⁻¹
  have hcomp := Measure.integral_comp_mul_left g_y h
  rw [abs_inv, abs_of_pos hh, Complex.real_smul] at hcomp
  have hmul := congrArg (fun w : ℂ ↦ (h : ℂ) * w) hcomp
  have hcancel : (h : ℂ) * ((h⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hh.ne', Complex.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  rw [← hmul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [trapezPhi, g_y]; push_cast
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [show ((-2 * (Real.pi : ℂ) * (u : ℂ) * (ξ : ℂ)) * I) =
      -2 * Real.pi * I * (ξ : ℂ) * ((h : ℂ) * (u : ℂ)) / (h : ℂ) by field_simp [hh0]]
  ring

private lemma fourierIntegral_trapezPhi_zero {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (x : ℝ) :
    𝓕 (trapezPhi x t h) 0 = (coshGaussianIntegralReal x t : ℂ) := by
  rw [fourierIntegral_trapezPhi_eq_y hh x 0, ← coshGaussianIntegral_ofReal x ht]
  unfold coshGaussianIntegral
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul]
  rw [show ((x : ℂ) - (y : ℂ)) ^ 2 = ((y : ℂ) - (x : ℂ)) ^ 2 by ring]

private lemma fourierIntegral_trapezPhi {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (x ξ : ℝ) :
    𝓕 (trapezPhi x t h) ξ =
      ∫ ω : ℝ, Complex.exp (-(t : ℂ) / 2 * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) ^ 2 +
          I * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) * (x : ℂ)) *
        (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [fourierIntegral_trapezPhi_eq_y hh x ξ]
  have hrew : ∀ y : ℝ,
      Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (y : ℂ) / (h : ℂ)) *
        ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2) *
        (Complex.cosh ((y : ℂ) / 2))⁻¹ =
      ∫ ω : ℝ,
        (Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (y : ℂ) / (h : ℂ)) *
          ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2)) *
        (Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) := fun y ↦ by
    rw [integral_const_mul, integral_cexp_mul_inv_cosh_pi y]
  simp_rw [hrew]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      (Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (p.1 : ℂ) / (h : ℂ)) *
        ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (p.1 : ℂ)) ^ 2)) *
      (Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ)) * (Complex.cosh (Real.pi * (p.2 : ℂ)))⁻¹))
      (volume.prod volume) := by
    have h1 : Integrable (fun y : ℝ ↦
        (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / (2 * t)) * (y - x) ^ 2)) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).comp_sub_right x).const_mul _
    have h2 : Integrable (fun ω : ℝ ↦ 2 * Real.exp (-(Real.pi * |ω|))) :=
      (TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul 2
    refine (h1.mul_prod h2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    have hp1 : ‖Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (p.1 : ℂ) / (h : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * I * (ξ : ℂ) * (p.1 : ℂ) / (h : ℂ) =
          I * ((-2 * Real.pi * ξ * p.1 / h : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    have hp2 : ‖Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ))‖ = 1 := by
      rw [show I * (p.1 : ℂ) * (p.2 : ℂ) = I * ((p.1 * p.2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    have hexp_r : ‖Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (p.1 : ℂ)) ^ 2)‖ =
        Real.exp (-(1 / (2 * t)) * (p.1 - x) ^ 2) := by
      have hcast : Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (p.1 : ℂ)) ^ 2) =
          ((Real.exp (-(1 / (2 * t)) * (p.1 - x) ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; congr 1; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hcosh_r : ‖(Complex.cosh (Real.pi * (p.2 : ℂ)))⁻¹‖ ≤
        2 * Real.exp (-(Real.pi * |p.2|)) := by
      simpa [neg_mul] using norm_inv_cosh_pi_le p.2
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hp1, one_mul, hp2, one_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hexp_r]
    exact mul_le_mul_of_nonneg_left hcosh_r (by positivity)
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  let η : ℂ := (ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)
  have hinner_eq : ∀ y : ℝ,
      (Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (y : ℂ) / (h : ℂ)) *
        ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2)) *
        (Complex.exp (I * (y : ℂ) * (ω : ℂ)) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) =
      (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) *
        (Complex.exp (I * η * (y : ℂ)) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2)) := fun y ↦ by
    calc _ = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ *
          ((Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * (y : ℂ) / (h : ℂ)) *
            Complex.exp (I * (y : ℂ) * (ω : ℂ))) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2)) := by ring
      _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          · congr 1; dsimp only [η]; ring
          · congr 1; ring
  simp_rw [hinner_eq, integral_const_mul]
  have hshift_eq :
      (∫ y : ℝ, Complex.exp (I * η * (y : ℂ)) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2)) =
        Complex.exp (I * η * (x : ℂ)) *
          ∫ v : ℝ, Complex.exp (I * η * (v : ℂ)) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * (v : ℂ) ^ 2) := by
    have hshift := integral_sub_right_eq_self (μ := volume) (fun v : ℝ ↦
      Complex.exp (I * η * (v : ℂ)) * Complex.exp (-(1 / (2 * (t : ℂ))) * (v : ℂ) ^ 2)) x
    rw [← hshift, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); push_cast
    rw [← Complex.exp_add,
      show I * η * (y : ℂ) + -(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2 =
          I * η * (x : ℂ) + (I * η * ((y : ℂ) - (x : ℂ)) +
            -(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2) by ring,
      Complex.exp_add, Complex.exp_add, mul_assoc]
  have hb : 0 < (1 / (2 * (t : ℂ))).re := by
    rw [show 1 / (2 * (t : ℂ)) = ((1 / (2 * t) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    positivity
  rw [hshift_eq, fourierIntegral_gaussian hb,
    show (Real.pi : ℂ) / (1 / (2 * (t : ℂ))) = ((2 * Real.pi * t : ℝ) : ℂ) by
      push_cast; field_simp [ht0],
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi * t), ← Real.sqrt_eq_rpow,
    show -η ^ 2 / (4 * (1 / (2 * (t : ℂ)))) = -(t : ℂ) / 2 * η ^ 2 by field_simp [ht0]; ring]
  have hsqrt0 : (Real.sqrt (2 * Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹) *
        (Complex.exp (I * η * (x : ℂ)) *
          ((Real.sqrt (2 * Real.pi * t) : ℂ) * Complex.exp (-(t : ℂ) / 2 * η ^ 2)))
      = (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (Real.sqrt (2 * Real.pi * t) : ℂ)) *
          (Complex.exp (-(t : ℂ) / 2 * η ^ 2) * Complex.exp (I * η * (x : ℂ))) *
          (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ := by ring
    _ = Complex.exp (-(t : ℂ) / 2 * η ^ 2 + I * η * (x : ℂ)) *
          (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹ := by
        rw [inv_mul_cancel₀ hsqrt0, one_mul, ← Complex.exp_add]

private lemma norm_fourierIntegral_trapezPhi_le {t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (x ξ : ℝ) :
    ‖𝓕 (trapezPhi x t h) ξ‖ ≤
      4 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) *
        Real.exp (-(2 * Real.pi ^ 2 / h) * |ξ|) := by
  rw [fourierIntegral_trapezPhi ht hh x ξ]
  let C : ℝ := 2 * Real.exp (Real.pi ^ 2 / t - (2 * Real.pi ^ 2 / h) * |ξ|)
  have hint_dom : Integrable (fun ω : ℝ ↦
      C * Real.exp (-(t / 4) * (ω - 2 * Real.pi * ξ / h) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < t / 4)).comp_sub_right _).const_mul C
  calc ‖∫ ω : ℝ, Complex.exp (-(t : ℂ) / 2 * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) ^ 2 +
          I * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) * (x : ℂ)) *
        (Complex.cosh (Real.pi * (ω : ℂ)))⁻¹‖
      ≤ ∫ ω : ℝ, C * Real.exp (-(t / 4) * (ω - 2 * Real.pi * ξ / h) ^ 2) := by
          refine norm_integral_le_of_norm_le hint_dom (ae_of_all _ fun ω ↦ ?_)
          let u : ℝ := ω - 2 * Real.pi * ξ / h
          rw [norm_mul, Complex.norm_exp]
          have hre :
              (-(t : ℂ) / 2 * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) ^ 2 +
                  I * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) * (x : ℂ)).re =
                -(t / 2) * u ^ 2 := by
            have hsplit :
                -(t : ℂ) / 2 * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) ^ 2 +
                    I * ((ω : ℂ) - 2 * Real.pi * (ξ : ℂ) / (h : ℂ)) * (x : ℂ) =
                  ((-(t / 2) * u ^ 2 : ℝ) : ℂ) + I * ((u * x : ℝ) : ℂ) := by
              dsimp only [u]; push_cast; ring
            rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.I_im, Complex.ofReal_im]; ring
          have htri : |2 * Real.pi * ξ / h| - |u| ≤ |ω| := by
            have hsub := abs_sub_abs_le_abs_sub (2 * Real.pi * ξ / h) ω
            rw [show |(2 * Real.pi * ξ / h) - ω| = |u| by
              rw [← abs_neg]; dsimp only [u]; congr 1; ring] at hsub
            linarith
          have hpi_abs : -Real.pi * |ω| ≤ -(2 * Real.pi ^ 2 / h) * |ξ| + Real.pi * |u| := by
            have h1 : |2 * Real.pi * ξ / h| = (2 * Real.pi / h) * |ξ| := by
              rw [abs_div, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos, abs_of_pos hh]; ring
            have h2 : Real.pi * ((2 * Real.pi / h) * |ξ| - |u|) ≤ Real.pi * |ω| :=
              mul_le_mul_of_nonneg_left (by linarith [htri, h1]) Real.pi_pos.le
            linarith [show Real.pi * ((2 * Real.pi / h) * |ξ|) =
              (2 * Real.pi ^ 2 / h) * |ξ| by ring]
          have hsq_comp : Real.pi * |u| - (t / 2) * u ^ 2 ≤ Real.pi ^ 2 / t - (t / 4) * u ^ 2 := by
            have hsq : 0 ≤ (t * |u| - 2 * Real.pi) ^ 2 / (4 * t) := by positivity
            have hid : (t * |u| - 2 * Real.pi) ^ 2 / (4 * t) =
                (Real.pi ^ 2 / t - (t / 4) * u ^ 2) - (Real.pi * |u| - (t / 2) * u ^ 2) := by
              rw [← sq_abs u]; field_simp [ht.ne']; ring
            linarith
          rw [hre]
          calc Real.exp (-(t / 2) * u ^ 2) * ‖(Complex.cosh (Real.pi * (ω : ℂ)))⁻¹‖
              ≤ Real.exp (-(t / 2) * u ^ 2) * (2 * Real.exp (-Real.pi * |ω|)) :=
                mul_le_mul_of_nonneg_left (norm_inv_cosh_pi_le ω) (Real.exp_pos _).le
            _ = 2 * Real.exp (-Real.pi * |ω| - (t / 2) * u ^ 2) := by
                rw [sub_eq_add_neg, Real.exp_add]; ring
            _ ≤ 2 * Real.exp ((Real.pi ^ 2 / t - (2 * Real.pi ^ 2 / h) * |ξ|) + -(t / 4) * u ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
            _ = C * Real.exp (-(t / 4) * u ^ 2) := by rw [Real.exp_add]; dsimp only [C]; ring
    _ = 4 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) *
          Real.exp (-(2 * Real.pi ^ 2 / h) * |ξ|) := by
          rw [integral_const_mul, integral_sub_right_eq_self
            (fun ω : ℝ ↦ Real.exp (-(t / 4) * ω ^ 2)) (2 * Real.pi * ξ / h),
            integral_gaussian (t / 4),
            show Real.sqrt (Real.pi / (t / 4)) = 2 * Real.sqrt (Real.pi / t) by
              rw [show Real.pi / (t / 4) = 2 ^ 2 * (Real.pi / t) by field_simp [ht.ne']; ring,
                Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]]
          dsimp only [C]; rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma fourierIntegral_trapezPhi_isBigO {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (x : ℝ) :
    (𝓕 (trapezPhi x t h)) =O[cocompact ℝ] fun ξ : ℝ ↦ |ξ| ^ (-2 : ℝ) := by
  let a : ℝ := 2 * Real.pi ^ 2 / h
  have ha : 0 < a := by dsimp only [a]; positivity
  let C : ℝ := 4 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) * (2 / a ^ 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_cocompact_one_le_abs.mono fun ξ hξ ↦ ?_⟩
  have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, abs_zero] at hξ; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
  calc ‖𝓕 (trapezPhi x t h) ξ‖
      ≤ 4 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) * Real.exp (-a * |ξ|) :=
        norm_fourierIntegral_trapezPhi_le ht hh x ξ
    _ ≤ 4 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) *
          ((2 / a ^ 2) * |ξ| ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (exp_neg_mul_abs_le_inv_sq ha hξ0) (by positivity)
    _ = C * |ξ| ^ (-2 : ℝ) := by dsimp only [C]; ring

/-- Exponential error bound for the infinite trapezoidal quadrature rule (`\label{Trapez}`, Eq. 50)
via Poisson summation (`Real.tsum_eq_tsum_fourier_of_rpow_decay`), for all $x \in \mathbb{R}$,
$t > 0$, and $h > 0$:
$$|g(x, t) - g_{T, \infty}(x, t, h)| \le
8 \sqrt{\frac{\pi}{t}} e^{\frac{\pi^2}{t}}
\frac{e^{-2\pi^2 / h}}{1 - e^{-2\pi^2 / h}}.$$ -/
theorem coshGaussianIntegralReal_trapezoidalInf_error_le (x : ℝ) {t h : ℝ}
    (ht : 0 < t) (hh : 0 < h) :
    |coshGaussianIntegralReal x t - coshGaussianIntegralRealTrapezoidalInf x t h| ≤
      8 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) *
        Real.exp (-2 * Real.pi ^ 2 / h) / (1 - Real.exp (-2 * Real.pi ^ 2 / h)) := by
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_trapezPhi x t h)
    (by norm_num : (1 : ℝ) < 2) (trapezPhi_isBigO ht hh x)
    (fourierIntegral_trapezPhi_isBigO ht hh x)
  have hpoisson0 : (∑' k : ℤ, trapezPhi x t h k) = ∑' n : ℤ, 𝓕 (trapezPhi x t h) n := by
    simpa using hpoisson 0
  have hlhs : (∑' k : ℤ, trapezPhi x t h k) =
      (coshGaussianIntegralRealTrapezoidalInf x t h : ℂ) := by
    rw [← coshGaussianIntegralTrapezoidalInf_ofReal]; rfl
  let F : ℤ → ℂ := fun n ↦ 𝓕 (trapezPhi x t h) n
  let M : ℝ := 4 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t)
  let r : ℝ := Real.exp (-2 * Real.pi ^ 2 / h)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos Real.pi_pos]) hh)
  have hF_bd : ∀ n : ℤ, ‖F n‖ ≤ M * r ^ n.natAbs := fun n ↦ by
    calc ‖F n‖
        ≤ M * Real.exp (-(2 * Real.pi ^ 2 / h) * |(n : ℝ)|) :=
          norm_fourierIntegral_trapezPhi_le ht hh x n
      _ = M * r ^ n.natAbs := by
          congr 1; dsimp only [r]; rw [← Real.exp_nat_mul, abs_intCast_eq_natAbs]; congr 1; ring
  have hF_summ : Summable F := ((summable_pow_natAbs hr0.le hr1).mul_left M).of_norm_bounded hF_bd
  have hpos_summ : Summable (fun m : ℕ ↦ F m) := hF_summ.comp_injective Nat.cast_injective
  have hneg_summ : Summable (fun m : ℕ ↦ F (-(m + 1 : ℕ))) :=
    hF_summ.comp_injective fun a b (hab : (-(a + 1 : ℕ) : ℤ) = -(b + 1 : ℕ)) ↦ by omega
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun k ↦ match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := by rintro (n | n) <;> rfl
      right_inv := by rintro (n | n) <;> rfl }
  have hsplit : (∑' n : ℤ, F n) =
      F 0 + (∑' m : ℕ, F ((m + 1 : ℕ) : ℤ)) + ∑' m : ℕ, F (-(m + 1 : ℕ)) := by
    have hs1 : Summable (fun m : ℕ ↦ F (e (Sum.inl m))) := by
      simpa [e, Int.ofNat_eq_natCast] using hpos_summ
    have hs2 : Summable (fun m : ℕ ↦ F (e (Sum.inr m))) := by
      refine hneg_summ.congr fun m ↦ ?_; simp [e, Int.negSucc_eq]
    have hlr : (∑' n : ℤ, F n) = (∑' m : ℕ, F m) + ∑' m : ℕ, F (-(m + 1 : ℕ)) := by
      calc ∑' n : ℤ, F n = ∑' k : ℕ ⊕ ℕ, F (e k) := (e.tsum_eq F).symm
        _ = (∑' m : ℕ, F (e (Sum.inl m))) + ∑' m : ℕ, F (e (Sum.inr m)) :=
            Summable.tsum_sum hs1 hs2
        _ = _ := rfl
    rw [hlr, hpos_summ.tsum_eq_zero_add]; simp only [Nat.cast_zero]
  have hdiff_eq :
      ((coshGaussianIntegralRealTrapezoidalInf x t h - coshGaussianIntegralReal x t : ℝ) : ℂ) =
        (∑' m : ℕ, F ((m + 1 : ℕ) : ℤ)) + ∑' m : ℕ, F (-(m + 1 : ℕ)) := by
    rw [Complex.ofReal_sub, ← hlhs, hpoisson0, ← fourierIntegral_trapezPhi_zero ht hh x,
      show 𝓕 (trapezPhi x t h) 0 = F 0 by simp [F]]
    change (∑' n : ℤ, F n) - F 0 = _
    rw [hsplit]; ring
  have hsum_tail : Summable (fun m : ℕ ↦ M * r ^ (m + 1)) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left (M * r) |>.congr fun m ↦ by
      rw [pow_succ']; ring
  have htail_val : (∑' m : ℕ, M * r ^ (m + 1)) = M * r / (1 - r) := by
    rw [show (fun m : ℕ ↦ M * r ^ (m + 1)) = fun m : ℕ ↦ (M * r) * r ^ m by
        ext m; rw [pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, ← div_eq_mul_inv]
  have hbd_tail : ∀ g : ℕ → ℤ, (∀ m : ℕ, (g m).natAbs = m + 1) →
      Summable (fun m ↦ F (g m)) → ‖∑' m : ℕ, F (g m)‖ ≤ M * r / (1 - r) := fun g hg hgs ↦ by
    calc ‖∑' m : ℕ, F (g m)‖ ≤ ∑' m : ℕ, ‖F (g m)‖ := norm_tsum_le_tsum_norm hgs.norm
      _ ≤ ∑' m : ℕ, M * r ^ (m + 1) :=
          Summable.tsum_le_tsum (fun m ↦ by rw [← hg m]; exact hF_bd (g m)) hgs.norm hsum_tail
      _ = M * r / (1 - r) := htail_val
  have hbd_pos := hbd_tail (fun m ↦ ((m + 1 : ℕ) : ℤ)) (fun m ↦ Int.natAbs_natCast (m + 1))
    ((summable_nat_add_iff 1).mpr hpos_summ)
  have hbd_neg := hbd_tail (fun m ↦ -(m + 1 : ℕ))
    (fun m ↦ by rw [Int.natAbs_neg, Int.natAbs_natCast]) hneg_summ
  calc |coshGaussianIntegralReal x t - coshGaussianIntegralRealTrapezoidalInf x t h|
      = ‖((coshGaussianIntegralRealTrapezoidalInf x t h -
          coshGaussianIntegralReal x t : ℝ) : ℂ)‖ := by
        rw [abs_sub_comm, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(∑' m : ℕ, F ((m + 1 : ℕ) : ℤ)) + ∑' m : ℕ, F (-(m + 1 : ℕ))‖ := by rw [hdiff_eq]
    _ ≤ ‖∑' m : ℕ, F ((m + 1 : ℕ) : ℤ)‖ + ‖∑' m : ℕ, F (-(m + 1 : ℕ))‖ := norm_add_le _ _
    _ ≤ M * r / (1 - r) + M * r / (1 - r) := add_le_add hbd_pos hbd_neg
    _ = 8 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) *
          Real.exp (-2 * Real.pi ^ 2 / h) / (1 - Real.exp (-2 * Real.pi ^ 2 / h)) := by
        dsimp only [M, r]; ring

/-- Tight specialization of `coshGaussianIntegralReal_trapezoidalInf_error_le` at $h = 1/10$ and
$t > 1$: $|g(x, t) - g_{T, \infty}(x, t, 1/10)| \le 10^{-50}$. -/
theorem coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth_tight (x : ℝ) {t : ℝ}
    (ht : 1 < t) :
    |coshGaussianIntegralReal x t - coshGaussianIntegralRealTrapezoidalInf x t (1 / 10)| ≤
      (10 : ℝ) ^ (-50 : ℤ) := by
  have ht0 : 0 < t := by linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hbase := coshGaussianIntegralReal_trapezoidalInf_error_le x ht0
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hsqrt : Real.sqrt (Real.pi / t) ≤ 2 := by
    have hdiv : Real.pi / t ≤ 4 := (div_le_self Real.pi_pos.le ht.le).trans hpi4.le
    calc Real.sqrt (Real.pi / t) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq zero_le_two
  have hexp_1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; linarith
  have hr_eq : -2 * Real.pi ^ 2 / (1 / 10 : ℝ) = -20 * Real.pi ^ 2 := by ring
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 180 := by
      calc (2 : ℝ) ≤ (2 : ℝ) ^ 180 := by norm_num
        _ ≤ (Real.exp 1) ^ 180 := pow_le_pow_left₀ (by norm_num) (by linarith) 180
        _ = Real.exp 180 := by rw [← Real.exp_nat_mul]; norm_num
    have hle : Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ)) ≤ 1 / 2 := by
      calc Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ))
          = Real.exp (-20 * Real.pi ^ 2) := by rw [hr_eq]
        _ ≤ Real.exp (-180 : ℝ) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.exp 180)⁻¹ := Real.exp_neg 180
        _ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have hexp_comb :
      Real.exp (Real.pi ^ 2 / t) * Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ)) ≤
        (32 * (10 : ℝ) ^ 50)⁻¹ := by
    have hpi_t : Real.pi ^ 2 / t ≤ Real.pi ^ 2 := div_le_self (sq_nonneg _) ht.le
    have hpow171 : 32 * (10 : ℝ) ^ 50 ≤ Real.exp 171 := by
      calc (32 : ℝ) * (10 : ℝ) ^ 50 ≤ (5 / 2 : ℝ) ^ 171 := by norm_num
        _ ≤ (Real.exp 1) ^ 171 := pow_le_pow_left₀ (by positivity) hexp_1 171
        _ = Real.exp 171 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp (Real.pi ^ 2 / t) * Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ))
        = Real.exp (Real.pi ^ 2 / t + (-2 * Real.pi ^ 2 / (1 / 10 : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-171 : ℝ) := Real.exp_le_exp.mpr (by rw [hr_eq]; nlinarith)
      _ = (Real.exp 171)⁻¹ := Real.exp_neg 171
      _ ≤ (32 * (10 : ℝ) ^ 50)⁻¹ := inv_anti₀ (by positivity) hpow171
  refine hbase.trans ?_
  calc 8 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) *
        Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ)) /
        (1 - Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ)))
      = (8 * Real.sqrt (Real.pi / t)) *
          (Real.exp (Real.pi ^ 2 / t) * Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ))) /
          (1 - Real.exp (-2 * Real.pi ^ 2 / (1 / 10 : ℝ))) := by ring
    _ ≤ (8 * 2) * (32 * (10 : ℝ) ^ 50)⁻¹ / (1 / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (by linarith) hexp_comb (by positivity) (by positivity))
          (by positivity) hden_ge
    _ = (10 : ℝ) ^ (-50 : ℤ) := by norm_num

/-- Paper error bound at $h = 0.1$ (`\label{Trapez}`, `paperR1.tex`, lines 854–855): for every
$x \in \mathbb{R}$ and $t > 1$, the infinite trapezoidal rule satisfies
$|g(x, t) - g_{T, \infty}(x, t, 1/10)| \le 10^{-42}$. -/
theorem coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth (x : ℝ) {t : ℝ} (ht : 1 < t) :
    |coshGaussianIntegralReal x t - coshGaussianIntegralRealTrapezoidalInf x t (1 / 10)| ≤
      (10 : ℝ) ^ (-42 : ℤ) :=
  (coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth_tight x ht).trans (by norm_num)

/-- Decomposition of the infinite trapezoidal sum into its finite truncation over $|k| \le N_q$
and the omitted tail over $|k| > N_q$. -/
theorem coshGaussianIntegralReal_trapezoidalInf_sub_trapezoidal (x t h : ℝ) (Nq : ℕ) :
    coshGaussianIntegralRealTrapezoidalInf x t h - coshGaussianIntegralRealTrapezoidal x t h Nq =
      ∑' k : {k : ℤ // (Nq : ℤ) < |k|}, coshGaussianIntegralRealTrapezoidalTerm x t h k := by
  let S : Finset ℤ := Finset.Icc (-(Nq : ℤ)) (Nq : ℤ)
  have hs := (summable_coshGaussianIntegralRealTrapezoidalTerm x t h).sum_add_tsum_compl (s := S)
  change coshGaussianIntegralRealTrapezoidal x t h Nq +
      ∑' k : ↥(S : Set ℤ)ᶜ, coshGaussianIntegralRealTrapezoidalTerm x t h k =
    coshGaussianIntegralRealTrapezoidalInf x t h at hs
  rw [show coshGaussianIntegralRealTrapezoidalInf x t h -
      coshGaussianIntegralRealTrapezoidal x t h Nq =
      ∑' k : ↥(S : Set ℤ)ᶜ, coshGaussianIntegralRealTrapezoidalTerm x t h k by linarith]
  let e : ↥(S : Set ℤ)ᶜ ≃ {k : ℤ // (Nq : ℤ) < |k|} :=
    Equiv.subtypeEquivRight fun k ↦ by
      simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le]
      constructor <;> intro hk
      · rcases hk with hk1 | hk2
        · exact lt_abs.mpr (Or.inr (by omega))
        · exact lt_abs.mpr (Or.inl hk2)
      · rcases lt_abs.mp hk with hk1 | hk2
        · exact Or.inr hk1
        · exact Or.inl (by omega)
  exact e.tsum_eq fun k : {k : ℤ // (Nq : ℤ) < |k|} ↦
    coshGaussianIntegralRealTrapezoidalTerm x t h k.1

/-- Finite-truncation error bound for Eq. (50) (`\label{Trapez}`): for $x \in \mathbb{R}$,
$t > 0$, $h > 0$, and $N_q \in \mathbb{N}$,
$|g(x, t) - g_{T, N_q}(x, t, h)|$ is bounded by the Poisson-summation error of the infinite rule
plus the omitted tail over $|k| > N_q$. -/
theorem coshGaussianIntegralReal_trapezoidal_error_bound (x : ℝ) {t h : ℝ}
    (ht : 0 < t) (hh : 0 < h) (Nq : ℕ) :
    |coshGaussianIntegralReal x t - coshGaussianIntegralRealTrapezoidal x t h Nq| ≤
      8 * Real.sqrt (Real.pi / t) * Real.exp (Real.pi ^ 2 / t) *
        Real.exp (-2 * Real.pi ^ 2 / h) / (1 - Real.exp (-2 * Real.pi ^ 2 / h)) +
      ∑' k : {k : ℤ // (Nq : ℤ) < |k|}, coshGaussianIntegralRealTrapezoidalTerm x t h k := by
  have hinf := coshGaussianIntegralReal_trapezoidalInf_error_le x ht hh
  have htail := coshGaussianIntegralReal_trapezoidalInf_sub_trapezoidal x t h Nq
  have htail_nonneg : 0 ≤ ∑' k : {k : ℤ // (Nq : ℤ) < |k|},
      coshGaussianIntegralRealTrapezoidalTerm x t h k :=
    tsum_nonneg fun k ↦ coshGaussianIntegralRealTrapezoidalTerm_nonneg x t hh.le k.1
  have htri : |coshGaussianIntegralReal x t - coshGaussianIntegralRealTrapezoidal x t h Nq| ≤
      |coshGaussianIntegralReal x t - coshGaussianIntegralRealTrapezoidalInf x t h| +
        |coshGaussianIntegralRealTrapezoidalInf x t h -
          coshGaussianIntegralRealTrapezoidal x t h Nq| :=
    (abs_sub_le _ (coshGaussianIntegralRealTrapezoidalInf x t h) _)
  rw [htail, abs_of_nonneg htail_nonneg] at htri
  linarith

/-! ### Proposition 6.1 & Appendix C Algorithm 1: Primitive-Cell Extension and Error Bounds -/

/-- Forward recursion loop of Appendix C Algorithm 1 (`\label{alg:1}`, lines 8–13):
given initial point $x_0$, initial value $g_0$, and $k$ forward steps of width $t$, applies
$$g \leftarrow 2 e^{-\frac{1}{2}z - \frac{3}{8}t} - e^{-z - \frac{1}{2}t} g,
\qquad z \leftarrow z + t$$
for $j = 1, \dots, k$. -/
def forwardRecursionSteps (t x0 g0 : ℝ) : ℕ → ℝ
  | 0 => g0
  | k + 1 =>
    2 * Real.exp (-(1 / 2) * (x0 + (k : ℝ) * t) - (3 / 8) * t) -
      Real.exp (-(x0 + (k : ℝ) * t) - (1 / 2) * t) * forwardRecursionSteps t x0 g0 k

/-- Primitive-cell reduction of a real point $x \ge 0$ into $[-t/2, t/2] + \mathbb{N} t$. -/
def primitiveCellReduce (x t : ℝ) : ℝ × ℕ :=
  let k0 := Nat.floor (x / t)
  let x0 := x - (k0 : ℝ) * t
  if t / 2 < x0 then (x0 - t, k0 + 1) else (x0, k0)

/-- Appendix C Algorithm 1 (`\label{alg:1}`, `\label{LNalgo}`, lines 1–14) for evaluating
$g(x, t)$ from a primitive-cell evaluator `gMain : ℝ → ℝ → ℝ` on $[-t/2, t/2]$:
reduces $|x| = x_0 + k t$ with $x_0 \in (-t/2, t/2]$ and applies $k$ forward recursion steps
starting from `gMain x0 t`. -/
def coshGaussianIntegralAlgorithm (gMain : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let cell := primitiveCellReduce |x| t
  forwardRecursionSteps t cell.1 (gMain cell.1 t) cell.2

/-- Primitive-cell reduction invariant for $x \ge 0$ and $t > 0$. -/
lemma primitiveCellReduce_spec {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    (primitiveCellReduce x t).1 ∈ Icc (-t / 2) (t / 2) ∧
      (primitiveCellReduce x t).1 + ((primitiveCellReduce x t).2 : ℝ) * t = x := by
  unfold primitiveCellReduce
  dsimp only
  have hfl_le : (Nat.floor (x / t) : ℝ) * t ≤ x :=
    (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le))
  have hlt_fl : x < ((Nat.floor (x / t) : ℝ) + 1) * t :=
    (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x / t))
  split_ifs with hhalf
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩; push_cast; ring
  · push Not at hhalf; refine ⟨⟨by linarith, hhalf⟩, by ring⟩

/-- Primitive-cell reduction invariant: for $t > 0$ and any $x \in \mathbb{R}$, the reduced pair
$(x_0, k)$ in Algorithm 1 satisfies $x_0 \in [-t/2, t/2]$ and $x_0 + k t = |x|$. -/
lemma primitiveCell_spec {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (primitiveCellReduce |x| t).1 ∈ Icc (-t / 2) (t / 2) ∧
      (primitiveCellReduce |x| t).1 + ((primitiveCellReduce |x| t).2 : ℝ) * t = |x| :=
  primitiveCellReduce_spec ht (abs_nonneg x)

private lemma cell_sq_div_le {t x0 : ℝ} (ht : 0 < t) (hx0 : x0 ∈ Icc (-t / 2) (t / 2)) :
    (1 / (2 * t)) * x0 ^ 2 ≤ (1 / 8) * t := by
  have hsq : x0 ^ 2 ≤ (t / 2) ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by positivity : 0 < t / 2)]
    exact abs_le.mpr ⟨by linarith [hx0.1], hx0.2⟩
  calc (1 / (2 * t)) * x0 ^ 2
      ≤ (1 / (2 * t)) * (t / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / 8) * t := by field_simp [ht.ne']; ring

private lemma mordell2g_forward_step {t : ℝ} (f : ℝ → ℝ)
    (hrec : ∀ x : ℝ,
      Real.exp (-(1 / 2) * x) * f (x - (1 / 2) * t) +
        Real.exp ((1 / 2) * x) * f (x + (1 / 2) * t) =
      2 * Real.exp (-(1 / 8) * t))
    (z : ℝ) :
    f (z + t) = 2 * Real.exp (-(1 / 2) * z - (3 / 8) * t) -
      Real.exp (-z - (1 / 2) * t) * f z := by
  have hr := hrec (z + (1 / 2) * t)
  rw [show (z + (1 / 2) * t) - (1 / 2) * t = z by ring,
    show (z + (1 / 2) * t) + (1 / 2) * t = z + t by ring] at hr
  refine mul_left_cancel₀ (Real.exp_ne_zero ((1 / 2) * (z + (1 / 2) * t))) ?_
  calc Real.exp ((1 / 2) * (z + (1 / 2) * t)) * f (z + t)
      = 2 * Real.exp (-(1 / 8) * t) -
          Real.exp (-(1 / 2) * (z + (1 / 2) * t)) * f z := by linear_combination hr
    _ = 2 * (Real.exp ((1 / 2) * (z + (1 / 2) * t)) *
            Real.exp (-(1 / 2) * z - (3 / 8) * t)) -
          (Real.exp ((1 / 2) * (z + (1 / 2) * t)) *
            Real.exp (-z - (1 / 2) * t)) * f z := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2 <;> [congr 1; congr 2] <;> ring
    _ = _ := by ring

private lemma mordell2g_forward_eq {t : ℝ} (f : ℝ → ℝ)
    (hrec : ∀ x : ℝ,
      Real.exp (-(1 / 2) * x) * f (x - (1 / 2) * t) +
        Real.exp ((1 / 2) * x) * f (x + (1 / 2) * t) =
      2 * Real.exp (-(1 / 8) * t))
    (x0 : ℝ) (k : ℕ) :
    f (x0 + (k : ℝ) * t) = forwardRecursionSteps t x0 (f x0) k := by
  induction k with
  | zero => simp [forwardRecursionSteps]
  | succ k ih =>
    unfold forwardRecursionSteps
    rw [← ih, show x0 + ((k + 1 : ℕ) : ℝ) * t = (x0 + (k : ℝ) * t) + t by push_cast; ring,
      mordell2g_forward_step f hrec]

/-- Exactness of `forwardRecursionSteps`: when $g_0 = g(x_0, t)$, $k$ forward recursion steps
produce $g(x_0 + k t, t)$ for every $k \in \mathbb{N}$. -/
theorem forwardRecursionSteps_eq_exact {t : ℝ} (ht : 0 < t) (x0 : ℝ) (k : ℕ) :
    forwardRecursionSteps t x0 (coshGaussianIntegralReal x0 t) k =
      coshGaussianIntegralReal (x0 + (k : ℝ) * t) t :=
  (mordell2g_forward_eq (fun z ↦ coshGaussianIntegralReal z t)
    (coshGaussianIntegralReal_rec ht) x0 k).symm

/-- Error propagation under $k$ forward recursion steps (Proposition 6.1, `\label{properr}`,
`\label{errbound}`):
$$|g_k - g(x_0 + k t, t)| = e^{-\frac{1}{2t}(x_0 + k t)^2 + \frac{1}{2t}x_0^2}
|g_0 - g(x_0, t)| \le e^{-\frac{1}{2t}(x_0 + k t)^2 + \frac{1}{8}t} |g_0 - g(x_0, t)|$$
whenever $x_0 \in [-t/2, t/2]$. -/
theorem forwardRecursionSteps_error_identity {t : ℝ} (ht : 0 < t) (x0 g0 : ℝ) (k : ℕ) :
    |forwardRecursionSteps t x0 g0 k - coshGaussianIntegralReal (x0 + (k : ℝ) * t) t| =
      Real.exp (-(1 / (2 * t)) * (x0 + (k : ℝ) * t) ^ 2 + (1 / (2 * t)) * x0 ^ 2) *
        |g0 - coshGaussianIntegralReal x0 t| := by
  induction k with
  | zero => simp [forwardRecursionSteps]
  | succ k ih =>
    unfold forwardRecursionSteps
    rw [show x0 + ((k + 1 : ℕ) : ℝ) * t = (x0 + (k : ℝ) * t) + t by push_cast; ring,
      mordell2g_forward_step (fun z ↦ coshGaussianIntegralReal z t)
        (coshGaussianIntegralReal_rec ht)]
    have hdiff :
        (2 * Real.exp (-(1 / 2) * (x0 + (k : ℝ) * t) - (3 / 8) * t) -
            Real.exp (-(x0 + (k : ℝ) * t) - (1 / 2) * t) * forwardRecursionSteps t x0 g0 k) -
          (2 * Real.exp (-(1 / 2) * (x0 + (k : ℝ) * t) - (3 / 8) * t) -
            Real.exp (-(x0 + (k : ℝ) * t) - (1 / 2) * t) *
              coshGaussianIntegralReal (x0 + (k : ℝ) * t) t) =
        -(Real.exp (-(x0 + (k : ℝ) * t) - (1 / 2) * t) *
          (forwardRecursionSteps t x0 g0 k - coshGaussianIntegralReal (x0 + (k : ℝ) * t) t)) := by
      ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), ih, ← mul_assoc, ← Real.exp_add]
    congr 2; field_simp [ht.ne']; ring

/-- Proposition 6.1 (`\label{properr}`, Eq. (51) `\label{errbound}`): for $x_0 \in [-t/2, t/2]$
and any $k \in \mathbb{N}$,
$$|g_k - g(x_0 + k t, t)| \le e^{-\frac{1}{2t}(x_0 + k t)^2 + \frac{1}{8}t}
|g_0 - g(x_0, t)|.$$ -/
theorem forwardRecursionSteps_error_bound {t : ℝ} (ht : 0 < t) {x0 : ℝ}
    (hx0 : x0 ∈ Icc (-t / 2) (t / 2)) (g0 : ℝ) (k : ℕ) :
    |forwardRecursionSteps t x0 g0 k - coshGaussianIntegralReal (x0 + (k : ℝ) * t) t| ≤
      Real.exp (-(1 / (2 * t)) * (x0 + (k : ℝ) * t) ^ 2 + (1 / 8) * t) *
        |g0 - coshGaussianIntegralReal x0 t| := by
  rw [forwardRecursionSteps_error_identity ht x0 g0 k]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [cell_sq_div_le ht hx0])) (abs_nonneg _)

/-- Non-amplification bound: for $x_0 \in [-t/2, t/2]$ and $k \in \mathbb{N}$,
$e^{-\frac{1}{2t}(x_0 + k t)^2 + \frac{1}{2t}x_0^2} \le 1$, so forward recursion never amplifies
the primitive-cell error. -/
theorem forwardRecursionSteps_error_le_initial {t : ℝ} (ht : 0 < t) {x0 : ℝ}
    (hx0 : x0 ∈ Icc (-t / 2) (t / 2)) (g0 : ℝ) (k : ℕ) :
    |forwardRecursionSteps t x0 g0 k - coshGaussianIntegralReal (x0 + (k : ℝ) * t) t| ≤
      |g0 - coshGaussianIntegralReal x0 t| := by
  rw [forwardRecursionSteps_error_identity ht x0 g0 k]
  have hexp_le :
      Real.exp (-(1 / (2 * t)) * (x0 + (k : ℝ) * t) ^ 2 + (1 / (2 * t)) * x0 ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkt : t ≤ (k : ℝ) * t := by nlinarith
      have hdiff : 0 ≤ (k : ℝ) * t * (2 * x0 + (k : ℝ) * t) :=
        mul_nonneg (by positivity) (by linarith [hx0.1])
      have hid : -(1 / (2 * t)) * (x0 + (k : ℝ) * t) ^ 2 + (1 / (2 * t)) * x0 ^ 2 =
          -(1 / (2 * t)) * ((k : ℝ) * t * (2 * x0 + (k : ℝ) * t)) := by ring
      nlinarith [show 0 < 1 / (2 * t) by positivity]
  exact mul_le_of_le_one_left (abs_nonneg _) hexp_le

/-- Backward recursion loop corresponding to Eq. (`\label{Mordell2g}`): given initial point
$x_0$, initial value $g_0$, and $k$ backward steps of width $t$, applies
$$g \leftarrow 2 e^{\frac{1}{2}z - \frac{3}{8}t} - e^{z - \frac{1}{2}t} g,
\qquad z \leftarrow z - t$$
for $j = 1, \dots, k$. -/
def backwardRecursionSteps (t x0 g0 : ℝ) : ℕ → ℝ
  | 0 => g0
  | k + 1 =>
    2 * Real.exp ((1 / 2) * (x0 - (k : ℝ) * t) - (3 / 8) * t) -
      Real.exp ((x0 - (k : ℝ) * t) - (1 / 2) * t) * backwardRecursionSteps t x0 g0 k

/-- Symmetry between backward and forward recursion steps under $x_0 \mapsto -x_0$. -/
lemma backwardRecursionSteps_eq_forwardRecursionSteps (t x0 g0 : ℝ) (k : ℕ) :
    backwardRecursionSteps t x0 g0 k = forwardRecursionSteps t (-x0) g0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold backwardRecursionSteps forwardRecursionSteps
    rw [ih, show (1 / 2) * (x0 - (k : ℝ) * t) - (3 / 8) * t =
        -(1 / 2) * (-x0 + (k : ℝ) * t) - (3 / 8) * t by ring,
      show (x0 - (k : ℝ) * t) - (1 / 2) * t = -(-x0 + (k : ℝ) * t) - (1 / 2) * t by ring]

/-- Exactness of `backwardRecursionSteps`: when $g_0 = g(x_0, t)$, $k$ backward recursion steps
produce $g(x_0 - k t, t)$ for every $k \in \mathbb{N}$. -/
theorem backwardRecursionSteps_eq_exact {t : ℝ} (ht : 0 < t) (x0 : ℝ) (k : ℕ) :
    backwardRecursionSteps t x0 (coshGaussianIntegralReal x0 t) k =
      coshGaussianIntegralReal (x0 - (k : ℝ) * t) t := by
  rw [backwardRecursionSteps_eq_forwardRecursionSteps, ← coshGaussianIntegralReal_neg x0 ht,
    forwardRecursionSteps_eq_exact ht, ← coshGaussianIntegralReal_neg _ ht]
  congr 2; ring

/-- Error propagation under $k$ backward recursion steps (Proposition 6.1, `\label{properr}`,
`\label{errbound}`). -/
theorem backwardRecursionSteps_error_identity {t : ℝ} (ht : 0 < t) (x0 g0 : ℝ) (k : ℕ) :
    |backwardRecursionSteps t x0 g0 k - coshGaussianIntegralReal (x0 - (k : ℝ) * t) t| =
      Real.exp (-(1 / (2 * t)) * (x0 - (k : ℝ) * t) ^ 2 + (1 / (2 * t)) * x0 ^ 2) *
        |g0 - coshGaussianIntegralReal x0 t| := by
  rw [backwardRecursionSteps_eq_forwardRecursionSteps,
    show x0 - (k : ℝ) * t = -(-x0 + (k : ℝ) * t) by ring, coshGaussianIntegralReal_neg _ ht,
    forwardRecursionSteps_error_identity ht (-x0) g0 k, ← coshGaussianIntegralReal_neg x0 ht]
  congr 2; ring

/-- Backward Proposition 6.1 (`\label{properr}`, Eq. (51) `\label{errbound}`): for
$x_0 \in [-t/2, t/2]$ and $k \in \mathbb{N}$,
$|g_{-k} - g(x_0 - k t, t)| \le e^{-\frac{1}{2t}(x_0 - k t)^2 + \frac{1}{8}t}
|g_0 - g(x_0, t)|$. -/
theorem backwardRecursionSteps_error_bound {t : ℝ} (ht : 0 < t) {x0 : ℝ}
    (hx0 : x0 ∈ Icc (-t / 2) (t / 2)) (g0 : ℝ) (k : ℕ) :
    |backwardRecursionSteps t x0 g0 k - coshGaussianIntegralReal (x0 - (k : ℝ) * t) t| ≤
      Real.exp (-(1 / (2 * t)) * (x0 - (k : ℝ) * t) ^ 2 + (1 / 8) * t) *
        |g0 - coshGaussianIntegralReal x0 t| := by
  rw [backwardRecursionSteps_error_identity ht x0 g0 k]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [cell_sq_div_le ht hx0])) (abs_nonneg _)

/-- Backward non-amplification bound: for $x_0 \in [-t/2, t/2]$ and $k \in \mathbb{N}$,
backward recursion never amplifies the primitive-cell error. -/
theorem backwardRecursionSteps_error_le_initial {t : ℝ} (ht : 0 < t) {x0 : ℝ}
    (hx0 : x0 ∈ Icc (-t / 2) (t / 2)) (g0 : ℝ) (k : ℕ) :
    |backwardRecursionSteps t x0 g0 k - coshGaussianIntegralReal (x0 - (k : ℝ) * t) t| ≤
      |g0 - coshGaussianIntegralReal x0 t| := by
  have hx0' : -x0 ∈ Icc (-t / 2) (t / 2) := ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
  rw [backwardRecursionSteps_eq_forwardRecursionSteps,
    show x0 - (k : ℝ) * t = -(-x0 + (k : ℝ) * t) by ring, coshGaussianIntegralReal_neg _ ht,
    ← coshGaussianIntegralReal_neg x0 ht]
  exact forwardRecursionSteps_error_le_initial ht hx0' g0 k

/-- Bidirectional extension (`\label{properr}`, Proposition 6.1) of a primitive-cell
approximation `gMain` from $[-t/2, t/2]$ to all $z \in \mathbb{R}$ by repeated forward steps
for $z > t/2$ and repeated backward steps for $z < -t/2$. -/
def primitiveCellExtension (gMain : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  if z ∈ Icc (-t / 2) (t / 2) then
    gMain z t
  else if t / 2 < z then
    let cell := primitiveCellReduce z t
    forwardRecursionSteps t cell.1 (gMain cell.1 t) cell.2
  else
    let cell := primitiveCellReduce (-z) t
    backwardRecursionSteps t (-cell.1) (gMain (-cell.1) t) cell.2

/-- On the primitive cell $[-t/2, t/2]$, `primitiveCellExtension` agrees with `gMain`. -/
theorem primitiveCellExtension_eq_of_mem (gMain : ℝ → ℝ → ℝ) {z t : ℝ}
    (hz : z ∈ Icc (-t / 2) (t / 2)) :
    primitiveCellExtension gMain z t = gMain z t := by
  simp [primitiveCellExtension, hz]

private lemma lt_neg_half_of_not_mem {z t : ℝ} (hz : z ∉ Icc (-t / 2) (t / 2))
    (hpos : ¬t / 2 < z) : z < -t / 2 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with hz1 | hz2
  · exact hz1
  · linarith

/-- Exactness of `primitiveCellExtension`: if `gMain y t = g(y, t)` on $[-t/2, t/2]$, then
`primitiveCellExtension gMain z t = g(z, t)` for all $z \in \mathbb{R}$. -/
theorem primitiveCellExtension_eq_of_exact {t : ℝ} (ht : 0 < t) (gMain : ℝ → ℝ → ℝ)
    (hexact : ∀ y ∈ Icc (-t / 2) (t / 2), gMain y t = coshGaussianIntegralReal y t)
    (z : ℝ) :
    primitiveCellExtension gMain z t = coshGaussianIntegralReal z t := by
  unfold primitiveCellExtension
  split_ifs with hz hpos
  · exact hexact z hz
  · obtain ⟨hcell, hsum⟩ := primitiveCellReduce_spec ht (by linarith : 0 ≤ z)
    dsimp only
    rw [hexact _ hcell, forwardRecursionSteps_eq_exact ht, hsum]
  · have hz_neg := lt_neg_half_of_not_mem hz hpos
    obtain ⟨hcell, hsum⟩ := primitiveCellReduce_spec ht (by linarith : 0 ≤ -z)
    have hcell_neg : -(primitiveCellReduce (-z) t).1 ∈ Icc (-t / 2) (t / 2) :=
      ⟨by linarith [hcell.2], by linarith [hcell.1]⟩
    dsimp only
    rw [hexact _ hcell_neg, backwardRecursionSteps_eq_exact ht]
    congr 1; linarith [hsum]

/-- Proposition 6.1 (`\label{properr}`, Eq. (51) `\label{errbound}`): if
$|g_{\mathrm{Main}}(y, t) - g(y, t)| \le \varepsilon$ on $[-t/2, t/2]$, then for all
$z \in \mathbb{R}$,
$|\bar{g}(z, t) - g(z, t)| \le
\min\left(\varepsilon e^{-\frac{1}{2t}z^2 + \frac{1}{8}t},\; \varepsilon\right)$. -/
theorem primitiveCellExtension_error_bound {t ε : ℝ} (ht : 0 < t) (gMain : ℝ → ℝ → ℝ)
    (herr : ∀ y ∈ Icc (-t / 2) (t / 2), |gMain y t - coshGaussianIntegralReal y t| ≤ ε)
    (z : ℝ) :
    |primitiveCellExtension gMain z t - coshGaussianIntegralReal z t| ≤
      min (ε * Real.exp (-(1 / (2 * t)) * z ^ 2 + (1 / 8) * t)) ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (herr 0 ⟨by linarith, by linarith⟩)
  unfold primitiveCellExtension
  split_ifs with hz hpos
  · refine le_min ?_ (herr z hz)
    have hexp1 : 1 ≤ Real.exp (-(1 / (2 * t)) * z ^ 2 + (1 / 8) * t) :=
      Real.one_le_exp (by linarith [cell_sq_div_le ht hz])
    exact (herr z hz).trans (le_mul_of_one_le_right hε hexp1)
  · obtain ⟨hcell, hsum⟩ := primitiveCellReduce_spec ht (by linarith : 0 ≤ z)
    dsimp only; set cell := primitiveCellReduce z t
    have hcell_err := herr _ hcell
    refine le_min ?_ ?_
    · rw [← hsum]
      calc |forwardRecursionSteps t cell.1 (gMain cell.1 t) cell.2 -
              coshGaussianIntegralReal (cell.1 + (cell.2 : ℝ) * t) t|
          ≤ Real.exp (-(1 / (2 * t)) * (cell.1 + (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) *
              |gMain cell.1 t - coshGaussianIntegralReal cell.1 t| :=
            forwardRecursionSteps_error_bound ht hcell _ _
        _ ≤ Real.exp (-(1 / (2 * t)) * (cell.1 + (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) * ε :=
            mul_le_mul_of_nonneg_left hcell_err (Real.exp_pos _).le
        _ = ε * Real.exp (-(1 / (2 * t)) * (cell.1 + (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) :=
            mul_comm _ _
    · rw [← hsum]
      exact (forwardRecursionSteps_error_le_initial ht hcell _ _).trans hcell_err
  · have hz_neg := lt_neg_half_of_not_mem hz hpos
    obtain ⟨hcell, hsum⟩ := primitiveCellReduce_spec ht (by linarith : 0 ≤ -z)
    dsimp only; set cell := primitiveCellReduce (-z) t
    have hcell_neg : -cell.1 ∈ Icc (-t / 2) (t / 2) :=
      ⟨by linarith [hcell.2], by linarith [hcell.1]⟩
    have hsum_neg : -cell.1 - (cell.2 : ℝ) * t = z := by linarith [hsum]
    have hcell_err := herr _ hcell_neg
    refine le_min ?_ ?_
    · rw [← hsum_neg]
      calc |backwardRecursionSteps t (-cell.1) (gMain (-cell.1) t) cell.2 -
              coshGaussianIntegralReal (-cell.1 - (cell.2 : ℝ) * t) t|
          ≤ Real.exp (-(1 / (2 * t)) * (-cell.1 - (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) *
              |gMain (-cell.1) t - coshGaussianIntegralReal (-cell.1) t| :=
            backwardRecursionSteps_error_bound ht hcell_neg _ _
        _ ≤ Real.exp (-(1 / (2 * t)) * (-cell.1 - (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) * ε :=
            mul_le_mul_of_nonneg_left hcell_err (Real.exp_pos _).le
        _ = ε * Real.exp (-(1 / (2 * t)) * (-cell.1 - (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) :=
            mul_comm _ _
    · rw [← hsum_neg]
      exact (backwardRecursionSteps_error_le_initial ht hcell_neg _ _).trans hcell_err

/-- `sSup` form of Proposition 6.1 (`\label{properr}`, Eq. (51) `\label{errbound}`), guarded by
`BddAbove` on $[-t/2, t/2]$. -/
theorem primitiveCellExtension_error_bound_sSup {t : ℝ} (ht : 0 < t) (gMain : ℝ → ℝ → ℝ)
    (hbdd : BddAbove
      ((fun q : ℝ ↦ |gMain q t - coshGaussianIntegralReal q t|) '' Icc (-t / 2) (t / 2)))
    (z : ℝ) :
    |primitiveCellExtension gMain z t - coshGaussianIntegralReal z t| ≤
      Real.exp (-(1 / (2 * t)) * z ^ 2 + (1 / 8) * t) *
        sSup ((fun q : ℝ ↦ |gMain q t - coshGaussianIntegralReal q t|) ''
          Icc (-t / 2) (t / 2)) := by
  let ε := sSup ((fun q : ℝ ↦ |gMain q t - coshGaussianIntegralReal q t|) '' Icc (-t / 2) (t / 2))
  have herr : ∀ y ∈ Icc (-t / 2) (t / 2), |gMain y t - coshGaussianIntegralReal y t| ≤ ε :=
    fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩
  calc |primitiveCellExtension gMain z t - coshGaussianIntegralReal z t|
      ≤ min (ε * Real.exp (-(1 / (2 * t)) * z ^ 2 + (1 / 8) * t)) ε :=
        primitiveCellExtension_error_bound ht gMain herr z
    _ ≤ ε * Real.exp (-(1 / (2 * t)) * z ^ 2 + (1 / 8) * t) := min_le_left _ _
    _ = Real.exp (-(1 / (2 * t)) * z ^ 2 + (1 / 8) * t) * ε := mul_comm _ _

private lemma mordell2g_backward_eq {t : ℝ} (f : ℝ → ℝ)
    (hrec : ∀ x : ℝ,
      Real.exp (-(1 / 2) * x) * f (x - (1 / 2) * t) +
        Real.exp ((1 / 2) * x) * f (x + (1 / 2) * t) =
      2 * Real.exp (-(1 / 8) * t))
    (x0 : ℝ) (k : ℕ) :
    f (x0 - (k : ℝ) * t) = backwardRecursionSteps t x0 (f x0) k := by
  let fNeg : ℝ → ℝ := fun y ↦ f (-y)
  have hrecNeg : ∀ x : ℝ,
      Real.exp (-(1 / 2) * x) * fNeg (x - (1 / 2) * t) +
        Real.exp ((1 / 2) * x) * fNeg (x + (1 / 2) * t) =
      2 * Real.exp (-(1 / 8) * t) := fun x ↦ by
    have hr := hrec (-x)
    dsimp only [fNeg]
    rw [show -(x - (1 / 2) * t) = -x + (1 / 2) * t by ring,
      show -(x + (1 / 2) * t) = -x - (1 / 2) * t by ring,
      show -(1 / 2) * x = (1 / 2) * (-x) by ring,
      show (1 / 2) * x = -(1 / 2) * (-x) by ring]
    linarith
  rw [backwardRecursionSteps_eq_forwardRecursionSteps,
    show x0 - (k : ℝ) * t = -(-x0 + (k : ℝ) * t) by ring]
  simpa [fNeg] using mordell2g_forward_eq fNeg hrecNeg (-x0) k

/-- Any function `gBar : ℝ → ℝ` satisfying Eq. (`\label{Mordell2g}`) everywhere on $\mathbb{R}$
coincides globally with `primitiveCellExtension (fun y _ ↦ gBar y)`. -/
theorem mordell2g_eq_primitiveCellExtension {t : ℝ} (ht : 0 < t) (gBar : ℝ → ℝ)
    (hrec : ∀ x : ℝ,
      Real.exp (-(1 / 2) * x) * gBar (x - (1 / 2) * t) +
        Real.exp ((1 / 2) * x) * gBar (x + (1 / 2) * t) =
      2 * Real.exp (-(1 / 8) * t))
    (z : ℝ) :
    gBar z = primitiveCellExtension (fun y _ ↦ gBar y) z t := by
  unfold primitiveCellExtension
  split_ifs with hz hpos
  · rfl
  · obtain ⟨_, hsum⟩ := primitiveCellReduce_spec ht (by linarith : 0 ≤ z)
    dsimp only
    rw [← mordell2g_forward_eq gBar hrec, hsum]
  · have hz_neg := lt_neg_half_of_not_mem hz hpos
    obtain ⟨_, hsum⟩ := primitiveCellReduce_spec ht (by linarith : 0 ≤ -z)
    dsimp only
    rw [← mordell2g_backward_eq gBar hrec]
    congr 1; linarith [hsum]

/-- Proposition 6.1 (`\label{properr}`, `\label{errbound}`) for any solution `gBar : ℝ → ℝ` of
Eq. (`\label{Mordell2g}`): if $|g_{\mathrm{bar}}(y) - g(y, t)| \le \varepsilon$ on
$[-t/2, t/2]$, then $|g_{\mathrm{bar}}(z) - g(z, t)| \le
\min\left(\varepsilon e^{-\frac{1}{2t}z^2 + \frac{1}{8}t},\; \varepsilon\right)$
for all $z \in \mathbb{R}$. -/
theorem mordell2g_extension_error_bound {t ε : ℝ} (ht : 0 < t) (gBar : ℝ → ℝ)
    (hrec : ∀ x : ℝ,
      Real.exp (-(1 / 2) * x) * gBar (x - (1 / 2) * t) +
        Real.exp ((1 / 2) * x) * gBar (x + (1 / 2) * t) =
      2 * Real.exp (-(1 / 8) * t))
    (herr : ∀ y ∈ Icc (-t / 2) (t / 2), |gBar y - coshGaussianIntegralReal y t| ≤ ε)
    (z : ℝ) :
    |gBar z - coshGaussianIntegralReal z t| ≤
      min (ε * Real.exp (-(1 / (2 * t)) * z ^ 2 + (1 / 8) * t)) ε := by
  rw [mordell2g_eq_primitiveCellExtension ht gBar hrec z]
  exact primitiveCellExtension_error_bound ht (fun y _ ↦ gBar y) herr z

/-- Exactness of Appendix C Algorithm 1 (`\label{alg:1}`, `\label{LNalgo}`): if `gMain y t`
equals $g(y, t)$ on the primitive cell $y \in [-t/2, t/2]$, then Algorithm 1 returns $g(x, t)$
for every $x \in \mathbb{R}$. -/
theorem coshGaussianIntegralAlgorithm_eq_of_exact {t : ℝ} (ht : 0 < t)
    (gMain : ℝ → ℝ → ℝ)
    (hexact : ∀ y ∈ Icc (-t / 2) (t / 2), gMain y t = coshGaussianIntegralReal y t)
    (x : ℝ) :
    coshGaussianIntegralAlgorithm gMain x t = coshGaussianIntegralReal x t := by
  unfold coshGaussianIntegralAlgorithm
  dsimp only
  obtain ⟨hcell, hsum⟩ := primitiveCell_spec ht x
  rw [hexact _ hcell, forwardRecursionSteps_eq_exact ht, hsum]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, coshGaussianIntegralReal_neg x ht]

/-- Global tail error bound for Appendix C Algorithm 1 (`\label{alg:1}`, `\label{LNalgo}`,
Proposition 6.1 `\label{properr}`, Eq. (51) `\label{errbound}`): if the primitive-cell
approximation error satisfies $|g_{\mathrm{Main}}(y, t) - g(y, t)| \le \varepsilon$ for all
$y \in [-t/2, t/2]$, then for all $x \in \mathbb{R}$,
$$|\mathrm{coshGaussianIntegralAlgorithm}(g_{\mathrm{Main}}, x, t) - g(x, t)| \le
\min\left(\varepsilon e^{-\frac{1}{2t}x^2 + \frac{1}{8}t},\; \varepsilon\right).$$ -/
theorem coshGaussianIntegralAlgorithm_error_bound {t ε : ℝ} (ht : 0 < t)
    (gMain : ℝ → ℝ → ℝ)
    (herr : ∀ y ∈ Icc (-t / 2) (t / 2), |gMain y t - coshGaussianIntegralReal y t| ≤ ε)
    (x : ℝ) :
    |coshGaussianIntegralAlgorithm gMain x t - coshGaussianIntegralReal x t| ≤
      min (ε * Real.exp (-(1 / (2 * t)) * x ^ 2 + (1 / 8) * t)) ε := by
  unfold coshGaussianIntegralAlgorithm
  dsimp only
  obtain ⟨hcell, hsum⟩ := primitiveCell_spec ht x
  set cell := primitiveCellReduce |x| t
  have hg_cell : coshGaussianIntegralReal x t =
      coshGaussianIntegralReal (cell.1 + (cell.2 : ℝ) * t) t := by
    rw [hsum]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, coshGaussianIntegralReal_neg x ht]
  rw [hg_cell]
  have hcell_err := herr _ hcell
  refine le_min ?_ ?_
  · calc |forwardRecursionSteps t cell.1 (gMain cell.1 t) cell.2 -
            coshGaussianIntegralReal (cell.1 + (cell.2 : ℝ) * t) t|
        ≤ Real.exp (-(1 / (2 * t)) * (cell.1 + (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) *
            |gMain cell.1 t - coshGaussianIntegralReal cell.1 t| :=
          forwardRecursionSteps_error_bound ht hcell _ _
      _ ≤ Real.exp (-(1 / (2 * t)) * (cell.1 + (cell.2 : ℝ) * t) ^ 2 + (1 / 8) * t) * ε :=
          mul_le_mul_of_nonneg_left hcell_err (Real.exp_pos _).le
      _ = ε * Real.exp (-(1 / (2 * t)) * x ^ 2 + (1 / 8) * t) := by
          rw [hsum, sq_abs, mul_comm]
  · exact le_trans (forwardRecursionSteps_error_le_initial ht hcell _ _) hcell_err

end Papers.arxiv_2607_07889
