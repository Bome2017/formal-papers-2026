module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.OrderedBellBernoulli
public import Papers.arxiv_2610_13864.SquarefreeDivisorPolynomials

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Primorial Root Sets, Bernoulli Divisor Sums, and Even Zeta Values

This module formalizes Example 4.5, Theorem 4.6 (`\label{thm11sf}`), Remark 4.7, and Corollary 4.8
from Section 4 (`\label{sec:Bell}`) of Martin N. Huxley, Matthew C. Lettington, and Karl Michael
Schmidt, *On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), under
standard Lean axioms.

## Main declarations

* `divisorPolyP_210_eq_zero_iff`, `divisorPolyQ_210_eq_zero_iff`,
  `divisorPolyP_210_ne_zero_of_mem_fubiniFiveRootSetP`,
  `divisorPolyQ_210_ne_zero_of_mem_fubiniFiveRootSetQ`, `divisorPolyP_2310_eq_zero_iff`,
  `divisorPolyQ_2310_eq_zero_iff`: complete root characterizations for $n = 210$ ($\omega = 4$) and
  $n = 2310$ ($\omega = 5$).
* `bernoulli_cardDistinctFactors_eq_sum_nonTrivialDivisor`,
  `bernoulli'_cardDistinctFactors_eq_sum_balancedDivisor`,
  `bernoulli_cardDistinctFactors_eq_sign_mul_sum_balancedDivisor`,
  `integral_mul_divisorPolyP_neg_one_zero`, `integral_mul_divisorPolyQ_zero_one`: Bernoulli divisor
  sums and interval integrals for squarefree $n \ge 2$.
* `sum_nonTrivialDivisor_div_eq_zero_of_squarefree_odd`,
  `sum_balancedDivisor_div_eq_zero_of_squarefree_odd`: vanishing for non-prime squarefree $n$ with
  odd $\omega(n)$.
* `riemannZeta_two_mul_eq_sum_balancedDivisor`, `re_riemannZeta_two_mul_eq_sum_balancedDivisor`,
  `sum_balancedDivisor_div_six_and_zeta_two`: $\zeta(2t)$ via balanced divisor sums when
  $\omega(n) = 2t$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 4
  (`\label{sec:Bell}`):
  * Example 4.5: `squarefree_210`, `cardDistinctFactors_210`, `squarefree_2310`,
    `cardDistinctFactors_2310`, `divisorPolyP_210_eq_zero_iff`, `divisorPolyQ_210_eq_zero_iff`,
    `divisorPolyP_210_ne_zero_of_mem_fubiniFiveRootSetP`,
    `divisorPolyQ_210_ne_zero_of_mem_fubiniFiveRootSetQ`, `divisorPolyP_2310_eq_zero_iff`,
    `divisorPolyQ_2310_eq_zero_iff`.
  * Theorem 4.6 (`\label{thm11sf}`, `\eqref{eq:Bwn}`):
    `bernoulli_cardDistinctFactors_eq_sum_nonTrivialDivisor`,
    `bernoulli'_cardDistinctFactors_eq_sum_balancedDivisor`,
    `bernoulli_cardDistinctFactors_eq_sign_mul_sum_balancedDivisor`,
    `integral_mul_divisorPolyP_eq_integral_fubiniPoly`,
    `integral_re_mul_divisorPolyP_neg_one_zero`, `integral_mul_divisorPolyP_neg_one_zero`,
    `integral_mul_divisorPolyQ_eq_integral_signedFubiniPoly`,
    `integral_re_mul_divisorPolyQ_zero_one`, `integral_mul_divisorPolyQ_zero_one`.
  * Remark 4.7: `sum_nonTrivialDivisor_div_eq_zero_of_squarefree_odd`,
    `sum_balancedDivisor_div_eq_zero_of_squarefree_odd`.
  * Corollary 4.8: `riemannZeta_two_mul_eq_sum_balancedDivisor`,
    `re_riemannZeta_two_mul_eq_sum_balancedDivisor`, `sum_balancedDivisor_div_six_and_zeta_two`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset

private lemma one_le_cardDistinctFactors_of_squarefree_of_two_le {n : ℕ} (hn : Squarefree n)
    (hn2 : 2 ≤ n) : 1 ≤ cardDistinctFactors n := by
  rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn]
  exact cardFactors_pos_iff_one_lt.mpr hn2

/-! ### 4. Explicit roots at `n = 210` and `n = 2310` -/

section PrimorialRootSets

private lemma squarefree_mul_prime {a p : ℕ} (ha : Squarefree a) (hp : p.Prime) (hndvd : ¬ p ∣ a) :
    Squarefree (a * p) :=
  (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hndvd).symm).mpr ⟨ha, hp.squarefree⟩

/-- The primorial $210 = 2 \cdot 3 \cdot 5 \cdot 7$ is squarefree. -/
theorem squarefree_210 : Squarefree (210 : ℕ) := by
  have h30 : Squarefree (30 : ℕ) :=
    squarefree_mul_prime squarefree_6 (by decide : Nat.Prime 5) (by omega)
  exact squarefree_mul_prime h30 (by decide : Nat.Prime 7) (by omega)

/-- The primorial $210 = 2 \cdot 3 \cdot 5 \cdot 7$ has $4$ distinct prime factors. -/
theorem cardDistinctFactors_210 : cardDistinctFactors 210 = 4 := by
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree (by norm_num)).mpr squarefree_210,
    show (210 : ℕ) = 6 * 5 * 7 from rfl, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_mul (by norm_num) (by norm_num),
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree (by norm_num)).mpr squarefree_6,
    cardDistinctFactors_6, cardFactors_apply_prime hp5, cardFactors_apply_prime hp7]

/-- The primorial $2310 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ is squarefree. -/
theorem squarefree_2310 : Squarefree (2310 : ℕ) :=
  squarefree_mul_prime squarefree_210 (by decide : Nat.Prime 11) (by omega)

/-- The primorial $2310 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ has $5$ distinct prime factors. -/
theorem cardDistinctFactors_2310 : cardDistinctFactors 2310 = 5 := by
  have hp11 : Nat.Prime 11 := by decide
  rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree (by norm_num)).mpr squarefree_2310,
    show (2310 : ℕ) = 210 * 11 from rfl, cardFactors_mul (by norm_num) (by norm_num),
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree (by norm_num)).mpr squarefree_210,
    cardDistinctFactors_210, cardFactors_apply_prime hp11]

/-- Complete characterization of the complex roots of $P(210, \cdot)$:
$$P(210, z) = 0 \iff
z = -\frac{1}{2} \lor z = -\frac{1}{2} + \frac{1}{\sqrt{6}} \lor
z = -\frac{1}{2} - \frac{1}{\sqrt{6}}.$$ -/
theorem divisorPolyP_210_eq_zero_iff (z : ℂ) :
    divisorPolyP z 210 = 0 ↔
      z = -1 / 2 ∨ z = -1 / 2 + 1 / (Real.sqrt 6 : ℂ) ∨ z = -1 / 2 - 1 / (Real.sqrt 6 : ℂ) := by
  rw [divisorPolyP_apply_of_squarefree squarefree_210, cardDistinctFactors_210,
    aeval_complex_reducedFubiniPoly_four_eq_zero_iff]

/-- Complete characterization of the complex roots of $Q(210, \cdot)$:
$Q(210, z) = 0 \iff z = \frac{1}{2} \lor z = \frac{1}{2} + \frac{1}{\sqrt{6}} \lor
z = \frac{1}{2} - \frac{1}{\sqrt{6}}$. -/
theorem divisorPolyQ_210_eq_zero_iff (z : ℂ) :
    divisorPolyQ z 210 = 0 ↔
      z = 1 / 2 ∨ z = 1 / 2 + 1 / (Real.sqrt 6 : ℂ) ∨ z = 1 / 2 - 1 / (Real.sqrt 6 : ℂ) := by
  rw [divisorPolyQ_apply_of_squarefree squarefree_210, cardDistinctFactors_210,
    aeval_complex_reducedFubiniPoly_four_eq_zero_iff]
  refine or_congr ?_ (or_congr ?_ ?_) <;> (constructor <;> intro h <;> linear_combination h)

/-- None of the four nested-radical elements of `fubiniFiveRootSetP` is a root of
$P(210, \cdot)$. -/
theorem divisorPolyP_210_ne_zero_of_mem_fubiniFiveRootSetP :
    ∀ z ∈ fubiniFiveRootSetP, divisorPolyP z 210 ≠ 0 := by
  intro z hz
  rw [divisorPolyP_apply_of_squarefree squarefree_210, cardDistinctFactors_210]
  exact aeval_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetP z hz

/-- None of the four nested-radical elements of `fubiniFiveRootSetQ` is a root of
$Q(210, \cdot)$. -/
theorem divisorPolyQ_210_ne_zero_of_mem_fubiniFiveRootSetQ :
    ∀ z ∈ fubiniFiveRootSetQ, divisorPolyQ z 210 ≠ 0 := by
  intro z hz
  rw [divisorPolyQ_apply_of_squarefree squarefree_210, cardDistinctFactors_210]
  exact aeval_sub_one_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetQ z hz

/-- Complete characterization of the complex roots of $P(2310, \cdot)$:
$P(2310, z) = 0 \iff z \in \mathrm{fubiniFiveRootSetP}$. -/
theorem divisorPolyP_2310_eq_zero_iff (z : ℂ) :
    divisorPolyP z 2310 = 0 ↔ z ∈ fubiniFiveRootSetP := by
  rw [divisorPolyP_apply_of_squarefree squarefree_2310, cardDistinctFactors_2310,
    aeval_reducedFubiniPoly_five_eq_zero_iff]

/-- Complete characterization of the complex roots of $Q(2310, \cdot)$:
$Q(2310, z) = 0 \iff z \in \mathrm{fubiniFiveRootSetQ}$. -/
theorem divisorPolyQ_2310_eq_zero_iff (z : ℂ) :
    divisorPolyQ z 2310 = 0 ↔ z ∈ fubiniFiveRootSetQ := by
  rw [divisorPolyQ_apply_of_squarefree squarefree_2310, cardDistinctFactors_2310,
    aeval_sub_one_reducedFubiniPoly_five_eq_zero_iff]

end PrimorialRootSets

/-! ### 5. Bernoulli numbers, divisor sums, and interval integrals -/

section BernoulliAndIntegrals

/-- For every squarefree integer $n \ge 2$, the Bernoulli number $B_{\omega(n)}$ equals
$\sum_{k=1}^{\omega(n)} \frac{(-1)^k c_k(n)}{k + 1}$. -/
theorem bernoulli_cardDistinctFactors_eq_sum_nonTrivialDivisor {n : ℕ} (hn : Squarefree n)
    (hn2 : 2 ≤ n) :
    bernoulli (cardDistinctFactors n) =
      ∑ k ∈ Finset.Icc 1 (cardDistinctFactors n),
        (-1 : ℚ) ^ k * (nonTrivialDivisor k n : ℚ) / ((k : ℚ) + 1) := by
  rw [bernoulli_eq_sum_Icc_stirlingSecond
    (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nonTrivialDivisor_apply_of_squarefree hn, Nat.cast_mul]

/-- For every squarefree integer $n \ge 2$, the positive Bernoulli number $B_{\omega(n)}^+$
(`bernoulli' (ω n)`) equals $\sum_{k=1}^{\omega(n)} \frac{c_k^{(-k)}(n)}{k + 1}$. -/
theorem bernoulli'_cardDistinctFactors_eq_sum_balancedDivisor {n : ℕ} (hn : Squarefree n)
    (hn2 : 2 ≤ n) :
    bernoulli' (cardDistinctFactors n) =
      ∑ k ∈ Finset.Icc 1 (cardDistinctFactors n),
        (balancedDivisor k n : ℚ) / ((k : ℚ) + 1) := by
  rw [bernoulli'_eq_sum_Icc_stirlingSecond
    (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [balancedDivisor_apply_of_squarefree hn, add_comm k (cardDistinctFactors n)]
  push_cast; ring

/-- For every squarefree integer $n \ge 2$,
$B_{\omega(n)} = (-1)^{\omega(n)} \sum_{k=1}^{\omega(n)} \frac{c_k^{(-k)}(n)}{k + 1}$. -/
theorem bernoulli_cardDistinctFactors_eq_sign_mul_sum_balancedDivisor {n : ℕ} (hn : Squarefree n)
    (hn2 : 2 ≤ n) :
    bernoulli (cardDistinctFactors n) =
      (-1 : ℚ) ^ cardDistinctFactors n *
        ∑ k ∈ Finset.Icc 1 (cardDistinctFactors n),
          (balancedDivisor k n : ℚ) / ((k : ℚ) + 1) := by
  rw [← bernoulli'_cardDistinctFactors_eq_sum_balancedDivisor hn hn2, bernoulli'_eq_bernoulli,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma aeval_complex_ofReal_int_poly (p : Polynomial ℤ) (x : ℝ) :
    Polynomial.aeval (x : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [zsmul_eq_mul]

private lemma continuous_aeval_complex_int_poly (p : Polynomial ℤ) :
    Continuous (fun x : ℝ ↦ Polynomial.aeval (x : ℂ) p) := by
  rw [funext (aeval_complex_ofReal_int_poly p)]
  exact Complex.continuous_ofReal.comp (Polynomial.continuous_aeval p)

/-- For every $n \in \mathbb{N}$ and $a, b \in \mathbb{R}$, the complex function
$x \mapsto x\,P(n, x)$ is interval integrable on $[a, b]$. -/
theorem intervalIntegrable_mul_divisorPolyP (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) * divisorPolyP (x : ℂ) n) MeasureTheory.volume a b := by
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) * divisorPolyP (x : ℂ) n) := by
    simp only [divisorPolyP_apply]
    exact Complex.continuous_ofReal.mul
      (continuous_aeval_complex_int_poly (nonTrivialDivisorPoly n))
  exact hcont.intervalIntegrable a b

/-- For every $n \in \mathbb{N}$ and $a, b \in \mathbb{R}$, the complex function
$x \mapsto x\,Q(n, x)$ is interval integrable on $[a, b]$. -/
theorem intervalIntegrable_mul_divisorPolyQ (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) * divisorPolyQ (x : ℂ) n) MeasureTheory.volume a b := by
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) * divisorPolyQ (x : ℂ) n) := by
    simp only [divisorPolyQ_apply]
    exact Complex.continuous_ofReal.mul
      (continuous_aeval_complex_int_poly (balancedDivisorPoly n))
  exact hcont.intervalIntegrable a b

/-- For every squarefree integer $n$, the complex interval integral
$\int_{-1}^0 x\,P(n, x)\,\mathrm{d}x$ equals $\int_{-1}^0 F_{\omega(n)}(x)\,\mathrm{d}x$. -/
theorem integral_mul_divisorPolyP_eq_integral_fubiniPoly {n : ℕ} (hn : Squarefree n) :
    (∫ x in (-1 : ℝ)..0, (x : ℂ) * divisorPolyP (x : ℂ) n) =
      ∫ x in (-1 : ℝ)..0,
        Polynomial.aeval (x : ℂ) (fubiniPoly (cardDistinctFactors n)) := by
  congr 1 with x
  exact mul_divisorPolyP_apply_of_squarefree hn (x : ℂ)

/-- For every squarefree integer $n$, the real interval integral
$\int_{-1}^0 x\,\mathrm{Re}(P(n, x))\,\mathrm{d}x$ equals
$\int_{-1}^0 F_{\omega(n)}(x)\,\mathrm{d}x$. -/
theorem integral_re_mul_divisorPolyP_eq_integral_fubiniPoly {n : ℕ} (hn : Squarefree n) :
    (∫ x in (-1 : ℝ)..0, x * (divisorPolyP (x : ℂ) n).re) =
      ∫ x in (-1 : ℝ)..0,
        Polynomial.aeval x (fubiniPoly (cardDistinctFactors n)) := by
  congr 1 with x
  rw [divisorPolyP_apply_of_squarefree hn, aeval_complex_ofReal_int_poly, Complex.ofReal_re,
    ← X_mul_reducedFubiniPoly, map_mul, Polynomial.aeval_X]

/-- For every squarefree integer $n \ge 2$,
$\int_{-1}^0 x\,\mathrm{Re}(P(n, x))\,\mathrm{d}x = B_{\omega(n)}$ in $\mathbb{R}$. -/
theorem integral_re_mul_divisorPolyP_neg_one_zero {n : ℕ} (hn : Squarefree n) (hn2 : 2 ≤ n) :
    (∫ x in (-1 : ℝ)..0, x * (divisorPolyP (x : ℂ) n).re) =
      (bernoulli (cardDistinctFactors n) : ℝ) := by
  rw [integral_re_mul_divisorPolyP_eq_integral_fubiniPoly hn,
    integral_fubiniPoly_neg_one_zero (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]

/-- For every squarefree integer $n \ge 2$,
$\int_{-1}^0 x\,P(n, x)\,\mathrm{d}x = B_{\omega(n)}$ in $\mathbb{C}$. -/
theorem integral_mul_divisorPolyP_neg_one_zero {n : ℕ} (hn : Squarefree n) (hn2 : 2 ≤ n) :
    (∫ x in (-1 : ℝ)..0, (x : ℂ) * divisorPolyP (x : ℂ) n) =
      (bernoulli (cardDistinctFactors n) : ℂ) := by
  rw [integral_mul_divisorPolyP_eq_integral_fubiniPoly hn,
    funext (aeval_complex_ofReal_int_poly _), intervalIntegral.integral_ofReal,
    integral_fubiniPoly_neg_one_zero (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]
  norm_cast

/-- For every squarefree integer $n$, the complex interval integral
$\int_0^1 x\,Q(n, x)\,\mathrm{d}x$ equals $\int_0^1 F_{\omega(n)}^-(x)\,\mathrm{d}x$. -/
theorem integral_mul_divisorPolyQ_eq_integral_signedFubiniPoly {n : ℕ} (hn : Squarefree n) :
    (∫ x in (0 : ℝ)..1, (x : ℂ) * divisorPolyQ (x : ℂ) n) =
      ∫ x in (0 : ℝ)..1,
        Polynomial.aeval (x : ℂ) (signedFubiniPoly (cardDistinctFactors n)) := by
  congr 1 with x
  exact mul_divisorPolyQ_apply_of_squarefree hn (x : ℂ)

/-- For every squarefree integer $n$, the real interval integral
$\int_0^1 x\,\mathrm{Re}(Q(n, x))\,\mathrm{d}x$ equals
$\int_0^1 F_{\omega(n)}^-(x)\,\mathrm{d}x$. -/
theorem integral_re_mul_divisorPolyQ_eq_integral_signedFubiniPoly {n : ℕ} (hn : Squarefree n) :
    (∫ x in (0 : ℝ)..1, x * (divisorPolyQ (x : ℂ) n).re) =
      ∫ x in (0 : ℝ)..1,
        Polynomial.aeval x (signedFubiniPoly (cardDistinctFactors n)) := by
  congr 1 with x
  rw [divisorPolyQ_apply, aeval_complex_ofReal_int_poly, Complex.ofReal_re,
    ← X_mul_balancedDivisorPoly_of_squarefree hn, map_mul, Polynomial.aeval_X]

/-- For every squarefree integer $n \ge 2$,
$\int_0^1 x\,\mathrm{Re}(Q(n, x))\,\mathrm{d}x = B_{\omega(n)}^+$ in $\mathbb{R}$. -/
theorem integral_re_mul_divisorPolyQ_zero_one {n : ℕ} (hn : Squarefree n) (hn2 : 2 ≤ n) :
    (∫ x in (0 : ℝ)..1, x * (divisorPolyQ (x : ℂ) n).re) =
      (bernoulli' (cardDistinctFactors n) : ℝ) := by
  rw [integral_re_mul_divisorPolyQ_eq_integral_signedFubiniPoly hn,
    integral_signedFubiniPoly_zero_one (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]

/-- For every squarefree integer $n \ge 2$,
$\int_0^1 x\,Q(n, x)\,\mathrm{d}x = B_{\omega(n)}^+$ in $\mathbb{C}$. -/
theorem integral_mul_divisorPolyQ_zero_one {n : ℕ} (hn : Squarefree n) (hn2 : 2 ≤ n) :
    (∫ x in (0 : ℝ)..1, (x : ℂ) * divisorPolyQ (x : ℂ) n) =
      (bernoulli' (cardDistinctFactors n) : ℂ) := by
  rw [integral_mul_divisorPolyQ_eq_integral_signedFubiniPoly hn,
    funext (aeval_complex_ofReal_int_poly _), intervalIntegral.integral_ofReal,
    integral_signedFubiniPoly_zero_one (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]
  norm_cast

private lemma two_le_and_one_lt_cardDistinctFactors_of_squarefree_odd_not_prime {n : ℕ}
    (hn : Squarefree n) (hodd : Odd (cardDistinctFactors n)) (hnp : ¬ n.Prime) :
    2 ≤ n ∧ 1 < cardDistinctFactors n := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne_zero
  have hω_ne0 : cardDistinctFactors n ≠ 0 := fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
  have hn_ne1 : n ≠ 1 := fun h1 ↦ hω_ne0 (h1 ▸ cardDistinctFactors_one)
  have hω_ne1 : cardDistinctFactors n ≠ 1 := fun hω1 ↦ hnp <| by
    rw [← cardFactors_eq_one_iff_prime,
      ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn]
    exact hω1
  exact ⟨by omega, by omega⟩

/-- When $n$ is squarefree, has an odd number of distinct prime factors, and is not prime itself,
$\sum_{k=1}^{\omega(n)} \frac{(-1)^k c_k(n)}{k + 1} = 0$. -/
theorem sum_nonTrivialDivisor_div_eq_zero_of_squarefree_odd {n : ℕ} (hn : Squarefree n)
    (hodd : Odd (cardDistinctFactors n)) (hnp : ¬ n.Prime) :
    ∑ k ∈ Finset.Icc 1 (cardDistinctFactors n),
        (-1 : ℚ) ^ k * (nonTrivialDivisor k n : ℚ) / ((k : ℚ) + 1) = 0 := by
  obtain ⟨hn2, hω_gt1⟩ :=
    two_le_and_one_lt_cardDistinctFactors_of_squarefree_odd_not_prime hn hodd hnp
  rw [← bernoulli_cardDistinctFactors_eq_sum_nonTrivialDivisor hn hn2]
  exact bernoulli_eq_zero_of_odd hodd hω_gt1

/-- When $n$ is squarefree, has an odd number of distinct prime factors, and is not prime itself,
$\sum_{k=1}^{\omega(n)} \frac{c_k^{(-k)}(n)}{k + 1} = 0$. -/
theorem sum_balancedDivisor_div_eq_zero_of_squarefree_odd {n : ℕ} (hn : Squarefree n)
    (hodd : Odd (cardDistinctFactors n)) (hnp : ¬ n.Prime) :
    ∑ k ∈ Finset.Icc 1 (cardDistinctFactors n),
        (balancedDivisor k n : ℚ) / ((k : ℚ) + 1) = 0 := by
  obtain ⟨hn2, hω_gt1⟩ :=
    two_le_and_one_lt_cardDistinctFactors_of_squarefree_odd_not_prime hn hodd hnp
  rw [← bernoulli'_cardDistinctFactors_eq_sum_balancedDivisor hn hn2,
    ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  exact bernoulli_eq_zero_of_odd hodd hω_gt1

end BernoulliAndIntegrals

/-! ### 6. Even Riemann zeta values via balanced divisor functions -/

section EvenZetaValues

private lemma bernoulli_two_mul_eq_range_sum_balancedDivisor {t n : ℕ} (ht : 1 ≤ t)
    (hn : Squarefree n) (hω : cardDistinctFactors n = 2 * t) :
    bernoulli (2 * t) =
      ∑ k ∈ Finset.range (2 * t + 1), (balancedDivisor k n : ℚ) / ((k : ℚ) + 1) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne_zero
  have hn_ne1 : n ≠ 1 := fun h1 ↦ by rw [h1, cardDistinctFactors_one] at hω; omega
  have hber := bernoulli_cardDistinctFactors_eq_sign_mul_sum_balancedDivisor hn (by omega)
  rw [hω, pow_mul, neg_one_sq, one_pow, one_mul] at hber
  rw [hber]
  have hsplit : Finset.range (2 * t + 1) = insert 0 (Finset.Icc 1 (2 * t)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), balancedDivisor_zero, one_apply_ne hn_ne1]
  simp

/-- For every integer $t \ge 1$ and every squarefree natural number $n$ with $\omega(n) = 2t$,
$$\zeta(2t) = \frac{(-1)^{t + 1} 2^{2t - 1} \pi^{2t}}{(2t)!}
  \sum_{k=0}^{2t} \frac{c_k^{(-k)}(n)}{k + 1}.$$ -/
theorem riemannZeta_two_mul_eq_sum_balancedDivisor {t n : ℕ} (ht : 1 ≤ t) (hn : Squarefree n)
    (hω : cardDistinctFactors n = 2 * t) :
    riemannZeta (2 * (t : ℂ)) =
      (-1 : ℂ) ^ (t + 1) * (2 : ℂ) ^ (2 * t - 1) * (Real.pi : ℂ) ^ (2 * t) /
        ((2 * t).factorial : ℂ) *
        ∑ k ∈ Finset.range (2 * t + 1), (balancedDivisor k n : ℂ) / ((k : ℂ) + 1) := by
  rw [riemannZeta_two_mul_nat (by omega : t ≠ 0),
    bernoulli_two_mul_eq_range_sum_balancedDivisor ht hn hω]
  push_cast; ring

/-- Real-part specialization: for every integer $t \ge 1$ and every squarefree natural number $n$
with $\omega(n) = 2t$,
$$\mathrm{Re}(\zeta(2t)) = \frac{(-1)^{t + 1} 2^{2t - 1} \pi^{2t}}{(2t)!}
  \sum_{k=0}^{2t} \frac{c_k^{(-k)}(n)}{k + 1}.$$ -/
theorem re_riemannZeta_two_mul_eq_sum_balancedDivisor {t n : ℕ} (ht : 1 ≤ t) (hn : Squarefree n)
    (hω : cardDistinctFactors n = 2 * t) :
    (riemannZeta (2 * (t : ℂ))).re =
      (-1 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (2 * t - 1) * Real.pi ^ (2 * t) /
        ((2 * t).factorial : ℝ) *
        ∑ k ∈ Finset.range (2 * t + 1), (balancedDivisor k n : ℝ) / ((k : ℝ) + 1) := by
  have h := riemannZeta_two_mul_eq_sum_balancedDivisor ht hn hω
  have hrhs_real :
      (-1 : ℂ) ^ (t + 1) * (2 : ℂ) ^ (2 * t - 1) * (Real.pi : ℂ) ^ (2 * t) /
          ((2 * t).factorial : ℂ) *
          (∑ k ∈ Finset.range (2 * t + 1), (balancedDivisor k n : ℂ) / ((k : ℂ) + 1)) =
        (((-1 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (2 * t - 1) * Real.pi ^ (2 * t) /
          ((2 * t).factorial : ℝ) *
          ∑ k ∈ Finset.range (2 * t + 1), (balancedDivisor k n : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, hrhs_real, Complex.ofReal_re]

/-- Concrete specialization at $(t, n) = (1, 6)$ ($\omega(6) = 2$): the balanced divisor sum
evaluates to $\sum_{k=0}^2 \frac{c_k^{(-k)}(6)}{k + 1} = \frac{1}{6}$, yielding
$\zeta(2) = \frac{\pi^2}{6}$. -/
theorem sum_balancedDivisor_div_six_and_zeta_two :
    (∑ k ∈ Finset.range 3, (balancedDivisor k 6 : ℚ) / ((k : ℚ) + 1)) = 1 / 6 ∧
      riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hsum : (∑ k ∈ Finset.range 3, (balancedDivisor k 6 : ℚ) / ((k : ℚ) + 1)) = 1 / 6 := by
    rw [← bernoulli_two_mul_eq_range_sum_balancedDivisor (t := 1) le_rfl squarefree_6
      cardDistinctFactors_6]
    norm_num [bernoulli_two]
  refine ⟨hsum, ?_⟩
  have hzeta :=
    riemannZeta_two_mul_eq_sum_balancedDivisor (t := 1) (n := 6) le_rfl squarefree_6
      cardDistinctFactors_6
  have hsumC : (∑ k ∈ Finset.range 3, (balancedDivisor k 6 : ℂ) / ((k : ℂ) + 1)) = 1 / 6 := by
    have hc := congrArg (Rat.cast (K := ℂ)) hsum; push_cast at hc; exact hc
  rw [show (2 : ℂ) = 2 * (1 : ℕ) by norm_num, hzeta, show 2 * 1 + 1 = 3 from rfl, hsumC]
  norm_num [Nat.factorial]; ring

end EvenZetaValues


end Papers.arxiv_2610_13864
