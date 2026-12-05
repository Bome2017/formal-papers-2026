module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Matthias Beck,
   "Bergeron's conjecture & a tale of two binomial coefficients", arXiv:2607.04050,
   https://arxiv.org/abs/2607.04050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04050.Combinatorics
public import Papers.arxiv_2607_04050.GammaProof
public import Papers.arxiv_2607_04050.RealProof

/-!
# Bergeron's Conjecture & A Tale of Two Binomial Coefficients

Complete Lean 4 formalization of Tewodros Amdeberhan and Matthias Beck, *"Bergeron's Conjecture &
A Tale of Two Binomial Coefficients"*, `arXiv:2607.04050` (`arXiv math.CO (2026)`, 2026-07-04,
https://arxiv.org/abs/2607.04050).

## Mathematical scope

All definitions, lemmas, and theorems in this formalization are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven
conjecture hypotheses assumed on any proved theorem:

- **Section 1 — Gaussian polynomials, Vessenes' conjecture, and the `q = 1` specialization
  (`Papers.arxiv_2607_04050.RealProof`)**:
  coefficient-wise polynomial inequality `PolyCoeffLe`, statements of `BergeronConjecture` and
  `VessenesConjecture` (together with integer-quantified and Schur-basis coordinate equivalences),
  two-variable plethysm evaluation `(h_n ∘ h_k)(1, q) = binom(n + k, k)_q`, two-variable Schur
  polynomial evaluation at `(1, X)` as a contiguous unimodal sum `∑_{m=r₁}^{r₀} X^m`, Bergeron's
  implication `VessenesConjecture → BergeronConjecture`, the `q = 1` specialization
  `binom(a + d, a) ≤ binom(b + c, b)` for `1 ≤ a < b < c < d` with `a d = b c`, and the bounded
  Young-diagram box interpretation `card (BoxDiagram a d) ≤ card (BoxDiagram b c)`.
- **Section 2 — Real-top binomial coefficients and first calculus proof
  (`Papers.arxiv_2607_04050.RealProof`)**:
  equivalence between `Ring.choose x n`, `(descPochhammer ℝ n).eval x / n!`, and Euler's
  Gamma-binomial `Real.gammaChoose x n`; the ratio functions `prodRatio`, `binomRatio`, and
  `auxQuad`; exact logarithmic derivative and lower bound on `[1, ∞)`; strict monotonicity of
  `prodRatio` and `binomRatio`; the real-parameter inequality
  `Ring.choose (a + β b) a ≤ Ring.choose (b + β a) b` for `1 ≤ a < b` and real `β ≥ 1`; the
  real-top Chu–Vandermonde identity; and the first deduction of the `q = 1` binomial inequality.
- **Section 3 — Gamma-function proof (`Papers.arxiv_2607_04050.GammaProof`)**:
  the logarithmic Gamma-binomial function `logGammaBinom θ x = log (gammaChoose (x + θ / x) x)`,
  its log-Gamma decomposition and digamma derivative formula, secant-slope monotonicity from
  strict concavity of `Real.digamma` on `(0, ∞)`, monotonicity (and strict monotonicity) of
  `logGammaBinom θ` on `(0, √θ]` for `θ > 0`, and the second deduction of the `q = 1` binomial
  inequality via `θ = a d = b c`.
- **Section 4 — Combinatorial double-counting proof (`Papers.arxiv_2607_04050.Combinatorics`)**:
  Euclidean division-algorithm cardinality identities for `b = n a + r`, the explicit subset-linking
  incidence family `linkedPairs U V a m` on disjoint finite sets `U` and `V`, exact `𝓑`-side fiber
  enumeration, `𝓐`-side fiber lower bounds, and the combinatorial double-counting + induction proof
  of `(a + β b).choose a ≤ (b + β a).choose b` for integers `1 ≤ a < b` and `β ≥ 2` (with base case
  `β = 2`).

## Main declarations (umbrella non-vacuity benchmarks)

- `Papers.arxiv_2607_04050.benchmark_q_eq_one_two_three_four_six`: concrete intended-domain
  witness `(a, b, c, d) = (2, 3, 4, 6)` with `1 ≤ 2 < 3 < 4 < 6` and `2 * 6 = 3 * 4 = 12`,
  satisfying `(2 + 6).choose 2 = 28 < 35 = (3 + 4).choose 3` and
  `PolyCoeffLe (polyQBinom ℤ 8 2) (polyQBinom ℤ 7 3)`.
- `Papers.arxiv_2607_04050.benchmark_real_choose_half_step`: concrete non-integer real-parameter
  witness `(a, b, β) = (2, 3, 3 / 2)` verifying strict inequality
  `Ring.choose (2 + (3 / 2) * 3) 2 < Ring.choose (3 + (3 / 2) * 2) 3`.
- `Papers.arxiv_2607_04050.benchmark_logGammaBinom_twelve`: concrete continuous witness `θ = 12`
  verifying `logGammaBinom 12 2 < logGammaBinom 12 3` on `(0, √12]`.
- `Papers.arxiv_2607_04050.benchmark_combinatorial_beta_three`: concrete combinatorial witness
  `(a, b, β) = (2, 5, 3)` verifying `(2 + 3 * 5).choose 2 = 136 ≤ 462 = (5 + 3 * 2).choose 5`.

## Source correspondence

Source file: `bergeron.tex` (`arXiv:2607.04050`):
- Section 1 (`bconjecture`):
  `Papers/arxiv_2607_04050/RealProof.lean`.
- Section 2 (`\label{real_case}`, Chu–Vandermonde remark):
  `Papers/arxiv_2607_04050/RealProof.lean`.
- Section 3 (`\label{q=1_thr_gamma}` and second proof of `\label{thm:q=1_case}`):
  `Papers/arxiv_2607_04050/GammaProof.lean`.
- Section 4 (`\label{sec:combin1}`, and general integer `β ≥ 2` theorem):
  `Papers/arxiv_2607_04050/Combinatorics.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04050

private theorem polyQBinom_eight_two_eq :
    QAnalogue.polyQBinom ℤ 8 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 +
        3 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 9 +
        2 * Polynomial.X ^ 10 + Polynomial.X ^ 11 + Polynomial.X ^ 12 := by
  simp only [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_zero_left_succ]
  ring

private theorem polyQBinom_seven_three_eq :
    QAnalogue.polyQBinom ℤ 7 3 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        4 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 6 +
        4 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 + 3 * Polynomial.X ^ 9 +
        2 * Polynomial.X ^ 10 + Polynomial.X ^ 11 + Polynomial.X ^ 12 := by
  simp only [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_zero_left_succ]
  ring

/-- Concrete intended-domain benchmark `(a, b, c, d) = (2, 3, 4, 6)` satisfying
`1 ≤ a < b < c < d` and `a * d = b * c = 12`: verifies
`(2 + 6).choose 2 = 28 < 35 = (3 + 4).choose 3`, the bounded Young-diagram box count comparison,
and the coefficient-wise Gaussian polynomial inequality
`PolyCoeffLe (polyQBinom ℤ 8 2) (polyQBinom ℤ 7 3)`. -/
theorem benchmark_q_eq_one_two_three_four_six :
    (2 + 6).choose 2 = 28 ∧
      (3 + 4).choose 3 = 35 ∧
      (2 + 6).choose 2 < (3 + 4).choose 3 ∧
      Fintype.card (YoungDiagram.BoxDiagram 2 6) <
        Fintype.card (YoungDiagram.BoxDiagram 3 4) ∧
      PolyCoeffLe (QAnalogue.polyQBinom ℤ (2 + 6) 2) (QAnalogue.polyQBinom ℤ (3 + 4) 3) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · exact choose_add_gt_of_mul_eq (a := 2) (b := 3) (c := 4) (d := 6)
      (by decide) (by decide) (by decide) (by decide)
  · rw [card_boxDiagram 2 6, card_boxDiagram 3 4]
    exact choose_add_gt_of_mul_eq (a := 2) (b := 3) (c := 4) (d := 6)
      (by decide) (by decide) (by decide) (by decide)
  · intro k
    have hdiff :
        QAnalogue.polyQBinom ℤ 7 3 - QAnalogue.polyQBinom ℤ 8 2 =
          Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 +
            Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
      rw [polyQBinom_seven_three_eq, polyQBinom_eight_two_eq]
      ring
    change (QAnalogue.polyQBinom ℤ 8 2).coeff k ≤ (QAnalogue.polyQBinom ℤ 7 3).coeff k
    rw [← sub_nonneg, ← Polynomial.coeff_sub, hdiff]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    positivity

/-- Concrete non-integer real-parameter benchmark `(a, b, β) = (2, 3, 3 / 2)` for the real-top
binomial inequality: `Ring.choose (13 / 2) 2 < Ring.choose 6 3`. -/
theorem benchmark_real_choose_half_step :
    Ring.choose ((2 : ℝ) + (3 / 2 : ℝ) * (3 : ℝ)) 2 <
      Ring.choose ((3 : ℝ) + (3 / 2 : ℝ) * (2 : ℝ)) 3 :=
  real_choose_add_mul_gt (a := 2) (b := 3) (by decide) (by decide) (by norm_num)

/-- Concrete continuous benchmark `θ = 12` for the logarithmic Gamma-binomial monotonicity on
`(0, √12]`: `logGammaBinom 12 2 < logGammaBinom 12 3`. -/
theorem benchmark_logGammaBinom_twelve :
    logGammaBinom 12 2 < logGammaBinom 12 3 := by
  refine strictMonoOn_logGammaBinom_Ioc (θ := 12) (by norm_num) ⟨by norm_num, ?_⟩
    ⟨by norm_num, ?_⟩ (by norm_num)
  · rw [← sq_le_iff_le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [← sq_le_iff_le_sqrt (by norm_num) (by norm_num)]
    norm_num

/-- Concrete combinatorial benchmark `(a, b, β) = (2, 5, 3)`:
`(2 + 3 * 5).choose 2 = 136 ≤ 462 = (5 + 3 * 2).choose 5`. -/
theorem benchmark_combinatorial_beta_three :
    (2 + 3 * 5).choose 2 = 136 ∧
      (5 + 3 * 2).choose 5 = 462 ∧
      (2 + 3 * 5).choose 2 ≤ (5 + 3 * 2).choose 5 :=
  ⟨by decide, by decide,
    choose_add_nat_mul_ge (a := 2) (b := 5) (β := 3) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2607_04050
