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

public import Papers.arxiv_2603_07793.TrigonometricLinearization

/-!
# Counterexamples for Section 4.2 Normalization Discrepancies

This module records compiling counterexamples on genuine carriers for three factor/normalization
discrepancies in Section 4.2 of C. Vignat's *A trigonometric approach to an identity by Ramanujan*
(`arXiv:2603.07793`), paired with the repaired statements in `TrigonometricLinearization.lean`.

## Main declarations

- `erratum_oddFourierCoeff_counterexample`: refutes the source's odd-power coefficient formula
  $a_{2m+1, p} = \binom{2p+1}{p-m} / 2^{2p+1}$ at `p = 0, N = 1, θ = 0` (`1 ≠ 1/2`).
- `erratum_oddFourierCoeff_three_counterexample`: refutes the same formula at `p = 1, N = 3, θ = 0`
  (`1/4 ≠ 1/8`), contrasting with Section 3's own formula $f_3(\theta) = \frac{3}{4}\cos(3\theta)$.
- `erratum_rootOfUnity_sum_counterexample`: refutes the un-normalized root-of-unity sum
  $\sum_{k=0}^{N-1} e^{2\pi i k n / N} = 1$ for $N \mid n$ at `N = 2, n = 0` (`2 ≠ 1`).
- `erratum_fourierExpCoeff_cos_even_pow_counterexample`: refutes
  $\frac{1}{2\pi}\int_0^{2\pi} \cos^{2p}(\eta) e^{-i 2m\eta}\,d\eta = \binom{2p}{p+m}/2^{2p-1}$ for
  `m ≠ 0` at `p = 1, m = 1` (`1/4 ≠ 1/2`).

## Source correspondence

- `main_arxiv.tex`:
  - Section 4.2, Proposition (line 278): `erratum_oddFourierCoeff_counterexample` and
    `erratum_oddFourierCoeff_three_counterexample`.
  - Section 4.2, Proof of Proposition (lines 297–300): `erratum_rootOfUnity_sum_counterexample`.
  - Section 4.2, Proof of Proposition (line 305):
    `erratum_fourierExpCoeff_cos_even_pow_counterexample`.

See `README.md#formalization-notes` for detailed notes on each discrepancy.
-/

public section

namespace Papers.arxiv_2603_07793

/-- Counterexample at `p = 0, N = 1, θ = 0` showing that the source's literal odd-power Fourier
coefficient `literalOddFourierCoeff p m = Nat.choose (2 * p + 1) (p - m) / 2 ^ (2 * p + 1)`
understates the `N`-point odd cosine-power average by a factor of `2` (`1 ≠ 1 / 2`). -/
theorem erratum_oddFourierCoeff_counterexample :
    ((1 : ℝ)⁻¹) *
        ∑ k ∈ Finset.range 1, Real.cos (0 + 2 * (k : ℝ) * Real.pi / 1) ^ (2 * 0 + 1) = 1 ∧
      (∑ m ∈ (Finset.range (0 + 1)).filter (fun m ↦ 1 ∣ 2 * m + 1),
        literalOddFourierCoeff 0 m * Real.cos ((2 * (m : ℝ) + 1) * 0)) = 1 / 2 ∧
      (1 : ℝ) ≠ 1 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp
  · simp [literalOddFourierCoeff_def]

/-- Counterexample at `p = 1, N = 3, θ = 0` showing that the literal formula
`literalOddFourierCoeff` gives `1 / 8` whereas the true `3`-point cubic cosine average is `1 / 4`
(matching `f_3(0) = 3 / 4` in Section 3). -/
theorem erratum_oddFourierCoeff_three_counterexample :
    ((3 : ℝ)⁻¹) *
        ∑ k ∈ Finset.range 3, Real.cos (0 + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * 1 + 1) = 1 / 4 ∧
      (∑ m ∈ (Finset.range (1 + 1)).filter (fun m ↦ 3 ∣ 2 * m + 1),
        literalOddFourierCoeff 1 m * Real.cos ((2 * (m : ℝ) + 1) * 0)) = 1 / 8 ∧
      (1 / 4 : ℝ) ≠ 1 / 8 := by
  have havg :
      ((3 : ℝ)⁻¹) *
          ∑ k ∈ Finset.range 3, Real.cos (0 + 2 * (k : ℝ) * Real.pi / 3) ^ (2 * 1 + 1) =
        ∑ m ∈ (Finset.range (1 + 1)).filter (fun m ↦ 3 ∣ 2 * m + 1),
          oddFourierCoeff 1 m * Real.cos ((2 * (m : ℝ) + 1) * 0) :=
    avg_cos_odd_pow_eq 1 (by omega : 0 < 3) 0
  refine ⟨?_, ?_, by norm_num⟩
  · rw [havg]
    simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, oddFourierCoeff_def]
    have hc1 : Nat.choose 3 0 = 1 := rfl
    norm_num [hc1]
  · simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, literalOddFourierCoeff_def]
    have hc1 : Nat.choose 3 0 = 1 := rfl
    norm_num [hc1]

/-- Counterexample at `N = 2, n = 0` showing that the un-normalized root-of-unity sum
`∑ k ∈ Finset.range N, exp (2π i k n / N)` equals `N = 2` rather than `1` when `N ∣ n`. -/
theorem erratum_rootOfUnity_sum_counterexample :
    ∑ k ∈ Finset.range 2, Complex.exp (2 * Real.pi * (k : ℂ) * (0 : ℂ) / 2 * Complex.I) = 2 ∧
      (2 : ℂ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  simp

/-- Counterexample at `p = 1, m = 1` showing that the complex exponential Fourier integral
`(2π)⁻¹ ∫_0^{2π} cos^2(η) e^{-i 2η} dη` evaluates to `1 / 4`, whereas `evenFourierCoeff 1 1`
(the cosine Fourier coefficient `π⁻¹ ∫_0^{2π} cos^2(η) cos(2η) dη`) equals `1 / 2`. -/
theorem erratum_fourierExpCoeff_cos_even_pow_counterexample :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ η in (0 : ℝ)..2 * Real.pi,
          ((Real.cos η : ℂ) ^ (2 * 1)) * Complex.exp (-((2 * (1 : ℂ)) * (η : ℂ) * Complex.I)) =
      1 / 4 ∧
      (evenFourierCoeff 1 1 : ℂ) = 1 / 2 ∧
      (1 / 4 : ℂ) ≠ 1 / 2 := by
  have hint :
      (2 * (Real.pi : ℂ))⁻¹ *
          ∫ η in (0 : ℝ)..2 * Real.pi,
            ((Real.cos η : ℂ) ^ (2 * 1)) * Complex.exp (-((2 * (1 : ℂ)) * (η : ℂ) * Complex.I)) =
        if 1 ≤ 1 then (Nat.choose (2 * 1) (1 + 1) : ℂ) / 2 ^ (2 * 1) else 0 := by
    simpa using fourierExpCoeff_cos_even_pow 1 1
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hint]
    have hc : Nat.choose 2 2 = 1 := rfl
    norm_num [hc]
  · simp only [evenFourierCoeff_ne_zero 1 (by omega : 1 ≠ 0)]
    have hc : Nat.choose 2 2 = 1 := rfl
    norm_num [hc]

end Papers.arxiv_2603_07793
