module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Martina
   Conte, Tommaso Lorenzi, "Speed and stability of segregated waves in a pressure-based model of
   heterogeneous cell populations", arXiv:2609.09043 (v1), https://arxiv.org/abs/2609.09043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09043.VariationalPrinciple

/-!
# Counterexamples for Compiled Source Discrepancies

This module provides explicit counterexamples under the standing parameter assumptions of
`arXiv:2609.09043v1` for the typographical sign and exponent errors documented in
`README.md#formalization-notes`.

## Main declarations

* `erratum_c_logistic_denominator_sign`: at `κ = 1, ϱ = 0`, the denominator
  `1 - (1/2) e^{+κ(1 - ϱ)}` printed in Eq. `c_logistic` (`main.tex:373`) is strictly negative,
  whereas the exact variational denominator `1 - (1/2) e^{-κ(1 - ϱ)}` is strictly positive.
* `erratum_gompertz_integral_sign`: at `m = 0, κ = 1, ϱ = 1/2`, the unnumbered Gompertz
  expression `e^{κ ϱ} (∂/∂m) [κ^{-(m+2)} (Γ(m+2, κϱ) - Γ(m+2, κ))]` printed at `main.tex:391`
  is strictly negative, whereas `∫_ϱ^1 (-u log u) u^m e^{-κ(u - ϱ)} du > 0`.
* `erratum_gompertz_small_kappa_exponent`: at `m = 0, ϱ = 1/2`, the printed `O(κ²)` Gompertz
  coefficient `(2 / (m+2)²) [1 - ϱ^{m+1} + (m+2) ϱ^{m+2} log ϱ]` at `main.tex:400` differs from
  the exact integral `2 ∫_ϱ^1 (-u^{m+1} log u) du` by `1/8`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2609_09043

/-- Counterexample for Eq. `c_logistic` (`main.tex:373`): at `κ = 1, ϱ = 0`, the printed
denominator factor `1 - (1/2) exp(+κ(1 - ϱ))` is strictly negative (`1 - e/2 < 0`), while the
exact factor `1 - (1/2) exp(-κ(1 - ϱ))` is strictly positive. -/
theorem erratum_c_logistic_denominator_sign :
    1 - (1 / 2 : ℝ) * Real.exp (1 * (1 - 0)) < 0 ∧
      0 < 1 - (1 / 2 : ℝ) * Real.exp (-1 * (1 - 0)) := by
  have he : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have heneg : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [sub_zero, one_mul]
    linarith
  · simp only [sub_zero, neg_mul, one_mul]
    linarith

/-- Counterexample for `main.tex:391`: at `m = 0, κ = 1, ϱ = 1/2`, the unnumbered Gompertz
expression `exp(κ ϱ) (∂/∂m) [κ^{-(m+2)} (Γ(m+2, κϱ) - Γ(m+2, κ))]` is strictly negative,
contradicting `∫_ϱ^1 (-u log u) u^m exp(-κ(u - ϱ)) du > 0`. -/
theorem erratum_gompertz_integral_sign :
    Real.exp (1 * (1 / 2 : ℝ)) *
      deriv (fun m' : ℝ => (1 / (1 : ℝ) ^ (m' + 2)) *
        (Real.upperIncompleteGamma (m' + 2) (1 * (1 / 2)) -
          Real.upperIncompleteGamma (m' + 2) 1)) 0 < 0 := by
  have hderiv_s := hasDerivAt_upperIncompleteGamma_diff
    (s := (0 : ℝ) + 2) (kappa := 1) (ϱ := 1 / 2)
    (by norm_num) zero_lt_one (by norm_num) (by norm_num)
  have hshift : HasDerivAt (fun m' : ℝ => m' + 2) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const 2
  have hderiv_m := hderiv_s.comp (0 : ℝ) hshift
  simp only [mul_one, Function.comp_def] at hderiv_m
  rw [hderiv_m.deriv]
  have hneg_int :
      (∫ u in (1 / 2 : ℝ)..1, u ^ ((0 : ℝ) + 2 - 1) * Real.log u * Real.exp (-1 * u)) < 0 := by
    have hpos_neg :
        0 < ∫ u in (1 / 2 : ℝ)..1, -(u ^ ((0 : ℝ) + 2 - 1) * Real.log u * Real.exp (-1 * u)) := by
      refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
      · refine ContinuousOn.neg ?_
        refine ((ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).mul
          (Real.continuousOn_log.mono fun u hu => ?_)).mul (by fun_prop)
        · dsimp; linarith [hu.1]
        · simp only [mem_compl_iff, mem_singleton_iff]; linarith [hu.1]
      · intro u hu
        have hupos : 0 < u := by linarith [hu.1]
        have hlog : Real.log u ≤ 0 := Real.log_nonpos hupos.le hu.2
        have hpow : 0 ≤ u ^ ((0 : ℝ) + 2 - 1) := Real.rpow_nonneg hupos.le _
        have hexp : 0 ≤ Real.exp (-1 * u) := (Real.exp_pos _).le
        have hprod : u ^ ((0 : ℝ) + 2 - 1) * Real.log u * Real.exp (-1 * u) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpow hlog) hexp
        linarith
      · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
        have hlog : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
        have hpow : 0 < (3 / 4 : ℝ) ^ ((0 : ℝ) + 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
        have hexp : 0 < Real.exp (-1 * (3 / 4 : ℝ)) := Real.exp_pos _
        have hprod : (3 / 4 : ℝ) ^ ((0 : ℝ) + 2 - 1) * Real.log (3 / 4) *
            Real.exp (-1 * (3 / 4)) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpow hlog) hexp
        linarith
    rw [intervalIntegral.integral_neg] at hpos_neg
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hneg_int

/-- Counterexample for `main.tex:400`: at `m = 0, ϱ = 1/2`, the printed `O(κ²)` Gompertz
coefficient `(2 / (m + 2)²) [1 - ϱ^{m+1} + (m + 2) ϱ^{m+2} log ϱ]` with exponent `m + 1` on the
middle `ϱ` term differs from the exact coefficient `2 ∫_ϱ^1 (-u^{m+1} log u) du` by `1/8`. -/
theorem erratum_gompertz_small_kappa_exponent :
    2 * (∫ u in (1 / 2 : ℝ)..1, -u ^ ((0 : ℝ) + 1) * Real.log u) ≠
      (2 / ((0 : ℝ) + 2) ^ 2) *
        (1 - (1 / 2 : ℝ) ^ ((0 : ℝ) + 1) +
          ((0 : ℝ) + 2) * (1 / 2 : ℝ) ^ ((0 : ℝ) + 2) * Real.log (1 / 2)) := by
  rw [porousFisher_gompertz_small_kappa_coeff (le_refl 0) (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_2609_09043
