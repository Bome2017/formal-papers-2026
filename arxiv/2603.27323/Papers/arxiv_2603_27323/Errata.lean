module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Alain Njamen Njomen, Fidel Djongreba
   Ndikwa, "Property Of The Beta Modified Weibull Distribution With Six Parameters",
   arXiv:2603.27323, https://arxiv.org/abs/2603.27323. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27323.BetaModifiedWeibull

import TauCeti.Probability.Distributions.Dirac

/-!
# Counterexamples for the Six-Parameter Beta Modified Weibull Distribution

This module formalizes concrete counterexamples on canonical distributions witnessing three
mathematical discrepancies in Njamen Njomen and Djongreba Ndikwa (2026), using valid positive
parameters throughout:

1. **Omitted grouping parentheses in the literal PDF and hazard formulas**: omitting parentheses
   around `(\lambda^{1-\tau}((x/\beta)^\gamma + \lambda)^\tau - \lambda)` after the factor `b`
   multiplies `paperLiteralPDFReal` by `Real.exp (-((b - 1) * lam / τ))` relative to the true
   derivative `betaModifiedWeibullPDFReal` of `betaModifiedWeibullCDF`. At `(1, 2, 1, 1, 1, 1)`,
   the literal density equals `2 * Real.exp (-3)` at `x = 1` instead of `2 * Real.exp (-2)`, fails
   to differentiate `betaModifiedWeibullCDF`, integrates to `Real.exp (-1) ≠ 1`, and yields a
   literal hazard rate `2 * Real.exp (-1) ≠ 2 = f(1) / S(1)`.
2. **Defective sub-CDF and sub-probability measure for `τ ≤ 0`**: under the stated parameter range
   `-\infty < \tau < \infty`, at `τ = -1` (and `(a, b, γ, β, lam) = (1, 1, 1, 1, 1)`), neither
   `betaModifiedWeibullCDF` nor `jeongWeibullCDF` satisfies `ProbabilityTheory.IsCdf`, neither
   `betaModifiedWeibullMeasure` nor `jeongWeibullMeasure` is a probability measure, and both real
   densities integrate to `1 - Real.exp (-1) < 1`; at `τ = 0`, the denominator `τ` vanishes.
3. **Degenerate `τ → +∞` limit**: for every fixed `0 < a, b, β, lam` and real `γ`,
   `betaModifiedWeibullCDF a b γ β lam τ x` converges pointwise as `τ → +∞` to the parameter-free
   step function `pointMassZeroLimitCDF x = if x ≤ 0 then 0 else 1`, which agrees with
   `cdf (Measure.dirac 0)` for all `x ≠ 0` and has a jump discontinuity at `0`, rather than
   producing a continuous five-parameter Beta modified Weibull distribution.

## Main declarations

* `paperLiteralPDFReal`, `paperLiteralHazard`: literal expressions from the paper with ungrouped
  `b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam` in the exponential.
* `paperLiteralPDFReal_eq_exp_mul_betaModifiedWeibullPDFReal`, `paperLiteralPDFReal_at_one`,
  `betaModifiedWeibullPDFReal_at_one`, `not_hasDerivAt_betaModifiedWeibullCDF_paperLiteralPDFReal`,
  `integral_paperLiteralPDFReal_counterexample`, `paperLiteralHazard_at_one`,
  `paperLiteralHazard_ne_ratio_at_one`: counterexamples at `(1, 2, 1, 1, 1, 1)`.
* `not_isCdf_betaModifiedWeibullCDF_neg_tau`,
  `not_isProbabilityMeasure_betaModifiedWeibullMeasure_neg_tau`,
  `integral_betaModifiedWeibullPDFReal_neg_tau_lt_one`, `not_isCdf_jeongWeibullCDF_neg_tau`,
  `not_isProbabilityMeasure_jeongWeibullMeasure_neg_tau`,
  `jeongWeibullMeasure_neg_tau_univ_lt_one`, `integral_jeongWeibullPDFReal_neg_tau_lt_one`:
  defective-mass counterexamples at `(1, 1, 1, 1, 1, -1)` and `(1, 1, 1, -1)`.
* `pointMassZeroLimitCDF`, `tendsto_betaModifiedWeibullCDF_atTop_tau_eq_pointMass`,
  `pointMassZeroLimitCDF_eq_cdf_dirac_of_ne_zero`, `not_continuous_pointMassZeroLimitCDF`,
  `not_isCdf_pointMassZeroLimitCDF`: degenerate point-mass limit as `τ → +∞`.

## Source correspondence

Cited from `Article_2_FD.tex`:
* `\eqref{dnf0}`, `\eqref{dnf3}`, `\eqref{dnf4}`, `\label{prop2}`, `\eqref{dnf6}`–`\eqref{dnf10}`:
  parameter range `-\infty < \tau < \infty`.
* `\label{theo1}`, `\eqref{dnf9}`, `\eqref{dnf10}`: literal density and hazard formulas omitting
  parentheses around `(\lambda^{1-\tau}((x/\beta)^\gamma + \lambda)^\tau - \lambda)` after `b`.
* Table 1 (`\label{tab1}`), row 2: claim that `τ → ∞` yields a five-parameter Beta modified Weibull
  distribution.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2603_27323

/-! ### Omitted grouping parentheses in the literal PDF and hazard rate -/

section LiteralGroupingErratum

/-- Literal probability density formula printed in the paper, where `b` multiplies only the first
term `lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ` without grouping `- lam`. -/
def paperLiteralPDFReal (a b γ β lam τ x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
    (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
      ((x / β) ^ γ + lam) ^ (1 - τ) *
      Real.exp (-(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) *
      (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
  else 0

/-- Definitional unfolding of `paperLiteralPDFReal`. -/
theorem paperLiteralPDFReal_def (a b γ β lam τ x : ℝ) :
    paperLiteralPDFReal a b γ β lam τ x =
      if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
        (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
          ((x / β) ^ γ + lam) ^ (1 - τ) *
          Real.exp (-(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) *
          (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
      else 0 := (rfl)

/-- Pointwise evaluation of `paperLiteralPDFReal` at valid parameters and `0 < x`. -/
@[simp]
theorem paperLiteralPDFReal_of_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) :
    paperLiteralPDFReal a b γ β lam τ x =
      (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
        ((x / β) ^ γ + lam) ^ (1 - τ) *
        Real.exp (-(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) *
        (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1) := by
  simp [paperLiteralPDFReal_def, ha, hb, hγ, hβ, hlam, hτ, hx]

/-- On `(-∞, 0]`, `paperLiteralPDFReal` vanishes. -/
@[simp]
theorem paperLiteralPDFReal_of_nonpos (a b γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    paperLiteralPDFReal a b γ β lam τ x = 0 := by
  simp [paperLiteralPDFReal_def, not_lt.mpr hx]

/-- Exact multiplicative discrepancy between `paperLiteralPDFReal` and the true density
`betaModifiedWeibullPDFReal`: omitting parentheses around `lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ
- lam` introduces the spurious constant factor `Real.exp (-((b - 1) * lam / τ))`. -/
theorem paperLiteralPDFReal_eq_exp_mul_betaModifiedWeibullPDFReal (a b γ β lam τ x : ℝ) :
    paperLiteralPDFReal a b γ β lam τ x =
      Real.exp (-((b - 1) * lam / τ)) * betaModifiedWeibullPDFReal a b γ β lam τ x := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x
  · rcases hvalid with ⟨ha, hb, hγ, hβ, hlam, hτ, hx⟩
    rw [paperLiteralPDFReal_of_pos ha hb hγ hβ hlam hτ hx,
      betaModifiedWeibullPDFReal_of_pos ha hb hγ hβ hlam hτ hx]
    have hexp_eq :
        -(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ =
          -((b - 1) * lam / τ) +
            -(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ := by
      field_simp [hτ]
      ring
    rw [hexp_eq, Real.exp_add]
    ring
  · rw [paperLiteralPDFReal_def, ite_eq_right hvalid,
      betaModifiedWeibullPDFReal_def, ite_eq_right hvalid, mul_zero]

/-- Explicit piecewise formula for `paperLiteralPDFReal 1 2 1 1 1 1`. -/
theorem paperLiteralPDFReal_one_two_eq (x : ℝ) :
    paperLiteralPDFReal 1 2 1 1 1 1 x = if 0 < x then 2 * Real.exp (-2 * x - 1) else 0 := by
  by_cases hx : 0 < x
  · rw [ite_eq_left hx,
      paperLiteralPDFReal_of_pos one_pos (by norm_num) one_pos one_pos one_pos one_ne_zero hx,
      ProbabilityTheory.beta_one_left (by norm_num)]
    simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
      show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
    congr 2
    ring
  · rw [ite_eq_right hx, paperLiteralPDFReal_of_nonpos 1 2 1 1 1 1 (not_lt.mp hx)]

/-- Value of `paperLiteralPDFReal` at valid parameters `(1, 2, 1, 1, 1, 1)` and `x = 1`. -/
theorem paperLiteralPDFReal_at_one :
    paperLiteralPDFReal 1 2 1 1 1 1 1 = 2 * Real.exp (-3) := by
  rw [paperLiteralPDFReal_one_two_eq, ite_eq_left one_pos]
  norm_num

/-- Value of the true density `betaModifiedWeibullPDFReal` at `(1, 2, 1, 1, 1, 1)` and `x = 1`. -/
theorem betaModifiedWeibullPDFReal_at_one :
    betaModifiedWeibullPDFReal 1 2 1 1 1 1 1 = 2 * Real.exp (-2) := by
  rw [betaModifiedWeibullPDFReal_of_pos one_pos (by norm_num) one_pos one_pos one_pos
      one_ne_zero one_pos,
    ProbabilityTheory.beta_one_left (by norm_num)]
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
    show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
  norm_num

/-- At `(1, 2, 1, 1, 1, 1)` and `x = 1`, `paperLiteralPDFReal` is not the derivative of
`betaModifiedWeibullCDF`. -/
theorem not_hasDerivAt_betaModifiedWeibullCDF_paperLiteralPDFReal :
    ¬ HasDerivAt (betaModifiedWeibullCDF 1 2 1 1 1 1)
        (paperLiteralPDFReal 1 2 1 1 1 1 1) 1 := by
  intro hlit
  have htrue : HasDerivAt (betaModifiedWeibullCDF 1 2 1 1 1 1)
      (betaModifiedWeibullPDFReal 1 2 1 1 1 1 1) 1 :=
    hasDerivAt_betaModifiedWeibullCDF one_pos (by norm_num) one_pos one_pos one_pos
      one_ne_zero one_pos
  have heq := hlit.unique htrue
  rw [paperLiteralPDFReal_at_one, betaModifiedWeibullPDFReal_at_one] at heq
  have hlt : 2 * Real.exp (-3) < 2 * Real.exp (-2) := by
    gcongr
    norm_num
  exact hlt.ne heq

/-- At `(1, 2, 1, 1, 1, 1)`, `paperLiteralPDFReal` integrates to `Real.exp (-1)`, which is not `1`.
-/
theorem integral_paperLiteralPDFReal_counterexample :
    ∫ x, paperLiteralPDFReal 1 2 1 1 1 1 x = Real.exp (-1) ∧
      ∫ x, paperLiteralPDFReal 1 2 1 1 1 1 x ≠ 1 := by
  have heq_fun : paperLiteralPDFReal 1 2 1 1 1 1 =
      fun x ↦ Real.exp (-1) * betaModifiedWeibullPDFReal 1 2 1 1 1 1 x := by
    ext x
    rw [paperLiteralPDFReal_eq_exp_mul_betaModifiedWeibullPDFReal]
    norm_num
  have hint : ∫ x, paperLiteralPDFReal 1 2 1 1 1 1 x = Real.exp (-1) := by
    rw [heq_fun, MeasureTheory.integral_const_mul,
      integral_betaModifiedWeibullPDFReal_of_pos one_pos (by norm_num) one_pos one_pos one_pos
        one_pos,
      mul_one]
  refine ⟨hint, ?_⟩
  rw [hint]
  exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne

/-- Literal hazard rate formula printed in the paper, carrying the same ungrouped exponential term
`-(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ`. -/
def paperLiteralHazard (a b γ β lam τ x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
    γ * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
      (β * ProbabilityTheory.beta a b *
        (1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x)) *
        ((x / β) ^ γ + lam) ^ (1 - τ)) *
      Real.exp (-(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) *
      (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
  else 0

/-- Definitional unfolding of `paperLiteralHazard`. -/
theorem paperLiteralHazard_def (a b γ β lam τ x : ℝ) :
    paperLiteralHazard a b γ β lam τ x =
      if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
        γ * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
          (β * ProbabilityTheory.beta a b *
            (1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x)) *
            ((x / β) ^ γ + lam) ^ (1 - τ)) *
          Real.exp (-(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) *
          (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
      else 0 := (rfl)

/-- Pointwise evaluation of `paperLiteralHazard` at valid parameters and `0 < x`. -/
@[simp]
theorem paperLiteralHazard_of_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) :
    paperLiteralHazard a b γ β lam τ x =
      γ * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
        (β * ProbabilityTheory.beta a b *
          (1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x)) *
          ((x / β) ^ γ + lam) ^ (1 - τ)) *
        Real.exp (-(b * lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) *
        (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1) := by
  simp [paperLiteralHazard_def, ha, hb, hγ, hβ, hlam, hτ, hx]

/-- On `(-∞, 0]`, `paperLiteralHazard` vanishes. -/
@[simp]
theorem paperLiteralHazard_of_nonpos (a b γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    paperLiteralHazard a b γ β lam τ x = 0 := by
  simp [paperLiteralHazard_def, not_lt.mpr hx]

/-- Relation between `paperLiteralHazard` and `paperLiteralPDFReal / betaModifiedWeibullSurvival`.
-/
theorem paperLiteralHazard_eq_div_survival (a b γ β lam τ x : ℝ) :
    paperLiteralHazard a b γ β lam τ x =
      paperLiteralPDFReal a b γ β lam τ x / betaModifiedWeibullSurvival a b γ β lam τ x := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x
  · rcases hvalid with ⟨ha, hb, hγ, hβ, hlam, hτ, hx⟩
    rw [paperLiteralHazard_of_pos ha hb hγ hβ hlam hτ hx,
      paperLiteralPDFReal_of_pos ha hb hγ hβ hlam hτ hx,
      betaModifiedWeibullSurvival_def, betaModifiedWeibullCDF_def]
    have h1 : ProbabilityTheory.beta a b ≠ 0 := (ProbabilityTheory.beta_pos ha hb).ne'
    have h2 : 1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x) ≠ 0 := by
      rw [← betaModifiedWeibullCDF_def, ← betaModifiedWeibullSurvival_def]
      exact (betaModifiedWeibullSurvival_pos ha hb γ β lam τ x).ne'
    have h3 : ((x / β) ^ γ + lam) ^ (1 - τ) ≠ 0 :=
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (div_pos hx hβ) _) hlam) _).ne'
    field_simp [hβ.ne', h1, h2, h3]
  · rw [paperLiteralHazard_def, ite_eq_right hvalid,
      paperLiteralPDFReal_def, ite_eq_right hvalid, zero_div]

/-- Exact value of `betaModifiedWeibullSurvival 1 2 1 1 1 1 1`. -/
theorem betaModifiedWeibullSurvival_one_two_at_one :
    betaModifiedWeibullSurvival 1 2 1 1 1 1 1 = Real.exp (-2) := by
  have hG : jeongWeibullCDF 1 1 1 1 1 = 1 - Real.exp (-1) := by
    rw [jeongWeibullCDF_tau_one, ite_eq_right (not_le.mpr one_pos), div_one, Real.rpow_one]
  have hG_mem : 1 - Real.exp (-1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)),
      sub_le_self 1 (Real.exp_pos (-1)).le⟩
  rw [betaModifiedWeibullSurvival_def, betaModifiedWeibullCDF_def, hG,
    TauCeti.regularizedIncompleteBeta_one_left (by norm_num) hG_mem.1 hG_mem.2]
  have hexp : (Real.exp (-1)) ^ (2 : ℝ) = Real.exp (-2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.exp_nat_mul]
    norm_num
  rw [sub_sub_cancel, sub_sub_cancel, hexp]

/-- Exact value of `paperLiteralHazard` at `(1, 2, 1, 1, 1, 1)` and `x = 1`. -/
theorem paperLiteralHazard_at_one :
    paperLiteralHazard 1 2 1 1 1 1 1 = 2 * Real.exp (-1) := by
  rw [paperLiteralHazard_eq_div_survival, paperLiteralPDFReal_at_one,
    betaModifiedWeibullSurvival_one_two_at_one,
    show (-3 : ℝ) = -1 + -2 by norm_num, Real.exp_add, ← mul_assoc,
    mul_div_cancel_right₀ _ (Real.exp_pos (-2)).ne']

/-- At `(1, 2, 1, 1, 1, 1)` and `x = 1`, `paperLiteralHazard` differs from the true hazard ratio
`f(1) / S(1) = 2`. -/
theorem paperLiteralHazard_ne_ratio_at_one :
    paperLiteralHazard 1 2 1 1 1 1 1 ≠
      betaModifiedWeibullPDFReal 1 2 1 1 1 1 1 /
        betaModifiedWeibullSurvival 1 2 1 1 1 1 1 := by
  rw [paperLiteralHazard_at_one, betaModifiedWeibullPDFReal_at_one,
    betaModifiedWeibullSurvival_one_two_at_one,
    mul_div_cancel_right₀ _ (Real.exp_pos (-2)).ne']
  have hlt : 2 * Real.exp (-1) < 2 := by
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact hlt.ne

end LiteralGroupingErratum

/-! ### Defective sub-CDF and sub-probability measure for `τ ≤ 0` -/

section DefectiveNegativeTau

/-- For any positive `a, b, γ, β` and negative `τ < 0`, `betaModifiedWeibullCDF` fails
`ProbabilityTheory.IsCdf` because its `+∞` limit is strictly less than `1`. -/
theorem not_isCdf_betaModifiedWeibullCDF_of_neg {a b γ β : ℝ} (lam : ℝ) {τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hτ : τ < 0) :
    ¬ ProbabilityTheory.IsCdf (betaModifiedWeibullCDF a b γ β lam τ) := by
  intro hcdf
  have hlim :
      TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ)) = 1 :=
    tendsto_nhds_unique (tendsto_betaModifiedWeibullCDF_atTop_of_neg lam ha hb hγ hβ hτ)
      hcdf.tendsto_atTop
  have hlt : TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ)) < 1 :=
    (TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb).mpr
      (sub_lt_self 1 (Real.exp_pos (lam / τ)))
  exact hlt.ne hlim

/-- At valid positive parameters `(a, b, γ, β, lam) = (1, 1, 1, 1, 1)` and `τ = -1`,
`betaModifiedWeibullCDF` is not a proper CDF (`ProbabilityTheory.IsCdf`). -/
theorem not_isCdf_betaModifiedWeibullCDF_neg_tau :
    ¬ ProbabilityTheory.IsCdf (betaModifiedWeibullCDF 1 1 1 1 1 (-1)) :=
  not_isCdf_betaModifiedWeibullCDF_of_neg 1 one_pos one_pos one_pos one_pos (by norm_num)

/-- At `(a, b, γ, β, lam, τ) = (1, 1, 1, 1, 1, -1)`, `betaModifiedWeibullMeasure` is not a
probability measure. -/
theorem not_isProbabilityMeasure_betaModifiedWeibullMeasure_neg_tau :
    ¬ IsProbabilityMeasure (betaModifiedWeibullMeasure 1 1 1 1 1 (-1)) := by
  rw [isProbabilityMeasure_betaModifiedWeibullMeasure_iff]
  norm_num

/-- At `(a, b, γ, β, lam, τ) = (1, 1, 1, 1, 1, -1)`, the total measure
`betaModifiedWeibullMeasure 1 1 1 1 1 (-1) univ` is strictly less than `1`. -/
theorem betaModifiedWeibullMeasure_neg_tau_univ_lt_one :
    betaModifiedWeibullMeasure 1 1 1 1 1 (-1) Set.univ < 1 := by
  rw [betaModifiedWeibullMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_betaModifiedWeibullPDF_lt_one_of_neg one_pos one_pos one_pos one_pos one_pos
    (by norm_num)

/-- At `(a, b, γ, β, lam, τ) = (1, 1, 1, 1, 1, -1)`, the real Beta modified Weibull density
integrates to `1 - Real.exp (-1) < 1`. -/
theorem integral_betaModifiedWeibullPDFReal_neg_tau_lt_one :
    ∫ x, betaModifiedWeibullPDFReal 1 1 1 1 1 (-1) x < 1 := by
  rw [integral_betaModifiedWeibullPDFReal_of_neg one_pos one_pos one_pos one_pos one_pos
      (by norm_num)]
  exact (TauCeti.regularizedIncompleteBeta_lt_one_iff one_pos one_pos).mpr
    (sub_lt_self 1 (Real.exp_pos _))

/-- At `(γ, β, lam, τ) = (1, 1, 1, -1)`, `jeongWeibullCDF` is not a proper CDF. -/
theorem not_isCdf_jeongWeibullCDF_neg_tau :
    ¬ ProbabilityTheory.IsCdf (jeongWeibullCDF 1 1 1 (-1)) := by
  intro hcdf
  have hlim : 1 - Real.exp (1 / (-1 : ℝ)) = 1 :=
    tendsto_nhds_unique (tendsto_jeongWeibullCDF_atTop_of_neg 1 one_pos one_pos (by norm_num))
      hcdf.tendsto_atTop
  have hlt : 1 - Real.exp (1 / (-1 : ℝ)) < 1 := sub_lt_self 1 (Real.exp_pos _)
  exact hlt.ne hlim

/-- At `(γ, β, lam, τ) = (1, 1, 1, -1)`, `jeongWeibullMeasure` is not a probability measure. -/
theorem not_isProbabilityMeasure_jeongWeibullMeasure_neg_tau :
    ¬ IsProbabilityMeasure (jeongWeibullMeasure 1 1 1 (-1)) := by
  rw [isProbabilityMeasure_jeongWeibullMeasure_iff]
  norm_num

/-- At `(γ, β, lam, τ) = (1, 1, 1, -1)`, the total measure `jeongWeibullMeasure 1 1 1 (-1) univ`
is strictly less than `1`. -/
theorem jeongWeibullMeasure_neg_tau_univ_lt_one :
    jeongWeibullMeasure 1 1 1 (-1) Set.univ < 1 := by
  rw [jeongWeibullMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_jeongWeibullPDF_lt_one_of_neg one_pos one_pos one_pos (by norm_num)

/-- At `(γ, β, lam, τ) = (1, 1, 1, -1)`, the real Jeong density integrates to `1 - Real.exp (-1)`,
strictly less than `1`. -/
theorem integral_jeongWeibullPDFReal_neg_tau_lt_one :
    ∫ x, jeongWeibullPDFReal 1 1 1 (-1) x < 1 := by
  rw [integral_jeongWeibullPDFReal_of_neg one_pos one_pos one_pos (by norm_num)]
  exact sub_lt_self 1 (Real.exp_pos _)

/-- At `τ = 0` (included in the stated range `-\infty < \tau < \infty`), `betaModifiedWeibullCDF`
vanishes identically and fails `ProbabilityTheory.IsCdf`. -/
theorem not_isCdf_betaModifiedWeibullCDF_zero_tau :
    ¬ ProbabilityTheory.IsCdf (betaModifiedWeibullCDF 1 1 1 1 1 0) := by
  intro hcdf
  have hzero : ∀ x : ℝ, betaModifiedWeibullCDF 1 1 1 1 1 0 x = 0 := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · exact betaModifiedWeibullCDF_of_nonpos one_ne_zero 1 1 1 1 0 hx
    · rw [betaModifiedWeibullCDF_def, jeongWeibullCDF_def, jeongWeibullSurvival_def,
        jeongWeibullCumHazard_tau_zero, neg_zero, Real.exp_zero, sub_self,
        TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero 1 le_rfl]
  have hlim : (0 : ℝ) = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x ↦ (hzero x).symm) hcdf.tendsto_atTop
  exact zero_ne_one hlim

/-- At `τ = 0`, `betaModifiedWeibullMeasure` is the zero measure and not a probability measure. -/
theorem not_isProbabilityMeasure_betaModifiedWeibullMeasure_zero_tau :
    ¬ IsProbabilityMeasure (betaModifiedWeibullMeasure 1 1 1 1 1 0) := by
  rw [isProbabilityMeasure_betaModifiedWeibullMeasure_iff]
  norm_num

end DefectiveNegativeTau

/-! ### Degenerate `τ → +∞` limit -/

section DegenerateLargeTauLimit

/-- Pointwise limit function of `betaModifiedWeibullCDF a b γ β lam τ` as `τ → +∞`: `0` on
`(-∞, 0]` and `1` on `(0, ∞)`. -/
def pointMassZeroLimitCDF (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1

/-- Definitional unfolding of `pointMassZeroLimitCDF`. -/
theorem pointMassZeroLimitCDF_def (x : ℝ) :
    pointMassZeroLimitCDF x = if x ≤ 0 then 0 else 1 := (rfl)

/-- On `(-∞, 0]`, `pointMassZeroLimitCDF` equals `0`. -/
@[simp]
theorem pointMassZeroLimitCDF_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    pointMassZeroLimitCDF x = 0 := by
  rw [pointMassZeroLimitCDF_def, ite_eq_left hx]

/-- On `(0, ∞)`, `pointMassZeroLimitCDF` equals `1`. -/
@[simp]
theorem pointMassZeroLimitCDF_of_pos {x : ℝ} (hx : 0 < x) :
    pointMassZeroLimitCDF x = 1 := by
  rw [pointMassZeroLimitCDF_def, ite_eq_right (not_le.mpr hx)]

/-- At every `x ≠ 0`, `pointMassZeroLimitCDF` agrees with `cdf (Measure.dirac 0)`. -/
theorem pointMassZeroLimitCDF_eq_cdf_dirac_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    pointMassZeroLimitCDF x = cdf (Measure.dirac (0 : ℝ)) x := by
  rw [TauCeti.Probability.cdf_dirac]
  rcases hx.lt_or_gt with hlt | hgt
  · rw [pointMassZeroLimitCDF_of_nonpos hlt.le, ite_eq_right (not_le.mpr hlt)]
  · rw [pointMassZeroLimitCDF_of_pos hgt, ite_eq_left hgt.le]

/-- For all `0 < a, b, β, lam` and every real `γ` (in particular `0 < γ`),
`betaModifiedWeibullCDF a b γ β lam τ x` converges pointwise as `τ → +∞` to the parameter-free
step function `pointMassZeroLimitCDF x`. -/
theorem tendsto_betaModifiedWeibullCDF_atTop_tau_eq_pointMass {a b γ β lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ β lam τ x) atTop
      (𝓝 (pointMassZeroLimitCDF x)) := by
  rcases le_or_gt x 0 with hx | hx
  · simp_rw [betaModifiedWeibullCDF_of_nonpos ha.ne' b γ β lam _ hx,
      pointMassZeroLimitCDF_of_nonpos hx]
    exact tendsto_const_nhds
  · rw [pointMassZeroLimitCDF_of_pos hx]
    have h1 : TauCeti.regularizedIncompleteBeta a b 1 = 1 :=
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl
    rw [← h1]
    exact ((TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt.tendsto.comp
      (tendsto_jeongWeibullCDF_atTop_tau γ hβ hlam hx)).congr fun τ ↦
      (betaModifiedWeibullCDF_def a b γ β lam τ x).symm

/-- At every continuity point `x ≠ 0` of `Measure.dirac 0`, `betaModifiedWeibullCDF` converges as
`τ → +∞` to `cdf (Measure.dirac 0) x`. -/
theorem tendsto_betaModifiedWeibullCDF_atTop_tau_eq_cdf_dirac_of_ne_zero {a b γ β lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ β lam τ x) atTop
      (𝓝 (cdf (Measure.dirac (0 : ℝ)) x)) := by
  rw [← pointMassZeroLimitCDF_eq_cdf_dirac_of_ne_zero hx]
  exact tendsto_betaModifiedWeibullCDF_atTop_tau_eq_pointMass ha hb hβ hlam x

private lemma not_continuousWithinAt_Ici_pointMassZeroLimitCDF :
    ¬ ContinuousWithinAt pointMassZeroLimitCDF (Set.Ici 0) 0 := by
  intro hc
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (by positivity))
  have hlim : Tendsto (fun n : ℕ ↦ pointMassZeroLimitCDF (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun n : ℕ ↦ pointMassZeroLimitCDF (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (pointMassZeroLimitCDF 0)) :=
      hc.tendsto.comp hseq
    rwa [pointMassZeroLimitCDF_of_nonpos le_rfl] at hcomp
  have hone : ∀ n : ℕ, pointMassZeroLimitCDF (1 / ((n : ℝ) + 1)) = 1 := fun n ↦
    pointMassZeroLimitCDF_of_pos (by positivity)
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hone n).symm) hlim)

/-- `pointMassZeroLimitCDF` has a jump discontinuity at `0`, so it is not continuous. -/
theorem not_continuous_pointMassZeroLimitCDF : ¬ Continuous pointMassZeroLimitCDF :=
  fun hcont ↦ not_continuousWithinAt_Ici_pointMassZeroLimitCDF hcont.continuousWithinAt

/-- `pointMassZeroLimitCDF` is not right-continuous at `0` (`0 ≠ 1`), so it does not even satisfy
`ProbabilityTheory.IsCdf` without modifying its value at `0` to `cdf (Measure.dirac 0)`. -/
theorem not_isCdf_pointMassZeroLimitCDF : ¬ ProbabilityTheory.IsCdf pointMassZeroLimitCDF :=
  fun hcdf ↦ not_continuousWithinAt_Ici_pointMassZeroLimitCDF (hcdf.continuousWithinAt_Ici 0)

end DegenerateLargeTauLimit

end Papers.arxiv_2603_27323
