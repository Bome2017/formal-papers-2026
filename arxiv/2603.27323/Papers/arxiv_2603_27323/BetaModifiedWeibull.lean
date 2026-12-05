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

public import Papers.arxiv_2603_27323.JeongWeibull
public import PaperLib.Probability.Cdf.Distortion
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Hazard

/-!
# Six-Parameter Beta Modified Weibull Distribution

This module formalizes the six-parameter Beta modified Weibull distribution introduced by
Njamen Njomen and Djongreba Ndikwa (2026), obtained by composing the Beta generator
`TauCeti.regularizedIncompleteBeta a b` with the four-parameter Jeong (2006) modified Weibull
baseline `jeongWeibullCDF γ β lam τ`. It develops the complete CDF, survival, PDF, hazard-rate,
and Borel probability-measure theory, together with analytic witnesses realizing all five hazard
rate shapes discussed in Section 4.

## Main declarations

* `betaModifiedWeibullCDF`, `betaModifiedWeibullSurvival`, `betaModifiedWeibullPDFReal`,
  `betaModifiedWeibullPDF`, `betaModifiedWeibullHazard`, `betaModifiedWeibullMeasure`: the
  six-parameter Beta modified Weibull CDF, survival function, density, hazard rate, and Borel
  measure on `ℝ`.
* `betaModifiedWeibullCDF_eq_cdf_betaMeasure`, `betaModifiedWeibullCDF_eq_integral`,
  `betaModifiedWeibullSurvival_eq_one_sub_integral`, `betaModifiedWeibullPDFReal_eq_beta_chain`,
  `hasDerivAt_betaModifiedWeibullCDF`, `betaModifiedWeibullHazard_eq_div_survival`,
  `betaModifiedWeibullPDFReal_eq_hazard_mul_survival`: integral, chain-rule derivative, density,
  and hazard identities.
* `isDistortionFun_regularizedIncompleteBeta`, `isCdf_betaModifiedWeibullCDF`,
  `isProbabilityMeasure_betaModifiedWeibullMeasure_iff`, `cdf_betaModifiedWeibullMeasure_eq`,
  `survivalFun_betaModifiedWeibullMeasure_eq`, `hazardRate_betaModifiedWeibullMeasure_eq`,
  `survivalFun_betaModifiedWeibullMeasure_eq_exp_neg_integral_hazard`,
  `map_jeongWeibullCDF_betaModifiedWeibullMeasure`: distortion framework, probability-measure
  characterization (`0 < a, b, γ, β, lam, τ`), hazard reconstruction, and Beta pushforward law.
* `betaModifiedWeibullHazard_constant_witness`, `betaModifiedWeibullHazard_strictMono_witness`,
  `betaModifiedWeibullHazard_strictAnti_witness`, `betaModifiedWeibullHazard_bathtub_witness`,
  `betaModifiedWeibullHazard_unimodal_witness`: analytic witnesses for constant, increasing,
  decreasing, bathtub-shaped, and unimodal hazard functions.

## Source correspondence

Cited from `Article_2_FD.tex`:
* `\eqref{dnf00}`: `betaModifiedWeibullCDF_eq_cdf_betaMeasure`,
  `map_jeongWeibullCDF_betaModifiedWeibullMeasure`.
* `\label{prop2}`, `\eqref{dnf6}`, `\eqref{dnf7}`: `betaModifiedWeibullCDF_eq_integral`,
  `betaModifiedWeibullCDF_eq_integral_of_pos`,
  `betaModifiedWeibullSurvival_eq_one_sub_integral`,
  `betaModifiedWeibullSurvival_eq_one_sub_integral_of_pos`.
* `\label{theo1}`, `\eqref{dnf8}`, `\eqref{dnf9}`: `betaModifiedWeibullPDFReal_eq_beta_chain`,
  `hasDerivAt_betaModifiedWeibullCDF`.
* `\eqref{dnf10}`: `betaModifiedWeibullHazard_eq_div_survival`,
  `betaModifiedWeibullPDFReal_eq_hazard_mul_survival`.
* Section 4 (hazard shapes): `betaModifiedWeibullHazard_constant_witness`,
  `betaModifiedWeibullHazard_strictMono_witness`, `betaModifiedWeibullHazard_strictAnti_witness`,
  `betaModifiedWeibullHazard_bathtub_witness`, `betaModifiedWeibullHazard_unimodal_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_27323

/-! ### Six-parameter Beta modified Weibull definitions and evaluation API -/

section BetaModifiedWeibullDefs

/-- Cumulative distribution function of the six-parameter Beta modified Weibull distribution,
defined by composing `TauCeti.regularizedIncompleteBeta a b` with `jeongWeibullCDF γ β lam τ`. -/
def betaModifiedWeibullCDF (a b γ β lam τ x : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x)

/-- Definitional unfolding of `betaModifiedWeibullCDF`. -/
theorem betaModifiedWeibullCDF_def (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullCDF a b γ β lam τ x =
      TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x) := (rfl)

/-- For `0 < a` and `0 < b`, `betaModifiedWeibullCDF` equals the Beta law CDF evaluated at the
Jeong baseline CDF `jeongWeibullCDF γ β lam τ x`. -/
theorem betaModifiedWeibullCDF_eq_cdf_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (γ β lam τ x : ℝ) :
    betaModifiedWeibullCDF a b γ β lam τ x = cdf (betaMeasure a b) (jeongWeibullCDF γ β lam τ x) :=
  (TauCeti.Probability.cdf_betaMeasure_eq ha hb _).symm

/-- On `(-∞, 0]`, `betaModifiedWeibullCDF` vanishes when `a ≠ 0`. -/
@[simp]
theorem betaModifiedWeibullCDF_of_nonpos {a : ℝ} (ha : a ≠ 0) (b γ β lam τ : ℝ)
    {x : ℝ} (hx : x ≤ 0) : betaModifiedWeibullCDF a b γ β lam τ x = 0 := by
  rw [betaModifiedWeibullCDF_def, jeongWeibullCDF_of_nonpos γ β lam τ hx,
    TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha b le_rfl]

/-- On `(0, ∞)`, `betaModifiedWeibullCDF` evaluates the regularized incomplete beta function at the
closed-form Jeong CDF expression. -/
theorem betaModifiedWeibullCDF_of_pos (a b γ β lam τ : ℝ) {x : ℝ} (hx : 0 < x) :
    betaModifiedWeibullCDF a b γ β lam τ x =
      TauCeti.regularizedIncompleteBeta a b
        (1 - Real.exp (-((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ))) := by
  rw [betaModifiedWeibullCDF_def, jeongWeibullCDF_of_pos γ β lam τ hx]

/-- `betaModifiedWeibullCDF` is everywhere nonnegative. -/
theorem betaModifiedWeibullCDF_nonneg (a b γ β lam τ x : ℝ) :
    0 ≤ betaModifiedWeibullCDF a b γ β lam τ x :=
  TauCeti.regularizedIncompleteBeta_nonneg a b _

/-- `betaModifiedWeibullCDF` is bounded above by `1` everywhere on `ℝ`. -/
theorem betaModifiedWeibullCDF_le_one (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullCDF a b γ β lam τ x ≤ 1 :=
  TauCeti.regularizedIncompleteBeta_le_one a b _

/-- For `0 < a` and `0 < b`, `betaModifiedWeibullCDF` is strictly less than `1` everywhere on `ℝ`.
-/
theorem betaModifiedWeibullCDF_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (γ β lam τ x : ℝ) : betaModifiedWeibullCDF a b γ β lam τ x < 1 :=
  (TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb).mpr (jeongWeibullCDF_lt_one γ β lam τ x)

/-- For `0 < a` and `0 < b`, `betaModifiedWeibullCDF` takes values in `[0, 1)` everywhere on `ℝ`.
-/
theorem betaModifiedWeibullCDF_mem_Ico {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (γ β lam τ x : ℝ) : betaModifiedWeibullCDF a b γ β lam τ x ∈ Set.Ico 0 1 :=
  ⟨betaModifiedWeibullCDF_nonneg a b γ β lam τ x,
    betaModifiedWeibullCDF_lt_one ha hb γ β lam τ x⟩

/-- `betaModifiedWeibullCDF` is strictly positive on `(0, ∞)` when `0 < a, b, β, lam` and `τ ≠ 0`.
-/
theorem betaModifiedWeibullCDF_pos {a b γ β lam τ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    0 < betaModifiedWeibullCDF a b γ β lam τ x :=
  (TauCeti.regularizedIncompleteBeta_pos_iff ha hb).mpr (jeongWeibullCDF_pos hβ hlam hτ hx)

/-- At valid shape, scale, and `τ ≠ 0`, `betaModifiedWeibullCDF` is positive iff `0 < x`. -/
theorem betaModifiedWeibullCDF_pos_iff {a b γ β lam τ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    0 < betaModifiedWeibullCDF a b γ β lam τ x ↔ 0 < x := by
  rw [betaModifiedWeibullCDF_def, TauCeti.regularizedIncompleteBeta_pos_iff ha hb]
  refine ⟨fun h ↦ ?_, fun hx ↦ jeongWeibullCDF_pos hβ hlam hτ hx⟩
  by_contra! hx
  rw [jeongWeibullCDF_of_nonpos γ β lam τ hx] at h
  exact lt_irrefl 0 h

/-- Measurability of `betaModifiedWeibullCDF` in `x`. -/
@[fun_prop]
theorem measurable_betaModifiedWeibullCDF (a b γ β lam τ : ℝ) :
    Measurable (betaModifiedWeibullCDF a b γ β lam τ) := by
  have hcdf : jeongWeibullCDF γ β lam τ = fun x ↦ 1 - jeongWeibullSurvival γ β lam τ x :=
    funext (jeongWeibullCDF_def γ β lam τ)
  have heq : betaModifiedWeibullCDF a b γ β lam τ =
      fun x ↦ TauCeti.regularizedIncompleteBeta a b (1 - jeongWeibullSurvival γ β lam τ x) := by
    ext x; rw [betaModifiedWeibullCDF_def, hcdf]
  rw [heq]
  exact (TauCeti.regularizedIncompleteBeta_monotone a b).measurable.comp
    (measurable_const.sub (measurable_jeongWeibullSurvival γ β lam τ))

/-- Survival function `1 - betaModifiedWeibullCDF` of the six-parameter Beta modified Weibull
distribution. -/
def betaModifiedWeibullSurvival (a b γ β lam τ x : ℝ) : ℝ :=
  1 - betaModifiedWeibullCDF a b γ β lam τ x

/-- Definitional unfolding of `betaModifiedWeibullSurvival`. -/
theorem betaModifiedWeibullSurvival_def (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullSurvival a b γ β lam τ x = 1 - betaModifiedWeibullCDF a b γ β lam τ x :=
  (rfl)

/-- On `(-∞, 0]`, `betaModifiedWeibullSurvival` equals `1` when `a ≠ 0`. -/
@[simp]
theorem betaModifiedWeibullSurvival_of_nonpos {a : ℝ} (ha : a ≠ 0) (b γ β lam τ : ℝ)
    {x : ℝ} (hx : x ≤ 0) : betaModifiedWeibullSurvival a b γ β lam τ x = 1 := by
  rw [betaModifiedWeibullSurvival_def, betaModifiedWeibullCDF_of_nonpos ha b γ β lam τ hx,
    sub_zero]

/-- On `(0, ∞)`, `betaModifiedWeibullSurvival` evaluates in terms of the regularized incomplete
beta function at the closed-form Jeong CDF expression. -/
theorem betaModifiedWeibullSurvival_of_pos (a b γ β lam τ : ℝ) {x : ℝ} (hx : 0 < x) :
    betaModifiedWeibullSurvival a b γ β lam τ x =
      1 - TauCeti.regularizedIncompleteBeta a b
        (1 - Real.exp (-((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ))) := by
  rw [betaModifiedWeibullSurvival_def, betaModifiedWeibullCDF_of_pos a b γ β lam τ hx]

/-- `betaModifiedWeibullSurvival` is everywhere nonnegative. -/
theorem betaModifiedWeibullSurvival_nonneg (a b γ β lam τ x : ℝ) :
    0 ≤ betaModifiedWeibullSurvival a b γ β lam τ x :=
  sub_nonneg.mpr (betaModifiedWeibullCDF_le_one a b γ β lam τ x)

/-- `betaModifiedWeibullSurvival` is bounded above by `1` everywhere on `ℝ`. -/
theorem betaModifiedWeibullSurvival_le_one (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullSurvival a b γ β lam τ x ≤ 1 :=
  sub_le_self 1 (betaModifiedWeibullCDF_nonneg a b γ β lam τ x)

/-- For `0 < a` and `0 < b`, `betaModifiedWeibullSurvival` is strictly positive everywhere on `ℝ`.
-/
theorem betaModifiedWeibullSurvival_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (γ β lam τ x : ℝ) : 0 < betaModifiedWeibullSurvival a b γ β lam τ x :=
  sub_pos.mpr (betaModifiedWeibullCDF_lt_one ha hb γ β lam τ x)

/-- On `(0, ∞)`, `betaModifiedWeibullSurvival` is strictly less than `1` when `0 < a, b, β, lam`
and `τ ≠ 0`. -/
theorem betaModifiedWeibullSurvival_lt_one {a b γ β lam τ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    betaModifiedWeibullSurvival a b γ β lam τ x < 1 :=
  sub_lt_self 1 (betaModifiedWeibullCDF_pos ha hb hβ hlam hτ hx)

/-- At valid parameters and `τ ≠ 0`, `betaModifiedWeibullSurvival` is strictly less than `1` iff
`0 < x`. -/
theorem betaModifiedWeibullSurvival_lt_one_iff {a b γ β lam τ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    betaModifiedWeibullSurvival a b γ β lam τ x < 1 ↔ 0 < x := by
  rw [betaModifiedWeibullSurvival_def, sub_lt_self_iff]
  exact betaModifiedWeibullCDF_pos_iff ha hb hβ hlam hτ

/-- Measurability of `betaModifiedWeibullSurvival` in `x`. -/
@[fun_prop]
theorem measurable_betaModifiedWeibullSurvival (a b γ β lam τ : ℝ) :
    Measurable (betaModifiedWeibullSurvival a b γ β lam τ) := by
  have heq : betaModifiedWeibullSurvival a b γ β lam τ =
      fun x ↦ 1 - betaModifiedWeibullCDF a b γ β lam τ x :=
    funext (betaModifiedWeibullSurvival_def a b γ β lam τ)
  rw [heq]
  exact measurable_const.sub (measurable_betaModifiedWeibullCDF a b γ β lam τ)

/-- Real-valued probability density function of the six-parameter Beta modified Weibull
distribution, guarded by `0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x` and
incorporating the corrected `b` factor in the exponential term. -/
def betaModifiedWeibullPDFReal (a b γ β lam τ x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
    (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
      ((x / β) ^ γ + lam) ^ (1 - τ) *
      Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
      (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
  else 0

/-- Definitional unfolding of `betaModifiedWeibullPDFReal`. -/
theorem betaModifiedWeibullPDFReal_def (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullPDFReal a b γ β lam τ x =
      if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
        (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
          ((x / β) ^ γ + lam) ^ (1 - τ) *
          Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
          (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
      else 0 := (rfl)

/-- Pointwise evaluation of `betaModifiedWeibullPDFReal` at valid parameters and `0 < x`. -/
@[simp]
theorem betaModifiedWeibullPDFReal_of_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a b γ β lam τ x =
      (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
        ((x / β) ^ γ + lam) ^ (1 - τ) *
        Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
        (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1) := by
  simp [betaModifiedWeibullPDFReal, ha, hb, hγ, hβ, hlam, hτ, hx]

/-- On `(-∞, 0]`, `betaModifiedWeibullPDFReal` vanishes. -/
@[simp]
theorem betaModifiedWeibullPDFReal_of_nonpos (a b γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    betaModifiedWeibullPDFReal a b γ β lam τ x = 0 := by
  simp [betaModifiedWeibullPDFReal, not_lt.mpr hx]

/-- At `τ = 0`, `betaModifiedWeibullPDFReal` vanishes everywhere by the domain guard. -/
@[simp]
theorem betaModifiedWeibullPDFReal_of_tau_zero (a b γ β lam x : ℝ) :
    betaModifiedWeibullPDFReal a b γ β lam 0 x = 0 := by
  simp [betaModifiedWeibullPDFReal]

private lemma one_sub_exp_jeong_pos {γ β lam τ x : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    0 < 1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) := by
  have hG := jeongWeibullCDF_pos hβ hlam hτ hx (γ := γ)
  rw [jeongWeibullCDF_of_pos γ β lam τ hx, ← neg_div] at hG
  exact hG

/-- `betaModifiedWeibullPDFReal` is everywhere nonnegative. -/
theorem betaModifiedWeibullPDFReal_nonneg (a b γ β lam τ x : ℝ) :
    0 ≤ betaModifiedWeibullPDFReal a b γ β lam τ x := by
  rw [betaModifiedWeibullPDFReal_def]
  split_ifs with h
  · rcases h with ⟨ha, hb, _, hβ, hlam, hτ, hx⟩
    have hbeta : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
    have h1 : 0 ≤ (x / β) ^ (γ - 1) := Real.rpow_nonneg (div_pos hx hβ).le _
    have h2 : 0 ≤ lam ^ (1 - τ) := Real.rpow_nonneg hlam.le _
    have h3 : 0 ≤ ((x / β) ^ γ + lam) ^ (1 - τ) :=
      Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (div_pos hx hβ).le _) hlam.le) _
    have h4 : 0 ≤ (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^
        (a - 1) :=
      Real.rpow_nonneg (one_sub_exp_jeong_pos hβ hlam hτ hx).le _
    positivity
  · exact le_rfl

/-- `betaModifiedWeibullPDFReal` is strictly positive on `(0, ∞)` at valid parameters. -/
theorem betaModifiedWeibullPDFReal_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) : 0 < betaModifiedWeibullPDFReal a b γ β lam τ x := by
  rw [betaModifiedWeibullPDFReal_of_pos ha hb hγ hβ hlam hτ hx]
  have hbeta : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have h1 : 0 < (x / β) ^ (γ - 1) := Real.rpow_pos_of_pos (div_pos hx hβ) _
  have h2 : 0 < lam ^ (1 - τ) := Real.rpow_pos_of_pos hlam _
  have h3 : 0 < ((x / β) ^ γ + lam) ^ (1 - τ) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (div_pos hx hβ) _) hlam) _
  have h4 : 0 < (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^
      (a - 1) :=
    Real.rpow_pos_of_pos (one_sub_exp_jeong_pos hβ hlam hτ hx) _
  positivity

/-- At valid parameters and `τ ≠ 0`, `betaModifiedWeibullPDFReal` is positive iff `0 < x`. -/
theorem betaModifiedWeibullPDFReal_pos_iff {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    0 < betaModifiedWeibullPDFReal a b γ β lam τ x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ betaModifiedWeibullPDFReal_pos ha hb hγ hβ hlam hτ hx⟩
  by_contra! hx
  rw [betaModifiedWeibullPDFReal_of_nonpos a b γ β lam τ hx] at h
  exact lt_irrefl 0 h

/-- Measurability of `betaModifiedWeibullPDFReal` in `x`. -/
@[fun_prop]
theorem measurable_betaModifiedWeibullPDFReal (a b γ β lam τ : ℝ) :
    Measurable (betaModifiedWeibullPDFReal a b γ β lam τ) := by
  unfold betaModifiedWeibullPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- `ℝ≥0∞`-valued probability density of the six-parameter Beta modified Weibull distribution. -/
def betaModifiedWeibullPDF (a b γ β lam τ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (betaModifiedWeibullPDFReal a b γ β lam τ x)

/-- Definitional unfolding of `betaModifiedWeibullPDF`. -/
theorem betaModifiedWeibullPDF_def (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullPDF a b γ β lam τ x =
      ENNReal.ofReal (betaModifiedWeibullPDFReal a b γ β lam τ x) := (rfl)

/-- Coercion identity for `betaModifiedWeibullPDF`. -/
theorem betaModifiedWeibullPDF_eq_ofReal (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullPDF a b γ β lam τ x =
      ENNReal.ofReal (betaModifiedWeibullPDFReal a b γ β lam τ x) := (rfl)

/-- On `(-∞, 0]`, `betaModifiedWeibullPDF` vanishes. -/
@[simp]
theorem betaModifiedWeibullPDF_of_nonpos (a b γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    betaModifiedWeibullPDF a b γ β lam τ x = 0 := by
  rw [betaModifiedWeibullPDF_def, betaModifiedWeibullPDFReal_of_nonpos a b γ β lam τ hx,
    ENNReal.ofReal_zero]

/-- `ENNReal.toReal` of `betaModifiedWeibullPDF` recovers `betaModifiedWeibullPDFReal`. -/
@[simp]
theorem toReal_betaModifiedWeibullPDF (a b γ β lam τ x : ℝ) :
    (betaModifiedWeibullPDF a b γ β lam τ x).toReal =
      betaModifiedWeibullPDFReal a b γ β lam τ x :=
  ENNReal.toReal_ofReal (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ x)

/-- Measurability of `betaModifiedWeibullPDF` in `x`. -/
@[fun_prop]
theorem measurable_betaModifiedWeibullPDF (a b γ β lam τ : ℝ) :
    Measurable (betaModifiedWeibullPDF a b γ β lam τ) :=
  (measurable_betaModifiedWeibullPDFReal a b γ β lam τ).ennreal_ofReal

/-- Hazard rate function of the six-parameter Beta modified Weibull distribution, incorporating
the corrected `b` factor in the exponential term. -/
def betaModifiedWeibullHazard (a b γ β lam τ x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
    γ * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
      (β * ProbabilityTheory.beta a b *
        (1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x)) *
        ((x / β) ^ γ + lam) ^ (1 - τ)) *
      Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
      (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
  else 0

/-- Definitional unfolding of `betaModifiedWeibullHazard`. -/
theorem betaModifiedWeibullHazard_def (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullHazard a b γ β lam τ x =
      if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
        γ * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
          (β * ProbabilityTheory.beta a b *
            (1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x)) *
            ((x / β) ^ γ + lam) ^ (1 - τ)) *
          Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
          (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
      else 0 := (rfl)

/-- Pointwise evaluation of `betaModifiedWeibullHazard` at valid parameters and `0 < x`. -/
@[simp]
theorem betaModifiedWeibullHazard_of_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) :
    betaModifiedWeibullHazard a b γ β lam τ x =
      γ * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
        (β * ProbabilityTheory.beta a b *
          (1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x)) *
          ((x / β) ^ γ + lam) ^ (1 - τ)) *
        Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
        (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1) := by
  simp [betaModifiedWeibullHazard, ha, hb, hγ, hβ, hlam, hτ, hx]

/-- On `(-∞, 0]`, `betaModifiedWeibullHazard` vanishes. -/
@[simp]
theorem betaModifiedWeibullHazard_of_nonpos (a b γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    betaModifiedWeibullHazard a b γ β lam τ x = 0 := by
  simp [betaModifiedWeibullHazard, not_lt.mpr hx]

/-- At `τ = 0`, `betaModifiedWeibullHazard` vanishes everywhere by the domain guard. -/
@[simp]
theorem betaModifiedWeibullHazard_of_tau_zero (a b γ β lam x : ℝ) :
    betaModifiedWeibullHazard a b γ β lam 0 x = 0 := by
  simp [betaModifiedWeibullHazard]

/-- `betaModifiedWeibullHazard` is everywhere nonnegative. -/
theorem betaModifiedWeibullHazard_nonneg (a b γ β lam τ x : ℝ) :
    0 ≤ betaModifiedWeibullHazard a b γ β lam τ x := by
  rw [betaModifiedWeibullHazard_def]
  split_ifs with h
  · rcases h with ⟨ha, hb, _, hβ, hlam, hτ, hx⟩
    have hbeta : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
    have hsurv : 0 ≤ 1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x) :=
      sub_nonneg.mpr (TauCeti.regularizedIncompleteBeta_le_one a b _)
    have h1 : 0 ≤ (x / β) ^ (γ - 1) := Real.rpow_nonneg (div_pos hx hβ).le _
    have h2 : 0 ≤ lam ^ (1 - τ) := Real.rpow_nonneg hlam.le _
    have h3 : 0 ≤ ((x / β) ^ γ + lam) ^ (1 - τ) :=
      Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (div_pos hx hβ).le _) hlam.le) _
    have h4 : 0 ≤ (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^
        (a - 1) :=
      Real.rpow_nonneg (one_sub_exp_jeong_pos hβ hlam hτ hx).le _
    positivity
  · exact le_rfl

/-- `betaModifiedWeibullHazard` is strictly positive on `(0, ∞)` at valid parameters. -/
theorem betaModifiedWeibullHazard_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam)
    (hτ : τ ≠ 0) (hx : 0 < x) : 0 < betaModifiedWeibullHazard a b γ β lam τ x := by
  rw [betaModifiedWeibullHazard_of_pos ha hb hγ hβ hlam hτ hx]
  have hbeta : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have hsurv : 0 < 1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x) :=
    betaModifiedWeibullSurvival_pos ha hb γ β lam τ x
  have h1 : 0 < (x / β) ^ (γ - 1) := Real.rpow_pos_of_pos (div_pos hx hβ) _
  have h2 : 0 < lam ^ (1 - τ) := Real.rpow_pos_of_pos hlam _
  have h3 : 0 < ((x / β) ^ γ + lam) ^ (1 - τ) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (div_pos hx hβ) _) hlam) _
  have h4 : 0 < (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^
      (a - 1) :=
    Real.rpow_pos_of_pos (one_sub_exp_jeong_pos hβ hlam hτ hx) _
  positivity

/-- At valid parameters and `τ ≠ 0`, `betaModifiedWeibullHazard` is positive iff `0 < x`. -/
theorem betaModifiedWeibullHazard_pos_iff {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    0 < betaModifiedWeibullHazard a b γ β lam τ x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ betaModifiedWeibullHazard_pos ha hb hγ hβ hlam hτ hx⟩
  by_contra! hx
  rw [betaModifiedWeibullHazard_of_nonpos a b γ β lam τ hx] at h
  exact lt_irrefl 0 h

/-- Measurability of `betaModifiedWeibullHazard` in `x`. -/
@[fun_prop]
theorem measurable_betaModifiedWeibullHazard (a b γ β lam τ : ℝ) :
    Measurable (betaModifiedWeibullHazard a b γ β lam τ) := by
  have heq : betaModifiedWeibullHazard a b γ β lam τ = fun x ↦
      if 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x then
        γ * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
          (β * ProbabilityTheory.beta a b *
            (1 - betaModifiedWeibullCDF a b γ β lam τ x) *
            ((x / β) ^ γ + lam) ^ (1 - τ)) *
          Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
          (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
      else 0 := rfl
  rw [heq]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Borel measure on `ℝ` induced by the six-parameter Beta modified Weibull density. -/
def betaModifiedWeibullMeasure (a b γ β lam τ : ℝ) : Measure ℝ :=
  volume.withDensity (betaModifiedWeibullPDF a b γ β lam τ)

/-- Definitional unfolding of `betaModifiedWeibullMeasure`. -/
theorem betaModifiedWeibullMeasure_def (a b γ β lam τ : ℝ) :
    betaModifiedWeibullMeasure a b γ β lam τ =
      volume.withDensity (betaModifiedWeibullPDF a b γ β lam τ) := (rfl)

/-- Outside the positive parameter domain with `τ ≠ 0`, `betaModifiedWeibullMeasure` is zero. -/
@[simp]
theorem betaModifiedWeibullMeasure_of_not_valid {a b γ β lam τ : ℝ}
    (h : ¬ (0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0)) :
    betaModifiedWeibullMeasure a b γ β lam τ = 0 := by
  have hpdf : betaModifiedWeibullPDF a b γ β lam τ = 0 := by
    funext x
    rw [betaModifiedWeibullPDF_def, betaModifiedWeibullPDFReal_def,
      ite_eq_right (fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1,
        hx.2.2.2.2.2.1⟩),
      ENNReal.ofReal_zero]
    rfl
  rw [betaModifiedWeibullMeasure_def, hpdf, withDensity_zero]

/-- `betaModifiedWeibullMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem betaModifiedWeibullMeasure_Iic_zero (a b γ β lam τ : ℝ) :
    betaModifiedWeibullMeasure a b γ β lam τ (Set.Iic 0) = 0 := by
  rw [betaModifiedWeibullMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  simpa only [Pi.zero_apply] using betaModifiedWeibullPDF_of_nonpos a b γ β lam τ hx

/-- A random variable distributed according to `betaModifiedWeibullMeasure` is almost surely
positive. -/
theorem ae_pos_betaModifiedWeibullMeasure (a b γ β lam τ : ℝ) :
    ∀ᵐ x ∂betaModifiedWeibullMeasure a b γ β lam τ, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Set.Iic_def] using betaModifiedWeibullMeasure_Iic_zero a b γ β lam τ

end BetaModifiedWeibullDefs

/-! ### Integral, chain-rule, and hazard identities -/

section MainIdentities

/-- Integral representation of `betaModifiedWeibullCDF` via the normalized incomplete beta
integral with upper limit `jeongWeibullCDF γ β lam τ x`. -/
theorem betaModifiedWeibullCDF_eq_integral {a b γ β lam τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (x : ℝ) :
    betaModifiedWeibullCDF a b γ β lam τ x =
      (∫ u in (0 : ℝ)..jeongWeibullCDF γ β lam τ x, u ^ (a - 1) * (1 - u) ^ (b - 1)) /
        ProbabilityTheory.beta a b := by
  rw [betaModifiedWeibullCDF_def]
  exact TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb
    (Set.Ico_subset_Icc_self (jeongWeibullCDF_mem_Ico hβ hlam hτ x))

/-- Explicit integral representation of `betaModifiedWeibullCDF` on `(0, ∞)` with the closed-form
Jeong CDF upper limit. -/
theorem betaModifiedWeibullCDF_eq_integral_of_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    betaModifiedWeibullCDF a b γ β lam τ x =
      (∫ u in (0 : ℝ)..(1 - Real.exp (-((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ))),
        u ^ (a - 1) * (1 - u) ^ (b - 1)) / ProbabilityTheory.beta a b := by
  rw [betaModifiedWeibullCDF_eq_integral ha hb hβ hlam hτ x,
    jeongWeibullCDF_of_pos γ β lam τ hx]

/-- Integral representation of `betaModifiedWeibullSurvival` via `1` minus the normalized
incomplete beta integral. -/
theorem betaModifiedWeibullSurvival_eq_one_sub_integral {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (x : ℝ) :
    betaModifiedWeibullSurvival a b γ β lam τ x =
      1 - (∫ u in (0 : ℝ)..jeongWeibullCDF γ β lam τ x, u ^ (a - 1) * (1 - u) ^ (b - 1)) /
        ProbabilityTheory.beta a b := by
  rw [betaModifiedWeibullSurvival_def, betaModifiedWeibullCDF_eq_integral ha hb hβ hlam hτ x]

/-- Explicit integral representation of `betaModifiedWeibullSurvival` on `(0, ∞)` with the
closed-form Jeong CDF upper limit. -/
theorem betaModifiedWeibullSurvival_eq_one_sub_integral_of_pos {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) (hx : 0 < x) :
    betaModifiedWeibullSurvival a b γ β lam τ x =
      1 - (∫ u in (0 : ℝ)..(1 - Real.exp (-((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) /
          τ))), u ^ (a - 1) * (1 - u) ^ (b - 1)) / ProbabilityTheory.beta a b := by
  rw [betaModifiedWeibullSurvival_eq_one_sub_integral ha hb hβ hlam hτ x,
    jeongWeibullCDF_of_pos γ β lam τ hx]

/-- Beta-generator chain-rule factorization of `betaModifiedWeibullPDFReal` in terms of the Jeong
baseline CDF, survival, and density on `(0, ∞)`. -/
theorem betaModifiedWeibullPDFReal_eq_beta_chain {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0)
    (hx : 0 < x) :
    betaModifiedWeibullPDFReal a b γ β lam τ x =
      (1 / ProbabilityTheory.beta a b) * (jeongWeibullCDF γ β lam τ x) ^ (a - 1) *
        (jeongWeibullSurvival γ β lam τ x) ^ (b - 1) * jeongWeibullPDFReal γ β lam τ x := by
  rw [betaModifiedWeibullPDFReal_of_pos ha hb hγ hβ hlam hτ hx,
    jeongWeibullPDFReal_eq_div hγ hβ hlam hτ hx, jeongWeibullCDF_of_pos γ β lam τ hx]
  have hS_pos : 0 < jeongWeibullSurvival γ β lam τ x := jeongWeibullSurvival_pos γ β lam τ x
  have hS_pow : (jeongWeibullSurvival γ β lam τ x) ^ (b - 1) * jeongWeibullSurvival γ β lam τ x =
      Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) := by
    rw [Real.rpow_sub_one hS_pos.ne', div_mul_cancel₀ _ hS_pos.ne', jeongWeibullSurvival_def,
      jeongWeibullCumHazard_of_pos γ β lam τ hx, ← Real.exp_mul]
    congr 1; ring
  have hexp : -(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ =
      -((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ) := by ring
  calc
    (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
        ((x / β) ^ γ + lam) ^ (1 - τ) *
        Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
        (1 - Real.exp (-(lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ)) ^ (a - 1)
      = (1 / ProbabilityTheory.beta a b) *
          (1 - Real.exp (-((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ))) ^ (a - 1) *
          Real.exp (-(b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)) / τ) *
          ((γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
            ((x / β) ^ γ + lam) ^ (1 - τ)) := by rw [hexp]; ring
    _ = (1 / ProbabilityTheory.beta a b) *
          (1 - Real.exp (-((lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam) / τ))) ^ (a - 1) *
          ((jeongWeibullSurvival γ β lam τ x) ^ (b - 1) *
            ((γ / β) * (x / β) ^ (γ - 1) * lam ^ (1 - τ) /
              ((x / β) ^ γ + lam) ^ (1 - τ) * jeongWeibullSurvival γ β lam τ x)) := by
        rw [← hS_pow]; ring
    _ = _ := by ring

/-- At valid parameters and `0 < x`, the derivative of `betaModifiedWeibullCDF` equals
`betaModifiedWeibullPDFReal`. -/
theorem hasDerivAt_betaModifiedWeibullCDF {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0)
    (hx : 0 < x) :
    HasDerivAt (betaModifiedWeibullCDF a b γ β lam τ)
      (betaModifiedWeibullPDFReal a b γ β lam τ x) x := by
  have hG : HasDerivAt (jeongWeibullCDF γ β lam τ) (jeongWeibullPDFReal γ β lam τ x) x :=
    hasDerivAt_jeongWeibullCDF hγ hβ hlam hτ hx
  have hI : HasDerivAt (TauCeti.regularizedIncompleteBeta a b)
      ((jeongWeibullCDF γ β lam τ x) ^ (a - 1) * (1 - jeongWeibullCDF γ β lam τ x) ^ (b - 1) /
        ProbabilityTheory.beta a b) (jeongWeibullCDF γ β lam τ x) :=
    TauCeti.hasDerivAt_regularizedIncompleteBeta ha hb (jeongWeibullCDF_pos hβ hlam hτ hx)
      (jeongWeibullCDF_lt_one γ β lam τ x)
  have hcomp : HasDerivAt (betaModifiedWeibullCDF a b γ β lam τ)
      (((jeongWeibullCDF γ β lam τ x) ^ (a - 1) * (1 - jeongWeibullCDF γ β lam τ x) ^ (b - 1) /
        ProbabilityTheory.beta a b) * jeongWeibullPDFReal γ β lam τ x) x :=
    HasDerivAt.comp x hI hG
  refine hcomp.congr_deriv ?_
  rw [betaModifiedWeibullPDFReal_eq_beta_chain ha hb hγ hβ hlam hτ hx, jeongWeibullCDF_def,
    sub_sub_cancel]
  ring

/-- Hazard-ratio identity `h(x) = f(x) / S(x)` for the six-parameter Beta modified Weibull model.
-/
theorem betaModifiedWeibullHazard_eq_div_survival (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullHazard a b γ β lam τ x =
      betaModifiedWeibullPDFReal a b γ β lam τ x /
        betaModifiedWeibullSurvival a b γ β lam τ x := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x
  · rcases hvalid with ⟨ha, hb, hγ, hβ, hlam, hτ, hx⟩
    rw [betaModifiedWeibullHazard_of_pos ha hb hγ hβ hlam hτ hx,
      betaModifiedWeibullPDFReal_of_pos ha hb hγ hβ hlam hτ hx,
      betaModifiedWeibullSurvival_def, betaModifiedWeibullCDF_def]
    have h1 : ProbabilityTheory.beta a b ≠ 0 := (ProbabilityTheory.beta_pos ha hb).ne'
    have h2 : 1 - TauCeti.regularizedIncompleteBeta a b (jeongWeibullCDF γ β lam τ x) ≠ 0 :=
      (betaModifiedWeibullSurvival_pos ha hb γ β lam τ x).ne'
    have h3 : ((x / β) ^ γ + lam) ^ (1 - τ) ≠ 0 :=
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (div_pos hx hβ) _) hlam) _).ne'
    field_simp [hβ.ne', h1, h2, h3]
  · rw [betaModifiedWeibullHazard_def, ite_eq_right hvalid,
      betaModifiedWeibullPDFReal_def, ite_eq_right hvalid, zero_div]

/-- Density-hazard-survival factorization `f(x) = h(x) * S(x)` for the six-parameter Beta
modified Weibull model. -/
theorem betaModifiedWeibullPDFReal_eq_hazard_mul_survival (a b γ β lam τ x : ℝ) :
    betaModifiedWeibullPDFReal a b γ β lam τ x =
      betaModifiedWeibullHazard a b γ β lam τ x *
        betaModifiedWeibullSurvival a b γ β lam τ x := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x
  · rcases hvalid with ⟨ha, hb, _, _, _, _, _⟩
    have hS : betaModifiedWeibullSurvival a b γ β lam τ x ≠ 0 :=
      (betaModifiedWeibullSurvival_pos ha hb γ β lam τ x).ne'
    rw [betaModifiedWeibullHazard_eq_div_survival, div_mul_cancel₀ _ hS]
  · rw [betaModifiedWeibullPDFReal_def, ite_eq_right hvalid,
      betaModifiedWeibullHazard_def, ite_eq_right hvalid, zero_mul]

end MainIdentities

/-! ### Distortion framework, `IsCdf`, and Borel measure theory -/

section MeasureTheoryResults

/-- For positive shape parameters `a, b`, `TauCeti.regularizedIncompleteBeta a b` is a univariate
probability distortion function on `[0, 1]`. -/
theorem isDistortionFun_regularizedIncompleteBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.IsDistortionFun (TauCeti.regularizedIncompleteBeta a b) where
  continuousOn := (TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousOn
  monotoneOn := (TauCeti.regularizedIncompleteBeta_monotone a b).monotoneOn (Set.Icc 0 1)
  map_zero := TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b le_rfl
  map_one := TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl

/-- Global continuity of `betaModifiedWeibullCDF` when `0 < a, b, γ, β, lam`. -/
theorem continuous_betaModifiedWeibullCDF {a b γ β lam : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (τ : ℝ) :
    Continuous (betaModifiedWeibullCDF a b γ β lam τ) :=
  (TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).comp
    (continuous_jeongWeibullCDF hγ hβ hlam τ)

/-- Global continuity of `betaModifiedWeibullSurvival` when `0 < a, b, γ, β, lam`. -/
theorem continuous_betaModifiedWeibullSurvival {a b γ β lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (τ : ℝ) :
    Continuous (betaModifiedWeibullSurvival a b γ β lam τ) :=
  continuous_const.sub (continuous_betaModifiedWeibullCDF ha hb hγ hβ hlam τ)

/-- Continuity of `betaModifiedWeibullPDFReal` on `(0, ∞)` at valid parameters. -/
theorem continuousOn_betaModifiedWeibullPDFReal_Ioi {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    ContinuousOn (betaModifiedWeibullPDFReal a b γ β lam τ) (Set.Ioi 0) := by
  have heq : Set.EqOn (betaModifiedWeibullPDFReal a b γ β lam τ)
      (fun x ↦ (1 / ProbabilityTheory.beta a b) * (jeongWeibullCDF γ β lam τ x) ^ (a - 1) *
        (jeongWeibullSurvival γ β lam τ x) ^ (b - 1) * jeongWeibullPDFReal γ β lam τ x)
      (Set.Ioi 0) :=
    fun _ hx ↦ betaModifiedWeibullPDFReal_eq_beta_chain ha hb hγ hβ hlam hτ hx
  refine ContinuousOn.congr ?_ heq
  have h1 : ContinuousOn (fun x : ℝ ↦ (jeongWeibullCDF γ β lam τ x) ^ (a - 1)) (Set.Ioi 0) :=
    (continuous_jeongWeibullCDF hγ hβ hlam τ).continuousOn.rpow_const fun _ hx ↦
      Or.inl (jeongWeibullCDF_pos hβ hlam hτ hx).ne'
  have h2 : ContinuousOn (fun x : ℝ ↦ (jeongWeibullSurvival γ β lam τ x) ^ (b - 1))
      (Set.Ioi 0) :=
    (continuous_jeongWeibullSurvival hγ hβ hlam τ).continuousOn.rpow_const fun x _ ↦
      Or.inl (jeongWeibullSurvival_pos γ β lam τ x).ne'
  exact (((continuousOn_const.mul h1).mul h2).mul
    (continuousOn_jeongWeibullPDFReal_Ioi hγ hβ hlam hτ))

/-- `betaModifiedWeibullCDF` is strictly increasing on `[0, ∞)` when `0 < a, b, γ, β, lam` and
`τ ≠ 0`. -/
theorem strictMonoOn_betaModifiedWeibullCDF_Ici {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    StrictMonoOn (betaModifiedWeibullCDF a b γ β lam τ) (Set.Ici 0) :=
  (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb).comp
    (strictMonoOn_jeongWeibullCDF_Ici hγ hβ hlam hτ)
    fun x _ ↦ Set.Ico_subset_Icc_self (jeongWeibullCDF_mem_Ico hβ hlam hτ x)

/-- `betaModifiedWeibullCDF` is monotone on `ℝ` when `0 < γ, β, lam` and `τ ≠ 0`. -/
theorem monotone_betaModifiedWeibullCDF (a b : ℝ) {γ β lam τ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0) :
    Monotone (betaModifiedWeibullCDF a b γ β lam τ) :=
  (TauCeti.regularizedIncompleteBeta_monotone a b).comp
    (monotone_jeongWeibullCDF hγ hβ hlam hτ)

/-- As `x → -∞`, `betaModifiedWeibullCDF` tends to `0` whenever `a ≠ 0`. -/
theorem tendsto_betaModifiedWeibullCDF_atBot {a : ℝ} (ha : a ≠ 0) (b γ β lam τ : ℝ) :
    Tendsto (betaModifiedWeibullCDF a b γ β lam τ) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' <| (eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦
    (betaModifiedWeibullCDF_of_nonpos ha b γ β lam τ hx).symm

/-- As `x → +∞` with `τ > 0`, `betaModifiedWeibullCDF` tends to `1`. -/
theorem tendsto_betaModifiedWeibullCDF_atTop_of_pos {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    Tendsto (betaModifiedWeibullCDF a b γ β lam τ) atTop (𝓝 1) := by
  have h1 : TauCeti.regularizedIncompleteBeta a b 1 = 1 :=
    TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl
  rw [← h1]
  exact ((TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt.tendsto.comp
    (tendsto_jeongWeibullCDF_atTop_of_pos hγ hβ hlam hτ)).congr fun _ ↦ rfl

/-- As `x → +∞` with `τ < 0`, `betaModifiedWeibullCDF` tends to the defective limit
`TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ))`. -/
theorem tendsto_betaModifiedWeibullCDF_atTop_of_neg {a b γ β : ℝ} (lam : ℝ) {τ : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hτ : τ < 0) :
    Tendsto (betaModifiedWeibullCDF a b γ β lam τ) atTop
      (𝓝 (TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ)))) :=
  ((TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt.tendsto.comp
    (tendsto_jeongWeibullCDF_atTop_of_neg lam hγ hβ hτ)).congr fun _ ↦ rfl

/-- For `0 < a, b, γ, β, lam, τ`, `betaModifiedWeibullCDF a b γ β lam τ` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_betaModifiedWeibullCDF {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    ProbabilityTheory.IsCdf (betaModifiedWeibullCDF a b γ β lam τ) :=
  (isCdf_jeongWeibullCDF hγ hβ hlam hτ).comp_isDistortionFun
    (isDistortionFun_regularizedIncompleteBeta ha hb)

private theorem lintegral_betaModifiedWeibullPDF_eq_of_tendsto {a b γ β lam τ L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ ≠ 0)
    (htop : Tendsto (betaModifiedWeibullCDF a b γ β lam τ) atTop (𝓝 L)) :
    ∫⁻ x, betaModifiedWeibullPDF a b γ β lam τ x = ENNReal.ofReal L := by
  simp_rw [betaModifiedWeibullPDF_eq_ofReal]
  exact lintegral_ofReal_eq_of_tendsto_atTop
    (continuous_betaModifiedWeibullCDF ha hb hγ hβ hlam τ)
    (fun _ hx ↦ betaModifiedWeibullCDF_of_nonpos ha.ne' b γ β lam τ hx)
    (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ)
    (fun _ hx ↦ betaModifiedWeibullPDFReal_of_nonpos a b γ β lam τ hx)
    (measurable_betaModifiedWeibullPDFReal a b γ β lam τ)
    (continuousOn_betaModifiedWeibullPDFReal_Ioi ha hb hγ hβ hlam hτ)
    (fun _ hx ↦ hasDerivAt_betaModifiedWeibullCDF ha hb hγ hβ hlam hτ hx) htop

/-- For `0 < a, b, γ, β, lam, τ`, the `ℝ≥0∞`-valued density integrates to `1`. -/
theorem lintegral_betaModifiedWeibullPDF_eq_one {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    ∫⁻ x, betaModifiedWeibullPDF a b γ β lam τ x = 1 := by
  rw [lintegral_betaModifiedWeibullPDF_eq_of_tendsto ha hb hγ hβ hlam hτ.ne'
    (tendsto_betaModifiedWeibullCDF_atTop_of_pos ha hb hγ hβ hlam hτ), ENNReal.ofReal_one]

/-- For `0 < a, b, γ, β, lam` and `τ < 0`, the density integrates to the defective mass
`ENNReal.ofReal (TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ)))`. -/
theorem lintegral_betaModifiedWeibullPDF_of_neg {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ < 0) :
    ∫⁻ x, betaModifiedWeibullPDF a b γ β lam τ x =
      ENNReal.ofReal (TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ))) :=
  lintegral_betaModifiedWeibullPDF_eq_of_tendsto ha hb hγ hβ hlam hτ.ne
    (tendsto_betaModifiedWeibullCDF_atTop_of_neg lam ha hb hγ hβ hτ)

/-- For `0 < a, b, γ, β, lam` and `τ < 0`, the total mass of `betaModifiedWeibullPDF` is strictly
less than `1`. -/
theorem lintegral_betaModifiedWeibullPDF_lt_one_of_neg {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ < 0) :
    ∫⁻ x, betaModifiedWeibullPDF a b γ β lam τ x < 1 := by
  rw [lintegral_betaModifiedWeibullPDF_of_neg ha hb hγ hβ hlam hτ, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
  exact (TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb).mpr
    (sub_lt_self 1 (Real.exp_pos (lam / τ)))

/-- For `0 < a, b, γ, β, lam, τ`, `betaModifiedWeibullMeasure` is a probability measure. -/
theorem isProbabilityMeasure_betaModifiedWeibullMeasure {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    IsProbabilityMeasure (betaModifiedWeibullMeasure a b γ β lam τ) := by
  constructor
  rw [betaModifiedWeibullMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_betaModifiedWeibullPDF_eq_one ha hb hγ hβ hlam hτ]

/-- `betaModifiedWeibullMeasure a b γ β lam τ` is a probability measure if and only if all six
parameters `a, b, γ, β, lam, τ` are strictly positive. -/
@[simp]
theorem isProbabilityMeasure_betaModifiedWeibullMeasure_iff {a b γ β lam τ : ℝ} :
    IsProbabilityMeasure (betaModifiedWeibullMeasure a b γ β lam τ) ↔
      0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ 0 < τ := by
  constructor
  · intro hp
    by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0
    · rcases hvalid with ⟨ha, hb, hγ, hβ, hlam, hτ⟩
      rcases hτ.lt_or_gt with hneg | hpos
      · have h1 : betaModifiedWeibullMeasure a b γ β lam τ Set.univ = 1 :=
          @IsProbabilityMeasure.measure_univ ℝ _ _ hp
        rw [betaModifiedWeibullMeasure_def, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
        exact absurd h1 (lintegral_betaModifiedWeibullPDF_lt_one_of_neg ha hb hγ hβ hlam hneg).ne
      · exact ⟨ha, hb, hγ, hβ, hlam, hpos⟩
    · rw [betaModifiedWeibullMeasure_of_not_valid hvalid] at hp
      have h1 : (0 : Measure ℝ) Set.univ = 1 := @IsProbabilityMeasure.measure_univ ℝ _ _ hp
      exact absurd (h1 : (0 : ℝ≥0∞) = 1) zero_ne_one
  · rintro ⟨ha, hb, hγ, hβ, hlam, hτ⟩
    exact isProbabilityMeasure_betaModifiedWeibullMeasure ha hb hγ hβ hlam hτ

/-- Every `betaModifiedWeibullMeasure` is a finite measure, including for `τ ≤ 0` and invalid
parameters. -/
instance instIsFiniteMeasureBetaModifiedWeibullMeasure (a b γ β lam τ : ℝ) :
    IsFiniteMeasure (betaModifiedWeibullMeasure a b γ β lam τ) := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0
  · rcases hvalid with ⟨ha, hb, hγ, hβ, hlam, hτ⟩
    rcases hτ.lt_or_gt with hneg | hpos
    · refine ⟨?_⟩
      rw [betaModifiedWeibullMeasure_def, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      exact (lintegral_betaModifiedWeibullPDF_lt_one_of_neg ha hb hγ hβ hlam hneg).trans
        ENNReal.one_lt_top
    · let _ := isProbabilityMeasure_betaModifiedWeibullMeasure ha hb hγ hβ hlam hpos
      infer_instance
  · rw [betaModifiedWeibullMeasure_of_not_valid hvalid]; infer_instance

/-- The CDF of `betaModifiedWeibullMeasure` equals `betaModifiedWeibullCDF` for positive
parameters. -/
theorem cdf_betaModifiedWeibullMeasure_eq {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    cdf (betaModifiedWeibullMeasure a b γ β lam τ) x =
      betaModifiedWeibullCDF a b γ β lam τ x := by
  rw [betaModifiedWeibullMeasure_def, funext (betaModifiedWeibullPDF_eq_ofReal a b γ β lam τ)]
  exact cdf_withDensity_ofReal_eq_of_tendsto
    (continuous_betaModifiedWeibullCDF ha hb hγ hβ hlam τ)
    (fun _ hx ↦ betaModifiedWeibullCDF_of_nonpos ha.ne' b γ β lam τ hx)
    (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ)
    (fun _ hx ↦ betaModifiedWeibullPDFReal_of_nonpos a b γ β lam τ hx)
    (measurable_betaModifiedWeibullPDFReal a b γ β lam τ)
    (continuousOn_betaModifiedWeibullPDFReal_Ioi ha hb hγ hβ hlam hτ.ne')
    (fun _ hx ↦ hasDerivAt_betaModifiedWeibullCDF ha hb hγ hβ hlam hτ.ne' hx)
    (tendsto_betaModifiedWeibullCDF_atTop_of_pos ha hb hγ hβ hlam hτ) x

/-- Bridge from `ProbabilityTheory.survivalFun` of `betaModifiedWeibullMeasure` to
`betaModifiedWeibullSurvival`. -/
theorem survivalFun_betaModifiedWeibullMeasure_eq {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    survivalFun (betaModifiedWeibullMeasure a b γ β lam τ) x =
      betaModifiedWeibullSurvival a b γ β lam τ x := by
  rw [survivalFun_def, cdf_betaModifiedWeibullMeasure_eq ha hb hγ hβ hlam hτ x,
    betaModifiedWeibullSurvival_def]

/-- Bridge from `ProbabilityTheory.hazardRate` of `betaModifiedWeibullMeasure` to
`betaModifiedWeibullHazard` on `(0, ∞)`. -/
theorem hazardRate_betaModifiedWeibullMeasure_eq {a b γ β lam τ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ)
    (hx : 0 < x) :
    hazardRate (betaModifiedWeibullMeasure a b γ β lam τ) x =
      betaModifiedWeibullHazard a b γ β lam τ x := by
  have hcdf_eq : (cdf (betaModifiedWeibullMeasure a b γ β lam τ) : ℝ → ℝ) =
      betaModifiedWeibullCDF a b γ β lam τ :=
    funext (cdf_betaModifiedWeibullMeasure_eq ha hb hγ hβ hlam hτ)
  have hd : HasDerivAt (cdf (betaModifiedWeibullMeasure a b γ β lam τ))
      (betaModifiedWeibullPDFReal a b γ β lam τ x) x :=
    hcdf_eq ▸ hasDerivAt_betaModifiedWeibullCDF ha hb hγ hβ hlam hτ.ne' hx
  have hS : 0 < survivalFun (betaModifiedWeibullMeasure a b γ β lam τ) x := by
    rw [survivalFun_betaModifiedWeibullMeasure_eq ha hb hγ hβ hlam hτ x]
    exact betaModifiedWeibullSurvival_pos ha hb γ β lam τ x
  rw [hazardRate_eq_div_of_hasDerivAt hd hS,
    survivalFun_betaModifiedWeibullMeasure_eq ha hb hγ hβ hlam hτ x,
    ← betaModifiedWeibullHazard_eq_div_survival]

/-- Reconstruction of `survivalFun` of `betaModifiedWeibullMeasure` from the exponential of the
negative integrated hazard rate. -/
theorem survivalFun_betaModifiedWeibullMeasure_eq_exp_neg_integral_hazard {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    survivalFun (betaModifiedWeibullMeasure a b γ β lam τ) x =
      Real.exp (-∫ t in (0 : ℝ)..x, betaModifiedWeibullHazard a b γ β lam τ t) := by
  let _ := isProbabilityMeasure_betaModifiedWeibullMeasure ha hb hγ hβ hlam hτ
  have hμ : betaModifiedWeibullMeasure a b γ β lam τ =
      volume.withDensity fun t ↦ ENNReal.ofReal (betaModifiedWeibullPDFReal a b γ β lam τ t) := by
    rw [betaModifiedWeibullMeasure_def, funext (betaModifiedWeibullPDF_eq_ofReal a b γ β lam τ)]
  have h0 : betaModifiedWeibullMeasure a b γ β lam τ (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (betaModifiedWeibullMeasure_Iic_zero a b γ β lam τ)
  have hSx : 0 < survivalFun (betaModifiedWeibullMeasure a b γ β lam τ) x := by
    rw [survivalFun_betaModifiedWeibullMeasure_eq ha hb hγ hβ hlam hτ x]
    exact betaModifiedWeibullSurvival_pos ha hb γ β lam τ x
  have hrec := survivalFun_eq_exp_neg_integral_of_eq_withDensity hμ
    (measurable_betaModifiedWeibullPDFReal a b γ β lam τ).aemeasurable
    (ae_of_all _ (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ)) h0 hSx
  rw [hrec]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [survivalFun_betaModifiedWeibullMeasure_eq ha hb hγ hβ hlam hτ t,
    ← betaModifiedWeibullHazard_eq_div_survival]

/-- Integrability of `betaModifiedWeibullPDFReal` for all parameter values. -/
theorem integrable_betaModifiedWeibullPDFReal (a b γ β lam τ : ℝ) :
    Integrable (betaModifiedWeibullPDFReal a b γ β lam τ) := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0
  · rcases hvalid with ⟨ha, hb, hγ, hβ, hlam, hτ⟩
    rcases hτ.lt_or_gt with hneg | hpos
    · have h := lintegral_betaModifiedWeibullPDF_of_neg ha hb hγ hβ hlam hneg
      simp_rw [betaModifiedWeibullPDF_eq_ofReal] at h
      exact integrable_of_lintegral_ofReal_eq
        (measurable_betaModifiedWeibullPDFReal a b γ β lam τ)
        (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ) h
    · have h := lintegral_betaModifiedWeibullPDF_eq_one ha hb hγ hβ hlam hpos
      simp_rw [betaModifiedWeibullPDF_eq_ofReal, ← ENNReal.ofReal_one] at h
      exact integrable_of_lintegral_ofReal_eq
        (measurable_betaModifiedWeibullPDFReal a b γ β lam τ)
        (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ) h
  · have hzero : betaModifiedWeibullPDFReal a b γ β lam τ = fun _ ↦ 0 := by
      funext x
      rw [betaModifiedWeibullPDFReal_def,
        ite_eq_right (fun hx ↦ hvalid ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1,
          hx.2.2.2.2.2.1⟩)]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < a, b, γ, β, lam, τ`, the real density integrates to `1`. -/
theorem integral_betaModifiedWeibullPDFReal_of_pos {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    ∫ x, betaModifiedWeibullPDFReal a b γ β lam τ x = 1 := by
  have h := lintegral_betaModifiedWeibullPDF_eq_one ha hb hγ hβ hlam hτ
  simp_rw [betaModifiedWeibullPDF_eq_ofReal, ← ENNReal.ofReal_one] at h
  exact integral_of_lintegral_ofReal_eq (measurable_betaModifiedWeibullPDFReal a b γ β lam τ)
    (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ) h zero_le_one

/-- For `0 < a, b, γ, β, lam` and `τ < 0`, the real density integrates to the defective total mass
`TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ))`. -/
theorem integral_betaModifiedWeibullPDFReal_of_neg {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : τ < 0) :
    ∫ x, betaModifiedWeibullPDFReal a b γ β lam τ x =
      TauCeti.regularizedIncompleteBeta a b (1 - Real.exp (lam / τ)) := by
  have h := lintegral_betaModifiedWeibullPDF_of_neg ha hb hγ hβ hlam hτ
  simp_rw [betaModifiedWeibullPDF_eq_ofReal] at h
  exact integral_of_lintegral_ofReal_eq (measurable_betaModifiedWeibullPDFReal a b γ β lam τ)
    (betaModifiedWeibullPDFReal_nonneg a b γ β lam τ) h
    (TauCeti.regularizedIncompleteBeta_nonneg a b _)

/-- Pushing `betaModifiedWeibullMeasure a b γ β lam τ` forward along `jeongWeibullCDF γ β lam τ`
recovers the Beta distribution `betaMeasure a b`. -/
theorem map_jeongWeibullCDF_betaModifiedWeibullMeasure {a b γ β lam τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hτ : 0 < τ) :
    (betaModifiedWeibullMeasure a b γ β lam τ).map (jeongWeibullCDF γ β lam τ) =
      betaMeasure a b := by
  let _ := isProbabilityMeasure_betaModifiedWeibullMeasure ha hb hγ hβ hlam hτ
  let _ := isProbabilityMeasureBeta ha hb
  have hG_cont : Continuous (jeongWeibullCDF γ β lam τ) :=
    continuous_jeongWeibullCDF hγ hβ hlam τ
  let _ : IsProbabilityMeasure
      ((betaModifiedWeibullMeasure a b γ β lam τ).map (jeongWeibullCDF γ β lam τ)) :=
    (Measure.isProbabilityMeasure_map_iff hG_cont.measurable.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun u ↦ ?_)
  rw [Measure.cdf_map _ _ hG_cont.measurable.aemeasurable u,
    TauCeti.Probability.cdf_betaMeasure_eq ha hb u]
  rcases le_or_gt u 0 with hu0 | hu0
  · have hsub : jeongWeibullCDF γ β lam τ ⁻¹' Set.Iic u ⊆ Set.Iic 0 := by
      intro x hx
      rw [Set.mem_Iic]
      by_contra! hx_pos
      exact ((Set.mem_Iic.mp (Set.mem_preimage.mp hx)).trans hu0).not_gt
        (jeongWeibullCDF_pos hβ hlam hτ.ne' hx_pos)
    have hzero : betaModifiedWeibullMeasure a b γ β lam τ
        (jeongWeibullCDF γ β lam τ ⁻¹' Set.Iic u) = 0 :=
      measure_mono_null hsub (betaModifiedWeibullMeasure_Iic_zero a b γ β lam τ)
    rw [measureReal_def, hzero, ENNReal.toReal_zero,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b hu0]
  · rcases le_or_gt 1 u with hu1 | hu1
    · have huniv : jeongWeibullCDF γ β lam τ ⁻¹' Set.Iic u = Set.univ := by
        ext x; simp [(jeongWeibullCDF_lt_one γ β lam τ x).le.trans hu1]
      rw [huniv, probReal_univ, TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb hu1]
    · obtain ⟨M, hM_pos, hMu⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((tendsto_jeongWeibullCDF_atTop_of_pos hγ hβ hlam hτ).eventually
          (eventually_gt_nhds hu1))).exists
      have hG0 : jeongWeibullCDF γ β lam τ 0 = 0 :=
        jeongWeibullCDF_of_nonpos γ β lam τ le_rfl
      have huIcc : u ∈ Set.Icc (jeongWeibullCDF γ β lam τ 0) (jeongWeibullCDF γ β lam τ M) :=
        ⟨hG0.symm ▸ hu0.le, hMu.le⟩
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hM_pos.le hG_cont.continuousOn huIcc
      have hpre : jeongWeibullCDF γ β lam τ ⁻¹' Set.Iic u = Set.Iic x₀ := by
        ext x
        simp only [mem_preimage, mem_Iic]
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · by_contra! hx_gt
          have hlt := strictMonoOn_jeongWeibullCDF_Ici hγ hβ hlam hτ.ne'
            hx₀_mem.1 (hx₀_mem.1.trans hx_gt.le) hx_gt
          rw [hx₀_eq] at hlt
          exact hlt.not_ge hx
        · exact (monotone_jeongWeibullCDF hγ hβ hlam hτ.ne' hx).trans_eq hx₀_eq
      rw [hpre, ← cdf_eq_real, cdf_betaModifiedWeibullMeasure_eq ha hb hγ hβ hlam hτ x₀,
        betaModifiedWeibullCDF_def, hx₀_eq]

end MeasureTheoryResults

/-! ### Analytic hazard-shape witnesses -/

section HazardShapeWitnesses

/-- Exponential specialization `(a, b, γ, β, lam, τ) = (1, 1, 1, 1, 1, 1)` realizes a constant
hazard rate on `(0, ∞)`. -/
theorem betaModifiedWeibullHazard_constant_witness :
    ∀ x > 0, betaModifiedWeibullHazard 1 1 1 1 1 1 x = 1 := by
  intro x hx
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta_one_right one_pos, div_one]
  have hG : jeongWeibullCDF 1 1 1 1 x = 1 - Real.exp (-x) := by
    rw [jeongWeibullCDF_tau_one, ite_eq_right (not_le.mpr hx), div_one, Real.rpow_one]
  have hG_mem : 1 - Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)),
      sub_le_self 1 (Real.exp_pos (-x)).le⟩
  have hI : TauCeti.regularizedIncompleteBeta 1 1 (jeongWeibullCDF 1 1 1 1 x) =
      1 - Real.exp (-x) := by
    rw [hG, TauCeti.regularizedIncompleteBeta_one_right one_pos hG_mem.1 hG_mem.2, Real.rpow_one]
  rw [betaModifiedWeibullHazard_of_pos one_pos one_pos one_pos one_pos one_pos one_ne_zero hx,
    hbeta, hI]
  simp [sub_self, Real.rpow_zero, Real.rpow_one]

private lemma betaModifiedWeibullHazard_strictMono_eval {x : ℝ} (hx : 0 < x) :
    betaModifiedWeibullHazard 1 1 2 1 1 1 x = 2 * x := by
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta_one_right one_pos, div_one]
  have hG : jeongWeibullCDF 2 1 1 1 x = 1 - Real.exp (-x ^ 2) := by
    rw [jeongWeibullCDF_tau_one, ite_eq_right (not_le.mpr hx), div_one, Real.rpow_two]
  have hG_mem : 1 - Real.exp (-x ^ 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hI : TauCeti.regularizedIncompleteBeta 1 1 (jeongWeibullCDF 2 1 1 1 x) =
      1 - Real.exp (-x ^ 2) := by
    rw [hG, TauCeti.regularizedIncompleteBeta_one_right one_pos hG_mem.1 hG_mem.2, Real.rpow_one]
  rw [betaModifiedWeibullHazard_of_pos one_pos one_pos two_pos one_pos one_pos one_ne_zero hx,
    hbeta, hI]
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
    sub_sub_cancel]
  rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_two, add_sub_cancel_right]
  field_simp [(Real.exp_pos (-x ^ 2)).ne']

/-- Weibull specialization `(a, b, γ, β, lam, τ) = (1, 1, 2, 1, 1, 1)` realizes a strictly
increasing hazard rate on `(0, ∞)`. -/
theorem betaModifiedWeibullHazard_strictMono_witness :
    StrictMonoOn (betaModifiedWeibullHazard 1 1 2 1 1 1) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [betaModifiedWeibullHazard_strictMono_eval hx, betaModifiedWeibullHazard_strictMono_eval hy]
  linarith

private lemma betaModifiedWeibullHazard_strictAnti_eval {x : ℝ} (hx : 0 < x) :
    betaModifiedWeibullHazard 1 1 (1 / 2) 1 1 1 x = (1 / 2) * x ^ (-1 / 2 : ℝ) := by
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta_one_right one_pos, div_one]
  have hG : jeongWeibullCDF (1 / 2) 1 1 1 x = 1 - Real.exp (-x ^ (1 / 2 : ℝ)) := by
    rw [jeongWeibullCDF_tau_one, ite_eq_right (not_le.mpr hx), div_one]
  have hG_mem : 1 - Real.exp (-x ^ (1 / 2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hx.le _))),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hI : TauCeti.regularizedIncompleteBeta 1 1 (jeongWeibullCDF (1 / 2) 1 1 1 x) =
      1 - Real.exp (-x ^ (1 / 2 : ℝ)) := by
    rw [hG, TauCeti.regularizedIncompleteBeta_one_right one_pos hG_mem.1 hG_mem.2, Real.rpow_one]
  rw [betaModifiedWeibullHazard_of_pos one_pos one_pos (by norm_num) one_pos one_pos one_ne_zero hx,
    hbeta, hI]
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
    sub_sub_cancel]
  rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num, add_sub_cancel_right]
  field_simp [(Real.exp_pos (-x ^ (1 / 2 : ℝ))).ne']

/-- Weibull specialization `(a, b, γ, β, lam, τ) = (1, 1, 1/2, 1, 1, 1)` realizes a strictly
decreasing hazard rate on `(0, ∞)`. -/
theorem betaModifiedWeibullHazard_strictAnti_witness :
    StrictAntiOn (betaModifiedWeibullHazard 1 1 (1 / 2) 1 1 1) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [betaModifiedWeibullHazard_strictAnti_eval hx, betaModifiedWeibullHazard_strictAnti_eval hy]
  have hx_lt : x ^ (1 / 2 : ℝ) < y ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow hx.le hxy (by norm_num)
  have hinv : (y ^ (1 / 2 : ℝ))⁻¹ < (x ^ (1 / 2 : ℝ))⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos hx _) hx_lt
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  linarith

private lemma betaModifiedWeibullHazard_bathtub_eval {x : ℝ} (hx : 0 < x) :
    let u := (1 - Real.exp (-x ^ 2)) ^ (1 / 4 : ℝ)
    0 < u ∧ u < 1 ∧ u ^ 4 = 1 - Real.exp (-x ^ 2) ∧
      betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 x =
        (x / 2) * (1 + u + u ^ 2 + u ^ 3) / u ^ 3 := by
  dsimp only
  set g := 1 - Real.exp (-x ^ 2)
  set u := g ^ (1 / 4 : ℝ)
  have hg_pos : 0 < g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos hx)))
  have hg_lt : g < 1 := sub_lt_self 1 (Real.exp_pos (-x ^ 2))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hg_pos _
  have hu_lt : u < 1 := Real.rpow_lt_one hg_pos.le hg_lt (by norm_num)
  have hu4 : u ^ 4 = g := by
    change (g ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = g
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]
    norm_num
  have hbeta : ProbabilityTheory.beta (1 / 4) 1 = 4 := by
    rw [ProbabilityTheory.beta_one_right (by norm_num)]; norm_num
  have hG : jeongWeibullCDF 2 1 1 1 x = g := by
    rw [jeongWeibullCDF_tau_one, ite_eq_right (not_le.mpr hx), div_one, Real.rpow_two]
  have hI : TauCeti.regularizedIncompleteBeta (1 / 4) 1 (jeongWeibullCDF 2 1 1 1 x) = u := by
    rw [hG, TauCeti.regularizedIncompleteBeta_one_right (by norm_num) hg_pos.le hg_lt.le]
  have hpow : g ^ (1 / 4 - 1 : ℝ) = 1 / u ^ 3 := by
    rw [show (1 / 4 - 1 : ℝ) = 1 / 4 + (-1 : ℝ) by norm_num, Real.rpow_add hg_pos,
      Real.rpow_neg_one]
    change u * g⁻¹ = 1 / u ^ 3
    rw [← hu4]
    field_simp [hu_pos.ne']
  have hexp : Real.exp (-x ^ 2) = (1 - u) * (1 + u + u ^ 2 + u ^ 3) := by
    have h1 : Real.exp (-x ^ 2) = 1 - u ^ 4 := by linarith [hu4]
    rw [h1]; ring
  refine ⟨hu_pos, hu_lt, hu4, ?_⟩
  rw [betaModifiedWeibullHazard_of_pos (by norm_num) one_pos two_pos one_pos one_pos one_ne_zero hx,
    hbeta, hI]
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
    show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_two, add_sub_cancel_right]
  change 2 * x / (4 * (1 - u)) * Real.exp (-x ^ 2) * g ^ (1 / 4 - 1 : ℝ) = _
  rw [hexp, hpow]
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu_lt.ne'
  field_simp [h1u, hu_pos.ne']
  norm_num

/-- Bathtub (U-shaped) hazard rate realization at `(a, b, γ, β, lam, τ) = (1/4, 1, 2, 1, 1, 1)`. -/
theorem betaModifiedWeibullHazard_bathtub_witness :
    ∃ x₁ x₂ x₃, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 x₂ <
        betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 x₁ ∧
      betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 x₂ <
        betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 x₃ := by
  have h2_lt : betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 1 < 4 := by
    obtain ⟨hu₂_pos, hu₂_lt, hu₂4, h2_eq⟩ := betaModifiedWeibullHazard_bathtub_eval (x := 1)
      one_pos
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hu₂4_gt : (1 / 2 : ℝ) < 1 - Real.exp (-(1 : ℝ) ^ 2) := by
      rw [one_pow, Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp1
      linarith
    have hu₂_cubed_gt : (1 / 2 : ℝ) < ((1 - Real.exp (-(1 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)) ^ 3 := by
      have h43 : ((1 - Real.exp (-(1 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)) ^ 4 <
          ((1 - Real.exp (-(1 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)) ^ 3 := by
        rw [show ((1 - Real.exp (-(1 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)) ^ 4 =
            (1 - Real.exp (-(1 : ℝ) ^ 2)) ^ (1 / 4 : ℝ) *
              ((1 - Real.exp (-(1 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)) ^ 3 by ring]
        exact mul_lt_of_lt_one_left (pow_pos hu₂_pos 3) hu₂_lt
      linarith [hu₂4, hu₂4_gt]
    set u₂ := (1 - Real.exp (-(1 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)
    rw [h2_eq]
    have hnum : 1 + u₂ + u₂ ^ 2 + u₂ ^ 3 < 4 := by
      have hsq : u₂ ^ 2 < 1 := by nlinarith
      have hcb : u₂ ^ 3 < 1 := by nlinarith
      linarith
    rw [div_lt_iff₀ (pow_pos hu₂_pos 3)]
    nlinarith
  refine ⟨1 / 10000, 1, 10, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · obtain ⟨hu₁_pos, _, hu₁4, h1_eq⟩ := betaModifiedWeibullHazard_bathtub_eval (x := 1 / 10000)
      (by norm_num)
    have hu₁_le : (1 - Real.exp (-(1 / 10000 : ℝ) ^ 2)) ^ (1 / 4 : ℝ) ≤ 1 / 100 := by
      set u₁ := (1 - Real.exp (-(1 / 10000 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)
      have hexp_le : 1 - Real.exp (-(1 / 10000 : ℝ) ^ 2) ≤ (1 / 100 : ℝ) ^ 4 := by
        linarith [Real.add_one_le_exp (-(1 / 10000 : ℝ) ^ 2)]
      by_contra! hgt
      have hpow : (1 / 100 : ℝ) ^ 4 < u₁ ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith [hu₁4]
    have h1_gt : 4 < betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 (1 / 10000) := by
      set u₁ := (1 - Real.exp (-(1 / 10000 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)
      rw [h1_eq, lt_div_iff₀ (pow_pos hu₁_pos 3)]
      have hcb : u₁ ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hu₁_pos.le hu₁_le 3
      have hnum : (1 : ℝ) < 1 + u₁ + u₁ ^ 2 + u₁ ^ 3 := by
        have : 0 < u₁ ^ 2 := pow_pos hu₁_pos 2
        have : 0 < u₁ ^ 3 := pow_pos hu₁_pos 3
        linarith
      nlinarith
    exact h2_lt.trans h1_gt
  · obtain ⟨hu₃_pos, hu₃_lt, _, h3_eq⟩ := betaModifiedWeibullHazard_bathtub_eval (x := 10)
      (by norm_num)
    have h3_gt : 4 < betaModifiedWeibullHazard (1 / 4) 1 2 1 1 1 10 := by
      set u₃ := (1 - Real.exp (-(10 : ℝ) ^ 2)) ^ (1 / 4 : ℝ)
      rw [h3_eq, lt_div_iff₀ (pow_pos hu₃_pos 3)]
      have hcb : u₃ ^ 3 < 1 := by nlinarith
      have hnum : (1 : ℝ) < 1 + u₃ + u₃ ^ 2 + u₃ ^ 3 := by
        have : 0 < u₃ ^ 2 := pow_pos hu₃_pos 2
        have : 0 < u₃ ^ 3 := pow_pos hu₃_pos 3
        linarith
      nlinarith
    exact h2_lt.trans h3_gt

private lemma betaModifiedWeibullHazard_unimodal_eval {x : ℝ} (hx : 0 < x) :
    let u := 1 - Real.exp (-x ^ (1 / 2 : ℝ))
    0 < u ∧ u < 1 ∧
      betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 x =
        (3 / 2) * x ^ (-1 / 2 : ℝ) * u ^ 2 / (1 + u + u ^ 2) := by
  dsimp only
  set u := 1 - Real.exp (-x ^ (1 / 2 : ℝ))
  have hu_pos : 0 < u :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos hx _)))
  have hu_lt : u < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hbeta : ProbabilityTheory.beta 3 1 = 1 / 3 := by
    rw [ProbabilityTheory.beta_one_right (by norm_num)]
  have hG : jeongWeibullCDF (1 / 2) 1 1 1 x = u := by
    rw [jeongWeibullCDF_tau_one, ite_eq_right (not_le.mpr hx), div_one]
  have hI : TauCeti.regularizedIncompleteBeta 3 1 (jeongWeibullCDF (1 / 2) 1 1 1 x) = u ^ 3 := by
    rw [hG, TauCeti.regularizedIncompleteBeta_one_right (by norm_num) hu_pos.le hu_lt.le]
    norm_cast
  have h1u : 1 - u = Real.exp (-x ^ (1 / 2 : ℝ)) := by ring
  have hden : 1 - u ^ 3 = (1 - u) * (1 + u + u ^ 2) := by ring
  have hpow : u ^ (3 - 1 : ℝ) = u ^ 2 := by
    rw [show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨hu_pos, hu_lt, ?_⟩
  rw [betaModifiedWeibullHazard_of_pos (by norm_num) one_pos (by norm_num) one_pos one_pos
    one_ne_zero hx, hbeta, hI]
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
    show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num, add_sub_cancel_right]
  change (1 / 2) * x ^ (-1 / 2 : ℝ) / (1 / 3 * (1 - u ^ 3)) *
      Real.exp (-x ^ (1 / 2 : ℝ)) * u ^ (3 - 1 : ℝ) = _
  rw [hpow, hden, ← h1u]
  have hpos1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu_lt.ne'
  have hquad : 1 + u + u ^ 2 ≠ 0 := by positivity
  field_simp [hpos1u, hquad]

/-- Unimodal (inverted-U) hazard rate realization at `(a, b, γ, β, lam, τ) = (3, 1, 1/2, 1, 1, 1)`.
-/
theorem betaModifiedWeibullHazard_unimodal_witness :
    ∃ x₁ x₂ x₃, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 x₁ <
        betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 x₂ ∧
      betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 x₃ <
        betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 x₂ := by
  have h2_gt : (1 / 8 : ℝ) < betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 1 := by
    obtain ⟨hu₂_pos, hu₂_lt, h2_eq⟩ := betaModifiedWeibullHazard_unimodal_eval (x := 1) one_pos
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hu₂_gt : (1 / 2 : ℝ) < 1 - Real.exp (-(1 : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [Real.one_rpow, Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp1
      linarith
    set u₂ := 1 - Real.exp (-(1 : ℝ) ^ (1 / 2 : ℝ))
    rw [h2_eq, Real.one_rpow, mul_one, lt_div_iff₀ (by positivity)]
    have hquad : 1 + u₂ + u₂ ^ 2 < 3 := by nlinarith
    have hsq : (1 / 4 : ℝ) < u₂ ^ 2 := by nlinarith
    nlinarith
  refine ⟨1 / 10000, 1, 10000, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · obtain ⟨hu₁_pos, _, h1_eq⟩ := betaModifiedWeibullHazard_unimodal_eval (x := 1 / 10000)
      (by norm_num)
    have hsqrt1 : (1 / 10000 : ℝ) ^ (1 / 2 : ℝ) = 1 / 100 := by
      rw [show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnsqrt1 : (1 / 10000 : ℝ) ^ (-1 / 2 : ℝ) = 100 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), hsqrt1]
      norm_num
    have hu₁_le : 1 - Real.exp (-(1 / 10000 : ℝ) ^ (1 / 2 : ℝ)) ≤ 1 / 100 := by
      rw [hsqrt1]
      linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
    have h1_lt : betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 (1 / 10000) < 1 / 8 := by
      set u₁ := 1 - Real.exp (-(1 / 10000 : ℝ) ^ (1 / 2 : ℝ))
      rw [h1_eq, hnsqrt1, div_lt_iff₀ (by positivity)]
      have hsq : u₁ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hu₁_pos.le hu₁_le 2
      have hquad : (1 : ℝ) < 1 + u₁ + u₁ ^ 2 := by nlinarith
      nlinarith
    exact h1_lt.trans h2_gt
  · obtain ⟨hu₃_pos, hu₃_lt, h3_eq⟩ := betaModifiedWeibullHazard_unimodal_eval (x := 10000)
      (by norm_num)
    have hsqrt3 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
      rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnsqrt3 : (10000 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 100 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), hsqrt3]
      norm_num
    have h3_lt : betaModifiedWeibullHazard 3 1 (1 / 2) 1 1 1 10000 < 1 / 8 := by
      set u₃ := 1 - Real.exp (-(10000 : ℝ) ^ (1 / 2 : ℝ))
      rw [h3_eq, hnsqrt3, div_lt_iff₀ (by positivity)]
      have hsq : u₃ ^ 2 < 1 := by nlinarith
      have hquad : (1 : ℝ) < 1 + u₃ + u₃ ^ 2 := by nlinarith
      nlinarith
    exact h3_lt.trans h2_gt

end HazardShapeWitnesses

end Papers.arxiv_2603_27323
