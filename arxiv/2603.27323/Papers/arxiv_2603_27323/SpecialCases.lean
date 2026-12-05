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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27323.BetaModifiedWeibull
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Special Cases and Parameter Limits of the Beta Modified Weibull Distribution

This module formalizes Section 5 and Table 1 (`\label{tab1}`) of Njamen Njomen and Djongreba
Ndikwa (2026), realizing the parameter specializations and limiting sub-models of the six-parameter
Beta modified Weibull family `betaModifiedWeibullCDF` and `betaModifiedWeibullMeasure` against
standard distributions in Mathlib and TauCeti:

1. **Beta Weibull (`τ = 1`)**: reduction to `TauCeti.regularizedIncompleteBeta` composed with
   `TauCeti.Probability.weibullMeasure`, independence of `lam`, and explicit density.
2. **Beta Exponential (`τ = 1, γ = 1`)**: reduction via `weibullMeasure_one_eq_expMeasure` to
   `expMeasure β⁻¹` and explicit density.
3. **Exponentiated Weibull (`τ = 1, b = 1`) and Exponentiated Exponential (`τ = 1, b = 1, γ = 1`)**:
   power-law CDFs and identification with the cumulative distribution functions of finite i.i.d.
   maxima via `TauCeti.Probability.cdf_max_iid`.
4. **Four-parameter Weibull (`a = 1, b = 1`), Classical Weibull (`a = 1, b = 1, τ = 1`), and
   Exponential (`a = 1, b = 1, γ = 1, τ = 1`)**: exact CDF, density, and measure identities with
   `jeongWeibullMeasure`, `TauCeti.Probability.weibullMeasure`, and `expMeasure`.
5. **Rayleigh family (`γ = 2, lam = 1, τ = 1`)**: bridge from `weibullPDFReal 2 β` and
   `weibullMeasure 2 β` to `TauCeti.Probability.chiPDFReal 2 (β / √2)` and
   `TauCeti.Probability.chiMeasure 2 (β / √2)`, yielding the Modified Rayleigh, Classical Rayleigh,
   Beta Modified Rayleigh, and Beta Rayleigh sub-distributions.
6. **Limit cases (`τ → 0` and `τ → +∞`)**: convergence as `τ → 0` to `betaThreeParamWeibullCDF`
   (and `threeParamWeibullCDF` when `a = 1, b = 1`), convergence as `τ → +∞` on `(0, ∞)` to the
   degenerate unit-step limit `1`, and comparison with the genuine five-parameter Beta modified
   Weibull CDF `silvaBetaModWeibullCDF` of Silva, Ortega, and Cordeiro (2010).

## Main declarations

* `betaModifiedWeibullCDF_tau_one`, `betaModifiedWeibullCDF_tau_one_indep_lam`,
  `betaModifiedWeibullMeasure_tau_one_indep_lam`, `betaModifiedWeibullPDFReal_tau_one`: Beta Weibull
  specialization (`τ = 1`) and `lam`-invariance.
* `betaModifiedWeibullCDF_betaExponential`, `betaModifiedWeibullPDFReal_betaExponential`: Beta
  Exponential specialization (`τ = 1, γ = 1`).
* `betaModifiedWeibullCDF_exponentiatedWeibull`,
  `cdf_max_iid_weibullMeasure_eq_betaModifiedWeibullCDF`,
  `betaModifiedWeibullCDF_exponentiatedExponential`,
  `cdf_max_iid_expMeasure_eq_betaModifiedWeibullCDF`: Exponentiated Weibull and Exponentiated
  Exponential CDFs and i.i.d. maximum laws.
* `betaModifiedWeibullCDF_fourParamWeibull`, `betaModifiedWeibullMeasure_fourParamWeibull`,
  `betaModifiedWeibullMeasure_weibull`, `betaModifiedWeibullMeasure_exponential`: four-parameter
  Weibull, classical Weibull, and exponential reductions (`a = 1, b = 1`).
* `weibullPDFReal_two_eq_chiPDFReal`, `weibullMeasure_two_eq_chiMeasure`,
  `betaModifiedWeibullMeasure_modifiedRayleigh`, `betaModifiedWeibullMeasure_rayleigh`,
  `betaModifiedWeibullCDF_betaModifiedRayleigh`, `betaModifiedWeibullCDF_betaRayleigh`: Rayleigh
  family bridged to `TauCeti.Probability.chiMeasure`.
* `betaThreeParamWeibullCDF`, `tendsto_betaModifiedWeibullCDF_nhds_zero`,
  `betaModifiedWeibullCDF_one_one_tendsto_threeParamWeibullCDF`: three-parameter generalized
  Weibull limit (`τ → 0`).
* `tendsto_betaModifiedWeibullCDF_atTop_tau`, `betaModifiedWeibullCDF_atTop_tau_of_nonpos`,
  `silvaBetaModWeibullCDF`, `isCdf_silvaBetaModWeibullCDF`, `silvaBetaModWeibullCDF_lt_one`:
  degenerate `τ → +∞` point-mass limit versus Silva et al.'s (2010) five-parameter distribution.

## Source correspondence

Cited from `Article_2_FD.tex`, Section 5 and Table 1
(`\label{tab1}`):
* Beta Weibull (`τ = 1`): `betaModifiedWeibullCDF_tau_one`, `betaModifiedWeibullPDFReal_tau_one`.
* Beta Exponential (`τ = 1, γ = 1`): `betaModifiedWeibullCDF_betaExponential`,
  `betaModifiedWeibullPDFReal_betaExponential`.
* Exponentiated Weibull (`τ = 1, b = 1`): `betaModifiedWeibullCDF_exponentiatedWeibull`,
  `cdf_max_iid_weibullMeasure_eq_betaModifiedWeibullCDF`.
* Exponentiated Exponential (`τ = 1, b = 1, γ = 1`):
  `betaModifiedWeibullCDF_exponentiatedExponential`,
  `cdf_max_iid_expMeasure_eq_betaModifiedWeibullCDF`.
* Four-parameter Weibull (`a = 1, b = 1`): `betaModifiedWeibullCDF_fourParamWeibull`,
  `betaModifiedWeibullMeasure_fourParamWeibull`.
* Three-parameter Weibull (`a = 1, b = 1, τ → 0`): `betaThreeParamWeibullCDF`,
  `tendsto_betaModifiedWeibullCDF_nhds_zero`,
  `betaModifiedWeibullCDF_one_one_tendsto_threeParamWeibullCDF`.
* Classical Weibull (`a = 1, b = 1, τ = 1`) and Exponential (`a = 1, b = 1, γ = 1, τ = 1`):
  `betaModifiedWeibullMeasure_weibull`, `betaModifiedWeibullMeasure_exponential`.
* Modified Rayleigh, Classical Rayleigh, Beta Modified Rayleigh, and Beta Rayleigh:
  `weibullPDFReal_two_eq_chiPDFReal`, `betaModifiedWeibullMeasure_modifiedRayleigh`,
  `betaModifiedWeibullMeasure_rayleigh`, `betaModifiedWeibullCDF_betaModifiedRayleigh`,
  `betaModifiedWeibullCDF_betaRayleigh`.
* Five-parameter Beta modified Weibull row (`τ → ∞`): `tendsto_betaModifiedWeibullCDF_atTop_tau`,
  `betaModifiedWeibullCDF_atTop_tau_of_nonpos`, `silvaBetaModWeibullCDF`,
  `isCdf_silvaBetaModWeibullCDF`, `silvaBetaModWeibullCDF_lt_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_27323

/-! ### Beta Weibull (`τ = 1`) and `lam`-invariance -/

section BetaWeibull

/-- At `τ = 1`, `betaModifiedWeibullCDF` reduces to `TauCeti.regularizedIncompleteBeta` composed
with the two-parameter Weibull CDF, independently of `lam` (and in particular for
`0 < a, b, γ, β, lam`). -/
theorem betaModifiedWeibullCDF_tau_one (a b : ℝ) {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (lam x : ℝ) :
    betaModifiedWeibullCDF a b γ β lam 1 x =
      TauCeti.regularizedIncompleteBeta a b (cdf (TauCeti.Probability.weibullMeasure γ β) x) := by
  rw [betaModifiedWeibullCDF_def, jeongWeibullCDF_tau_one,
    TauCeti.Probability.cdf_weibullMeasure_eq hγ hβ]

/-- Explicit closed form of `betaModifiedWeibullCDF` at `τ = 1`. -/
theorem betaModifiedWeibullCDF_tau_one_eq (a b γ β lam x : ℝ) :
    betaModifiedWeibullCDF a b γ β lam 1 x =
      TauCeti.regularizedIncompleteBeta a b
        (if x ≤ 0 then 0 else 1 - Real.exp (-(x / β) ^ γ)) := by
  rw [betaModifiedWeibullCDF_def, jeongWeibullCDF_tau_one]

/-- At `τ = 1`, `betaModifiedWeibullCDF` is completely independent of `lam`. -/
theorem betaModifiedWeibullCDF_tau_one_indep_lam (a b γ β lam₁ lam₂ x : ℝ) :
    betaModifiedWeibullCDF a b γ β lam₁ 1 x = betaModifiedWeibullCDF a b γ β lam₂ 1 x := by
  rw [betaModifiedWeibullCDF_def, betaModifiedWeibullCDF_def, jeongWeibullCDF_tau_one,
    jeongWeibullCDF_tau_one]

/-- Explicit Beta Weibull density formula at `τ = 1` on `(0, ∞)` for `0 < a, b, γ, β, lam`. -/
theorem betaModifiedWeibullPDFReal_tau_one {a b γ β lam x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a b γ β lam 1 x =
      (γ / (β * ProbabilityTheory.beta a b)) * (x / β) ^ (γ - 1) *
        Real.exp (-b * (x / β) ^ γ) * (1 - Real.exp (-(x / β) ^ γ)) ^ (a - 1) := by
  rw [betaModifiedWeibullPDFReal_of_pos ha hb hγ hβ hlam one_ne_zero hx]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, div_one,
    add_sub_cancel_right]
  ring_nf

/-- Beta-generator chain-rule factorization of `betaModifiedWeibullPDFReal` at `τ = 1` in terms of
`TauCeti.Probability.weibullMeasure` and `TauCeti.Probability.weibullPDFReal`. -/
theorem betaModifiedWeibullPDFReal_tau_one_eq_beta_chain {a b γ β lam x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a b γ β lam 1 x =
      (1 / ProbabilityTheory.beta a b) *
        (cdf (TauCeti.Probability.weibullMeasure γ β) x) ^ (a - 1) *
        (1 - cdf (TauCeti.Probability.weibullMeasure γ β) x) ^ (b - 1) *
        TauCeti.Probability.weibullPDFReal γ β x := by
  rw [betaModifiedWeibullPDFReal_eq_beta_chain ha hb hγ hβ hlam one_ne_zero hx,
    jeongWeibullCDF_tau_one, TauCeti.Probability.cdf_weibullMeasure_eq hγ hβ,
    jeongWeibullPDFReal_tau_one hγ hβ hlam x, jeongWeibullSurvival_def,
    jeongWeibullCumHazard_of_pos γ β lam 1 hx]
  simp [sub_self, Real.rpow_zero, Real.rpow_one, ite_eq_right (not_le.mpr hx)]

/-- At `τ = 1`, `betaModifiedWeibullPDFReal` is independent of `lam > 0` everywhere on `ℝ`. -/
theorem betaModifiedWeibullPDFReal_tau_one_indep_lam (a b γ β : ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (x : ℝ) :
    betaModifiedWeibullPDFReal a b γ β lam₁ 1 x = betaModifiedWeibullPDFReal a b γ β lam₂ 1 x := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < x
  · rcases hvalid with ⟨ha, hb, hγ, hβ, hx⟩
    rw [betaModifiedWeibullPDFReal_tau_one ha hb hγ hβ hlam₁ hx,
      betaModifiedWeibullPDFReal_tau_one ha hb hγ hβ hlam₂ hx]
  · have h1 : ¬ (0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam₁ ∧ (1 : ℝ) ≠ 0 ∧ 0 < x) :=
      fun ⟨ha, hb, hγ, hβ, _, _, hx⟩ ↦ hvalid ⟨ha, hb, hγ, hβ, hx⟩
    have h2 : ¬ (0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < β ∧ 0 < lam₂ ∧ (1 : ℝ) ≠ 0 ∧ 0 < x) :=
      fun ⟨ha, hb, hγ, hβ, _, _, hx⟩ ↦ hvalid ⟨ha, hb, hγ, hβ, hx⟩
    rw [betaModifiedWeibullPDFReal_def, ite_eq_right h1,
      betaModifiedWeibullPDFReal_def, ite_eq_right h2]

/-- At `τ = 1`, `betaModifiedWeibullMeasure` is independent of `lam > 0`. -/
theorem betaModifiedWeibullMeasure_tau_one_indep_lam (a b γ β : ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    betaModifiedWeibullMeasure a b γ β lam₁ 1 = betaModifiedWeibullMeasure a b γ β lam₂ 1 := by
  rw [betaModifiedWeibullMeasure_def, betaModifiedWeibullMeasure_def]
  congr 1
  ext x
  rw [betaModifiedWeibullPDF_def, betaModifiedWeibullPDF_def,
    betaModifiedWeibullPDFReal_tau_one_indep_lam a b γ β hlam₁ hlam₂ x]

/-- Pushing `betaModifiedWeibullMeasure a b γ β lam 1` forward along the two-parameter Weibull CDF
recovers `betaMeasure a b`. -/
theorem map_cdf_weibull_betaModifiedWeibullMeasure_tau_one {a b γ β lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) :
    (betaModifiedWeibullMeasure a b γ β lam 1).map
        (cdf (TauCeti.Probability.weibullMeasure γ β)) =
      betaMeasure a b := by
  have hcdf : (cdf (TauCeti.Probability.weibullMeasure γ β) : ℝ → ℝ) =
      jeongWeibullCDF γ β lam 1 := by
    ext x
    rw [TauCeti.Probability.cdf_weibullMeasure_eq hγ hβ, jeongWeibullCDF_tau_one]
  rw [hcdf]
  exact map_jeongWeibullCDF_betaModifiedWeibullMeasure ha hb hγ hβ hlam one_pos

end BetaWeibull

/-! ### Beta Exponential (`τ = 1, γ = 1`) -/

section BetaExponential

/-- At `τ = 1` and `γ = 1`, `betaModifiedWeibullCDF` reduces to the Beta Exponential CDF expressed
via `expMeasure β⁻¹`. -/
theorem betaModifiedWeibullCDF_betaExponential (a b : ℝ) {β : ℝ} (hβ : 0 < β) (lam x : ℝ) :
    betaModifiedWeibullCDF a b 1 β lam 1 x =
      TauCeti.regularizedIncompleteBeta a b (cdf (expMeasure β⁻¹) x) := by
  rw [betaModifiedWeibullCDF_tau_one a b one_pos hβ lam x,
    TauCeti.Probability.weibullMeasure_one_eq_expMeasure]

/-- Explicit closed form of `betaModifiedWeibullCDF` at `τ = 1, γ = 1`. -/
theorem betaModifiedWeibullCDF_betaExponential_eq (a b β lam x : ℝ) :
    betaModifiedWeibullCDF a b 1 β lam 1 x =
      TauCeti.regularizedIncompleteBeta a b
        (if x ≤ 0 then 0 else 1 - Real.exp (-(x / β))) := by
  simpa only [Real.rpow_one] using betaModifiedWeibullCDF_tau_one_eq a b 1 β lam x

/-- Explicit Beta Exponential density formula at `τ = 1, γ = 1` on `(0, ∞)`. -/
theorem betaModifiedWeibullPDFReal_betaExponential {a b β lam x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a b 1 β lam 1 x =
      (1 / (β * ProbabilityTheory.beta a b)) * Real.exp (-b * (x / β)) *
        (1 - Real.exp (-(x / β))) ^ (a - 1) := by
  rw [betaModifiedWeibullPDFReal_tau_one ha hb one_pos hβ hlam hx]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one]

/-- Pushing `betaModifiedWeibullMeasure a b 1 β lam 1` forward along `cdf (expMeasure β⁻¹)`
recovers `betaMeasure a b`. -/
theorem map_cdf_exp_betaModifiedWeibullMeasure_betaExponential {a b β lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) :
    (betaModifiedWeibullMeasure a b 1 β lam 1).map (cdf (expMeasure β⁻¹)) = betaMeasure a b := by
  simpa only [TauCeti.Probability.weibullMeasure_one_eq_expMeasure] using
    map_cdf_weibull_betaModifiedWeibullMeasure_tau_one ha hb one_pos hβ hlam

end BetaExponential

/-! ### Exponentiated Weibull and Exponentiated Exponential (`τ = 1, b = 1`) -/

section ExponentiatedSubmodels

/-- At `τ = 1` and `b = 1`, `betaModifiedWeibullCDF` equals the `a`-th power of the two-parameter
Weibull CDF (the Exponentiated Weibull distribution). -/
theorem betaModifiedWeibullCDF_exponentiatedWeibull {a γ β : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hβ : 0 < β) (lam x : ℝ) :
    betaModifiedWeibullCDF a 1 γ β lam 1 x =
      (cdf (TauCeti.Probability.weibullMeasure γ β) x) ^ a := by
  rw [betaModifiedWeibullCDF_tau_one a 1 hγ hβ lam x,
    TauCeti.regularizedIncompleteBeta_one_right ha (cdf_nonneg _ x) (cdf_le_one _ x)]

/-- Explicit closed form of `betaModifiedWeibullCDF` at `τ = 1, b = 1` for `0 < a, γ, β`. -/
theorem betaModifiedWeibullCDF_exponentiatedWeibull_eq {a γ β : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hβ : 0 < β) (lam x : ℝ) :
    betaModifiedWeibullCDF a 1 γ β lam 1 x =
      if x ≤ 0 then 0 else (1 - Real.exp (-(x / β) ^ γ)) ^ a := by
  rw [betaModifiedWeibullCDF_exponentiatedWeibull ha hγ hβ lam x,
    TauCeti.Probability.cdf_weibullMeasure_eq hγ hβ]
  split_ifs
  · exact Real.zero_rpow ha.ne'
  · rfl

/-- Explicit Exponentiated Weibull density formula at `τ = 1, b = 1` on `(0, ∞)`. -/
theorem betaModifiedWeibullPDFReal_exponentiatedWeibull {a γ β lam x : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a 1 γ β lam 1 x =
      (a * γ / β) * (x / β) ^ (γ - 1) * Real.exp (-(x / β) ^ γ) *
        (1 - Real.exp (-(x / β) ^ γ)) ^ (a - 1) := by
  rw [betaModifiedWeibullPDFReal_tau_one ha one_pos hγ hβ hlam hx,
    ProbabilityTheory.beta_one_right ha]
  field_simp [hβ.ne', ha.ne']

/-- The cumulative distribution function of the maximum of finitely many independent identically
distributed Weibull variables equals the Exponentiated Weibull specialization of
`betaModifiedWeibullCDF` with first Beta shape parameter `Fintype.card ι`. -/
theorem cdf_max_iid_weibullMeasure_eq_betaModifiedWeibullCDF
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (lam : ℝ)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.weibullMeasure γ β) P)
    (x : ℝ) :
    cdf (P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) x =
      betaModifiedWeibullCDF (Fintype.card ι) 1 γ β lam 1 x := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure γ β) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hγ hβ
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [TauCeti.Probability.cdf_max_iid hindep hlaw x, ← Real.rpow_natCast,
    betaModifiedWeibullCDF_exponentiatedWeibull hcard hγ hβ lam x]

/-- At `τ = 1, b = 1, γ = 1`, `betaModifiedWeibullCDF` equals the `a`-th power of the exponential
CDF `cdf (expMeasure β⁻¹) x` (the Exponentiated Exponential distribution). -/
theorem betaModifiedWeibullCDF_exponentiatedExponential {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (lam x : ℝ) :
    betaModifiedWeibullCDF a 1 1 β lam 1 x = (cdf (expMeasure β⁻¹) x) ^ a := by
  rw [betaModifiedWeibullCDF_exponentiatedWeibull ha one_pos hβ lam x,
    TauCeti.Probability.weibullMeasure_one_eq_expMeasure]

/-- Explicit closed form of `betaModifiedWeibullCDF` at `τ = 1, b = 1, γ = 1` for `0 < a, β`. -/
theorem betaModifiedWeibullCDF_exponentiatedExponential_eq {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (lam x : ℝ) :
    betaModifiedWeibullCDF a 1 1 β lam 1 x =
      if x ≤ 0 then 0 else (1 - Real.exp (-(x / β))) ^ a := by
  simpa only [Real.rpow_one] using
    betaModifiedWeibullCDF_exponentiatedWeibull_eq ha one_pos hβ lam x

/-- Explicit Exponentiated Exponential density formula at `τ = 1, b = 1, γ = 1` on `(0, ∞)`. -/
theorem betaModifiedWeibullPDFReal_exponentiatedExponential {a β lam x : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a 1 1 β lam 1 x =
      (a / β) * Real.exp (-(x / β)) * (1 - Real.exp (-(x / β))) ^ (a - 1) := by
  rw [betaModifiedWeibullPDFReal_exponentiatedWeibull ha one_pos hβ hlam hx]
  simp only [mul_one, sub_self, Real.rpow_zero, Real.rpow_one]

/-- The cumulative distribution function of the maximum of finitely many independent identically
distributed exponential variables of rate `β⁻¹` equals the Exponentiated Exponential specialization
of `betaModifiedWeibullCDF` with first Beta shape parameter `Fintype.card ι`. -/
theorem cdf_max_iid_expMeasure_eq_betaModifiedWeibullCDF
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {β : ℝ} (hβ : 0 < β) (lam : ℝ)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure β⁻¹) P) (x : ℝ) :
    cdf (P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) x =
      betaModifiedWeibullCDF (Fintype.card ι) 1 1 β lam 1 x := by
  simp_rw [← TauCeti.Probability.weibullMeasure_one_eq_expMeasure] at hlaw
  exact cdf_max_iid_weibullMeasure_eq_betaModifiedWeibullCDF one_pos hβ lam hindep hlaw x

end ExponentiatedSubmodels

/-! ### Four-parameter Weibull, Classical Weibull, and Exponential (`a = 1, b = 1`) -/

section FourParamAndClassical

/-- At `a = 1, b = 1`, `betaModifiedWeibullCDF` recovers the four-parameter Jeong modified Weibull
CDF `jeongWeibullCDF` for `0 < β, lam`. -/
theorem betaModifiedWeibullCDF_fourParamWeibull (γ : ℝ) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (τ x : ℝ) :
    betaModifiedWeibullCDF 1 1 γ β lam τ x = jeongWeibullCDF γ β lam τ x := by
  by_cases hτ : τ = 0
  · subst hτ
    rw [betaModifiedWeibullCDF_def, jeongWeibullCDF_def, jeongWeibullSurvival_def,
      jeongWeibullCumHazard_tau_zero, neg_zero, Real.exp_zero, sub_self,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero 1 le_rfl]
  · have hmem := Set.Ico_subset_Icc_self (jeongWeibullCDF_mem_Ico hβ hlam hτ x (γ := γ))
    rw [betaModifiedWeibullCDF_def,
      TauCeti.regularizedIncompleteBeta_one_right one_pos hmem.1 hmem.2, Real.rpow_one]

/-- At `a = 1, b = 1`, `betaModifiedWeibullPDFReal` coincides identically with
`jeongWeibullPDFReal`. -/
theorem betaModifiedWeibullPDFReal_fourParamWeibull (γ β lam τ x : ℝ) :
    betaModifiedWeibullPDFReal 1 1 γ β lam τ x = jeongWeibullPDFReal γ β lam τ x := by
  by_cases hvalid : 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x
  · rcases hvalid with ⟨hγ, hβ, hlam, hτ, hx⟩
    rw [betaModifiedWeibullPDFReal_eq_beta_chain one_pos one_pos hγ hβ hlam hτ hx]
    simp only [ProbabilityTheory.beta_one_right one_pos, div_one, sub_self,
      Real.rpow_zero, one_mul]
  · have h1 : ¬ (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧ τ ≠ 0 ∧ 0 < x) :=
      fun ⟨_, _, hγ, hβ, hlam, hτ, hx⟩ ↦ hvalid ⟨hγ, hβ, hlam, hτ, hx⟩
    rw [betaModifiedWeibullPDFReal_def, ite_eq_right h1,
      jeongWeibullPDFReal_def, ite_eq_right hvalid]

/-- At `a = 1, b = 1`, `betaModifiedWeibullMeasure` coincides with `jeongWeibullMeasure`. -/
theorem betaModifiedWeibullMeasure_fourParamWeibull (γ β lam τ : ℝ) :
    betaModifiedWeibullMeasure 1 1 γ β lam τ = jeongWeibullMeasure γ β lam τ := by
  rw [betaModifiedWeibullMeasure_def, jeongWeibullMeasure_def]
  congr 1
  ext x
  rw [betaModifiedWeibullPDF_def, jeongWeibullPDF_def,
    betaModifiedWeibullPDFReal_fourParamWeibull]

/-- At `a = 1, b = 1, τ = 1`, `betaModifiedWeibullCDF` equals the two-parameter Weibull CDF. -/
theorem betaModifiedWeibullCDF_weibull {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (lam x : ℝ) :
    betaModifiedWeibullCDF 1 1 γ β lam 1 x =
      cdf (TauCeti.Probability.weibullMeasure γ β) x := by
  rw [betaModifiedWeibullCDF_tau_one 1 1 hγ hβ lam x,
    TauCeti.regularizedIncompleteBeta_one_right one_pos (cdf_nonneg _ x) (cdf_le_one _ x),
    Real.rpow_one]

/-- At `a = 1, b = 1, τ = 1`, `betaModifiedWeibullPDFReal` coincides with `weibullPDFReal`. -/
theorem betaModifiedWeibullPDFReal_weibull {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    betaModifiedWeibullPDFReal 1 1 γ β lam 1 x = TauCeti.Probability.weibullPDFReal γ β x := by
  rw [betaModifiedWeibullPDFReal_fourParamWeibull, jeongWeibullPDFReal_tau_one hγ hβ hlam x]

/-- At `a = 1, b = 1, τ = 1`, `betaModifiedWeibullMeasure` coincides with
`TauCeti.Probability.weibullMeasure γ β`. -/
theorem betaModifiedWeibullMeasure_weibull {γ β lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) :
    betaModifiedWeibullMeasure 1 1 γ β lam 1 = TauCeti.Probability.weibullMeasure γ β := by
  rw [betaModifiedWeibullMeasure_fourParamWeibull, jeongWeibullMeasure_tau_one hγ hβ hlam]

/-- At `a = 1, b = 1, γ = 1, τ = 1`, `betaModifiedWeibullCDF` equals the exponential CDF
`cdf (expMeasure β⁻¹) x`. -/
theorem betaModifiedWeibullCDF_exponential {β : ℝ} (hβ : 0 < β) (lam x : ℝ) :
    betaModifiedWeibullCDF 1 1 1 β lam 1 x = cdf (expMeasure β⁻¹) x := by
  rw [betaModifiedWeibullCDF_weibull one_pos hβ lam x,
    TauCeti.Probability.weibullMeasure_one_eq_expMeasure]

/-- At `a = 1, b = 1, γ = 1, τ = 1`, `betaModifiedWeibullPDFReal` coincides almost everywhere (and
away from `0`) with `exponentialPDFReal β⁻¹`. -/
theorem betaModifiedWeibullPDFReal_exponential {β lam x : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    betaModifiedWeibullPDFReal 1 1 1 β lam 1 x = exponentialPDFReal β⁻¹ x := by
  rw [betaModifiedWeibullPDFReal_weibull one_pos hβ hlam x,
    TauCeti.Probability.weibullPDFReal_of_pos one_pos hβ hx]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one, one_div]
  have hpdf : ENNReal.ofReal (exponentialPDFReal β⁻¹ x) =
      ENNReal.ofReal (β⁻¹ * Real.exp (-(β⁻¹ * x))) := by
    rw [← exponentialPDF, exponentialPDF_of_nonneg hx.le]
  have hnn : 0 ≤ exponentialPDFReal β⁻¹ x := exponentialPDFReal_nonneg (inv_pos.mpr hβ) x
  have heq := congrArg ENNReal.toReal hpdf
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal (by positivity)] at heq
  rw [heq, div_eq_mul_inv, mul_comm x β⁻¹]

/-- At `a = 1, b = 1, γ = 1, τ = 1`, `betaModifiedWeibullMeasure` coincides with `expMeasure β⁻¹`.
-/
theorem betaModifiedWeibullMeasure_exponential {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    betaModifiedWeibullMeasure 1 1 1 β lam 1 = expMeasure β⁻¹ := by
  rw [betaModifiedWeibullMeasure_weibull one_pos hβ hlam,
    TauCeti.Probability.weibullMeasure_one_eq_expMeasure]

end FourParamAndClassical

/-! ### Rayleigh family (`γ = 2, lam = 1, τ = 1`) bridged to `TauCeti.Probability.chiMeasure` -/

section RayleighFamily

/-- A shape-two Weibull density with scale `β > 0` coincides everywhere on `ℝ` with the degree-two
chi density with scale `β / √2`. -/
theorem weibullPDFReal_two_eq_chiPDFReal {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    TauCeti.Probability.weibullPDFReal 2 β x =
      TauCeti.Probability.chiPDFReal 2 (β / Real.sqrt 2) x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.weibullPDFReal_of_nonpos hx,
      TauCeti.Probability.chiPDFReal_of_nonpos hx]
  · have hs : 0 < β / Real.sqrt 2 := div_pos hβ (Real.sqrt_pos.mpr two_pos)
    rw [TauCeti.Probability.weibullPDFReal_of_pos two_pos hβ hx,
      TauCeti.Probability.chiPDFReal_of_pos two_pos hs hx]
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hexp : -(x / β) ^ (2 : ℝ) = -(x / (β / Real.sqrt 2)) ^ 2 / 2 := by
      rw [Real.rpow_two, div_pow, div_pow, div_pow, hsq2]
      field_simp
    rw [h2, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_mul, h21, Real.rpow_one,
      Real.rpow_one, hexp]
    have hpre : (2 / β) * (x / β) = (x / (β / Real.sqrt 2)) / (β / Real.sqrt 2) := by
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hβ.ne', hsqrt_ne]
      rw [hsq2]
    rw [hpre]
    ring

/-- A shape-two Weibull measure with scale `β > 0` equals the degree-two chi measure with scale
`β / √2`. -/
theorem weibullMeasure_two_eq_chiMeasure {β : ℝ} (hβ : 0 < β) :
    TauCeti.Probability.weibullMeasure 2 β =
      TauCeti.Probability.chiMeasure 2 (β / Real.sqrt 2) := by
  rw [TauCeti.Probability.weibullMeasure_def, TauCeti.Probability.chiMeasure_eq_withDensity two_pos]
  congr 1
  ext x
  rw [TauCeti.Probability.weibullPDF_eq_ofReal, TauCeti.Probability.chiPDF_eq_ofReal,
    weibullPDFReal_two_eq_chiPDFReal hβ x]

/-- At `b = 1, γ = 2, lam = 1, τ = 1`, `betaModifiedWeibullCDF` equals the `a`-th power of the
Modified Rayleigh (degree-two chi) CDF (the Beta Modified Rayleigh distribution). -/
theorem betaModifiedWeibullCDF_betaModifiedRayleigh {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x : ℝ) :
    betaModifiedWeibullCDF a 1 2 β 1 1 x =
      (cdf (TauCeti.Probability.chiMeasure 2 (β / Real.sqrt 2)) x) ^ a := by
  rw [betaModifiedWeibullCDF_exponentiatedWeibull ha two_pos hβ 1 x,
    weibullMeasure_two_eq_chiMeasure hβ]

/-- Explicit closed form of the Beta Modified Rayleigh CDF (`b = 1, γ = 2, lam = 1, τ = 1`). -/
theorem betaModifiedWeibullCDF_betaModifiedRayleigh_eq {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (x : ℝ) :
    betaModifiedWeibullCDF a 1 2 β 1 1 x =
      if x ≤ 0 then 0 else (1 - Real.exp (-(x / β) ^ 2)) ^ a := by
  simpa only [Real.rpow_two] using
    betaModifiedWeibullCDF_exponentiatedWeibull_eq ha two_pos hβ 1 x

/-- Explicit Beta Modified Rayleigh density formula (`b = 1, γ = 2, lam = 1, τ = 1`) on `(0, ∞)`.
-/
theorem betaModifiedWeibullPDFReal_betaModifiedRayleigh {a β x : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a 1 2 β 1 1 x =
      (2 * a * x / β ^ 2) * Real.exp (-(x / β) ^ 2) *
        (1 - Real.exp (-(x / β) ^ 2)) ^ (a - 1) := by
  rw [betaModifiedWeibullPDFReal_exponentiatedWeibull ha two_pos hβ one_pos hx,
    show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  ring

/-- At `b = 1, γ = 2, β = 1, lam = 1, τ = 1`, `betaModifiedWeibullCDF` equals the `a`-th power of
the Classical Rayleigh (degree-two chi) CDF (the Beta Rayleigh distribution). -/
theorem betaModifiedWeibullCDF_betaRayleigh {a : ℝ} (ha : 0 < a) (x : ℝ) :
    betaModifiedWeibullCDF a 1 2 1 1 1 x =
      (cdf (TauCeti.Probability.chiMeasure 2 (Real.sqrt 2)⁻¹) x) ^ a := by
  simpa only [one_div] using betaModifiedWeibullCDF_betaModifiedRayleigh ha one_pos x

/-- Explicit closed form of the Beta Rayleigh CDF (`b = 1, γ = 2, β = 1, lam = 1, τ = 1`). -/
theorem betaModifiedWeibullCDF_betaRayleigh_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    betaModifiedWeibullCDF a 1 2 1 1 1 x =
      if x ≤ 0 then 0 else (1 - Real.exp (-x ^ 2)) ^ a := by
  simpa only [div_one] using betaModifiedWeibullCDF_betaModifiedRayleigh_eq ha one_pos x

/-- Explicit Beta Rayleigh density formula (`b = 1, γ = 2, β = 1, lam = 1, τ = 1`) on `(0, ∞)`. -/
theorem betaModifiedWeibullPDFReal_betaRayleigh {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    betaModifiedWeibullPDFReal a 1 2 1 1 1 x =
      (2 * a * x) * Real.exp (-x ^ 2) * (1 - Real.exp (-x ^ 2)) ^ (a - 1) := by
  simpa only [one_pow, div_one] using betaModifiedWeibullPDFReal_betaModifiedRayleigh ha one_pos hx

/-- At `a = 1, b = 1, γ = 2, lam = 1, τ = 1`, `betaModifiedWeibullPDFReal` coincides everywhere with
the Modified Rayleigh chi density `chiPDFReal 2 (β / √2)`. -/
theorem betaModifiedWeibullPDFReal_modifiedRayleigh {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    betaModifiedWeibullPDFReal 1 1 2 β 1 1 x =
      TauCeti.Probability.chiPDFReal 2 (β / Real.sqrt 2) x := by
  rw [betaModifiedWeibullPDFReal_weibull two_pos hβ one_pos x,
    weibullPDFReal_two_eq_chiPDFReal hβ x]

/-- At `a = 1, b = 1, γ = 2, lam = 1, τ = 1`, `betaModifiedWeibullMeasure` coincides with the
Modified Rayleigh chi law `TauCeti.Probability.chiMeasure 2 (β / √2)`. -/
theorem betaModifiedWeibullMeasure_modifiedRayleigh {β : ℝ} (hβ : 0 < β) :
    betaModifiedWeibullMeasure 1 1 2 β 1 1 =
      TauCeti.Probability.chiMeasure 2 (β / Real.sqrt 2) := by
  rw [betaModifiedWeibullMeasure_weibull two_pos hβ one_pos,
    weibullMeasure_two_eq_chiMeasure hβ]

/-- At `a = 1, b = 1, γ = 2, β = 1, lam = 1, τ = 1`, `betaModifiedWeibullPDFReal` coincides
everywhere with the Classical Rayleigh chi density `chiPDFReal 2 (√2)⁻¹`. -/
theorem betaModifiedWeibullPDFReal_rayleigh (x : ℝ) :
    betaModifiedWeibullPDFReal 1 1 2 1 1 1 x =
      TauCeti.Probability.chiPDFReal 2 (Real.sqrt 2)⁻¹ x := by
  simpa only [one_div] using betaModifiedWeibullPDFReal_modifiedRayleigh one_pos x

/-- At `a = 1, b = 1, γ = 2, β = 1, lam = 1, τ = 1`, `betaModifiedWeibullMeasure` coincides with
the Classical Rayleigh chi law `TauCeti.Probability.chiMeasure 2 (√2)⁻¹`. -/
theorem betaModifiedWeibullMeasure_rayleigh :
    betaModifiedWeibullMeasure 1 1 2 1 1 1 =
      TauCeti.Probability.chiMeasure 2 (Real.sqrt 2)⁻¹ := by
  simpa only [one_div] using betaModifiedWeibullMeasure_modifiedRayleigh one_pos

end RayleighFamily

/-! ### Limit cases (`τ → 0` and `τ → +∞`) and Silva et al. (2010) 5-parameter CDF -/

section LimitCases

/-- Cumulative distribution function of the five-parameter Beta three-parameter generalized Weibull
limit obtained as `τ → 0` (`τ ≠ 0`). -/
def betaThreeParamWeibullCDF (a b γ β lam x : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta a b (threeParamWeibullCDF γ β lam x)

/-- Definitional unfolding of `betaThreeParamWeibullCDF`. -/
theorem betaThreeParamWeibullCDF_def (a b γ β lam x : ℝ) :
    betaThreeParamWeibullCDF a b γ β lam x =
      TauCeti.regularizedIncompleteBeta a b (threeParamWeibullCDF γ β lam x) := (rfl)

/-- On `(-∞, 0]`, `betaThreeParamWeibullCDF` vanishes whenever `a ≠ 0`. -/
@[simp]
theorem betaThreeParamWeibullCDF_of_nonpos {a : ℝ} (ha : a ≠ 0) (b γ β lam : ℝ)
    {x : ℝ} (hx : x ≤ 0) : betaThreeParamWeibullCDF a b γ β lam x = 0 := by
  rw [betaThreeParamWeibullCDF_def, threeParamWeibullCDF_of_nonpos γ β lam hx,
    TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha b le_rfl]

/-- On `(0, ∞)`, `betaThreeParamWeibullCDF` evaluates the regularized incomplete beta function at
the three-parameter generalized Weibull CDF. -/
theorem betaThreeParamWeibullCDF_of_pos (a b γ β lam : ℝ) {x : ℝ} (hx : 0 < x) :
    betaThreeParamWeibullCDF a b γ β lam x =
      TauCeti.regularizedIncompleteBeta a b (1 - (1 + (x / β) ^ γ / lam) ^ (-lam)) := by
  rw [betaThreeParamWeibullCDF_def, threeParamWeibullCDF_of_pos γ β lam hx]

/-- At `a = 1, b = 1`, `betaThreeParamWeibullCDF` coincides with `threeParamWeibullCDF` for
`0 < β, lam`. -/
theorem betaThreeParamWeibullCDF_one_one (γ : ℝ) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (x : ℝ) : betaThreeParamWeibullCDF 1 1 γ β lam x = threeParamWeibullCDF γ β lam x := by
  have hmem : threeParamWeibullCDF γ β lam x ∈ Set.Icc (0 : ℝ) 1 := by
    rcases le_or_gt x 0 with hx | hx
    · rw [threeParamWeibullCDF_of_nonpos γ β lam hx]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [threeParamWeibullCDF_of_pos γ β lam hx]
      have hu : 1 ≤ 1 + (x / β) ^ γ / lam := by
        have : 0 ≤ (x / β) ^ γ / lam := div_nonneg (Real.rpow_nonneg (div_pos hx hβ).le γ) hlam.le
        linarith
      have hrpow_pos : 0 < (1 + (x / β) ^ γ / lam) ^ (-lam) :=
        Real.rpow_pos_of_pos (by linarith) _
      have hrpow_le : (1 + (x / β) ^ γ / lam) ^ (-lam) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.mpr hlam.le)
      exact ⟨sub_nonneg.mpr hrpow_le, sub_le_self 1 hrpow_pos.le⟩
  rw [betaThreeParamWeibullCDF_def,
    TauCeti.regularizedIncompleteBeta_one_right one_pos hmem.1 hmem.2, Real.rpow_one]

/-- For `0 < a, b, γ, β, lam`, `betaThreeParamWeibullCDF a b γ β lam` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_betaThreeParamWeibullCDF {a b γ β lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hβ : 0 < β) (hlam : 0 < lam) :
    ProbabilityTheory.IsCdf (betaThreeParamWeibullCDF a b γ β lam) :=
  (isCdf_threeParamWeibullCDF hγ hβ hlam).comp_isDistortionFun
    (isDistortionFun_regularizedIncompleteBeta ha hb)

/-- Pointwise limit as `τ → 0` (`τ ≠ 0`): for `0 < a, b, β, lam` and all real `γ` (in particular
`γ > 0`), `betaModifiedWeibullCDF a b γ β lam τ x` converges to
`betaThreeParamWeibullCDF a b γ β lam x`. -/
theorem tendsto_betaModifiedWeibullCDF_nhds_zero {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (γ : ℝ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ β lam τ x) (𝓝[≠] 0)
      (𝓝 (betaThreeParamWeibullCDF a b γ β lam x)) := by
  rw [betaThreeParamWeibullCDF_def]
  exact ((TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt.tendsto.comp
    (tendsto_jeongWeibullCDF_nhds_zero γ hβ hlam x)).congr fun τ ↦
    (betaModifiedWeibullCDF_def a b γ β lam τ x).symm

/-- Pointwise limit as `τ → 0` (`τ ≠ 0`) at `a = 1, b = 1`: `betaModifiedWeibullCDF 1 1 γ β lam τ x`
converges to `threeParamWeibullCDF γ β lam x`. -/
theorem betaModifiedWeibullCDF_one_one_tendsto_threeParamWeibullCDF (γ : ℝ) {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun τ ↦ betaModifiedWeibullCDF 1 1 γ β lam τ x) (𝓝[≠] 0)
      (𝓝 (threeParamWeibullCDF γ β lam x)) :=
  (tendsto_jeongWeibullCDF_nhds_zero γ hβ hlam x).congr fun τ ↦
    (betaModifiedWeibullCDF_fourParamWeibull γ hβ hlam τ x).symm

/-- On `(-∞, 0]`, `betaModifiedWeibullCDF` vanishes identically for all `τ : ℝ` when `a ≠ 0`
(so its limit as `τ → +∞` is `0`). -/
theorem betaModifiedWeibullCDF_atTop_tau_of_nonpos {a : ℝ} (ha : a ≠ 0)
    (b γ β lam τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    betaModifiedWeibullCDF a b γ β lam τ x = 0 :=
  betaModifiedWeibullCDF_of_nonpos ha b γ β lam τ hx

/-- Pointwise limit as `τ → +∞` on `(-∞, 0]`: `betaModifiedWeibullCDF` converges to `0` when
`a ≠ 0`. -/
theorem tendsto_betaModifiedWeibullCDF_atTop_tau_of_nonpos {a : ℝ} (ha : a ≠ 0)
    (b γ β lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ β lam τ x) atTop (𝓝 0) :=
  tendsto_const_nhds.congr fun τ ↦
    (betaModifiedWeibullCDF_atTop_tau_of_nonpos ha b γ β lam τ hx).symm

/-- Pointwise limit as `τ → +∞` on `(0, ∞)`: for `0 < a, b, β, lam`, `0 < x`, and all real `γ`
(in particular `γ > 0`), `betaModifiedWeibullCDF a b γ β lam τ x` converges to `1`. -/
theorem tendsto_betaModifiedWeibullCDF_atTop_tau {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (γ : ℝ)
    {β lam x : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ β lam τ x) atTop (𝓝 1) := by
  have h1 : TauCeti.regularizedIncompleteBeta a b 1 = 1 :=
    TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl
  rw [← h1]
  exact ((TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt.tendsto.comp
    (tendsto_jeongWeibullCDF_atTop_tau γ hβ hlam hx)).congr fun τ ↦
    (betaModifiedWeibullCDF_def a b γ β lam τ x).symm

/-- Complete pointwise limit as `τ → +∞`: `betaModifiedWeibullCDF` converges to the degenerate
unit-step function `if x ≤ 0 then 0 else 1`. -/
theorem tendsto_betaModifiedWeibullCDF_atTop_tau_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (γ : ℝ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ β lam τ x) atTop
      (𝓝 (if x ≤ 0 then 0 else 1)) := by
  split_ifs with hx
  · exact tendsto_betaModifiedWeibullCDF_atTop_tau_of_nonpos ha.ne' b γ β lam hx
  · exact tendsto_betaModifiedWeibullCDF_atTop_tau ha hb γ hβ hlam (not_le.mp hx)

private def laiModWeibullCDF (α γ lam x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 - Real.exp (-α * x ^ γ * Real.exp (lam * x))

private lemma isCdf_laiModWeibullCDF {α γ lam : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    ProbabilityTheory.IsCdf (laiModWeibullCDF α γ lam) := by
  have heq : laiModWeibullCDF α γ lam =
      fun x ↦ 1 - Real.exp (-α * (max x 0) ^ γ * Real.exp (lam * max x 0)) := by
    ext x
    rcases le_or_gt x 0 with hx | hx
    · simp [laiModWeibullCDF, hx, Real.zero_rpow hγ.ne']
    · simp [laiModWeibullCDF, hx.not_ge, max_eq_left hx.le]
  have hcont : Continuous (laiModWeibullCDF α γ lam) := by
    rw [heq]
    have hpow : Continuous fun x : ℝ ↦ (max x 0) ^ γ :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hγ.le
    have hexp : Continuous fun x : ℝ ↦ Real.exp (lam * max x 0) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
    exact continuous_const.sub (Real.continuous_exp.comp ((continuous_const.mul hpow).mul hexp))
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ hcont.continuousWithinAt, ?_, ?_⟩
  · rcases le_or_gt y 0 with hy | hy
    · simp [laiModWeibullCDF, hxy.trans hy, hy]
    · rcases le_or_gt x 0 with hx | hx
      · simp only [laiModWeibullCDF, hx, ↓reduceIte, hy.not_ge, sub_nonneg, Real.exp_le_one_iff]
        have hpos : 0 ≤ α * y ^ γ * Real.exp (lam * y) :=
          mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hy.le γ)) (Real.exp_pos _).le
        linarith
      · simp only [laiModWeibullCDF, hx.not_ge, hy.not_ge, ↓reduceIte]
        have hpow : x ^ γ ≤ y ^ γ := Real.rpow_le_rpow hx.le hxy hγ.le
        have hexp : Real.exp (lam * x) ≤ Real.exp (lam * y) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hlam)
        have hmul : α * x ^ γ * Real.exp (lam * x) ≤ α * y ^ γ * Real.exp (lam * y) := by
          gcongr
        have hneg : -α * y ^ γ * Real.exp (lam * y) ≤ -α * x ^ γ * Real.exp (lam * x) := by
          linarith
        linarith [Real.exp_le_exp.mpr hneg]
  · exact tendsto_const_nhds.congr' <| (eventually_le_atBot (0 : ℝ)).mono fun x hx ↦ by
      simp [laiModWeibullCDF, hx]
  · have h_lower : ∀ᶠ x : ℝ in atTop, α * x ^ γ ≤ α * x ^ γ * Real.exp (lam * x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact le_mul_of_one_le_right (mul_nonneg hα.le (Real.rpow_nonneg hx.le γ))
        (Real.one_le_exp (mul_nonneg hlam hx.le))
    have hpow_top : Tendsto (fun x : ℝ ↦ α * x ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ).const_mul_atTop hα
    have hmul_top : Tendsto (fun x : ℝ ↦ α * x ^ γ * Real.exp (lam * x)) atTop atTop :=
      tendsto_atTop_mono' atTop h_lower hpow_top
    have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp (-α * x ^ γ * Real.exp (lam * x)))
        atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul_top).congr fun x ↦ by
        simp only [Function.comp_apply]; congr 1; ring
    have hlim : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-α * x ^ γ * Real.exp (lam * x)))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hexp_zero
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      simp [laiModWeibullCDF, hx.not_ge])

/-- Cumulative distribution function of the five-parameter Beta modified Weibull distribution of
Silva, Ortega, and Cordeiro (2010), obtained by composing `TauCeti.regularizedIncompleteBeta a b`
with the Lai–Xie–Murthy modified Weibull baseline `1 - exp (-α * x ^ γ * exp (lam * x))`. -/
def silvaBetaModWeibullCDF (a b α γ lam x : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta a b
    (if x ≤ 0 then 0 else 1 - Real.exp (-α * x ^ γ * Real.exp (lam * x)))

/-- Definitional unfolding of `silvaBetaModWeibullCDF`. -/
theorem silvaBetaModWeibullCDF_def (a b α γ lam x : ℝ) :
    silvaBetaModWeibullCDF a b α γ lam x =
      TauCeti.regularizedIncompleteBeta a b
        (if x ≤ 0 then 0 else 1 - Real.exp (-α * x ^ γ * Real.exp (lam * x))) := (rfl)

/-- On `(-∞, 0]`, `silvaBetaModWeibullCDF` vanishes whenever `a ≠ 0`. -/
@[simp]
theorem silvaBetaModWeibullCDF_of_nonpos {a : ℝ} (ha : a ≠ 0) (b α γ lam : ℝ)
    {x : ℝ} (hx : x ≤ 0) : silvaBetaModWeibullCDF a b α γ lam x = 0 := by
  rw [silvaBetaModWeibullCDF_def, ite_eq_left hx,
    TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha b le_rfl]

/-- On `(0, ∞)`, `silvaBetaModWeibullCDF` evaluates the regularized incomplete beta function at
`1 - Real.exp (-α * x ^ γ * Real.exp (lam * x))`. -/
theorem silvaBetaModWeibullCDF_of_pos (a b α γ lam : ℝ) {x : ℝ} (hx : 0 < x) :
    silvaBetaModWeibullCDF a b α γ lam x =
      TauCeti.regularizedIncompleteBeta a b
        (1 - Real.exp (-α * x ^ γ * Real.exp (lam * x))) := by
  rw [silvaBetaModWeibullCDF_def, ite_eq_right (not_le.mpr hx)]

/-- `silvaBetaModWeibullCDF` is everywhere nonnegative. -/
theorem silvaBetaModWeibullCDF_nonneg (a b α γ lam x : ℝ) :
    0 ≤ silvaBetaModWeibullCDF a b α γ lam x :=
  TauCeti.regularizedIncompleteBeta_nonneg a b _

/-- For `0 < a` and `0 < b`, `silvaBetaModWeibullCDF` is strictly less than `1` at every `x : ℝ`.
-/
theorem silvaBetaModWeibullCDF_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (α γ lam x : ℝ) : silvaBetaModWeibullCDF a b α γ lam x < 1 := by
  rw [silvaBetaModWeibullCDF_def, TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb]
  split_ifs
  · exact zero_lt_one
  · exact sub_lt_self 1 (Real.exp_pos _)

/-- For `0 < a, b, α` and `0 < x`, `silvaBetaModWeibullCDF` is strictly positive. -/
theorem silvaBetaModWeibullCDF_pos {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (γ lam : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < silvaBetaModWeibullCDF a b α γ lam x := by
  rw [silvaBetaModWeibullCDF_of_pos a b α γ lam hx,
    TauCeti.regularizedIncompleteBeta_pos_iff ha hb, sub_pos, Real.exp_lt_one_iff]
  have hpos : 0 < α * x ^ γ * Real.exp (lam * x) :=
    mul_pos (mul_pos hα (Real.rpow_pos_of_pos hx γ)) (Real.exp_pos _)
  linarith

/-- For `0 < a, b, α, γ` and `0 ≤ lam`, `silvaBetaModWeibullCDF a b α γ lam` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_silvaBetaModWeibullCDF {a b α γ lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    ProbabilityTheory.IsCdf (silvaBetaModWeibullCDF a b α γ lam) := by
  have hcomp : silvaBetaModWeibullCDF a b α γ lam =
      TauCeti.regularizedIncompleteBeta a b ∘ laiModWeibullCDF α γ lam := rfl
  rw [hcomp]
  exact (isCdf_laiModWeibullCDF hα hγ hlam).comp_isDistortionFun
    (isDistortionFun_regularizedIncompleteBeta ha hb)

/-- Strict separation of the `τ → +∞` limit from Silva et al.'s (2010) five-parameter distribution:
at every `x > 0`, the `τ → +∞` limit of `betaModifiedWeibullCDF` equals `1`, whereas
`silvaBetaModWeibullCDF` is strictly less than `1` for all real parameters `α, γ₂, lam₂`. -/
theorem silvaBetaModWeibullCDF_lt_tendsto_atTop_tau {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (γ₁ : ℝ) {β lam₁ x : ℝ} (hβ : 0 < β) (hlam₁ : 0 < lam₁) (hx : 0 < x)
    (α γ₂ lam₂ : ℝ) :
    silvaBetaModWeibullCDF a b α γ₂ lam₂ x < 1 ∧
      Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ₁ β lam₁ τ x) atTop (𝓝 1) :=
  ⟨silvaBetaModWeibullCDF_lt_one ha hb α γ₂ lam₂ x,
    tendsto_betaModifiedWeibullCDF_atTop_tau ha hb γ₁ hβ hlam₁ hx⟩

end LimitCases

end Papers.arxiv_2603_27323
