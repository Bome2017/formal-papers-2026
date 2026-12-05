module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto Vila and Frederico Almeida,
"Characterizations of independence between order statistics and rank indicators",
arXiv:2608.05428 (v1), https://arxiv.org/abs/2608.05428. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_05428.RightCensoring
public import Papers.arxiv_2608_05428.ProportionalRevHazards
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.Gompertz.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Beta.Basic

import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.PDF
import TauCeti.Probability.Distributions.Exponential.PDF
import TauCeti.Probability.Distributions.Gompertz.Cdf
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Parametric Proportional-Hazards and Proportional-Reversed-Hazards Families

Specialization of multiple right-censoring proportional-hazards and multiple left-censoring
proportional-reversed-hazards theorems to classical continuous parametric families (Tables 1 and 2,
Remarks 1 and 2), together with the analytical comparison between right- and left-censoring for
Weibull lifetimes under exponential censoring (Subsection 5.1).

## Main declarations

- General Cox PH closure: `Papers.arxiv_2608_05428.hasProportionalHazards_of_coxPH_survivalFun`,
  `Papers.arxiv_2608_05428.indepFun_rightCensored_of_coxPH_survivalFun`,
  `Papers.arxiv_2608_05428.measureReal_rightCensoredIndicator_of_coxPH_survivalFun`.
- Table 1 & Remark 1 families: `hasProportionalHazards_expMeasure_div`,
  `indepFun_rightCensored_expMeasure`, `hasProportionalHazards_weibullMeasure`,
  `indepFun_rightCensored_weibullMeasure`, `hasProportionalHazards_rayleigh`,
  `indepFun_rightCensored_rayleigh`, `hasProportionalHazards_gompertzMeasure`,
  `indepFun_rightCensored_gompertzMeasure`, `hasProportionalHazards_lomax`,
  `indepFun_rightCensored_lomax`, `hasProportionalHazards_burrXII`,
  `indepFun_rightCensored_burrXII`.
- General PRH closure: `Papers.arxiv_2608_05428.hasProportionalRevHazards_of_prh_cdf`,
  `Papers.arxiv_2608_05428.cdf_map_leftCensoredTime_eq_rpow`,
  `Papers.arxiv_2608_05428.indepFun_leftCensored_of_prh_cdf`,
  `Papers.arxiv_2608_05428.measureReal_leftCensoredIndicator_of_prh_cdf`.
- Table 2 & Remark 2 families: `hasProportionalRevHazards_betaMeasure_one_right`,
  `indepFun_leftCensored_betaMeasure_one_right`, `hasProportionalRevHazards_powerParetoI`,
  `indepFun_leftCensored_powerParetoI`, `hasProportionalHazards_paretoMeasure`,
  `indepFun_rightCensored_paretoMeasure`, `not_hasProportionalRevHazards_paretoMeasure`,
  `hasProportionalRevHazards_expExponential`, `indepFun_leftCensored_expExponential`,
  `hasProportionalRevHazards_expWeibull`, `indepFun_leftCensored_expWeibull`,
  `hasProportionalRevHazards_expRayleigh`, `indepFun_leftCensored_expRayleigh`.
- Subsection 5.1 comparison: `Papers.arxiv_2608_05428.indepFun_rightCensored_weibull_exp_iff`,
  `Papers.arxiv_2608_05428.indepFun_leftCensored_weibull_exp_iff`.

## Source correspondence

Formalizes Table 1 & Remark 1 (`main.tex`, lines 880--1006),
Table 2 & Remark 2 (`main.tex`, lines 1510--1649), and
Subsection 5.1 (`\label{subsec:discussion}`, `main.tex`, lines 1978--1988) of
`main.tex` (`arXiv:2608.05428`).

## Formalization Notes

None (note: in Table 2, line 1562, the authors write $F(t) = (1 - \sigma/t)^\theta$ for $t > \sigma$
under the label "Pareto I", which is the power-Pareto / inverted-Lomax CDF rather than the
standard Pareto Type I CDF $1 - (\sigma/t)^\theta$; both are recorded explicitly).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2608_05428

/-! ### Table 1 and Remark 1: Cox proportional-hazards families -/

section Table1ProportionalHazards

private lemma map_Iio_zero_eq_zero_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hmeasX : Measurable X) (hnnX : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    (P.map X) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply hmeasX measurableSet_Iio]
  exact measure_eq_zero_iff_ae_notMem.mpr (hnnX.mono fun _ hω hlt ↦ not_lt_of_ge hω hlt)

/-- **General Cox PH closure (Proportional Hazards relation)**: nonnegative variables with
$S_Y(t) = \exp(-\theta_Y H_0(t))$ and $S_C(t) = \exp(-\theta_C H_0(t))$ for $t \ge 0$
satisfy `HasProportionalHazards (P.map C) (P.map Y) (θC / θY)`. -/
theorem hasProportionalHazards_of_coxPH_survivalFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ} {H₀ : ℝ → ℝ} {θY θC : ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hθY : 0 < θY) (hθC : 0 < θC)
    (hSY : ∀ t ≥ 0, survivalFun (P.map Y) t = Real.exp (-θY * H₀ t))
    (hSC : ∀ t ≥ 0, survivalFun (P.map C) t = Real.exp (-θC * H₀ t)) :
    HasProportionalHazards (P.map C) (P.map Y) (θC / θY) := by
  let _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hmeasY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map C) :=
    ⟨by rw [Measure.map_apply hmeasC MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine hasProportionalHazards_iff.mpr ⟨div_pos hθC hθY, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · have hsub : Set.Iic t ⊆ Set.Iio (0 : ℝ) := fun _ hx ↦ hx.trans_lt ht
    rw [survivalFun_eq_one_of_measure_Iic_eq_zero
          (measure_mono_null hsub (map_Iio_zero_eq_zero_of_ae_nonneg hmeasC hnnC)),
        survivalFun_eq_one_of_measure_Iic_eq_zero
          (measure_mono_null hsub (map_Iio_zero_eq_zero_of_ae_nonneg hmeasY hnnY)),
        Real.one_rpow]
  · rw [hSC t ht, hSY t ht, ← Real.exp_mul]
    congr 1; field_simp [hθY.ne']

/-- **General Cox PH closure (Right-Censoring Independence)**: independent a.e. nonnegative
variables with `HasPDF Y P` and Cox survival functions $S_Y(t) = \exp(-\theta_Y H_0(t))$ and
$S_{C_j}(t) = \exp(-\theta_{C_j} H_0(t))$ for $t \ge 0$ yield independent `rightCensoredTime Y C`
and `rightCensoredIndicator Y C`. -/
theorem indepFun_rightCensored_of_coxPH_survivalFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {H₀ : ℝ → ℝ} {θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hSY : ∀ t ≥ 0, survivalFun (P.map Y) t = Real.exp (-θY * H₀ t))
    (hSC : ∀ j, ∀ t ≥ 0,
      survivalFun (P.map (C j)) t = Real.exp (-θC j * H₀ t)) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P :=
  indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    hasProportionalHazards_of_coxPH_survivalFun hmeasY (hmeasC j) hnnY (hnnC j)
      hθY (hθC j) hSY (hSC j)

/-- Uncensored probability $(1 + \sum_{j=1}^n \theta_{C_j}/\theta_Y)^{-1}$ in the general Cox PH
right-censoring model. -/
theorem measureReal_rightCensoredIndicator_of_coxPH_survivalFun {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    {C : Fin n → Ω → ℝ} {H₀ : ℝ → ℝ} {θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hSY : ∀ t ≥ 0, survivalFun (P.map Y) t = Real.exp (-θY * H₀ t))
    (hSC : ∀ j, ∀ t ≥ 0,
      survivalFun (P.map (C j)) t = Real.exp (-θC j * H₀ t)) :
    P.real {ω | rightCensoredIndicator Y C ω = 1} = (1 + ∑ j : Fin n, θC j / θY)⁻¹ :=
  measureReal_rightCensoredIndicator_of_hasProportionalHazards hmeasY hmeasC hindep fun j ↦
    hasProportionalHazards_of_coxPH_survivalFun hmeasY (hmeasC j) hnnY (hnnC j)
      hθY (hθC j) hSY (hSC j)

/-- Exponential laws satisfy
`HasProportionalHazards (expMeasure lamC) (expMeasure lamY) (lamC / lamY)`. -/
theorem hasProportionalHazards_expMeasure_div {lamY lamC : ℝ} (hlamY : 0 < lamY)
    (hlamC : 0 < lamC) :
    HasProportionalHazards (expMeasure lamC) (expMeasure lamY) (lamC / lamY) := by
  simpa only [div_mul_cancel₀ _ hlamY.ne'] using
    hasProportionalHazards_expMeasure hlamY (div_pos hlamC hlamY)

/-- **Table 1 (Exponential)**: independent exponential failure and censoring lifetimes yield
independent `rightCensoredTime Y C` and `rightCensoredIndicator Y C` for arbitrary positive
rates. -/
theorem indepFun_rightCensored_expMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {lamY : ℝ} {lamC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlamY : 0 < lamY) (hlamC : ∀ j, 0 < lamC j)
    (hlawY : HasLaw Y (expMeasure lamY) P)
    (hlawC : ∀ j, HasLaw (C j) (expMeasure (lamC j)) P) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  let _ : HasPDF Y P := hasPDF_of_hasLaw_expMeasure hlawY
  exact indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep
    ((ae_pos_of_hasLaw_expMeasure hlawY).mono fun _ h ↦ h.le)
    (fun j ↦ (ae_pos_of_hasLaw_expMeasure (hlawC j)).mono fun _ h ↦ h.le)
    fun j ↦ by
      rw [(hlawC j).map_eq, hlawY.map_eq]
      exact hasProportionalHazards_expMeasure_div hlamY (hlamC j)

/-- Uncensored probability $(1 + \sum_{j=1}^n \lambda_{C_j} / \lambda_Y)^{-1}$ for independent
exponential lifetimes. -/
theorem measureReal_rightCensoredIndicator_expMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {lamY : ℝ} {lamC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlamY : 0 < lamY) (hlamC : ∀ j, 0 < lamC j)
    (hlawY : HasLaw Y (expMeasure lamY) P)
    (hlawC : ∀ j, HasLaw (C j) (expMeasure (lamC j)) P) :
    P.real {ω | rightCensoredIndicator Y C ω = 1} = (1 + ∑ j : Fin n, lamC j / lamY)⁻¹ := by
  let _ : HasPDF Y P := hasPDF_of_hasLaw_expMeasure hlawY
  exact measureReal_rightCensoredIndicator_of_hasProportionalHazards hmeasY hmeasC hindep fun j ↦ by
    rw [(hlawC j).map_eq, hlawY.map_eq]
    exact hasProportionalHazards_expMeasure_div hlamY (hlamC j)

/-- Below zero, a valid Weibull law has unit survival probability. -/
theorem survivalFun_weibullMeasure_of_neg {β lam t : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (ht : t < 0) :
    survivalFun (weibullMeasure β lam) t = 1 := by
  let _ : IsProbabilityMeasure (weibullMeasure β lam) :=
    isProbabilityMeasure_weibullMeasure hβ hlam
  have hsub : Set.Iic t ⊆ Set.Iic (0 : ℝ) := fun _ hx ↦ (hx.trans_lt ht).le
  rw [survivalFun_def, cdf_eq_real, Measure.real_def,
    measure_mono_null hsub (weibullMeasure_Iic_zero β lam), ENNReal.toReal_zero, sub_zero]

/-- On `[0, ∞)`, `weibullMeasure β lam` has survival function `Real.exp (-(t / lam) ^ β)`. -/
theorem survivalFun_weibullMeasure_of_nonneg {β lam t : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (ht : 0 ≤ t) :
    survivalFun (weibullMeasure β lam) t = Real.exp (-(t / lam) ^ β) := by
  rw [survivalFun_def, cdf_weibullMeasure_eq hβ hlam t]
  split_ifs with ht0
  · simp [le_antisymm ht0 ht, Real.zero_rpow hβ.ne']
  · ring

/-- Weibull laws sharing shape `β > 0` satisfy
`HasProportionalHazards (weibullMeasure β lamC) (weibullMeasure β lamY) ((lamY / lamC) ^ β)`. -/
theorem hasProportionalHazards_weibullMeasure {β lamY lamC : ℝ} (hβ : 0 < β) (hlamY : 0 < lamY)
    (hlamC : 0 < lamC) :
    HasProportionalHazards (weibullMeasure β lamC) (weibullMeasure β lamY)
      ((lamY / lamC) ^ β) := by
  refine hasProportionalHazards_iff.mpr
    ⟨Real.rpow_pos_of_pos (div_pos hlamY hlamC) β, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [survivalFun_weibullMeasure_of_neg hβ hlamC ht,
      survivalFun_weibullMeasure_of_neg hβ hlamY ht, Real.one_rpow]
  · rw [survivalFun_weibullMeasure_of_nonneg hβ hlamC ht,
      survivalFun_weibullMeasure_of_nonneg hβ hlamY ht, ← Real.exp_mul]
    congr 1
    rw [Real.div_rpow ht hlamC.le, Real.div_rpow ht hlamY.le, Real.div_rpow hlamY.le hlamC.le]
    field_simp [(Real.rpow_pos_of_pos hlamY β).ne', (Real.rpow_pos_of_pos hlamC β).ne']

/-- **Table 1 (Weibull)**: independent Weibull failure and censoring lifetimes sharing shape
`β > 0` yield independent `rightCensoredTime Y C` and `rightCensoredIndicator Y C`. -/
theorem indepFun_rightCensored_weibullMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {β lamY : ℝ} {lamC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hβ : 0 < β) (hlamY : 0 < lamY) (hlamC : ∀ j, 0 < lamC j)
    (hlawY : HasLaw Y (weibullMeasure β lamY) P)
    (hlawC : ∀ j, HasLaw (C j) (weibullMeasure β (lamC j)) P) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  let _ : HasPDF Y P := hasPDF_of_hasLaw_weibullMeasure hlawY
  have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    ((hlawY.ae_iff measurableSet_Ioi.mem).mpr
      ((ae_pos_weibullMeasure β lamY).mono fun _ h ↦ h)).mono fun _ h ↦ h.le
  have hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω := fun j ↦
    (((hlawC j).ae_iff measurableSet_Ioi.mem).mpr
      ((ae_pos_weibullMeasure β (lamC j)).mono fun _ h ↦ h)).mono fun _ h ↦ h.le
  exact indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦ by
    rw [(hlawC j).map_eq, hlawY.map_eq]
    exact hasProportionalHazards_weibullMeasure hβ hlamY (hlamC j)

/-- Rayleigh laws `weibullMeasure 2 lamY` and `weibullMeasure 2 lamC` satisfy proportional hazards
with multiplier `(lamY / lamC) ^ (2 : ℝ)`. -/
theorem hasProportionalHazards_rayleigh {lamY lamC : ℝ} (hlamY : 0 < lamY) (hlamC : 0 < lamC) :
    HasProportionalHazards (weibullMeasure 2 lamC) (weibullMeasure 2 lamY)
      ((lamY / lamC) ^ (2 : ℝ)) :=
  hasProportionalHazards_weibullMeasure two_pos hlamY hlamC

/-- **Table 1 (Rayleigh)**: independent Rayleigh (`weibullMeasure 2`) failure and censoring
lifetimes yield independent `rightCensoredTime Y C` and `rightCensoredIndicator Y C`. -/
theorem indepFun_rightCensored_rayleigh {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {lamY : ℝ} {lamC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlamY : 0 < lamY) (hlamC : ∀ j, 0 < lamC j)
    (hlawY : HasLaw Y (weibullMeasure 2 lamY) P)
    (hlawC : ∀ j, HasLaw (C j) (weibullMeasure 2 (lamC j)) P) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P :=
  indepFun_rightCensored_weibullMeasure hmeasY hmeasC hindep two_pos hlamY hlamC hlawY hlawC

/-- Below zero, a valid Gompertz law has unit survival probability. -/
theorem survivalFun_gompertzMeasure_of_neg {η γ t : ℝ} (hη : 0 < η) (hγ : 0 < γ) (ht : t < 0) :
    survivalFun (gompertzMeasure η γ) t = 1 := by
  let _ : IsProbabilityMeasure (gompertzMeasure η γ) :=
    isProbabilityMeasure_gompertzMeasure hη hγ
  have hsub : Set.Iic t ⊆ Set.Iic (0 : ℝ) := fun _ hx ↦ (hx.trans_lt ht).le
  rw [survivalFun_def, cdf_eq_real, Measure.real_def,
    measure_mono_null hsub (gompertzMeasure_Iic_zero η γ), ENNReal.toReal_zero, sub_zero]

/-- On `[0, ∞)`, `gompertzMeasure η γ` has survival function
`Real.exp (-η * (Real.exp (γ * t) - 1))`. -/
theorem survivalFun_gompertzMeasure_of_nonneg {η γ t : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (ht : 0 ≤ t) :
    survivalFun (gompertzMeasure η γ) t = Real.exp (-η * (Real.exp (γ * t) - 1)) := by
  rw [survivalFun_def]; exact one_sub_cdf_gompertzMeasure hη hγ ht

/-- Gompertz laws sharing rate `γ > 0` satisfy
`HasProportionalHazards (gompertzMeasure ηC γ) (gompertzMeasure ηY γ) (ηC / ηY)`. -/
theorem hasProportionalHazards_gompertzMeasure {ηY ηC γ : ℝ} (hηY : 0 < ηY) (hηC : 0 < ηC)
    (hγ : 0 < γ) :
    HasProportionalHazards (gompertzMeasure ηC γ) (gompertzMeasure ηY γ) (ηC / ηY) := by
  refine hasProportionalHazards_iff.mpr ⟨div_pos hηC hηY, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [survivalFun_gompertzMeasure_of_neg hηC hγ ht,
      survivalFun_gompertzMeasure_of_neg hηY hγ ht, Real.one_rpow]
  · rw [survivalFun_gompertzMeasure_of_nonneg hηC hγ ht,
      survivalFun_gompertzMeasure_of_nonneg hηY hγ ht, ← Real.exp_mul]
    congr 1; field_simp [hηY.ne']

/-- **Table 1 (Gompertz)**: independent Gompertz failure and censoring lifetimes sharing rate
`γ > 0` yield independent `rightCensoredTime Y C` and `rightCensoredIndicator Y C`. -/
theorem indepFun_rightCensored_gompertzMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {γ ηY : ℝ} {ηC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hγ : 0 < γ) (hηY : 0 < ηY) (hηC : ∀ j, 0 < ηC j)
    (hlawY : HasLaw Y (gompertzMeasure ηY γ) P)
    (hlawC : ∀ j, HasLaw (C j) (gompertzMeasure (ηC j) γ) P) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  let _ : HasPDF Y P := hasPDF_of_hasLaw_gompertzMeasure hlawY
  have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    ((hlawY.ae_iff measurableSet_Ioi.mem).mpr
      ((ae_pos_gompertzMeasure ηY γ).mono fun _ h ↦ h)).mono fun _ h ↦ h.le
  have hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω := fun j ↦
    (((hlawC j).ae_iff measurableSet_Ioi.mem).mpr
      ((ae_pos_gompertzMeasure (ηC j) γ).mono fun _ h ↦ h)).mono fun _ h ↦ h.le
  exact indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦ by
    rw [(hlawC j).map_eq, hlawY.map_eq]
    exact hasProportionalHazards_gompertzMeasure hηY (hηC j) hγ

/-- **Table 1 (Lomax / Pareto II, Proportional Hazards)**: nonnegative variables with survival
functions $(1 + t/\sigma)^{-\kappa_Y}$ and $(1 + t/\sigma)^{-\kappa_C}$ on $[0, \infty)$
satisfy `HasProportionalHazards` with multiplier $\kappa_C / \kappa_Y$. -/
theorem hasProportionalHazards_lomax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ} {σ κY κC : ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hσ : 0 < σ) (hκY : 0 < κY) (hκC : 0 < κC)
    (hSY : ∀ t ≥ 0, survivalFun (P.map Y) t = (1 + t / σ) ^ (-κY))
    (hSC : ∀ t ≥ 0, survivalFun (P.map C) t = (1 + t / σ) ^ (-κC)) :
    HasProportionalHazards (P.map C) (P.map Y) (κC / κY) := by
  refine hasProportionalHazards_of_coxPH_survivalFun
    (H₀ := fun t ↦ Real.log (1 + t / σ)) hmeasY hmeasC hnnY hnnC hκY hκC ?_ ?_
  · intro t ht; rw [hSY t ht, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
  · intro t ht; rw [hSC t ht, Real.rpow_def_of_pos (by positivity)]; congr 1; ring

/-- **Table 1 (Lomax / Pareto II)**: independent Lomax failure and censoring lifetimes sharing
scale $\sigma > 0$ yield independent `rightCensoredTime Y C` and `rightCensoredIndicator Y C`. -/
theorem indepFun_rightCensored_lomax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {σ κY : ℝ} {κC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hσ : 0 < σ) (hκY : 0 < κY) (hκC : ∀ j, 0 < κC j)
    (hSY : ∀ t ≥ 0, survivalFun (P.map Y) t = (1 + t / σ) ^ (-κY))
    (hSC : ∀ j, ∀ t ≥ 0, survivalFun (P.map (C j)) t = (1 + t / σ) ^ (-κC j)) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P :=
  indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    hasProportionalHazards_lomax hmeasY (hmeasC j) hnnY (hnnC j) hσ hκY (hκC j) hSY (hSC j)

/-- **Table 1 (Burr XII, Proportional Hazards)**: nonnegative variables with survival functions
$(1 + t^c)^{-k_Y}$ and $(1 + t^c)^{-k_C}$ on $[0, \infty)$ satisfy `HasProportionalHazards`
with multiplier $k_C / k_Y$. -/
theorem hasProportionalHazards_burrXII {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ} {c kY kC : ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hkY : 0 < kY) (hkC : 0 < kC)
    (hSY : ∀ t ≥ 0, survivalFun (P.map Y) t = (1 + t ^ c) ^ (-kY))
    (hSC : ∀ t ≥ 0, survivalFun (P.map C) t = (1 + t ^ c) ^ (-kC)) :
    HasProportionalHazards (P.map C) (P.map Y) (kC / kY) := by
  refine hasProportionalHazards_of_coxPH_survivalFun
    (H₀ := fun t ↦ Real.log (1 + t ^ c)) hmeasY hmeasC hnnY hnnC hkY hkC ?_ ?_
  · intro t ht
    rw [hSY t ht, Real.rpow_def_of_pos (by linarith [Real.rpow_nonneg ht c])]; congr 1; ring
  · intro t ht
    rw [hSC t ht, Real.rpow_def_of_pos (by linarith [Real.rpow_nonneg ht c])]; congr 1; ring

/-- **Table 1 (Burr XII)**: independent Burr XII failure and censoring lifetimes sharing shape
$c \in \mathbb{R}$ yield independent `rightCensoredTime Y C` and `rightCensoredIndicator Y C`. -/
theorem indepFun_rightCensored_burrXII {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {c kY : ℝ} {kC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hkY : 0 < kY) (hkC : ∀ j, 0 < kC j)
    (hSY : ∀ t ≥ 0, survivalFun (P.map Y) t = (1 + t ^ c) ^ (-kY))
    (hSC : ∀ j, ∀ t ≥ 0, survivalFun (P.map (C j)) t = (1 + t ^ c) ^ (-kC j)) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P :=
  indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    hasProportionalHazards_burrXII hmeasY (hmeasC j) hnnY (hnnC j) hkY (hkC j) hSY (hSC j)

end Table1ProportionalHazards

/-! ### Table 2 and Remark 2: Proportional reversed-hazards families -/

section Table2ProportionalRevHazards

/-- **General PRH closure (Proportional Reversed Hazards relation)**: if
$F_Y(t) = F_0(t)^{\theta_Y}$ and $F_C(t) = F_0(t)^{\theta_C}$ for all $t \in \mathbb{R}$, then
`HasProportionalRevHazards (P.map C) (P.map Y) (θC / θY)`. -/
theorem hasProportionalRevHazards_of_prh_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y C : Ω → ℝ} {F₀ : ℝ → ℝ} {θY θC : ℝ}
    (hθY : 0 < θY) (hθC : 0 < θC) (hF₀ : ∀ t : ℝ, 0 ≤ F₀ t)
    (hFY : ∀ t : ℝ, cdf (P.map Y) t = F₀ t ^ θY)
    (hFC : ∀ t : ℝ, cdf (P.map C) t = F₀ t ^ θC) :
    HasProportionalRevHazards (P.map C) (P.map Y) (θC / θY) := by
  refine hasProportionalRevHazards_iff.mpr ⟨div_pos hθC hθY, fun t ↦ ?_⟩
  rw [hFC t, hFY t, ← Real.rpow_mul (hF₀ t), mul_div_cancel₀ _ hθY.ne']

/-- **Remark 2 (Maximum CDF power identity)**: under independent proportional reversed hazards
$F_Y(t) = F_0(t)^{\theta_Y}$ and $F_{C_j}(t) = F_0(t)^{\theta_{C_j}}$, the observed maximum
satisfies $F_Z(t) = F_Y(t)^{1 + \sum_{j=1}^n \theta_{C_j}/\theta_Y}$. -/
theorem cdf_map_leftCensoredTime_eq_rpow {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {F₀ : ℝ → ℝ} {θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j) (hF₀ : ∀ t : ℝ, 0 ≤ F₀ t)
    (hFY : ∀ t : ℝ, cdf (P.map Y) t = F₀ t ^ θY)
    (hFC : ∀ j, ∀ t : ℝ, cdf (P.map (C j)) t = F₀ t ^ θC j) (t : ℝ) :
    cdf (P.map (leftCensoredTime Y C)) t =
      cdf (P.map Y) t ^ (1 + ∑ j : Fin n, θC j / θY) := by
  have hprh : ∀ j : Fin n, HasProportionalRevHazards (P.map (C j)) (P.map Y) (θC j / θY) :=
    fun j ↦ hasProportionalRevHazards_of_prh_cdf hθY (hθC j) hF₀ hFY (hFC j)
  rw [cdf_map_leftCensoredTime hmeasY hmeasC hindep t,
    show (∏ j : Fin n, cdf (P.map (C j)) t) = ∏ j : Fin n, cdf (P.map Y) t ^ (θC j / θY) from
      Finset.prod_congr rfl fun j _ ↦ (hprh j).cdf_eq t]
  have hsum_nn : 0 ≤ ∑ j : Fin n, θC j / θY :=
    Finset.sum_nonneg fun j _ ↦ (hprh j).pos.le
  rcases (cdf_nonneg (P.map Y) t).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_sum_of_pos hpos _ Finset.univ, Real.rpow_add hpos, Real.rpow_one, mul_comm]

/-- **General PRH closure (Left-Censoring Independence)**: independent a.e. nonnegative variables
with `HasPDF Y P`, $F_Y(t) = F_0(t)^{\theta_Y}$, and $F_{C_j}(t) = F_0(t)^{\theta_{C_j}}$ yield
independent `leftCensoredTime Y C` and `leftCensoredIndicator Y C`. -/
theorem indepFun_leftCensored_of_prh_cdf {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {F₀ : ℝ → ℝ} {θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j) (hF₀ : ∀ t : ℝ, 0 ≤ F₀ t)
    (hFY : ∀ t : ℝ, cdf (P.map Y) t = F₀ t ^ θY)
    (hFC : ∀ j, ∀ t : ℝ, cdf (P.map (C j)) t = F₀ t ^ θC j) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P :=
  indepFun_leftCensored_of_hasProportionalRevHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    hasProportionalRevHazards_of_prh_cdf hθY (hθC j) hF₀ hFY (hFC j)

/-- Uncensored probability $(1 + \sum_{j=1}^n \theta_{C_j}/\theta_Y)^{-1}$ in the general PRH
left-censoring model. -/
theorem measureReal_leftCensoredIndicator_of_prh_cdf {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {F₀ : ℝ → ℝ} {θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j) (hF₀ : ∀ t : ℝ, 0 ≤ F₀ t)
    (hFY : ∀ t : ℝ, cdf (P.map Y) t = F₀ t ^ θY)
    (hFC : ∀ j, ∀ t : ℝ, cdf (P.map (C j)) t = F₀ t ^ θC j) :
    P.real {ω | leftCensoredIndicator Y C ω = 1} = (1 + ∑ j : Fin n, θC j / θY)⁻¹ :=
  measureReal_leftCensoredIndicator_of_hasProportionalRevHazards hmeasY hmeasC hindep hnnY fun j ↦
    hasProportionalRevHazards_of_prh_cdf hθY (hθC j) hF₀ hFY (hFC j)

/-- Global CDF formula `cdf (betaMeasure θ 1) t = (max 0 (min t 1)) ^ θ` for `0 < θ`. -/
theorem cdf_betaMeasure_one_right_eq_rpow {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    cdf (betaMeasure θ 1) t = (max 0 (min t 1)) ^ θ := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [cdf_betaMeasure_eq hθ one_pos,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hθ.ne' 1 ht0,
      min_eq_left (ht0.trans zero_le_one), max_eq_left ht0, Real.zero_rpow hθ.ne']
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [cdf_betaMeasure_one_right hθ ⟨ht0.le, ht1⟩, min_eq_left ht1, max_eq_right ht0.le]
    · rw [cdf_betaMeasure_eq hθ one_pos,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hθ.le one_pos ht1.le,
        min_eq_right ht1.le, max_eq_right zero_le_one, Real.one_rpow]

/-- Power / `Beta(θ, 1)` laws satisfy
`HasProportionalRevHazards (betaMeasure θC 1) (betaMeasure θY 1) (θC / θY)`. -/
theorem hasProportionalRevHazards_betaMeasure_one_right {θY θC : ℝ} (hθY : 0 < θY)
    (hθC : 0 < θC) :
    HasProportionalRevHazards (betaMeasure θC 1) (betaMeasure θY 1) (θC / θY) := by
  refine hasProportionalRevHazards_iff.mpr ⟨div_pos hθC hθY, fun t ↦ ?_⟩
  rw [cdf_betaMeasure_one_right_eq_rpow hθC t, cdf_betaMeasure_one_right_eq_rpow hθY t,
    ← Real.rpow_mul (le_max_left 0 (min t 1)), mul_div_cancel₀ _ hθY.ne']

/-- **Table 2 (Power / `Beta(θ, 1)`)**: independent `Beta(θ, 1)` failure and censoring variables
yield independent `leftCensoredTime Y C` and `leftCensoredIndicator Y C`. -/
theorem indepFun_leftCensored_betaMeasure_one_right {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hlawY : HasLaw Y (betaMeasure θY 1) P)
    (hlawC : ∀ j, HasLaw (C j) (betaMeasure (θC j) 1) P) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
  let _ : HasPDF Y P := hasPDF_of_hasLaw_betaMeasure hlawY
  have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    ((hlawY.ae_iff measurableSet_Ioo.mem).mpr (ae_mem_Ioo_betaMeasure θY 1)).mono fun _ h ↦ h.1.le
  have hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω := fun j ↦
    (((hlawC j).ae_iff measurableSet_Ioo.mem).mpr
      (ae_mem_Ioo_betaMeasure (θC j) 1)).mono fun _ h ↦ h.1.le
  exact indepFun_leftCensored_of_hasProportionalRevHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦ by
    rw [(hlawC j).map_eq, hlawY.map_eq]
    exact hasProportionalRevHazards_betaMeasure_one_right hθY (hθC j)

/-- **Table 2 (Power-Pareto I CDF $F(t) = (1 - \sigma/t)^\theta$ for $t > \sigma$)**: variables
with CDF `if t ≤ σ then 0 else (1 - σ / t) ^ θ` satisfy `HasProportionalRevHazards` with
multiplier $\theta_C / \theta_Y$. -/
theorem hasProportionalRevHazards_powerParetoI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y C : Ω → ℝ} {σ θY θC : ℝ}
    (hσ : 0 < σ) (hθY : 0 < θY) (hθC : 0 < θC)
    (hFY : ∀ t : ℝ, cdf (P.map Y) t = if t ≤ σ then 0 else (1 - σ / t) ^ θY)
    (hFC : ∀ t : ℝ, cdf (P.map C) t = if t ≤ σ then 0 else (1 - σ / t) ^ θC) :
    HasProportionalRevHazards (P.map C) (P.map Y) (θC / θY) := by
  refine hasProportionalRevHazards_of_prh_cdf
    (F₀ := fun t ↦ if t ≤ σ then 0 else 1 - σ / t) hθY hθC ?_ ?_ ?_
  · intro t; split_ifs with ht
    · exact le_rfl
    · have hgt : σ < t := not_le.mp ht
      linarith [(div_le_one (hσ.trans hgt)).mpr hgt.le]
  · intro t; rw [hFY t]; split_ifs
    · rw [Real.zero_rpow hθY.ne']
    · rfl
  · intro t; rw [hFC t]; split_ifs
    · rw [Real.zero_rpow hθC.ne']
    · rfl

/-- **Table 2 (Power-Pareto I left-censoring independence)**: independent nonnegative variables
with CDFs `if t ≤ σ then 0 else (1 - σ / t) ^ θ` yield independent `leftCensoredTime Y C` and
`leftCensoredIndicator Y C`. -/
theorem indepFun_leftCensored_powerParetoI {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {σ θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hσ : 0 < σ) (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hFY : ∀ t : ℝ, cdf (P.map Y) t = if t ≤ σ then 0 else (1 - σ / t) ^ θY)
    (hFC : ∀ j, ∀ t : ℝ, cdf (P.map (C j)) t = if t ≤ σ then 0 else (1 - σ / t) ^ θC j) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P :=
  indepFun_leftCensored_of_hasProportionalRevHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    hasProportionalRevHazards_powerParetoI hσ hθY (hθC j) hFY (hFC j)

/-- Standard Pareto Type I `paretoMeasure σ θ` has survival function
`if t < σ then 1 else (σ / t) ^ θ`. -/
theorem survivalFun_paretoMeasure_eq {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (t : ℝ) :
    survivalFun (paretoMeasure σ θ) t = if t < σ then 1 else (σ / t) ^ θ := by
  rw [survivalFun_def, cdf_paretoMeasure_eq hσ hθ t]; split_ifs <;> ring

/-- Standard Pareto Type I laws `paretoMeasure σ θC` and `paretoMeasure σ θY` sharing threshold
`σ > 0` satisfy `HasProportionalHazards` with multiplier `θC / θY`. -/
theorem hasProportionalHazards_paretoMeasure {σ θY θC : ℝ} (hσ : 0 < σ) (hθY : 0 < θY)
    (hθC : 0 < θC) :
    HasProportionalHazards (paretoMeasure σ θC) (paretoMeasure σ θY) (θC / θY) := by
  refine hasProportionalHazards_iff.mpr ⟨div_pos hθC hθY, fun t ↦ ?_⟩
  rw [survivalFun_paretoMeasure_eq hσ hθC t, survivalFun_paretoMeasure_eq hσ hθY t]
  split_ifs with ht
  · rw [Real.one_rpow]
  · rw [← Real.rpow_mul (div_nonneg hσ.le (hσ.le.trans (not_lt.mp ht))),
      mul_div_cancel₀ _ hθY.ne']

/-- Independent standard Pareto Type I variables yield independent `rightCensoredTime Y C` and
`rightCensoredIndicator Y C`. -/
theorem indepFun_rightCensored_paretoMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {σ θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hσ : 0 < σ) (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hlawY : HasLaw Y (paretoMeasure σ θY) P)
    (hlawC : ∀ j, HasLaw (C j) (paretoMeasure σ (θC j)) P) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  let _ : HasPDF Y P := hasPDF_of_hasLaw_paretoMeasure hlawY
  have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    ((hlawY.ae_iff measurableSet_Ici.mem).mpr
      (ae_paretoMeasure_mem_Ici σ θY)).mono fun _ h ↦ hσ.le.trans h
  have hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω := fun j ↦
    (((hlawC j).ae_iff measurableSet_Ici.mem).mpr
      (ae_paretoMeasure_mem_Ici σ (θC j))).mono fun _ h ↦ hσ.le.trans h
  exact indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦ by
    rw [(hlawC j).map_eq, hlawY.map_eq]
    exact hasProportionalHazards_paretoMeasure hσ hθY (hθC j)

/-- Standard Pareto Type I `paretoMeasure σ θ` with distinct shapes `θC ≠ θY` does not satisfy
`HasProportionalRevHazards (paretoMeasure σ θC) (paretoMeasure σ θY) (θC / θY)`. -/
theorem not_hasProportionalRevHazards_paretoMeasure {σ θY θC : ℝ} (hσ : 0 < σ)
    (hθY : 0 < θY) (hθC : 0 < θC) (hne : θC ≠ θY) :
    ¬ HasProportionalRevHazards (paretoMeasure σ θC) (paretoMeasure σ θY) (θC / θY) := by
  intro hprh
  have h2 := hprh.cdf_eq (2 * σ)
  have hnotlt : ¬ 2 * σ < σ := by linarith
  have hdiv : σ / (2 * σ) = (1 / 2 : ℝ) := by field_simp [hσ.ne']
  rw [cdf_paretoMeasure_eq hσ hθC (2 * σ), cdf_paretoMeasure_eq hσ hθY (2 * σ),
    ite_eq_right hnotlt, ite_eq_right hnotlt, hdiv] at h2
  let β : ℝ := θC / θY
  have hβ_ne : β ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hθY.ne').mp h1)
  have hb_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ θY := Real.rpow_pos_of_pos (by norm_num) θY
  have hb_lt1 : (1 / 2 : ℝ) ^ θY < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθY
  have h1b_pos : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ θY := sub_pos.mpr hb_lt1
  have h1b_lt1 : 1 - (1 / 2 : ℝ) ^ θY < 1 := sub_lt_self 1 hb_pos
  have hrpow : ((1 / 2 : ℝ) ^ θY) ^ β = (1 / 2 : ℝ) ^ θC := by
    rw [← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hθY.ne']
  rw [← hrpow] at h2
  rcases lt_or_gt_of_ne hβ_ne with hlt1 | hgt1
  · have h1 : (1 / 2 : ℝ) ^ θY < ((1 / 2 : ℝ) ^ θY) ^ β := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hb_pos hb_lt1 hlt1
    have h2' : 1 - (1 / 2 : ℝ) ^ θY < (1 - (1 / 2 : ℝ) ^ θY) ^ β := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt h1b_pos h1b_lt1 hlt1
    linarith
  · have h1 : ((1 / 2 : ℝ) ^ θY) ^ β < (1 / 2 : ℝ) ^ θY := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hb_pos hb_lt1 hgt1
    have h2' : (1 - (1 / 2 : ℝ) ^ θY) ^ β < 1 - (1 / 2 : ℝ) ^ θY := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt h1b_pos h1b_lt1 hgt1
    linarith

private lemma cdf_eq_zero_of_neg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeasX : Measurable X) (hnnX : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {t : ℝ} (ht : t < 0) :
    cdf (P.map X) t = 0 := by
  let _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hmeasX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (P.map X)
    (map_Iio_zero_eq_zero_of_ae_nonneg hmeasX hnnX) ht

/-- **Table 2 (Exponentiated Exponential, Proportional Reversed Hazards)**: nonnegative variables
with CDFs $(1 - \mathrm{e}^{-\lambda t})^{\theta_Y}$ and
$(1 - \mathrm{e}^{-\lambda t})^{\theta_C}$ on $[0, \infty)$ satisfy `HasProportionalRevHazards`
with multiplier $\theta_C / \theta_Y$. -/
theorem hasProportionalRevHazards_expExponential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ} {lam θY θC : ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hlam : 0 < lam) (hθY : 0 < θY) (hθC : 0 < θC)
    (hFY : ∀ t ≥ 0, cdf (P.map Y) t = (1 - Real.exp (-lam * t)) ^ θY)
    (hFC : ∀ t ≥ 0, cdf (P.map C) t = (1 - Real.exp (-lam * t)) ^ θC) :
    HasProportionalRevHazards (P.map C) (P.map Y) (θC / θY) := by
  refine hasProportionalRevHazards_of_prh_cdf
    (F₀ := fun t ↦ if t < 0 then 0 else 1 - Real.exp (-lam * t)) hθY hθC ?_ ?_ ?_
  · intro t; split_ifs with ht
    · exact le_rfl
    · have ht0 : 0 ≤ t := not_lt.mp ht
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -lam * t ≤ 0)]
  · intro t; split_ifs with ht
    · rw [cdf_eq_zero_of_neg_of_ae_nonneg hmeasY hnnY ht, Real.zero_rpow hθY.ne']
    · exact hFY t (not_lt.mp ht)
  · intro t; split_ifs with ht
    · rw [cdf_eq_zero_of_neg_of_ae_nonneg hmeasC hnnC ht, Real.zero_rpow hθC.ne']
    · exact hFC t (not_lt.mp ht)

/-- **Table 2 (Exponentiated Exponential)**: independent exponentiated-exponential failure and
censoring lifetimes sharing $\lambda > 0$ yield independent `leftCensoredTime Y C` and
`leftCensoredIndicator Y C`. -/
theorem indepFun_leftCensored_expExponential {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {lam θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hlam : 0 < lam) (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hFY : ∀ t ≥ 0, cdf (P.map Y) t = (1 - Real.exp (-lam * t)) ^ θY)
    (hFC : ∀ j, ∀ t ≥ 0, cdf (P.map (C j)) t = (1 - Real.exp (-lam * t)) ^ θC j) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P :=
  indepFun_leftCensored_of_hasProportionalRevHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    hasProportionalRevHazards_expExponential hmeasY (hmeasC j) hnnY (hnnC j)
      hlam hθY (hθC j) hFY (hFC j)

/-- **Table 2 (Exponentiated Weibull, Proportional Reversed Hazards)**: nonnegative variables with
CDFs $(1 - \mathrm{e}^{-\lambda t^\beta})^{\theta_Y}$ and
$(1 - \mathrm{e}^{-\lambda t^\beta})^{\theta_C}$ on $[0, \infty)$ satisfy
`HasProportionalRevHazards` with multiplier $\theta_C / \theta_Y$. -/
theorem hasProportionalRevHazards_expWeibull {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ} {lam β θY θC : ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hlam : 0 < lam) (hθY : 0 < θY) (hθC : 0 < θC)
    (hFY : ∀ t ≥ 0, cdf (P.map Y) t = (1 - Real.exp (-lam * t ^ β)) ^ θY)
    (hFC : ∀ t ≥ 0, cdf (P.map C) t = (1 - Real.exp (-lam * t ^ β)) ^ θC) :
    HasProportionalRevHazards (P.map C) (P.map Y) (θC / θY) := by
  refine hasProportionalRevHazards_of_prh_cdf
    (F₀ := fun t ↦ if t < 0 then 0 else 1 - Real.exp (-lam * t ^ β)) hθY hθC ?_ ?_ ?_
  · intro t; split_ifs with ht
    · exact le_rfl
    · have ht0 : 0 ≤ t := not_lt.mp ht
      have hp : 0 ≤ t ^ β := Real.rpow_nonneg ht0 β
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -lam * t ^ β ≤ 0)]
  · intro t; split_ifs with ht
    · rw [cdf_eq_zero_of_neg_of_ae_nonneg hmeasY hnnY ht, Real.zero_rpow hθY.ne']
    · exact hFY t (not_lt.mp ht)
  · intro t; split_ifs with ht
    · rw [cdf_eq_zero_of_neg_of_ae_nonneg hmeasC hnnC ht, Real.zero_rpow hθC.ne']
    · exact hFC t (not_lt.mp ht)

/-- **Table 2 (Exponentiated Weibull)**: independent exponentiated-Weibull failure and censoring
lifetimes sharing $\lambda > 0$ and $\beta \in \mathbb{R}$ yield independent `leftCensoredTime Y C`
and `leftCensoredIndicator Y C`. -/
theorem indepFun_leftCensored_expWeibull {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {lam β θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hlam : 0 < lam) (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hFY : ∀ t ≥ 0, cdf (P.map Y) t = (1 - Real.exp (-lam * t ^ β)) ^ θY)
    (hFC : ∀ j, ∀ t ≥ 0, cdf (P.map (C j)) t = (1 - Real.exp (-lam * t ^ β)) ^ θC j) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P :=
  indepFun_leftCensored_of_hasProportionalRevHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    hasProportionalRevHazards_expWeibull hmeasY (hmeasC j) hnnY (hnnC j)
      hlam hθY (hθC j) hFY (hFC j)

/-- **Table 2 (Exponentiated Rayleigh, Proportional Reversed Hazards)**: nonnegative variables
with CDFs $(1 - \mathrm{e}^{-\lambda t^2})^{\theta_Y}$ and
$(1 - \mathrm{e}^{-\lambda t^2})^{\theta_C}$ on $[0, \infty)$ satisfy
`HasProportionalRevHazards` with multiplier $\theta_C / \theta_Y$. -/
theorem hasProportionalRevHazards_expRayleigh {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ} {lam θY θC : ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hlam : 0 < lam) (hθY : 0 < θY) (hθC : 0 < θC)
    (hFY : ∀ t ≥ 0, cdf (P.map Y) t = (1 - Real.exp (-lam * t ^ (2 : ℝ))) ^ θY)
    (hFC : ∀ t ≥ 0, cdf (P.map C) t = (1 - Real.exp (-lam * t ^ (2 : ℝ))) ^ θC) :
    HasProportionalRevHazards (P.map C) (P.map Y) (θC / θY) :=
  hasProportionalRevHazards_expWeibull hmeasY hmeasC hnnY hnnC hlam hθY hθC hFY hFC

/-- **Table 2 (Exponentiated Rayleigh)**: independent exponentiated-Rayleigh failure and
censoring lifetimes sharing $\lambda > 0$ yield independent `leftCensoredTime Y C` and
`leftCensoredIndicator Y C`. -/
theorem indepFun_leftCensored_expRayleigh {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {lam θY : ℝ} {θC : Fin n → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    [HasPDF Y P] (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hlam : 0 < lam) (hθY : 0 < θY) (hθC : ∀ j, 0 < θC j)
    (hFY : ∀ t ≥ 0, cdf (P.map Y) t = (1 - Real.exp (-lam * t ^ (2 : ℝ))) ^ θY)
    (hFC : ∀ j, ∀ t ≥ 0, cdf (P.map (C j)) t = (1 - Real.exp (-lam * t ^ (2 : ℝ))) ^ θC j) :
    IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P :=
  indepFun_leftCensored_expWeibull hmeasY hmeasC hindep hnnY hnnC hlam hθY hθC hFY hFC

end Table2ProportionalRevHazards

/-! ### Subsection 5.1: Analytical comparison of right- and left-censoring -/

section Subsection51WeibullExponential

/-- **Subsection 5.1 (Right-Censoring Weibull--Exponential Equivalence)**: for `1 ≤ n` and
independent `Y ~ weibullMeasure α φ` and `C j ~ expMeasure (μ j)` (`α, φ, μ j > 0`),
`rightCensoredTime Y C` and `rightCensoredIndicator Y C` are independent iff `α = 1`. -/
theorem indepFun_rightCensored_weibull_exp_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    {α φ : ℝ} {μ : Fin n → ℝ} (hn : 1 ≤ n)
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hα : 0 < α) (hφ : 0 < φ) (hμ : ∀ j, 0 < μ j)
    (hlawY : HasLaw Y (weibullMeasure α φ) P)
    (hlawC : ∀ j, HasLaw (C j) (expMeasure (μ j)) P) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P ↔ α = 1 := by
  constructor
  · intro hInd
    let M : ℝ := ∑ j : Fin n, μ j
    have hM_pos : 0 < M :=
      Finset.sum_pos (fun j _ ↦ hμ j) ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
    have hW_eq : ∀ y : ℝ,
        rightCensoredWeight P C y = ∏ j : Fin n, survivalFun (expMeasure (μ j)) y := by
      intro y
      let _ : ∀ j, NullSingletonClass (P.map (C j)) := fun j ↦ by
        rw [(hlawC j).map_eq]; infer_instance
      rw [rightCensoredWeight_of_noAtoms y]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [(hlawC j).map_eq]
    have hW_nonneg : ∀ y ≥ 0, rightCensoredWeight P C y = Real.exp (-M * y) := by
      intro y hy
      rw [hW_eq y,
        show (∏ j : Fin n, survivalFun (expMeasure (μ j)) y) =
          ∏ j : Fin n, Real.exp (-μ j * y) from
          Finset.prod_congr rfl fun j _ ↦ survivalFun_expMeasure_of_nonneg (hμ j) hy,
        ← Real.exp_sum]
      congr 1; simp only [M, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    let g : ℝ → ℝ := fun y ↦ weibullPDFReal α φ y * rightCensoredWeight P C y
    have hg_int : Integrable g :=
      (integrable_weibullPDFReal α φ).mono'
        ((measurable_weibullPDFReal α φ).aestronglyMeasurable.mul
          (measurable_rightCensoredWeight P C).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg
            (mul_nonneg (weibullPDFReal_nonneg α φ y) (rightCensoredWeight_nonneg P C y))]
          exact mul_le_of_le_one_right (weibullPDFReal_nonneg α φ y)
            (rightCensoredWeight_le_one P C y))
    let p : ℝ := ∫ ω, rightCensoredWeight P C (Y ω) ∂P
    have hp_eq : p = ∫ y, g y := by
      dsimp only [p, g]
      rw [← integral_map hmeasY.aemeasurable
          (measurable_rightCensoredWeight P C).aestronglyMeasurable,
        hlawY.map_eq, integral_weibullMeasure_eq]
      simp_rw [smul_eq_mul]
    have hp_pos : 0 < p := by
      rw [hp_eq, ← setIntegral_univ, setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun y ↦
          mul_nonneg (weibullPDFReal_nonneg α φ y) (rightCensoredWeight_nonneg P C y))
        hg_int.integrableOn]
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support g := by
        intro y hy
        rw [Function.mem_support, ne_eq]
        exact (mul_pos ((weibullPDFReal_pos_iff hα hφ).mpr hy)
          (by rw [hW_nonneg y hy.le]; exact Real.exp_pos _)).ne'
      exact lt_of_lt_of_le (Real.volume_Ioi ▸ ENNReal.zero_lt_top)
        (measure_mono (Set.subset_inter hsub (Set.subset_univ _)))
    have hp_lt_one : p < 1 := by
      have hsub_fn : (fun y ↦ weibullPDFReal α φ y * (1 - rightCensoredWeight P C y)) =
          fun y ↦ weibullPDFReal α φ y - g y := by ext y; simp [g, mul_sub]
      have hdiff_int :
          Integrable (fun y ↦ weibullPDFReal α φ y * (1 - rightCensoredWeight P C y)) := by
        rw [hsub_fn]; exact (integrable_weibullPDFReal α φ).sub hg_int
      have hdiff_pos : 0 < ∫ y, weibullPDFReal α φ y * (1 - rightCensoredWeight P C y) := by
        rw [← setIntegral_univ, setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun y ↦
            mul_nonneg (weibullPDFReal_nonneg α φ y)
              (sub_nonneg.mpr (rightCensoredWeight_le_one P C y))) hdiff_int.integrableOn]
        have hsub : Set.Ioi (0 : ℝ) ⊆
            Function.support (fun y ↦ weibullPDFReal α φ y * (1 - rightCensoredWeight P C y)) := by
          intro y hy
          have hy0 : 0 < y := hy
          rw [Function.mem_support, ne_eq]
          have hlt1 : rightCensoredWeight P C y < 1 := by
            rw [hW_nonneg y hy0.le, Real.exp_lt_one_iff]; nlinarith
          exact (mul_pos ((weibullPDFReal_pos_iff hα hφ).mpr hy0) (sub_pos.mpr hlt1)).ne'
        exact lt_of_lt_of_le (Real.volume_Ioi ▸ ENNReal.zero_lt_top)
          (measure_mono (Set.subset_inter hsub (Set.subset_univ _)))
      rw [hsub_fn, integral_sub (integrable_weibullPDFReal α φ) hg_int,
        integral_weibullPDFReal hα hφ, ← hp_eq] at hdiff_pos
      linarith
    have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
      ((hlawY.ae_iff measurableSet_Ioi.mem).mpr
        ((ae_pos_weibullMeasure α φ).mono fun _ h ↦ h)).mono fun _ h ↦ h.le
    have hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω := fun j ↦
      ((ae_pos_of_hasLaw_expMeasure (hlawC j)).mono fun _ h ↦ h.le)
    have hsurv_eq :=
      (survivalFun_rightReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep hnnY hnnC
        hp_pos).mpr hInd
    let f : ℝ → ℝ := fun y ↦ weibullPDFReal α φ y * Real.exp (-M * y)
    have hf_int : Integrable f := hg_int.congr (ae_of_all _ fun y ↦ by
      rcases le_or_gt y 0 with hy | hy
      · simp [f, g, weibullPDFReal_of_nonpos hy]
      · simp [f, g, hW_nonneg y hy.le])
    have htail : ∀ z ≥ 0, ∫ y in Set.Ioi z, f y =
        p * (Real.exp (-(z / φ) ^ α) * Real.exp (-M * z)) := by
      intro z hz
      have hsz := hsurv_eq z hz
      rw [survivalFun_rightReweightedMeasure_eq_setIntegral_map_div hmeasY hp_pos z,
        hlawY.map_eq] at hsz
      have hnum_eq : ∫ y in Set.Ioi z, rightCensoredWeight P C y ∂(weibullMeasure α φ) =
          ∫ y in Set.Ioi z, g y := by
        rw [← integral_indicator measurableSet_Ioi, integral_weibullMeasure_eq,
          ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Set.Ioi z <;> simp [g, hy]
      have htot_eq : ∫ y, rightCensoredWeight P C y ∂(weibullMeasure α φ) = p := by
        rw [integral_weibullMeasure_eq]
        simpa [g, smul_eq_mul] using hp_eq.symm
      rw [hnum_eq, htot_eq, div_eq_iff hp_pos.ne',
        survivalFun_weibullMeasure_of_nonneg hα hφ hz,
        show (∏ j : Fin n, survivalFun (P.map (C j)) z) = Real.exp (-M * z) by
          rw [← hW_nonneg z hz, hW_eq z]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [(hlawC j).map_eq]] at hsz
      rw [mul_comm p, ← hsz]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      dsimp only [f, g]; rw [hW_nonneg y (hz.trans (Set.mem_Ioi.mp hy).le)]
    have hode : ∀ z > 0, (1 - p) * (α / φ) * (z / φ) ^ (α - 1) = p * M := by
      intro z hz
      have hL_eq : ∀ x > 0, ∫ y in Set.Ioi x, f y = (∫ y, f y) - ∫ y in (0 : ℝ)..x, f y := by
        intro x hx
        have hcompl := integral_add_compl (s := Set.Iic x) measurableSet_Iic hf_int
        have hIic : ∫ y in Set.Iic x, f y = ∫ y in (0 : ℝ)..x, f y := by
          rw [intervalIntegral.integral_of_le hx.le, ← Iic_union_Ioc_eq_Iic hx.le,
            setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              hf_int.integrableOn hf_int.integrableOn,
            setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
              simp [f, weibullPDFReal_of_nonpos hy], zero_add]
        rw [compl_Iic] at hcompl
        linarith
      have hf_cont : ContinuousAt f z := by
        have heq : f =ᶠ[𝓝 z] fun y ↦
            ((α / φ) * (y / φ) ^ (α - 1) * Real.exp (-(y / φ) ^ α)) * Real.exp (-M * y) := by
          filter_upwards [Ioi_mem_nhds hz] with y hy
          simp [f, weibullPDFReal_of_pos hα hφ hy]
        refine ContinuousAt.congr ?_ heq.symm
        have hdiv_ne : z / φ ≠ 0 := (div_pos hz hφ).ne'
        have h1 : ContinuousAt (fun y : ℝ ↦ y / φ) z := continuousAt_id.div_const φ
        have h2 : ContinuousAt (fun y : ℝ ↦ (y / φ) ^ (α - 1)) z :=
          ContinuousAt.comp (g := fun u : ℝ ↦ u ^ (α - 1)) (f := fun y : ℝ ↦ y / φ)
            (Real.continuousAt_rpow_const (z / φ) (α - 1) (Or.inl hdiv_ne)) h1
        have h3 : ContinuousAt (fun y : ℝ ↦ (y / φ) ^ α) z :=
          ContinuousAt.comp (g := fun u : ℝ ↦ u ^ α) (f := fun y : ℝ ↦ y / φ)
            (Real.continuousAt_rpow_const (z / φ) α (Or.inl hdiv_ne)) h1
        exact (((continuousAt_const.mul h2).mul (Real.continuous_exp.continuousAt.comp h3.neg)).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
      have hd_int : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, f y) (f z) z :=
        intervalIntegral.integral_hasDerivAt_right (hf_int.intervalIntegrable (a := 0) (b := z))
          (hf_int.aestronglyMeasurable.stronglyMeasurableAtFilter) hf_cont
      have hd_L : HasDerivAt (fun x ↦ ∫ y in Set.Ioi x, f y) (-f z) z := by
        refine ((hd_int.const_sub (∫ y, f y)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
        filter_upwards [Ioi_mem_nhds hz] with x hx using hL_eq x hx
      have hd_R : HasDerivAt (fun x ↦ p * (Real.exp (-(x / φ) ^ α) * Real.exp (-M * x)))
          (p * (Real.exp (-(z / φ) ^ α) *
              (-((α / φ) * (z / φ) ^ (α - 1))) * Real.exp (-M * z) +
            Real.exp (-(z / φ) ^ α) * (Real.exp (-M * z) * (-M)))) z := by
        have hdiv_ne : z / φ ≠ 0 := (div_pos hz hφ).ne'
        have hpow : HasDerivAt (fun y : ℝ ↦ (y / φ) ^ α) ((α / φ) * (z / φ) ^ (α - 1)) z := by
          have hd := ((hasDerivAt_id z).div_const φ).rpow_const (p := α) (Or.inl hdiv_ne)
          have hmul : φ⁻¹ * α * (z / φ) ^ (α - 1) = (α / φ) * (z / φ) ^ (α - 1) := by ring
          simpa [id_eq, hmul] using hd
        have hexp2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-M * x))
            (Real.exp (-M * z) * (-M)) z := by
          simpa using ((hasDerivAt_id z).const_mul (-M)).exp
        exact (hpow.neg.exp.mul hexp2).const_mul p
      have hev : (fun x ↦ p * (Real.exp (-(x / φ) ^ α) * Real.exp (-M * x))) =ᶠ[𝓝 z]
          fun x ↦ ∫ y in Set.Ioi x, f y := by
        filter_upwards [Ioi_mem_nhds hz] with x hx using (htail x hx.le).symm
      have huniq := (hd_L.congr_of_eventuallyEq hev).unique hd_R
      dsimp only [f] at huniq
      rw [weibullPDFReal_of_pos hα hφ hz] at huniq
      have hexp_ne : Real.exp (-(z / φ) ^ α) * Real.exp (-M * z) ≠ 0 :=
        mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
      have hcancel : -((α / φ) * (z / φ) ^ (α - 1)) =
          p * (-((α / φ) * (z / φ) ^ (α - 1)) + (-M)) := by
        apply mul_right_cancel₀ hexp_ne; linarith
      linarith
    have h1 := hode φ hφ
    have h2 := hode (2 * φ) (by linarith)
    rw [div_self hφ.ne', Real.one_rpow, mul_one] at h1
    rw [show 2 * φ / φ = (2 : ℝ) by field_simp [hφ.ne']] at h2
    have hpow2 : (2 : ℝ) ^ (α - 1) = 1 := by
      apply mul_left_cancel₀ (mul_pos (sub_pos.mpr hp_lt_one) (div_pos hα hφ)).ne'
      linarith
    have hlog := congrArg Real.log hpow2
    rw [Real.log_rpow two_pos, Real.log_one] at hlog
    have hα1 : α - 1 = 0 :=
      (mul_eq_zero.mp hlog).resolve_right (Real.log_pos one_lt_two).ne'
    linarith
  · rintro rfl
    rw [weibullMeasure_one_eq_expMeasure φ] at hlawY
    exact indepFun_rightCensored_expMeasure hmeasY hmeasC hindep
      (inv_pos.mpr hφ) hμ hlawY hlawC

private lemma tendsto_log_one_sub_exp_neg_sub_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.log (1 - Real.exp (-c * t)) - Real.log t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log c)) := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub (1 : ℝ)
  have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    hderiv.tendsto_slope.congr fun u ↦ by simp [slope_def_field]
  have hct : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_const_nhds (x := c)).mul
        (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (mul_pos hc ht).ne'
  have hcomp := ((Real.continuousAt_log one_ne_zero).tendsto.comp (hslope.comp hct)).add
    (tendsto_const_nhds (x := Real.log c))
  rw [Real.log_one, zero_add] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hct_pos : 0 < c * t := mul_pos hc ht
  have hnum_pos : 0 < 1 - Real.exp (-(c * t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  dsimp only [Function.comp_apply]
  rw [Real.log_div hnum_pos.ne' hct_pos.ne', Real.log_mul hc.ne' ht.ne']; ring_nf

/-- **Subsection 5.1 (Left-Censoring Weibull--Exponential Equivalence)**: for independent
`Y ~ weibullMeasure α φ` and `C ~ expMeasure μ` (`α, φ, μ > 0`), `max (Y ω) (C ω)` and
`Set.indicator {ω | C ω ≤ Y ω} 1` are independent iff `α = 1 ∧ φ⁻¹ = μ`. -/
theorem indepFun_leftCensored_weibull_exp_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ} {α φ μ : ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C)
    (hindep : IndepFun Y C P)
    (hα : 0 < α) (hφ : 0 < φ) (hμ : 0 < μ)
    (hlawY : HasLaw Y (weibullMeasure α φ) P)
    (hlawC : HasLaw C (expMeasure μ) P) :
    IndepFun (fun ω ↦ max (Y ω) (C ω)) (Set.indicator {ω | C ω ≤ Y ω} (1 : Ω → ℝ)) P ↔
      α = 1 ∧ φ⁻¹ = μ := by
  constructor
  · intro hInd
    let _ : IsProbabilityMeasure (weibullMeasure α φ) :=
      isProbabilityMeasure_weibullMeasure hα hφ
    let _ : HasPDF Y P := hasPDF_of_hasLaw_weibullMeasure hlawY
    let _ : HasPDF C P := hasPDF_of_hasLaw_expMeasure hlawC
    have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
      ((hlawY.ae_iff measurableSet_Ioi.mem).mpr
        ((ae_pos_weibullMeasure α φ).mono fun _ h ↦ h)).mono fun _ h ↦ h.le
    have hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω :=
      (ae_pos_of_hasLaw_expMeasure hlawC).mono fun _ h ↦ h.le
    let C₁ : Fin 1 → Ω → ℝ := fun _ ↦ C
    have hind1 := iIndepFun_cons_singleton_iff.mpr hindep
    have hmeas_w : Measurable (leftCensoredWeight P C₁) :=
      Finset.measurable_prod _ fun j _ ↦ measurable_const.sub (measurable_survivalFun _)
    have hp_int : P.real {ω | C ω ≤ Y ω} =
        ∫ y, cdf (expMeasure μ) y ∂(weibullMeasure α φ) := by
      have heq_set : {ω | C ω ≤ Y ω} = {ω | leftCensoredIndicator Y C₁ ω = 1} := by
        ext ω; classical simp [C₁, Set.indicator_apply]
      rw [heq_set, ← integral_leftCensoredWeight_eq_measureReal hmeasY (fun _ ↦ hmeasC) hind1,
        ← integral_map hmeasY.aemeasurable hmeas_w.aestronglyMeasurable, hlawY.map_eq]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [leftCensoredWeight_one, survivalFun_def, sub_sub_cancel]
      change cdf (P.map C) y = cdf (expMeasure μ) y
      rw [hlawC.map_eq]
    have hcdf_int : Integrable (fun y ↦ cdf (expMeasure μ) y) (weibullMeasure α φ) :=
      (integrable_const (1 : ℝ)).mono' (monotone_cdf (expMeasure μ)).measurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (cdf_nonneg _ y)]; exact cdf_le_one _ y)
    have hpos : 0 < P.real {ω | C ω ≤ Y ω} := by
      rw [hp_int]
      have h_le : ∫ y in Set.Ioi (1 : ℝ), (1 - Real.exp (-μ)) ∂(weibullMeasure α φ) ≤
          ∫ y, cdf (expMeasure μ) y ∂(weibullMeasure α φ) := by
        refine le_trans ?_
          (setIntegral_le_integral (s := Set.Ioi (1 : ℝ)) hcdf_int
            (ae_of_all _ fun y ↦ cdf_nonneg _ y))
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hcdf_int.integrableOn measurableSet_Ioi fun y hy ↦ ?_
        have hy0 : 0 ≤ y := zero_le_one.trans (Set.mem_Ioi.mp hy).le
        rw [cdf_expMeasure_eq hμ, ite_eq_left hy0, sub_le_sub_iff_left, Real.exp_le_exp]
        nlinarith [Set.mem_Ioi.mp hy]
      rw [setIntegral_const, smul_eq_mul,
        measureReal_Ioi_weibullMeasure hα hφ zero_lt_one] at h_le
      have h1 : 0 < 1 - Real.exp (-μ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) h1) h_le
    have hlt : P.real {ω | C ω ≤ Y ω} < 1 := by
      have hsub : 1 - P.real {ω | C ω ≤ Y ω} =
          ∫ y, survivalFun (expMeasure μ) y ∂(weibullMeasure α φ) := by
        rw [hp_int]
        have h1 : (1 : ℝ) = ∫ _, (1 : ℝ) ∂(weibullMeasure α φ) := by simp
        rw [h1, ← integral_sub (integrable_const 1) hcdf_int]
        simp_rw [← survivalFun_def]
      have hsurv_int : Integrable (survivalFun (expMeasure μ)) (weibullMeasure α φ) :=
        (integrable_const (1 : ℝ)).mono' (measurable_survivalFun _).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (survivalFun_nonneg _ y)]; exact survivalFun_le_one _ y)
      have h_le : ∫ y in Set.Iic (1 : ℝ), Real.exp (-μ) ∂(weibullMeasure α φ) ≤
          ∫ y, survivalFun (expMeasure μ) y ∂(weibullMeasure α φ) := by
        refine le_trans ?_
          (setIntegral_le_integral (s := Set.Iic (1 : ℝ)) hsurv_int
            (ae_of_all _ fun y ↦ survivalFun_nonneg _ y))
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hsurv_int.integrableOn measurableSet_Iic fun y hy ↦ ?_
        by_cases hy0 : y < 0
        · rw [survivalFun_expMeasure_of_neg hμ hy0, Real.exp_le_one_iff]; linarith
        · push Not at hy0
          rw [survivalFun_expMeasure_of_nonneg hμ hy0, Real.exp_le_exp]
          nlinarith [Set.mem_Iic.mp hy]
      rw [setIntegral_const, smul_eq_mul, ← compl_Ioi,
        measureReal_compl measurableSet_Ioi,
        measureReal_Ioi_weibullMeasure hα hφ zero_lt_one, probReal_univ] at h_le
      have hpos2 : 0 < 1 - Real.exp (-(1 / φ) ^ α) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr
          (neg_lt_zero.mpr (Real.rpow_pos_of_pos (div_pos one_pos hφ) α)))
      linarith [mul_pos hpos2 (Real.exp_pos (-μ))]
    obtain ⟨β, hβ, hprh⟩ :=
      (indepFun_max_indicator_iff_exists_hasProportionalRevHazards hmeasY hmeasC
        hindep hnnY hnnC hpos hlt).mp hInd
    have hcdf_eq : ∀ t > 0, 1 - Real.exp (-μ * t) = (1 - Real.exp (-(t / φ) ^ α)) ^ β := by
      intro t ht
      have hc := hprh.cdf_eq t
      rw [hlawC.map_eq, hlawY.map_eq, cdf_expMeasure_eq hμ, ite_eq_left ht.le,
        cdf_weibullMeasure_eq hα hφ t, ite_eq_right (not_le.mpr ht)] at hc
      simpa only [neg_mul] using hc
    have hlog_eq : ∀ t > 0, Real.log (1 - Real.exp (-μ * t)) =
        β * Real.log (1 - Real.exp (-(t / φ) ^ α)) := by
      intro t ht
      have hpos_r : 0 < 1 - Real.exp (-(t / φ) ^ α) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr
          (neg_lt_zero.mpr (Real.rpow_pos_of_pos (div_pos ht hφ) α)))
      rw [hcdf_eq t ht, Real.log_rpow hpos_r]
    have hlim1 := tendsto_log_one_sub_exp_neg_sub_log hμ
    have hpow_tend : Tendsto (fun t : ℝ ↦ (t / φ) ^ α) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ (t / φ) ^ α) (𝓝 (0 : ℝ)) (𝓝 ((0 / φ) ^ α)) :=
          ((continuous_id.div_const φ).rpow_const fun _ ↦ Or.inr hα.le).tendsto 0
        rw [zero_div, Real.zero_rpow hα.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact Real.rpow_pos_of_pos (div_pos ht hφ) α
    have hlim2 : Tendsto (fun t : ℝ ↦
        β * Real.log (1 - Real.exp (-(t / φ) ^ α)) - (β * α) * Real.log t)
        (𝓝[>] (0 : ℝ)) (𝓝 (-β * α * Real.log φ)) := by
      have hcomp := ((tendsto_log_one_sub_exp_neg_sub_log one_pos).comp hpow_tend).const_mul β
      rw [Real.log_one, mul_zero] at hcomp
      have hadd := hcomp.add (tendsto_const_nhds (x := -β * α * Real.log φ))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      rw [neg_one_mul, Real.log_rpow (div_pos ht hφ), Real.log_div ht.ne' hφ.ne']
      ring
    have hlog_lim := (hlim1.sub hlim2).congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hlog_eq t ht])
    have hβα : β * α = 1 := by
      by_contra hne
      have hne' : β * α - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hm := hlog_lim.const_mul (β * α - 1)⁻¹
      rw [inv_mul_eq_div] at hm
      have hlog_conv : Tendsto Real.log (𝓝[>] (0 : ℝ))
          (𝓝 ((Real.log μ - -β * α * Real.log φ) / (β * α - 1))) :=
        hm.congr fun t ↦ by field_simp [hne']; ring
      exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ hlog_conv
    have hφμ : φ⁻¹ = μ := by
      have hzero_lim : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.log μ - -β * α * Real.log φ)) :=
        hlog_lim.congr' (Eventually.of_forall fun _ ↦ by simp [hβα])
      have heq0 : Real.log μ - -β * α * Real.log φ = 0 :=
        tendsto_nhds_unique hzero_lim tendsto_const_nhds
      rw [neg_mul, hβα] at heq0
      exact Real.log_injOn_pos (inv_pos.mpr hφ) hμ (by rw [Real.log_inv]; linarith)
    have h2 := hcdf_eq (2 / μ) (div_pos two_pos hμ)
    have hφμ' : φ * μ = 1 := by rw [← hφμ, mul_inv_cancel₀ hφ.ne']
    rw [neg_mul, mul_div_cancel₀ _ hμ.ne',
      show 2 / μ / φ = (2 : ℝ) by rw [div_div, mul_comm μ φ, hφμ', div_one]] at h2
    have h2_rpow := congrArg (fun x : ℝ ↦ x ^ α) h2
    have hbase2_pos : 0 < 1 - Real.exp (-(2 : ℝ) ^ α) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos two_pos α)))
    rw [← Real.rpow_mul hbase2_pos.le, hβα, Real.rpow_one] at h2_rpow
    have hα1 : α = 1 := by
      have he2_pos : 0 < 1 - Real.exp (-2) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have he2_lt1 : 1 - Real.exp (-2) < 1 := sub_lt_self 1 (Real.exp_pos _)
      rcases lt_trichotomy α 1 with hlt1 | rfl | hgt1
      · have h2a : (2 : ℝ) ^ α < 2 := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt1
        have hexp_lt : Real.exp (-2) < Real.exp (-(2 : ℝ) ^ α) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hrpow_gt : 1 - Real.exp (-2) < (1 - Real.exp (-2)) ^ α := by
          simpa using Real.rpow_lt_rpow_of_exponent_gt he2_pos he2_lt1 hlt1
        linarith
      · rfl
      · have h2a : 2 < (2 : ℝ) ^ α := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hgt1
        have hexp_lt : Real.exp (-(2 : ℝ) ^ α) < Real.exp (-2) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hrpow_lt : (1 - Real.exp (-2)) ^ α < 1 - Real.exp (-2) := by
          simpa using Real.rpow_lt_rpow_of_exponent_gt he2_pos he2_lt1 hgt1
        linarith
    exact ⟨hα1, hφμ⟩
  · rintro ⟨rfl, rfl⟩
    rw [weibullMeasure_one_eq_expMeasure φ] at hlawY
    let _ : HasPDF Y P := hasPDF_of_hasLaw_expMeasure hlawY
    have hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω := (ae_pos_of_hasLaw_expMeasure hlawY).mono fun _ h ↦ h.le
    have hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω := (ae_pos_of_hasLaw_expMeasure hlawC).mono fun _ h ↦ h.le
    let C₁ : Fin 1 → Ω → ℝ := fun _ ↦ C
    have hind1 := iIndepFun_cons_singleton_iff.mpr hindep
    rw [show (fun ω ↦ max (Y ω) (C ω)) = leftCensoredTime Y C₁ from
          funext fun ω ↦ (leftCensoredTime_one Y C₁ ω).symm,
        show Set.indicator {ω | C ω ≤ Y ω} (1 : Ω → ℝ) = leftCensoredIndicator Y C₁ from
          funext fun ω ↦ (leftCensoredIndicator_one Y C₁ ω).symm]
    refine indepFun_leftCensored_of_hasProportionalRevHazards
      (β := fun _ : Fin 1 ↦ (1 : ℝ)) hmeasY (fun _ ↦ hmeasC) hind1 hnnY (fun _ ↦ hnnC) fun _ ↦ ?_
    dsimp only [C₁]
    rw [hlawC.map_eq, hlawY.map_eq]
    exact HasProportionalRevHazards.refl _

end Subsection51WeibullExponential

end Papers.arxiv_2608_05428
