module

/- Source paper attribution (adapted work):
Authors: Alexander Shapiro and Yan Li.
Title: Statistical robustness and time consistency in risk averse optimization.
Source: arXiv:2611.23640 (v1), https://arxiv.org/abs/2611.23640.
Copyright © 2026 Alexander Shapiro and Yan Li.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode); provided without
  warranties per the CC BY 4.0 disclaimer of warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import Papers.arxiv_2611_23640.RiskMeasures

import Mathlib.Analysis.Convex.Between
import TauCeti.Probability.Quantile.Map

/-!
# Law Invariance, Spectral Risk Measures, and Generalized Risk Measures

This module formalizes the law-invariance, spectral, and generalized risk measure results of
Section 2 of Shapiro and Li (`arXiv:2611.23640v1`), continuing from
`Papers.arxiv_2611_23640.RiskMeasures`.

## Main declarations

* `Papers.arxiv_2611_23640.DistEquiv`, `Papers.arxiv_2611_23640.IsLawInvariantOn`,
  `Papers.arxiv_2611_23640.isLawInvariantOn_iff_exists_cdf_factor`: distributional equivalence, law
  invariance, and CDF factorization.
* `Papers.arxiv_2611_23640.stepApprox_tendsto_spectralRiskMeasure`,
  `Papers.arxiv_2611_23640.isRiskMeasureOn_spectralRiskMeasure`,
  `Papers.arxiv_2611_23640.spectralRiskMeasure_add_le_of_isRiskSpectrum`,
  `Papers.arxiv_2611_23640.isCoherentRiskOn_spectralRiskMeasure_bounded`,
  `Papers.arxiv_2611_23640.isCoherentRiskOn_spectralRiskMeasure_integrable`: step-spectrum
  convergence, risk-measure properties, and coherence of spectral risk measures.
* `Papers.arxiv_2611_23640.generalizedRiskMeasure`,
  `Papers.arxiv_2611_23640.generalizedSpectralRisk`,
  `Papers.arxiv_2611_23640.isLawInvariantOn_generalizedRiskMeasure`,
  `Papers.arxiv_2611_23640.isRiskMeasureOn_generalizedRiskMeasure`,
  `Papers.arxiv_2611_23640.generalizedRiskMeasure_singleton_dirac`,
  `Papers.arxiv_2611_23640.generalizedSpectralRisk_withDensity`: generalized risk measures unifying
  VaR and spectral risk measures.

## Source correspondence

All references are to `Non-convex-Nov16.tex` (`arXiv:2611.23640v1`):

* Distributional equivalence, law invariance, and Eq. `(2.3)` (lines 515–535):
  `Papers.arxiv_2611_23640.DistEquiv`, `Papers.arxiv_2611_23640.distEquiv_iff_cdf_eq`,
  `Papers.arxiv_2611_23640.distEquiv_iff_map_eq`, `Papers.arxiv_2611_23640.IsLawInvariantOn`,
  `Papers.arxiv_2611_23640.isLawInvariantOn_iff_exists_cdf_factor`,
  `Papers.arxiv_2611_23640.rvValueAtRisk_eq_sInf_cdf_fun`,
  `Papers.arxiv_2611_23640.rvExpectedShortfall_eq_sInf_cdf_measure`.
* Eq. `(2.4)`, Remark 2.1, Eq. `(2.5)`, and Def. 2.3 (lines 539–569):
  `Papers.arxiv_2611_23640.isLawInvariantOn_spectralRiskMeasure`,
  `Papers.arxiv_2611_23640.isRiskMeasureOn_spectralRiskMeasure`,
  `Papers.arxiv_2611_23640.spectralRiskMeasure_add_le_of_isRiskSpectrum`,
  `Papers.arxiv_2611_23640.isCoherentRiskOn_spectralRiskMeasure_bounded`,
  `Papers.arxiv_2611_23640.generalizedRiskMeasure`,
  `Papers.arxiv_2611_23640.generalizedSpectralRisk`,
  `Papers.arxiv_2611_23640.isLawInvariantOn_generalizedRiskMeasure`,
  `Papers.arxiv_2611_23640.isRiskMeasureOn_generalizedRiskMeasure`,
  `Papers.arxiv_2611_23640.generalizedRiskMeasure_singleton_dirac`,
  `Papers.arxiv_2611_23640.generalizedSpectralRisk_withDensity`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction ProbabilityTheory

namespace Papers.arxiv_2611_23640

/-! ### Distributional equivalence and law invariance (Eq. 2.3) -/

section LawInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two random variables `Z, Z' : Ω → ℝ` are **distributionally equivalent** under `P` if
`P {ω | Z ω ≤ z} = P {ω | Z' ω ≤ z}` for every `z : ℝ`. -/
@[expose]
def DistEquiv (P : Measure Ω) (Z Z' : Ω → ℝ) : Prop :=
  ∀ z : ℝ, P {ω | Z ω ≤ z} = P {ω | Z' ω ≤ z}

/-- Definitional equality for `Papers.arxiv_2611_23640.DistEquiv`. -/
lemma distEquiv_def (P : Measure Ω) (Z Z' : Ω → ℝ) :
    DistEquiv P Z Z' = (∀ z : ℝ, P {ω | Z ω ≤ z} = P {ω | Z' ω ≤ z}) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.DistEquiv`. -/
@[simp, grind =] lemma distEquiv_iff {P : Measure Ω} {Z Z' : Ω → ℝ} :
    DistEquiv P Z Z' ↔ ∀ z : ℝ, P {ω | Z ω ≤ z} = P {ω | Z' ω ≤ z} := by rfl

/-- Reflexivity of distributional equivalence. -/
theorem distEquiv_refl (P : Measure Ω) (Z : Ω → ℝ) : DistEquiv P Z Z := fun _ ↦ rfl

/-- Symmetry of distributional equivalence. -/
theorem distEquiv_symm {P : Measure Ω} {Z Z' : Ω → ℝ} (h : DistEquiv P Z Z') :
    DistEquiv P Z' Z := fun z ↦ (h z).symm

/-- Transitivity of distributional equivalence. -/
theorem distEquiv_trans {P : Measure Ω} {Z₁ Z₂ Z₃ : Ω → ℝ}
    (h₁₂ : DistEquiv P Z₁ Z₂) (h₂₃ : DistEquiv P Z₂ Z₃) :
    DistEquiv P Z₁ Z₃ := fun z ↦ (h₁₂ z).trans (h₂₃ z)

/-- For measurable `Z, Z'` on a probability space, `DistEquiv P Z Z'` holds iff
`cdf (P.map Z) = cdf (P.map Z')`. -/
theorem distEquiv_iff_cdf_eq {P : Measure Ω} [IsProbabilityMeasure P] {Z Z' : Ω → ℝ}
    (hZ : Measurable Z) (hZ' : Measurable Z') :
    DistEquiv P Z Z' ↔ cdf (P.map Z) = cdf (P.map Z') := by
  constructor
  · intro h
    ext z
    rw [Measure.cdf_map P Z hZ.aemeasurable, Measure.cdf_map P Z' hZ'.aemeasurable,
      Measure.real, Measure.real]
    exact congrArg ENNReal.toReal (h z)
  · intro h z
    have hc := congrArg (fun F : StieltjesFunction ℝ ↦ F z) h
    rw [Measure.cdf_map P Z hZ.aemeasurable, Measure.cdf_map P Z' hZ'.aemeasurable,
      Measure.real, Measure.real] at hc
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp hc

/-- For measurable `Z, Z'` on a probability space, `DistEquiv P Z Z'` holds iff
`P.map Z = P.map Z'`. -/
theorem distEquiv_iff_map_eq {P : Measure Ω} [IsProbabilityMeasure P] {Z Z' : Ω → ℝ}
    (hZ : Measurable Z) (hZ' : Measurable Z') :
    DistEquiv P Z Z' ↔ P.map Z = P.map Z' :=
  (distEquiv_iff_cdf_eq hZ hZ').trans (Measure.cdf_eq_iff (P.map Z) (P.map Z'))

/-- A functional `R` on `Z` is **law invariant** under `P` if `R f = R g` whenever `f, g ∈ Z`
are distributionally equivalent under `P`. -/
@[expose]
def IsLawInvariantOn (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ Z, ∀ g ∈ Z, DistEquiv P f g → R f = R g

/-- Definitional equality for `Papers.arxiv_2611_23640.IsLawInvariantOn`. -/
lemma isLawInvariantOn_def (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) :
    IsLawInvariantOn P Z R = (∀ f ∈ Z, ∀ g ∈ Z, DistEquiv P f g → R f = R g) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsLawInvariantOn`. -/
@[simp, grind =] lemma isLawInvariantOn_iff {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} :
    IsLawInvariantOn P Z R ↔ ∀ f ∈ Z, ∀ g ∈ Z, DistEquiv P f g → R f = R g := by rfl

/-- Applying law invariance to two distributionally equivalent elements of `Z`. -/
lemma IsLawInvariantOn.eq_of_distEquiv {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsLawInvariantOn P Z R) {f g : Ω → ℝ}
    (hf : f ∈ Z) (hg : g ∈ Z) (heq : DistEquiv P f g) : R f = R g := h f hf g hg heq

/-- **CDF factorization (Eq. 2.3)**: `R` is law invariant on a risk space `Z` iff `R` factors
through the cumulative distribution function `f ↦ (cdf (P.map f) : ℝ → ℝ)`. -/
theorem isLawInvariantOn_iff_exists_cdf_factor {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Submodule ℝ (Ω → ℝ)} (hZ : ∀ f ∈ Z, Measurable f) (R : (Ω → ℝ) → ℝ) :
    IsLawInvariantOn P Z R ↔
      ∃ ρ : (ℝ → ℝ) → ℝ, ∀ f ∈ Z, R f = ρ (cdf (P.map f)) := by
  classical
  constructor
  · intro hlaw
    refine ⟨fun ϕ ↦
        if h : ∃ f ∈ Z, (cdf (P.map f) : ℝ → ℝ) = ϕ then R h.choose else 0,
      fun f hf ↦ ?_⟩
    have hex : ∃ g ∈ Z, (cdf (P.map g) : ℝ → ℝ) = (cdf (P.map f) : ℝ → ℝ) :=
      ⟨f, hf, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    have hg : hex.choose ∈ Z := hex.choose_spec.1
    have hcdf : cdf (P.map hex.choose) = cdf (P.map f) := by
      ext z; exact congrFun hex.choose_spec.2 z
    exact (hlaw _ hg _ hf ((distEquiv_iff_cdf_eq (hZ _ hg) (hZ f hf)).mpr hcdf)).symm
  · rintro ⟨ρ, hρ⟩ f hf g hg hde
    rw [hρ f hf, hρ g hg, (distEquiv_iff_cdf_eq (hZ f hf) (hZ g hg)).mp hde]

/-- Value-at-Risk is law invariant on all measurable random variables. -/
theorem isLawInvariantOn_rvValueAtRisk (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ) :
    IsLawInvariantOn P (measurableRiskSpace Ω) (rvValueAtRisk P (1 - α)) := by
  intro f hf g hg hde
  rw [rvValueAtRisk_eq_quantile, rvValueAtRisk_eq_quantile,
    (distEquiv_iff_map_eq hf hg).mp hde]

/-- Explicit CDF factorization formula for Value-at-Risk (lines 532–534). -/
theorem rvValueAtRisk_eq_sInf_cdf_fun (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    rvValueAtRisk P (1 - α) Z =
      (fun ϕ : ℝ → ℝ ↦ sInf {z : ℝ | 1 - α ≤ ϕ z}) (cdf (P.map Z)) :=
  rvValueAtRisk_eq_sInf_cdf P α Z

/-- Average Value-at-Risk is law invariant on `L¹(P)`. -/
theorem isLawInvariantOn_rvExpectedShortfall (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ) :
    IsLawInvariantOn P (integrableRiskSpace P) (rvExpectedShortfall P (1 - α)) := by
  intro f hf g hg hde
  rw [rvExpectedShortfall_apply, rvExpectedShortfall_apply,
    (distEquiv_iff_map_eq hf.1 hg.1).mp hde]

/-- Explicit CDF-Stieltjes integral factorization formula for Average Value-at-Risk
(lines 527–531). -/
theorem rvExpectedShortfall_eq_sInf_cdf_measure {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    rvExpectedShortfall P (1 - α) Z =
      sInf (Set.range fun τ : ℝ ↦
        τ + α⁻¹ * ∫ z, max (z - τ) 0 ∂(cdf (P.map Z)).measure) := by
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  rw [rvExpectedShortfall_eq_sInf hα hZ]
  congr 1; ext y
  simp only [Set.mem_range, measure_cdf (P.map Z)]
  constructor <;> rintro ⟨τ, rfl⟩ <;> refine ⟨τ, ?_⟩
  · rw [integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  · rw [integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

end LawInvariance

/-! ### Spectral and generalized risk measures (Eqs. 2.4–2.5) -/

section SpectralAndGeneralized

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isProbabilityMeasure_map_of_measurable (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) : IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

private lemma ae_Icc_map_of_abs_le (P : Measure Ω) {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    ∀ᵐ x ∂(P.map f), x ∈ Set.Icc (-B) B := by
  have hae : ∀ᵐ x ∂(P.map f), -B ≤ x ∧ x ≤ B := by
    rw [ae_map_iff hf.aemeasurable measurableSet_Icc]
    exact ae_of_all P fun ω ↦ abs_le.mp (hB ω)
  exact hae

private lemma neg_bound_le_of_mem_cdf_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-B) B)
    {x : ℝ} (hx : x ∈ {x : ℝ | 1 ≤ cdf μ x}) :
    -B ≤ x := by
  have hx1 : 1 ≤ cdf μ x := hx
  by_contra hlt
  have h0 : cdf μ x = 0 :=
    Measure.cdf_eq_zero_of_ae_lt μ (hae.mono fun _ hy ↦ (not_le.mp hlt).trans_le hy.1)
  linarith

private lemma quantile_bound_of_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, |(P.map f).quantile τ| ≤ B := by
  have _ := isProbabilityMeasure_map_of_measurable P hf
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hB ω)
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
  · rw [Measure.quantile_of_nonpos _ le_rfl, abs_zero]; exact hB0
  have hae : ∀ᵐ x ∂(P.map f), x ∈ Set.Icc (-B) B := ae_Icc_map_of_abs_le P hf hB
  rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
  · have hcdfB : cdf (P.map f) B = 1 :=
      Measure.cdf_eq_one_of_ae_le (P.map f) (hae.mono fun _ hx ↦ hx.2)
    have hne : {x : ℝ | 1 ≤ cdf (P.map f) x}.Nonempty := ⟨B, hcdfB.ge⟩
    have hbdd : BddBelow {x : ℝ | 1 ≤ cdf (P.map f) x} :=
      ⟨-B, fun _ hx ↦ neg_bound_le_of_mem_cdf_one hae hx⟩
    rw [Measure.quantile_def, abs_le]
    exact ⟨le_csInf hne fun _ hx ↦ neg_bound_le_of_mem_cdf_one hae hx, csInf_le hbdd hcdfB.ge⟩
  · exact abs_le.mpr (ordConnected_Icc.quantile_mem hae hτ0 hτ1)

private lemma integrableOn_spectrum_mul_quantile_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo (0 : ℝ) 1)) {f : Ω → ℝ}
    (hf : f ∈ boundedMeasurableRiskSpace Ω) :
    IntegrableOn (fun t ↦ σ t * (P.map f).quantile t) (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨hf_meas, B, hB⟩ := hf
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hB ω)
  have hq_meas : Measurable (P.map f).quantile := Measure.measurable_quantile (P.map f)
  refine (hσ.norm.const_mul B).mono'
    (hσ.aestronglyMeasurable.mul hq_meas.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  rw [norm_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using
      quantile_bound_of_abs_le hf_meas hB t ⟨ht.1.le, ht.2.le⟩)
    (norm_nonneg _)

/-- Every spectral risk measure `Z ↦ spectralRiskMeasure σ (P.map Z)` is law invariant on any
space of measurable random variables. -/
theorem isLawInvariantOn_spectralRiskMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (σ : ℝ → ℝ) {Z : Submodule ℝ (Ω → ℝ)} (hZ : ∀ f ∈ Z, Measurable f) :
    IsLawInvariantOn P Z (fun f ↦ spectralRiskMeasure σ (P.map f)) := by
  intro f hf g hg hde
  dsimp only
  rw [(distEquiv_iff_map_eq (hZ f hf) (hZ g hg)).mp hde]

/-- Spectral risk measures with nonnegative integrable density `σ` on `(0, 1)` satisfy `(A1)` on
bounded measurable random variables. -/
theorem isMonotoneOn_spectralRiskMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ σ t)
    (hσ_int : IntegrableOn σ (Set.Ioo (0 : ℝ) 1)) :
    IsMonotoneOn P (boundedMeasurableRiskSpace Ω)
      (fun f ↦ spectralRiskMeasure σ (P.map f)) := by
  intro f hf g hg hle
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  have _ := isProbabilityMeasure_map_of_measurable P hg.1
  exact spectralRiskMeasure_mono_of_cdf_le hσ_nonneg
    (integrableOn_spectrum_mul_quantile_of_bdd hσ_int hg)
    (integrableOn_spectrum_mul_quantile_of_bdd hσ_int hf)
    (cdf_map_le_of_ae_le hf.1 hg.1 hle)

/-- Spectral risk measures with normalized integrable density `σ` on `(0, 1)` satisfy `(A2)` on
bounded measurable random variables. -/
theorem isTransEquivOn_spectralRiskMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ_int : IntegrableOn σ (Set.Ioo (0 : ℝ) 1))
    (hσ_one : ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1) :
    IsTransEquivOn (boundedMeasurableRiskSpace Ω)
      (fun f ↦ spectralRiskMeasure σ (P.map f)) := by
  intro f hf c
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  dsimp only
  rw [map_add_const_eq P hf.1 c, spectralRiskMeasure_map_add_const hσ_one
    (integrableOn_spectrum_mul_quantile_of_bdd hσ_int hf) c]

/-- Every spectral risk measure satisfies positive homogeneity `(A3)` on all measurable
functions. -/
theorem isPosHomOn_spectralRiskMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (σ : ℝ → ℝ) :
    IsPosHomOn (measurableRiskSpace Ω) (fun f ↦ spectralRiskMeasure σ (P.map f)) := by
  intro f hf c hc
  have _ := isProbabilityMeasure_map_of_measurable P hf
  dsimp only
  rw [map_const_smul_eq P hf c, spectralRiskMeasure_map_const_mul σ (P.map f) hc]

/-- A spectral risk measure with nonnegative density integrating to `1` on `(0, 1)` is a risk
measure on bounded measurable random variables. -/
theorem isRiskMeasureOn_spectralRiskMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ σ t)
    (hσ_one : ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1) :
    IsRiskMeasureOn P (boundedMeasurableRiskSpace Ω)
      (fun f ↦ spectralRiskMeasure σ (P.map f)) :=
  ⟨isMonotoneOn_spectralRiskMeasure P hσ_nonneg (integrable_of_integral_eq_one hσ_one),
    isTransEquivOn_spectralRiskMeasure P (integrable_of_integral_eq_one hσ_one) hσ_one⟩

/-- Uniform step-spectrum approximations of a risk spectrum `σ` converge in spectral risk
measure value to `spectralRiskMeasure σ μ` whenever `u ↦ σ u * μ.quantile u` is integrable on
`(0, 1)`. -/
theorem stepApprox_tendsto_spectralRiskMeasure {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    {μ : Measure ℝ} (hμ : IntegrableOn (fun u ↦ σ u * μ.quantile u) (Set.Ioo (0 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦
        spectralRiskMeasure
          (stepSpectrum (fun k : Fin (N + 2) ↦ (k.1 : ℝ) / ((N : ℝ) + 1))
            (fun i : Fin (N + 1) ↦ σ ((i.1 : ℝ) / ((N : ℝ) + 1)))) μ)
      atTop (𝓝 (spectralRiskMeasure σ μ)) := by
  let tN : (N : ℕ) → Fin (N + 2) → ℝ := fun N k ↦ (k.1 : ℝ) / ((N : ℝ) + 1)
  let σN : (N : ℕ) → Fin (N + 1) → ℝ := fun N i ↦ σ ((i.1 : ℝ) / ((N : ℝ) + 1))
  have htN_strict : ∀ N, StrictMono (tN N) := fun N i j hij ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
  have htN1 : ∀ N, tN N (Fin.last (N + 1)) = 1 := fun N ↦ by
    simp only [tN, Fin.val_last, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)
  have hstep_le : ∀ N, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ stepSpectrum (tN N) (σN N) u ∧ stepSpectrum (tN N) (σN N) u ≤ σ u := by
    intro N u hu
    let m : ℕ := Nat.floor (u * ((N : ℝ) + 1))
    have hm_nonneg : 0 ≤ u * ((N : ℝ) + 1) := mul_nonneg hu.1.le (by positivity)
    have hm_lt : m < N + 1 := by
      have h1 : (m : ℝ) ≤ u * ((N : ℝ) + 1) := Nat.floor_le hm_nonneg
      have h2 : u * ((N : ℝ) + 1) < (N : ℝ) + 1 := by nlinarith [hu.2]
      exact_mod_cast h1.trans_lt h2
    let i : Fin (N + 1) := ⟨m, hm_lt⟩
    have hi_mem : u ∈ Set.Ico (tN N i.castSucc) (tN N i.succ) := by
      refine ⟨(div_le_iff₀ (by positivity)).mpr (Nat.floor_le hm_nonneg),
        (lt_div_iff₀ (by positivity)).mpr ?_⟩
      simpa [i, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (u * ((N : ℝ) + 1))
    rw [stepSpectrum_eq_of_mem_Ico (htN_strict N) (htN1 N) (σN N) hi_mem]
    have hi0 : 0 ≤ (i.1 : ℝ) / ((N : ℝ) + 1) := by positivity
    have hi1 : (i.1 : ℝ) / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hm_lt
    exact ⟨hσ.nonneg _ ⟨hi0, hi1⟩,
      hσ.monotoneOn ⟨hi0, hi1⟩ ⟨hu.1.le, hu.2⟩ hi_mem.1⟩
  have hae_cont : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ContinuousAt σ u ∧ u ∈ Set.Ioo (0 : ℝ) 1 := by
    have hct : {u | u ∈ Set.Ioo (0 : ℝ) 1 ∧
        ¬ ContinuousWithinAt σ (Set.Ioo (0 : ℝ) 1) u}.Countable :=
      (hσ.monotoneOn.mono Set.Ioo_subset_Ico_self).countable_not_continuousWithinAt
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hct.ae_notMem volume] with u hnot hu
    refine ⟨?_, hu⟩
    have hcw : ContinuousWithinAt σ (Set.Ioo (0 : ℝ) 1) u := by
      by_contra hc; exact hnot ⟨hu, hc⟩
    exact hcw.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  have h_meas : ∀ N,
      AEStronglyMeasurable (fun u ↦ stepSpectrum (tN N) (σN N) u * μ.quantile u)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun N ↦ by
    have hstep_meas : Measurable (stepSpectrum (tN N) (σN N)) := by
      rw [stepSpectrum_def]
      refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
      exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico
    exact (hstep_meas.mul (Measure.measurable_quantile μ)).aestronglyMeasurable
  have h_bound : ∀ N, ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖stepSpectrum (tN N) (σN N) u * μ.quantile u‖ ≤
        ‖σ u * μ.quantile u‖ := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hle := hstep_le N u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hle.1, abs_of_nonneg (hσ.nonneg_of_mem_Ioo hu)]
    exact mul_le_mul_of_nonneg_right hle.2 (abs_nonneg _)
  have h_lim : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun N ↦ stepSpectrum (tN N) (σN N) u * μ.quantile u) atTop
        (𝓝 (σ u * μ.quantile u)) := by
    filter_upwards [hae_cont] with u ⟨hcu, hu⟩
    refine Tendsto.mul ?_ tendsto_const_nhds
    have harg :
        Tendsto (fun N : ℕ ↦ ((Nat.floor (u * ((N : ℝ) + 1)) : ℕ) : ℝ) / ((N : ℝ) + 1))
          atTop (𝓝 u) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun N : ℕ ↦ u - 1 / ((N : ℝ) + 1)) ?_ tendsto_const_nhds ?_ ?_
      · have h0 : Tendsto (fun N : ℕ ↦ u - 1 / ((N : ℝ) + 1)) atTop (𝓝 (u - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
        simpa using h0
      · intro N
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h1 : u * ((N : ℝ) + 1) - 1 < (Nat.floor (u * ((N : ℝ) + 1)) : ℝ) :=
          Nat.sub_one_lt_floor _
        rw [le_div_iff₀ hposN, sub_mul, one_div, inv_mul_cancel₀ hposN.ne']
        exact h1.le
      · intro N
        exact (div_le_iff₀ (by positivity)).mpr
          (Nat.floor_le (mul_nonneg hu.1.le (by positivity)))
    have heq_step : (fun N : ℕ ↦ stepSpectrum (tN N) (σN N) u) =
        fun N : ℕ ↦ σ ((Nat.floor (u * ((N : ℝ) + 1)) : ℝ) / ((N : ℝ) + 1)) := by
      ext N
      have hm_lt : Nat.floor (u * ((N : ℝ) + 1)) < N + 1 := by
        have h1 : (Nat.floor (u * ((N : ℝ) + 1)) : ℝ) ≤ u * ((N : ℝ) + 1) :=
          Nat.floor_le (mul_nonneg hu.1.le (by positivity))
        exact_mod_cast h1.trans_lt (by nlinarith [hu.2] : u * ((N : ℝ) + 1) < (N : ℝ) + 1)
      let i : Fin (N + 1) := ⟨Nat.floor (u * ((N : ℝ) + 1)), hm_lt⟩
      have hi_mem : u ∈ Set.Ico (tN N i.castSucc) (tN N i.succ) := by
        refine ⟨(div_le_iff₀ (by positivity)).mpr
            (Nat.floor_le (mul_nonneg hu.1.le (by positivity))),
          (lt_div_iff₀ (by positivity)).mpr ?_⟩
        simpa [i, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (u * ((N : ℝ) + 1))
      exact stepSpectrum_eq_of_mem_Ico (htN_strict N) (htN1 N) (σN N) hi_mem
    rw [heq_step]
    exact hcu.tendsto.comp harg
  simpa only [spectralRiskMeasure_apply] using
    tendsto_integral_of_dominated_convergence (fun u ↦ ‖σ u * μ.quantile u‖)
      h_meas hμ.norm h_bound h_lim

/-- **Subadditivity of spectral risk measures** with a risk spectrum `IsRiskSpectrum σ`
(Acerbi 2002): for integrable measurable `X, Y` whose spectrum-weighted quantiles are integrable
on `(0, 1)`, `spectralRiskMeasure σ (P.map (X + Y)) ≤ spectralRiskMeasure σ (P.map X) +
spectralRiskMeasure σ (P.map Y)`. -/
theorem spectralRiskMeasure_add_le_of_isRiskSpectrum {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hX_int : Integrable X P)
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    (hX_q : IntegrableOn (fun u ↦ σ u * (P.map X).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hY_q : IntegrableOn (fun u ↦ σ u * (P.map Y).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hXY_q : IntegrableOn (fun u ↦ σ u * (P.map (X + Y)).quantile u) (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure σ (P.map (X + Y)) ≤
      spectralRiskMeasure σ (P.map X) + spectralRiskMeasure σ (P.map Y) := by
  have _ := isProbabilityMeasure_map_of_measurable P hX_meas
  have _ := isProbabilityMeasure_map_of_measurable P hY_meas
  have _ := isProbabilityMeasure_map_of_measurable P (hX_meas.add hY_meas)
  have hqX : IntegrableOn (P.map X).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff _).mpr
      ((integrable_map_measure aestronglyMeasurable_id hX_meas.aemeasurable).mpr hX_int)
  have hqY : IntegrableOn (P.map Y).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff _).mpr
      ((integrable_map_measure aestronglyMeasurable_id hY_meas.aemeasurable).mpr hY_int)
  have hqXY : IntegrableOn (P.map (X + Y)).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff _).mpr
      ((integrable_map_measure aestronglyMeasurable_id (hX_meas.add hY_meas).aemeasurable).mpr
        (hX_int.add hY_int))
  have h_le_N : ∀ N : ℕ,
      let tN : Fin (N + 2) → ℝ := fun k ↦ (k.1 : ℝ) / ((N : ℝ) + 1)
      let σN : Fin (N + 1) → ℝ := fun i ↦ σ ((i.1 : ℝ) / ((N : ℝ) + 1))
      spectralRiskMeasure (stepSpectrum tN σN) (P.map (X + Y)) ≤
        spectralRiskMeasure (stepSpectrum tN σN) (P.map X) +
          spectralRiskMeasure (stepSpectrum tN σN) (P.map Y) := by
    intro N tN σN
    have ht_strict : StrictMono tN := fun i j hij ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
    have ht0 : tN 0 = 0 := by simp [tN]
    have ht1 : tN (Fin.last (N + 1)) = 1 := by
      simp only [tN, Fin.val_last, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    have ht_lt : ∀ j : Fin (N + 1), tN j.castSucc < 1 :=
      fun j ↦ ht1 ▸ ht_strict (Fin.castSucc_lt_last j)
    have hσN_nonneg : ∀ i, 0 ≤ σN i := fun i ↦
      hσ.nonneg _ ⟨by positivity, ht_lt i⟩
    have hσN_mono : Monotone σN := fun i j hij ↦
      hσ.monotoneOn ⟨by positivity, ht_lt i⟩ ⟨by positivity, ht_lt j⟩
        (ht_strict.monotone (Fin.castSucc_le_castSucc_iff.mpr hij))
    rw [spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht_strict ht0 ht1 σN hqXY,
      spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht_strict ht0 ht1 σN hqX,
      spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht_strict ht0 ht1 σN hqY,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (kusuokaWeight_nonneg ht_lt hσN_nonneg hσN_mono j)
    rcases (show 0 ≤ tN j.castSucc by positivity).eq_or_lt with h0 | hpos
    · have hid_add : ∫ x : ℝ, x ∂(P.map (X + Y)) = ∫ ω, (X + Y) ω ∂P :=
        integral_map (hX_meas.add hY_meas).aemeasurable (by fun_prop)
      have hid_X : ∫ x : ℝ, x ∂(P.map X) = ∫ ω, X ω ∂P :=
        integral_map hX_meas.aemeasurable (by fun_prop)
      have hid_Y : ∫ x : ℝ, x ∂(P.map Y) = ∫ ω, Y ω ∂P :=
        integral_map hY_meas.aemeasurable (by fun_prop)
      rw [← h0, expectedShortfall_zero, expectedShortfall_zero, expectedShortfall_zero,
        hid_add, hid_X, hid_Y]
      simp only [Pi.add_apply, integral_add hX_int hY_int, le_rfl]
    · simp_rw [← rvExpectedShortfall_apply]
      exact rvExpectedShortfall_add_le ⟨hpos, ht_lt j⟩ hX_int hY_int
  exact le_of_tendsto_of_tendsto' (stepApprox_tendsto_spectralRiskMeasure hσ hXY_q)
    ((stepApprox_tendsto_spectralRiskMeasure hσ hX_q).add
      (stepApprox_tendsto_spectralRiskMeasure hσ hY_q)) h_le_N

/-- Every spectral risk measure with a risk spectrum `IsRiskSpectrum σ` is coherent on bounded
measurable random variables (`boundedMeasurableRiskSpace Ω`). -/
theorem isCoherentRiskOn_spectralRiskMeasure_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    IsCoherentRiskOn P (boundedMeasurableRiskSpace Ω)
      (fun f ↦ spectralRiskMeasure σ (P.map f)) := by
  have hrm : IsRiskMeasureOn P (boundedMeasurableRiskSpace Ω)
      (fun f ↦ spectralRiskMeasure σ (P.map f)) :=
    isRiskMeasureOn_spectralRiskMeasure P (fun _ ht ↦ hσ.nonneg_of_mem_Ioo ht)
      hσ.setIntegral_eq_one
  have hpos : IsPosHomOn (boundedMeasurableRiskSpace Ω)
      (fun f ↦ spectralRiskMeasure σ (P.map f)) :=
    fun f hf c hc ↦ isPosHomOn_spectralRiskMeasure P σ f hf.1 c hc
  refine ⟨hrm, hpos, (isConvexOn_iff_subadditive_of_posHom hpos).mpr fun f hf g hg ↦ ?_⟩
  have hX_int : Integrable f P := .of_bound hf.1.aestronglyMeasurable hf.2.choose
    (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hf.2.choose_spec ω)
  have hY_int : Integrable g P := .of_bound hg.1.aestronglyMeasurable hg.2.choose
    (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hg.2.choose_spec ω)
  exact spectralRiskMeasure_add_le_of_isRiskSpectrum hσ hf.1 hX_int hg.1 hY_int
    (integrableOn_spectrum_mul_quantile_of_bdd hσ.integrableOn hf)
    (integrableOn_spectrum_mul_quantile_of_bdd hσ.integrableOn hg)
    (integrableOn_spectrum_mul_quantile_of_bdd hσ.integrableOn
      ((boundedMeasurableRiskSpace Ω).add_mem hf hg))

/-- Every spectral risk measure with a bounded risk spectrum `IsRiskSpectrum σ` is coherent on
`L¹(P)` (`integrableRiskSpace P`). -/
theorem isCoherentRiskOn_spectralRiskMeasure_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    {C : ℝ} (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, σ t ≤ C) :
    IsCoherentRiskOn P (integrableRiskSpace P)
      (fun f ↦ spectralRiskMeasure σ (P.map f)) := by
  have hint_q : ∀ f ∈ integrableRiskSpace P,
      IntegrableOn (fun t ↦ σ t * (P.map f).quantile t) (Set.Ioo (0 : ℝ) 1) := by
    intro f hf
    have _ := isProbabilityMeasure_map_of_measurable P hf.1
    have hqf : IntegrableOn (P.map f).quantile (Set.Ioo (0 : ℝ) 1) :=
      (Measure.integrableOn_quantile_iff _).mpr
        ((integrable_map_measure aestronglyMeasurable_id hf.1.aemeasurable).mpr hf.2)
    have hC0 : 0 ≤ C :=
      (hσ.nonneg 0 ⟨le_rfl, zero_lt_one⟩).trans (hC 0 ⟨le_rfl, zero_lt_one⟩)
    refine (hqf.norm.const_mul C).mono'
      (hσ.integrableOn.aestronglyMeasurable.mul
        (Measure.measurable_quantile _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hσ.nonneg_of_mem_Ioo ht)]
    exact mul_le_mul_of_nonneg_right (hC t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
  have hpos : IsPosHomOn (integrableRiskSpace P) (fun f ↦ spectralRiskMeasure σ (P.map f)) :=
    fun f hf c hc ↦ isPosHomOn_spectralRiskMeasure P σ f hf.1 c hc
  refine ⟨⟨fun f hf g hg hle ↦ ?_, fun f hf c ↦ ?_⟩, hpos,
    (isConvexOn_iff_subadditive_of_posHom hpos).mpr fun f hf g hg ↦ ?_⟩
  · have _ := isProbabilityMeasure_map_of_measurable P hf.1
    have _ := isProbabilityMeasure_map_of_measurable P hg.1
    exact spectralRiskMeasure_mono_of_cdf_le (fun _ ht ↦ hσ.nonneg_of_mem_Ioo ht)
      (hint_q g hg) (hint_q f hf) (cdf_map_le_of_ae_le hf.1 hg.1 hle)
  · have _ := isProbabilityMeasure_map_of_measurable P hf.1
    dsimp only
    rw [map_add_const_eq P hf.1 c,
      spectralRiskMeasure_map_add_const hσ.setIntegral_eq_one (hint_q f hf) c]
  · exact spectralRiskMeasure_add_le_of_isRiskSpectrum hσ hf.1 hf.2 hg.1 hg.2
      (hint_q f hf) (hint_q g hg) (hint_q _ ((integrableRiskSpace P).add_mem hf hg))

/-- **Generalized risk measure** (Eq. 2.5, Definition `def-genrisk`):
`sSup {∫ τ in Icc 0 1, (P.map Z).quantile τ ∂μ | μ ∈ M}`. -/
@[expose]
noncomputable def generalizedRiskMeasure
    (M : Set (Measure ℝ)) (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  sSup ((fun μ : Measure ℝ ↦ ∫ τ in Set.Icc (0 : ℝ) 1, (P.map Z).quantile τ ∂μ) '' M)

/-- Definitional equality for `Papers.arxiv_2611_23640.generalizedRiskMeasure`. -/
lemma generalizedRiskMeasure_def (M : Set (Measure ℝ)) (P : Measure Ω) :
    generalizedRiskMeasure M P = fun Z ↦ sSup (Set.image (fun μ : Measure ℝ ↦
      ∫ τ in Set.Icc (0 : ℝ) 1, (P.map Z).quantile τ ∂μ) M) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2611_23640.generalizedRiskMeasure`. -/
@[simp, grind =] lemma generalizedRiskMeasure_apply (M : Set (Measure ℝ)) (P : Measure Ω)
    (Z : Ω → ℝ) :
    generalizedRiskMeasure M P Z = sSup (Set.image (fun μ : Measure ℝ ↦
      ∫ τ in Set.Icc (0 : ℝ) 1, (P.map Z).quantile τ ∂μ) M) := rfl

/-- **Generalized spectral risk measure** (Def. 2.3): the singleton case
`M = {μ}` of `generalizedRiskMeasure`. -/
@[expose]
noncomputable def generalizedSpectralRisk
    (μ : Measure ℝ) (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  generalizedRiskMeasure {μ} P Z

/-- Definitional equality for `Papers.arxiv_2611_23640.generalizedSpectralRisk`. -/
lemma generalizedSpectralRisk_def (μ : Measure ℝ) (P : Measure Ω) :
    generalizedSpectralRisk μ P = generalizedRiskMeasure {μ} P := rfl

/-- Pointwise evaluation of `Papers.arxiv_2611_23640.generalizedSpectralRisk`. -/
@[simp, grind =]
lemma generalizedSpectralRisk_apply (μ : Measure ℝ) (P : Measure Ω) (Z : Ω → ℝ) :
    generalizedSpectralRisk μ P Z = generalizedRiskMeasure {μ} P Z := rfl

/-- Explicit integral formula for `generalizedSpectralRisk`. -/
theorem generalizedSpectralRisk_eq_setIntegral
    (μ : Measure ℝ) (P : Measure Ω) (Z : Ω → ℝ) :
    generalizedSpectralRisk μ P Z =
      ∫ τ in Set.Icc (0 : ℝ) 1, (P.map Z).quantile τ ∂μ := by
  rw [generalizedSpectralRisk_apply, generalizedRiskMeasure_apply,
    Set.image_singleton, csSup_singleton]

/-- Every generalized risk measure is law invariant on all measurable random variables. -/
theorem isLawInvariantOn_generalizedRiskMeasure (M : Set (Measure ℝ)) (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Submodule ℝ (Ω → ℝ)} (hZ : ∀ f ∈ Z, Measurable f) :
    IsLawInvariantOn P Z (generalizedRiskMeasure M P) := by
  intro f hf g hg hde
  rw [generalizedRiskMeasure_apply, generalizedRiskMeasure_apply,
    (distEquiv_iff_map_eq (hZ f hf) (hZ g hg)).mp hde]

private lemma csInf_image_orderIso (e : ℝ ≃o ℝ)
    {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    sInf (e '' S) = e (sInf S) := by
  have hbdd_im : BddBelow (e '' S) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨e b, by rintro _ ⟨s, hs, rfl⟩; exact e.monotone (hb hs)⟩
  refine le_antisymm ?_ (le_csInf (hne.image e) (by
    rintro _ ⟨s, hs, rfl⟩; exact e.monotone (csInf_le hbdd hs)))
  rw [← e.symm_apply_le]
  exact le_csInf hne fun s hs ↦ e.symm_apply_le.mpr (csInf_le hbdd_im ⟨s, hs, rfl⟩)

private lemma csSup_image_orderIso (e : ℝ ≃o ℝ)
    {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup (e '' S) = e (sSup S) := by
  have hbdd_im : BddAbove (e '' S) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨e b, by rintro _ ⟨s, hs, rfl⟩; exact e.monotone (hb hs)⟩
  refine le_antisymm (csSup_le (hne.image e) (by
    rintro _ ⟨s, hs, rfl⟩; exact e.monotone (le_csSup hbdd hs))) ?_
  rw [← e.le_symm_apply]
  exact csSup_le hne fun s hs ↦ e.le_symm_apply.mpr (le_csSup hbdd_im ⟨s, hs, rfl⟩)

private lemma ae_ne_zero_of_Ioc_compl_zero {μ : Measure ℝ}
    (hμ : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0) : ∀ᵐ τ ∂μ, τ ≠ 0 := by
  rw [ae_iff]; push Not
  exact measure_mono_null (fun x (hx : x = 0) ↦ by simp [hx]) hμ

private lemma integrableOn_quantile_Icc_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : f ∈ boundedMeasurableRiskSpace Ω) :
    IntegrableOn (P.map f).quantile (Set.Icc (0 : ℝ) 1) μ := by
  obtain ⟨hf_meas, B, hB⟩ := hf
  exact IntegrableOn.of_bound (measure_lt_top μ (Set.Icc (0 : ℝ) 1))
    (Measure.measurable_quantile (P.map f)).aestronglyMeasurable B
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦
      by simpa [Real.norm_eq_abs] using quantile_bound_of_abs_le hf_meas hB τ hτ)

private lemma quantile_dirac_zero {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.dirac (0 : ℝ)).quantile τ = 0 := by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
  · exact Measure.quantile_of_nonpos _ le_rfl
  · have hset : {x : ℝ | τ ≤ cdf (Measure.dirac 0) x} = Set.Ici 0 := by
      ext x
      rw [Set.mem_ofPred_eq, cdf_eq_real, Measure.dirac_real_apply]
      by_cases hx : 0 ≤ x <;> simp [hx, hτ0, hτ.2]
    rw [Measure.quantile_def, hset, csInf_Ici]

private lemma quantile_one_mono_of_ae_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} (hf : f ∈ boundedMeasurableRiskSpace Ω)
    (hg : g ∈ boundedMeasurableRiskSpace Ω)
    (hle : g ≤ᵐ[P] f) : (P.map g).quantile 1 ≤ (P.map f).quantile 1 := by
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  have _ := isProbabilityMeasure_map_of_measurable P hg.1
  obtain ⟨Bf, hBf⟩ := hf.2
  obtain ⟨Bg, hBg⟩ := hg.2
  have haef := ae_Icc_map_of_abs_le P hf.1 hBf
  have haeg := ae_Icc_map_of_abs_le P hg.1 hBg
  have hne : {x : ℝ | 1 ≤ cdf (P.map f) x}.Nonempty :=
    ⟨Bf, (Measure.cdf_eq_one_of_ae_le (P.map f) (haef.mono fun _ hx ↦ hx.2)).ge⟩
  have hbdd : BddBelow {x : ℝ | 1 ≤ cdf (P.map g) x} :=
    ⟨-Bg, fun _ hx ↦ neg_bound_le_of_mem_cdf_one haeg hx⟩
  rw [Measure.quantile_def, Measure.quantile_def]
  exact csInf_le_csInf hbdd hne fun x hx ↦ hx.trans (cdf_map_le_of_ae_le hf.1 hg.1 hle x)

private lemma quantile_one_add_const_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : f ∈ boundedMeasurableRiskSpace Ω) (c : ℝ) :
    (P.map (fun ω ↦ f ω + c)).quantile 1 = (P.map f).quantile 1 + c := by
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  have _ := isProbabilityMeasure_map_of_measurable P (hf.1.add_const c)
  obtain ⟨B, hB⟩ := hf.2
  have haef := ae_Icc_map_of_abs_le P hf.1 hB
  have hne : {x : ℝ | 1 ≤ cdf (P.map f) x}.Nonempty :=
    ⟨B, (Measure.cdf_eq_one_of_ae_le (P.map f) (haef.mono fun _ hx ↦ hx.2)).ge⟩
  have hbdd : BddBelow {x : ℝ | 1 ≤ cdf (P.map f) x} :=
    ⟨-B, fun _ hx ↦ neg_bound_le_of_mem_cdf_one haef hx⟩
  have hset : {x : ℝ | 1 ≤ cdf (P.map (fun ω ↦ f ω + c)) x} =
      (· + c) '' {y : ℝ | 1 ≤ cdf (P.map f) y} := by
    ext x
    have hcdf : cdf (P.map (fun ω ↦ f ω + c)) x = cdf (P.map f) (x - c) := by
      rw [Measure.cdf_map P _ (hf.1.add_const c).aemeasurable,
        Measure.cdf_map P _ hf.1.aemeasurable,
        show (fun ω ↦ f ω + c) ⁻¹' Set.Iic x = f ⁻¹' Set.Iic (x - c) by
          ext ω; simp [le_sub_iff_add_le]]
    simp only [Set.mem_ofPred_eq, hcdf, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x - c, hx, sub_add_cancel x c⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [Measure.quantile_def, Measure.quantile_def, hset]
  exact csInf_image_orderIso (OrderIso.addRight c) hne hbdd

private lemma quantile_one_const_smul_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : f ∈ boundedMeasurableRiskSpace Ω) {c : ℝ} (hc : 0 ≤ c) :
    (P.map (c • f)).quantile 1 = c * (P.map f).quantile 1 := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : (0 : ℝ) • f = fun _ ↦ (0 : ℝ) := by ext ω; simp
    rw [zero_mul, h0, Measure.map_const, measure_univ, one_smul]
    exact quantile_dirac_zero ⟨zero_le_one, le_rfl⟩
  have hsmul_meas : Measurable (c • f) := hf.1.const_mul c
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  have _ := isProbabilityMeasure_map_of_measurable P hsmul_meas
  obtain ⟨B, hB⟩ := hf.2
  have haef := ae_Icc_map_of_abs_le P hf.1 hB
  have hne : {x : ℝ | 1 ≤ cdf (P.map f) x}.Nonempty :=
    ⟨B, (Measure.cdf_eq_one_of_ae_le (P.map f) (haef.mono fun _ hx ↦ hx.2)).ge⟩
  have hbdd : BddBelow {x : ℝ | 1 ≤ cdf (P.map f) x} :=
    ⟨-B, fun _ hx ↦ neg_bound_le_of_mem_cdf_one haef hx⟩
  have hset : {x : ℝ | 1 ≤ cdf (P.map (c • f)) x} =
      (c * ·) '' {y : ℝ | 1 ≤ cdf (P.map f) y} := by
    ext x
    have hcdf : cdf (P.map (c • f)) x = cdf (P.map f) (x / c) := by
      rw [Measure.cdf_map P _ hsmul_meas.aemeasurable, Measure.cdf_map P _ hf.1.aemeasurable,
        show (c • f) ⁻¹' Set.Iic x = f ⁻¹' Set.Iic (x / c) by
          ext ω; simp [Pi.smul_apply, smul_eq_mul, le_div_iff₀' hc_pos]]
    simp only [Set.mem_ofPred_eq, hcdf, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x / c, hx, mul_div_cancel₀ x hc_pos.ne'⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, mul_div_cancel_left₀ y hc_pos.ne'] using hy⟩
  let iso : ℝ ≃o ℝ :=
    { toFun := (c * ·), invFun := (c⁻¹ * ·),
      left_inv := fun x ↦ by simp [hc_pos.ne'], right_inv := fun x ↦ by simp [hc_pos.ne'],
      map_rel_iff' := fun {a b} ↦ mul_le_mul_iff_right₀ hc_pos }
  rw [Measure.quantile_def, Measure.quantile_def, hset]
  exact csInf_image_orderIso iso hne hbdd

private lemma bddAbove_genRisk_image {M : Set (Measure ℝ)}
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ ∧ μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : f ∈ boundedMeasurableRiskSpace Ω) :
    BddAbove (Set.image
      (fun μ : Measure ℝ ↦ ∫ τ in Set.Icc (0 : ℝ) 1, (P.map f).quantile τ ∂μ) M) := by
  obtain ⟨B, hB⟩ := hf.2
  have hB0 : 0 ≤ B :=
    (abs_nonneg _).trans (hB (nonempty_of_isProbabilityMeasure P).some)
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨_, _⟩ := hM μ hμ
  have hle : ∫ τ in Set.Icc (0 : ℝ) 1, (P.map f).quantile τ ∂μ ≤
      ∫ _ in Set.Icc (0 : ℝ) 1, B ∂μ :=
    setIntegral_mono_on (integrableOn_quantile_Icc_of_bdd hf)
      (integrableOn_const (measure_lt_top μ _).ne) measurableSet_Icc fun τ hτ ↦
        (le_abs_self _).trans (quantile_bound_of_abs_le hf.1 hB τ hτ)
  refine hle.trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_of_le_one_right hB0 measureReal_le_one

private lemma measureReal_Icc_eq_one_of_Ioc_compl_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0) : μ.real (Set.Icc (0 : ℝ) 1) = 1 := by
  have hcompl : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.Ioc_subset_Icc_self) hμ
  have h0 : μ.real (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by simp [Measure.real, hcompl]
  linarith [probReal_compl_eq_one_sub (μ := μ) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]

/-- Generalized risk measures satisfy monotonicity `(A1)` on bounded measurable functions whenever
`M` is a nonempty set of probability measures supported on `(0, 1]`. -/
theorem isMonotoneOn_generalizedRiskMeasure {M : Set (Measure ℝ)} (hM_ne : M.Nonempty)
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ ∧ μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsMonotoneOn P (boundedMeasurableRiskSpace Ω) (generalizedRiskMeasure M P) := by
  intro f hf g hg hle
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  have _ := isProbabilityMeasure_map_of_measurable P hg.1
  rw [generalizedRiskMeasure_apply, generalizedRiskMeasure_apply]
  refine csSup_le (hM_ne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨_, hμ_supp⟩ := hM μ hμ
  have h_pt : ∫ τ in Set.Icc (0 : ℝ) 1, (P.map g).quantile τ ∂μ ≤
      ∫ τ in Set.Icc (0 : ℝ) 1, (P.map f).quantile τ ∂μ := by
    have h_ae : ∀ᵐ τ ∂(μ.restrict (Set.Icc (0 : ℝ) 1)),
        (P.map g).quantile τ ≤ (P.map f).quantile τ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_zero_of_Ioc_compl_zero hμ_supp] with τ hτ0 hτIcc
      rcases eq_or_lt_of_le hτIcc.2 with rfl | hτ1
      · exact quantile_one_mono_of_ae_le hf hg hle
      · exact (Measure.cdf_le_iff_quantile_le (P.map g) (P.map f)).mp
          (cdf_map_le_of_ae_le hf.1 hg.1 hle) τ
          (lt_of_le_of_ne hτIcc.1 hτ0.symm) hτ1
    exact integral_mono_ae (integrableOn_quantile_Icc_of_bdd hg)
      (integrableOn_quantile_Icc_of_bdd hf) h_ae
  exact h_pt.trans (le_csSup (bddAbove_genRisk_image hM hf) ⟨μ, hμ, rfl⟩)

/-- Generalized risk measures satisfy translation equivariance `(A2)` on bounded measurable
functions whenever `M` is a nonempty set of probability measures supported on `(0, 1]`. -/
theorem isTransEquivOn_generalizedRiskMeasure {M : Set (Measure ℝ)} (hM_ne : M.Nonempty)
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ ∧ μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsTransEquivOn (boundedMeasurableRiskSpace Ω) (generalizedRiskMeasure M P) := by
  intro f hf c
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  have hmap := map_add_const_eq P hf.1 c
  have hshift : ∀ μ ∈ M,
      ∫ τ in Set.Icc (0 : ℝ) 1, (P.map (fun ω ↦ f ω + c)).quantile τ ∂μ =
        (∫ τ in Set.Icc (0 : ℝ) 1, (P.map f).quantile τ ∂μ) + c := by
    intro μ hμ
    obtain ⟨_, hμ_supp⟩ := hM μ hμ
    have h_ae : ∀ᵐ τ ∂(μ.restrict (Set.Icc (0 : ℝ) 1)),
        (P.map (fun ω ↦ f ω + c)).quantile τ = (P.map f).quantile τ + c := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_zero_of_Ioc_compl_zero hμ_supp] with τ hτ0 hτIcc
      rcases eq_or_lt_of_le hτIcc.2 with rfl | hτ1
      · exact quantile_one_add_const_of_bdd hf c
      · rw [hmap, Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add_left h c)
          (continuous_id.add continuous_const) (lt_of_le_of_ne hτIcc.1 hτ0.symm) hτ1]
    rw [integral_congr_ae h_ae,
      integral_add (integrableOn_quantile_Icc_of_bdd hf)
        (integrableOn_const (measure_lt_top μ _).ne),
      setIntegral_const, measureReal_Icc_eq_one_of_Ioc_compl_zero hμ_supp, one_smul]
  rw [generalizedRiskMeasure_apply, generalizedRiskMeasure_apply]
  have h_img : Set.image (fun μ : Measure ℝ ↦
        ∫ τ in Set.Icc (0 : ℝ) 1, (P.map (fun ω ↦ f ω + c)).quantile τ ∂μ) M =
      (· + c) '' Set.image (fun μ : Measure ℝ ↦
        ∫ τ in Set.Icc (0 : ℝ) 1, (P.map f).quantile τ ∂μ) M := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨μ, hμ, hy⟩ ↦ ⟨_, ⟨μ, hμ, rfl⟩, hy ▸ (hshift μ hμ).symm⟩,
      fun ⟨x, ⟨μ, hμ, hx⟩, hy⟩ ↦ ⟨μ, hμ, by rw [hshift μ hμ, hx, hy]⟩⟩
  rw [h_img]
  exact csSup_image_orderIso (OrderIso.addRight c) (hM_ne.image _) (bddAbove_genRisk_image hM hf)

/-- Generalized risk measures satisfy positive homogeneity `(A3)` on bounded measurable functions
whenever `M` is a nonempty set of probability measures supported on `(0, 1]`. -/
theorem isPosHomOn_generalizedRiskMeasure {M : Set (Measure ℝ)} (hM_ne : M.Nonempty)
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ ∧ μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsPosHomOn (boundedMeasurableRiskSpace Ω) (generalizedRiskMeasure M P) := by
  intro f hf c hc
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : (0 : ℝ) • f = fun _ ↦ (0 : ℝ) := by ext ω; simp
    have hconst : ∀ μ ∈ M,
        ∫ τ in Set.Icc (0 : ℝ) 1, (P.map ((0 : ℝ) • f)).quantile τ ∂μ = 0 := by
      intro μ _
      rw [h0, Measure.map_const, measure_univ, one_smul]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ quantile_dirac_zero hτ
    rw [generalizedRiskMeasure_apply, zero_mul]
    have h_img : Set.image (fun μ : Measure ℝ ↦
        ∫ τ in Set.Icc (0 : ℝ) 1, (P.map ((0 : ℝ) • f)).quantile τ ∂μ) M = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨μ, hμ, hy⟩ ↦ hy ▸ hconst μ hμ,
        fun hy ↦ let ⟨μ, hμ⟩ := hM_ne; ⟨μ, hμ, hy ▸ hconst μ hμ⟩⟩
    rw [h_img, csSup_singleton]
  have _ := isProbabilityMeasure_map_of_measurable P hf.1
  have hmap := map_const_smul_eq P hf.1 c
  have hscale : ∀ μ ∈ M,
      ∫ τ in Set.Icc (0 : ℝ) 1, (P.map (c • f)).quantile τ ∂μ =
        c * ∫ τ in Set.Icc (0 : ℝ) 1, (P.map f).quantile τ ∂μ := by
    intro μ hμ
    obtain ⟨_, hμ_supp⟩ := hM μ hμ
    have h_ae : ∀ᵐ τ ∂(μ.restrict (Set.Icc (0 : ℝ) 1)),
        (P.map (c • f)).quantile τ = c * (P.map f).quantile τ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_zero_of_Ioc_compl_zero hμ_supp] with τ hτ0 hτIcc
      rcases eq_or_lt_of_le hτIcc.2 with rfl | hτ1
      · exact quantile_one_const_smul_of_bdd hf hc_pos.le
      · rw [hmap, Measure.quantile_map_const_mul hc_pos.le
          (lt_of_le_of_ne hτIcc.1 hτ0.symm) hτ1]
    rw [integral_congr_ae h_ae, integral_const_mul]
  let iso : ℝ ≃o ℝ :=
    { toFun := (c * ·), invFun := (c⁻¹ * ·),
      left_inv := fun x ↦ by simp [hc_pos.ne'], right_inv := fun x ↦ by simp [hc_pos.ne'],
      map_rel_iff' := fun {a b} ↦ mul_le_mul_iff_right₀ hc_pos }
  have h_img : Set.image (fun μ : Measure ℝ ↦
        ∫ τ in Set.Icc (0 : ℝ) 1, (P.map (c • f)).quantile τ ∂μ) M =
      (c * ·) '' Set.image (fun μ : Measure ℝ ↦
        ∫ τ in Set.Icc (0 : ℝ) 1, (P.map f).quantile τ ∂μ) M := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨μ, hμ, hy⟩ ↦ ⟨_, ⟨μ, hμ, rfl⟩, hy ▸ (hscale μ hμ).symm⟩,
      fun ⟨x, ⟨μ, hμ, hx⟩, hy⟩ ↦ ⟨μ, hμ, by rw [hscale μ hμ, hx, hy]⟩⟩
  rw [generalizedRiskMeasure_apply, generalizedRiskMeasure_apply, h_img]
  exact csSup_image_orderIso iso (hM_ne.image _) (bddAbove_genRisk_image hM hf)

/-- Generalized risk measures are risk measures (satisfy `(A1)` and `(A2)`) on bounded measurable
functions whenever `M` is a nonempty set of probability measures supported on `(0, 1]`. -/
theorem isRiskMeasureOn_generalizedRiskMeasure {M : Set (Measure ℝ)} (hM_ne : M.Nonempty)
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ ∧ μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsRiskMeasureOn P (boundedMeasurableRiskSpace Ω) (generalizedRiskMeasure M P) :=
  ⟨isMonotoneOn_generalizedRiskMeasure hM_ne hM P,
    isTransEquivOn_generalizedRiskMeasure hM_ne hM P⟩

/-- Value-at-Risk is a generalized spectral risk measure with `M = {Measure.dirac (1 - α)}`. -/
theorem generalizedRiskMeasure_singleton_dirac (P : Measure Ω) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    generalizedRiskMeasure {Measure.dirac (1 - α)} P Z = rvValueAtRisk P (1 - α) Z := by
  have hmem : 1 - α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(sub_pos.mpr hα.2).le, (sub_lt_self 1 hα.1).le⟩
  rw [generalizedRiskMeasure_apply, Set.image_singleton, csSup_singleton, setIntegral_dirac]
  simp [hmem]

/-- Singleton Dirac form of `generalizedSpectralRisk`. -/
theorem generalizedSpectralRisk_dirac (P : Measure Ω) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    generalizedSpectralRisk (Measure.dirac (1 - α)) P Z = rvValueAtRisk P (1 - α) Z :=
  generalizedRiskMeasure_singleton_dirac P hα Z

/-- Every spectral risk measure with nonnegative measurable density `σ` on `(0, 1)` is a
generalized spectral risk measure with
`μ = (volume.restrict (Ioo 0 1)).withDensity (ENNReal.ofReal ∘ σ)`. -/
theorem generalizedSpectralRisk_withDensity {σ : ℝ → ℝ}
    (hσ_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ σ t)
    (hσ_meas : AEMeasurable σ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (P : Measure Ω) (Z : Ω → ℝ) :
    generalizedSpectralRisk
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
          (fun τ ↦ ENNReal.ofReal (σ τ))) P Z =
      spectralRiskMeasure σ (P.map Z) := by
  rw [generalizedSpectralRisk_eq_setIntegral, spectralRiskMeasure_apply,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀' (Set.Icc (0 : ℝ) 1)
      (hσ_meas.ennreal_ofReal.mono_measure Measure.restrict_le_self)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with τ hτ
  rw [ENNReal.toReal_ofReal (hσ_nonneg τ hτ), smul_eq_mul]

/-- Singleton `withDensity` form of `generalizedRiskMeasure` for `IsRiskSpectrum σ`. -/
theorem generalizedRiskMeasure_singleton_withDensity {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    (P : Measure Ω) (Z : Ω → ℝ) :
    generalizedRiskMeasure
        {(volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
          (fun τ ↦ ENNReal.ofReal (σ τ))} P Z =
      spectralRiskMeasure σ (P.map Z) :=
  generalizedSpectralRisk_withDensity (fun _ ht ↦ hσ.nonneg_of_mem_Ioo ht)
    hσ.integrableOn.aemeasurable P Z

/-- A generalized spectral risk measure need not satisfy `(A4)`: for `μ = Measure.dirac (1 / 2)`
on `Fin 3` with `uniformOn`, it coincides with `rvValueAtRisk` and fails coherence. -/
theorem not_isCoherentRiskOn_generalizedSpectralRisk_dirac :
    ¬ IsCoherentRiskOn (uniformOn (Set.univ : Set (Fin 3))) (boundedMeasurableRiskSpace (Fin 3))
      (generalizedSpectralRisk (Measure.dirac (1 - (1 / 2 : ℝ)))
        (uniformOn (Set.univ : Set (Fin 3)))) := by
  intro hcoh
  let P := uniformOn (Set.univ : Set (Fin 3))
  let f : Fin 3 → ℝ := Set.indicator {0} 1
  let g : Fin 3 → ℝ := Set.indicator {1} 1
  have hf : f ∈ boundedMeasurableRiskSpace (Fin 3) :=
    ⟨measurable_of_finite f, 1, fun i ↦ by fin_cases i <;> simp [f]⟩
  have hg : g ∈ boundedMeasurableRiskSpace (Fin 3) :=
    ⟨measurable_of_finite g, 1, fun i ↦ by fin_cases i <;> simp [g]⟩
  have hsub := hcoh.subadditive hf hg
  rw [generalizedSpectralRisk_dirac P ⟨by norm_num, by norm_num⟩,
    generalizedSpectralRisk_dirac P ⟨by norm_num, by norm_num⟩,
    generalizedSpectralRisk_dirac P ⟨by norm_num, by norm_num⟩] at hsub
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h12] at hsub
  exact rvValueAtRisk_add_gt_uniformOn_fin3.not_ge hsub

/-- When `μ` has a risk spectrum density `σ`, `generalizedSpectralRisk μ P` is coherent on
bounded measurable random variables. -/
theorem isCoherentRiskOn_generalizedSpectralRisk_withDensity {σ : ℝ → ℝ}
    (hσ : IsRiskSpectrum σ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsCoherentRiskOn P (boundedMeasurableRiskSpace Ω)
      (generalizedSpectralRisk
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
          (fun τ ↦ ENNReal.ofReal (σ τ))) P) := by
  have heq : generalizedSpectralRisk
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
          (fun τ ↦ ENNReal.ofReal (σ τ))) P =
      fun f ↦ spectralRiskMeasure σ (P.map f) := by
    ext Z; exact generalizedRiskMeasure_singleton_withDensity hσ P Z
  rw [heq]
  exact isCoherentRiskOn_spectralRiskMeasure_bounded P hσ

end SpectralAndGeneralized

end Papers.arxiv_2611_23640
