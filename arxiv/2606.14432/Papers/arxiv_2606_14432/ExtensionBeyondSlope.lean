module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Cyril Aubin-Frankowski, Giacomo
   Enrico Sodini, Ulisse Stefanelli, "The Brezis-Ekeland-Nayroles principle in metric spaces:
   time-continuous setting", arXiv:2606.14432, https://arxiv.org/abs/2606.14432v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14432.ExtendedVariationalSlope

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 6 (Part 2): Time-Continuous Principle Without Assumption `(2.5)`

This module formalizes the time-continuous extended Brezis-Ekeland-Nayroles functionals
`tildeFunctionalE`, `tildeFunctionalG`, and `tildeFunctionalH`, null-minimization equivalence
without `(2.5)` (Proposition 6.3, `\label{prop:BEN2}`), reduction to `reducedE` and `functionalG`
when `minimalSlopeMu q φ < ⊤` (Proposition 6.4), and the double-well witness `φ(x) = (x² - 1)²`
with `q = 3` where `minimalSlopeMu 3 φ = ⊤`, following Section 6 (`\label{sec:beyond}`) of
Aubin-Frankowski, Sodini, and Stefanelli (`arXiv:2606.14432`), proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».tildeFunctionalE`, `Papers.«arxiv-2606.14432».tildeFunctionalG`,
  `Papers.«arxiv-2606.14432».tildeFunctionalH`,
  `Papers.«arxiv-2606.14432».brezisEkelandNayroles_beyond_equiv`, and
  `Papers.«arxiv-2606.14432».ae_eq_localSlope_of_tildeFunctionalG_eq_zero`:
  time-continuous extended functionals and null-minimization equivalence under
  `IsStrongUpperGradient φ (localSlope φ)` (Proposition 6.3, `\label{prop:BEN2}`).
* `Papers.«arxiv-2606.14432».tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top`,
  `Papers.«arxiv-2606.14432».tildeFunctionalG_eq_of_minimalSlopeMu_lt_top`, and
  `Papers.«arxiv-2606.14432».tildeFunctionalG_eq_on_admissibleTrajectories_of_minimalSlopeMu_lt_top`
  (coincidence with `reducedE` and `functionalG` when `minimalSlopeMu q φ < ⊤`, Proposition 6.4).
* `Papers.«arxiv-2606.14432».minimalSlopeMu_doubleWell_eq_top` and
  `Papers.«arxiv-2606.14432».brezisEkelandNayroles_beyond_doubleWell_nonvacuous`:
  double-well potential `φ(x) = (x² - 1)²` with `q = 3`, showing `minimalSlopeMu 3 φ = ⊤` while all
  hypotheses of Proposition 6.3 hold jointly.

## Source correspondence

* `AFSS26.tex`, Section 6 (`\label{sec:beyond}`), Proposition 6.3
  (`\label{prop:BEN2}`, lines 1339–1377): `tildeFunctionalE`, `tildeFunctionalG`,
  `tildeFunctionalH`, `measurable_tildeE`, `tildeFunctionalH_nonneg`,
  `tildeFunctionalG_nonneg_of_mem_admissibleTrajectories`, `brezisEkelandNayroles_beyond_equiv`,
  `ae_eq_localSlope_of_tildeFunctionalG_eq_zero`.
* Proposition 6.4 (`Case \mu_0 < \infty`, lines 1386–1390):
  `tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top`,
  `tildeFunctionalG_eq_of_minimalSlopeMu_lt_top`,
  `tildeFunctionalG_eq_on_admissibleTrajectories_of_minimalSlopeMu_lt_top`.

## Formalization notes

* See `Papers/arxiv-2606.14432/ExtendedVariationalSlope.lean` and `## Formalization Notes` in
  `Papers/arxiv-2606.14432/README.md` for the empty infimum index set when `μ₀ = 0` in `(6.7)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### Proposition 6.3: Time-Continuous Functionals `tildeFunctionalE`, `G`, `H` -/

section BeyondSlopeBENPrinciple

/-- Time-integrated extended action-error functional
`tildeFunctionalE(α, u) = ∫⁻ r in Ioo 0 T, tildeE q φ h (α r) (u r)`. -/
@[expose] def tildeFunctionalE {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) : ℝ≥0∞ :=
  ∫⁻ r in Ioo 0 T, tildeE q φ h (α r) (u r)

/-- Defining formula for `tildeFunctionalE`. -/
theorem tildeFunctionalE_def {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    tildeFunctionalE q φ h T α u = ∫⁻ r in Ioo 0 T, tildeE q φ h (α r) (u r) :=
  rfl

/-- Nonnegativity of `tildeFunctionalE`. -/
theorem tildeFunctionalE_nonneg {U : Type*} [MetricSpace U] (q : ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    0 ≤ tildeFunctionalE q φ h T α u :=
  bot_le

/-- Extended constrained Brezis-Ekeland-Nayroles functional `tildeFunctionalG(α, u)`, equal to
`functionalF ψ φ T α u` when `tildeFunctionalE q φ h T α u = 0` and `⊤` otherwise. -/
@[expose] def tildeFunctionalG {U : Type*} [MetricSpace U] (q : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) : EReal :=
  if tildeFunctionalE q φ h T α u = 0 then functionalF ψ φ T α u else ⊤

/-- Defining formula for `tildeFunctionalG`. -/
theorem tildeFunctionalG_def {U : Type*} [MetricSpace U] (q : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    tildeFunctionalG q ψ φ h T α u =
      if tildeFunctionalE q φ h T α u = 0 then functionalF ψ φ T α u else ⊤ :=
  rfl

/-- When `tildeFunctionalE q φ h T α u = 0`, `tildeFunctionalG` equals `functionalF`. -/
@[simp, grind =]
theorem tildeFunctionalG_of_tildeFunctionalE_eq_zero {U : Type*} [MetricSpace U] (q : ℝ)
    (ψ : ℝ → ℝ) (φ : U → EReal) (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U)
    (hz : tildeFunctionalE q φ h T α u = 0) :
    tildeFunctionalG q ψ φ h T α u = functionalF ψ φ T α u := by
  simp [tildeFunctionalG_def, hz]

/-- When `tildeFunctionalE q φ h T α u ≠ 0`, `tildeFunctionalG` equals `⊤`. -/
@[simp, grind =]
theorem tildeFunctionalG_of_tildeFunctionalE_ne_zero {U : Type*} [MetricSpace U] (q : ℝ)
    (ψ : ℝ → ℝ) (φ : U → EReal) (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U)
    (hnz : tildeFunctionalE q φ h T α u ≠ 0) :
    tildeFunctionalG q ψ φ h T α u = ⊤ := by
  simp [tildeFunctionalG_def, hnz]

/-- Extended unconstrained nonnegative Brezis-Ekeland-Nayroles functional
`tildeFunctionalH(α, u) = (functionalF(α, u))⁺ + tildeFunctionalE(α, u)`. -/
@[expose] def tildeFunctionalH {U : Type*} [MetricSpace U] (q : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) : EReal :=
  max (functionalF ψ φ T α u) 0 + ((tildeFunctionalE q φ h T α u : ℝ≥0∞) : EReal)

/-- Defining formula for `tildeFunctionalH`. -/
theorem tildeFunctionalH_def {U : Type*} [MetricSpace U] (q : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    tildeFunctionalH q ψ φ h T α u =
      max (functionalF ψ φ T α u) 0 + ((tildeFunctionalE q φ h T α u : ℝ≥0∞) : EReal) :=
  rfl

/-- Global nonnegativity of `tildeFunctionalH`. -/
theorem tildeFunctionalH_nonneg {U : Type*} [MetricSpace U] (q : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    0 ≤ tildeFunctionalH q ψ φ h T α u :=
  add_nonneg (le_max_right _ 0) (EReal.coe_ennreal_nonneg _)

/-- Vanishing of `tildeFunctionalH` is equivalent to `functionalF ≤ 0` and
`tildeFunctionalE = 0`. -/
theorem tildeFunctionalH_eq_zero_iff {U : Type*} [MetricSpace U] (q : ℝ) (ψ : ℝ → ℝ)
    (φ : U → EReal) (h : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    tildeFunctionalH q ψ φ h T α u = 0 ↔
      functionalF ψ φ T α u ≤ 0 ∧ tildeFunctionalE q φ h T α u = 0 := by
  constructor
  · intro hzero
    have h1 : max (functionalF ψ φ T α u) 0 ≤ 0 :=
      (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_eq hzero
    have h2 : ((tildeFunctionalE q φ h T α u : ℝ≥0∞) : EReal) ≤ 0 :=
      (le_add_of_nonneg_left (le_max_right _ 0)).trans_eq hzero
    refine ⟨(le_max_left _ 0).trans h1, ?_⟩
    rw [← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero] at h2
    exact h2
  · rintro ⟨hF, hE⟩
    rw [tildeFunctionalH_def, max_eq_right hF, hE, EReal.coe_ennreal_zero, add_zero]

/-- Joint Borel measurability of `(α, u) ↦ tildeE q φ h α u` on `ℝ × U`. -/
theorem measurable_tildeE {U : Type*} [MetricSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] {q : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) :
    Measurable (fun p : ℝ × U ↦ tildeE q φ h p.1 p.2) := by
  have hfun : (fun p : ℝ × U ↦ tildeE q φ h p.1 p.2) =
      fun p ↦ ⨆ (ε : ℚ), ⨆ (_ : (0 : ℚ) < ε),
        ⨅ (μ : ℚ), ⨅ (_ : (0 : ℚ) < μ), h (reducedE q (μ : ℝ) φ (p.1 + (ε : ℝ)) p.2) := by
    ext p; exact tildeE_def q φ h p.1 p.2
  rw [hfun]
  refine Measurable.iSup fun ε ↦ Measurable.iSup fun _ ↦
    Measurable.iInf fun μ ↦ Measurable.iInf fun _ ↦ ?_
  have hshift : Measurable (fun p : ℝ × U ↦ (p.1 + (ε : ℝ), p.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  exact hh.lowerSemicontinuous.measurable.comp ((measurable_reducedE (μ : ℝ) hφ hq).comp hshift)

/-- Joint almost-everywhere measurability of `r ↦ tildeE q φ h (α r) (u r)` on `(0, T)`. -/
theorem aemeasurable_tildeE_comp {U : Type*} [MetricSpace U] {q : ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h)
    {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hα : AEStronglyMeasurable α (timeMeasure T)) (hu : ContinuousOn u (Icc 0 T)) :
    AEMeasurable (fun r ↦ tildeE q φ h (α r) (u r)) (timeMeasure T) := by
  have hfun : (fun r ↦ tildeE q φ h (α r) (u r)) =
      fun r ↦ ⨆ (ε : ℚ), ⨆ (_ : (0 : ℚ) < ε),
        ⨅ (μ : ℚ), ⨅ (_ : (0 : ℚ) < μ),
          h (reducedE q (μ : ℝ) φ (α r + (ε : ℝ)) (u r)) := by
    ext r; exact tildeE_def q φ h (α r) (u r)
  rw [hfun]
  refine AEMeasurable.iSup fun ε ↦ AEMeasurable.iSup fun _ ↦
    AEMeasurable.iInf fun μ ↦ AEMeasurable.iInf fun _ ↦ ?_
  exact hh.lowerSemicontinuous.measurable.comp_aemeasurable
    (aemeasurable_reducedE_comp (μ : ℝ) hφ hq (hα.add_const (ε : ℝ)) hu)

/-- Vanishing of `tildeFunctionalE` is equivalent to almost-everywhere vanishing of
`r ↦ tildeE q φ h (α r) (u r)` on `(0, T)`. -/
theorem tildeFunctionalE_eq_zero_iff {U : Type*} [MetricSpace U] {q : ℝ} {φ : U → EReal}
    {h : ℝ≥0∞ → ℝ≥0∞} {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hmeas : AEMeasurable (fun r ↦ tildeE q φ h (α r) (u r)) (timeMeasure T)) :
    tildeFunctionalE q φ h T α u = 0 ↔
      ∀ᵐ r ∂timeMeasure T, tildeE q φ h (α r) (u r) = 0 :=
  lintegral_eq_zero_iff' hmeas

/-- Vanishing of `tildeFunctionalE q φ h T α u` implies `0 ≤ α r` and
`localSlope φ (u r) ≤ ENNReal.ofReal (α r)` almost everywhere on `(0, T)`. -/
theorem ae_localSlope_le_of_tildeFunctionalE_eq_zero {U : Type*} [MetricSpace U]
    {q : ℝ} (hq : 1 < q) {φ : U → EReal} (hφ : IsDrivingEnergy φ)
    {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hmeas : AEMeasurable (fun r ↦ tildeE q φ h (α r) (u r)) (timeMeasure T))
    (hz : tildeFunctionalE q φ h T α u = 0) :
    ∀ᵐ r ∂timeMeasure T, 0 ≤ α r ∧ localSlope φ (u r) ≤ ENNReal.ofReal (α r) := by
  filter_upwards [(tildeFunctionalE_eq_zero_iff hmeas).1 hz] with r hr
  exact (tildeE_eq_zero_iff hq hφ hh (α r) (u r)).1 hr

private lemma lintegral_ofReal_psiStar_ne_top_beyond {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsDissipationPotential p p' c_ψ ψ) {α : ℝ → ℝ}
    (hα : MemLp α (ENNReal.ofReal p') (timeMeasure T)) :
    ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) ≠ ∞ := by
  have : IsFiniteMeasure (timeMeasure T) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hp'_pos : 0 < p' := zero_lt_one.trans hψ.one_lt_p'
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.2 hp'_pos).ne'
  have hp'_real : 0 < (ENNReal.ofReal p').toReal := ENNReal.toReal_pos hp'0 ENNReal.ofReal_ne_top
  let C₁ : ℝ := (p' * (c_ψ * p) ^ (p' - 1))⁻¹
  have hC₁_nn : 0 ≤ C₁ := inv_nonneg.2 (mul_pos hψ.holderConjugate.symm.pos
    (Real.rpow_pos_of_pos (mul_pos hψ.c_pos hψ.holderConjugate.pos) (p' - 1))).le
  have hint_enorm : ∫⁻ r, ‖α r‖ₑ ^ p' ∂timeMeasure T < ∞ := by
    have h1 := hα.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp'0 ENNReal.ofReal_ne_top hα.aestronglyMeasurable] at h1
    have h2 : eLpNorm' α (ENNReal.ofReal p').toReal (timeMeasure T) ^
        (ENNReal.ofReal p').toReal < ∞ := ENNReal.rpow_lt_top_of_nonneg hp'_real.le h1.ne
    rwa [← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp'_real, ENNReal.toReal_ofReal hp'_pos.le] at h2
  have hm_pow : AEMeasurable (fun r ↦ ENNReal.ofReal C₁ * (‖α r‖ₑ ^ p')) (timeMeasure T) :=
    aemeasurable_const.mul (hα.aestronglyMeasurable.aemeasurable.eNorm.pow_const p')
  have hbound : ∫⁻ r, ENNReal.ofReal (psiStar ψ (α r)) ∂timeMeasure T < ∞ := by
    calc ∫⁻ r, ENNReal.ofReal (psiStar ψ (α r)) ∂timeMeasure T
        ≤ ∫⁻ r, ENNReal.ofReal C₁ * ‖α r‖ₑ ^ p' + ENNReal.ofReal c_ψ⁻¹ ∂timeMeasure T := by
          refine lintegral_mono fun r ↦ ?_
          refine (ENNReal.ofReal_le_ofReal (psiStar_le_rpow hψ (α r))).trans_eq ?_
          rw [ENNReal.ofReal_add (mul_nonneg hC₁_nn (Real.rpow_nonneg (abs_nonneg _) _))
              (inv_nonneg.2 hψ.c_pos.le), ENNReal.ofReal_mul hC₁_nn, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'_pos.le]
      _ = ENNReal.ofReal C₁ * (∫⁻ r, ‖α r‖ₑ ^ p' ∂timeMeasure T) +
            ENNReal.ofReal c_ψ⁻¹ * timeMeasure T univ := by
          rw [lintegral_add_left' hm_pow _,
            lintegral_const_mul'' _ (hα.aestronglyMeasurable.aemeasurable.eNorm.pow_const p'),
            lintegral_const]
      _ < ∞ := ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_enorm,
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (timeMeasure T) univ)⟩
  exact hbound.ne

private lemma lintegral_extPsi_metricDerivative_ne_top_beyond {U : Type*} [PseudoMetricSpace U]
    {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    {u : ℝ → U} (hu : MemACp p T u) :
    ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ := by
  have : IsFiniteMeasure (timeMeasure T) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hp_pos : 0 < p := zero_lt_one.trans hψ.one_lt_p
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hp_real : 0 < (ENNReal.ofReal p).toReal := ENNReal.toReal_pos hp0 ENNReal.ofReal_ne_top
  have hAC := hu.absolutelyContinuousOnInterval hψ.one_lt_p.le hT.le
  have hae_fin : ∀ᵐ r ∂timeMeasure T, TauCeti.metricDerivative u r < ∞ := by
    rw [timeMeasure_eq_restrict_uIoc hT.le]
    exact ae_lt_top' hAC.aemeasurable_metricDerivative hAC.lintegral_metricDerivative_lt_top.ne
  have hm := hu.memLp_metricDerivative hψ.one_lt_p.le hT.le
  let C₁ : ℝ := (p * (c_ψ * p') ^ (p - 1))⁻¹
  have hC₁_nn : 0 ≤ C₁ := inv_nonneg.2 (mul_pos hψ.holderConjugate.pos
    (Real.rpow_pos_of_pos (mul_pos hψ.c_pos hψ.holderConjugate.symm.pos) (p - 1))).le
  have hint_enorm : ∫⁻ r, ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p ∂timeMeasure T < ∞ := by
    have h1 := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable] at h1
    have h2 : eLpNorm' (fun r ↦ (TauCeti.metricDerivative u r).toReal)
        (ENNReal.ofReal p).toReal (timeMeasure T) ^ (ENNReal.ofReal p).toReal < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hp_real.le h1.ne
    rwa [← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_real, ENNReal.toReal_ofReal hp_pos.le] at h2
  have hm_pow : AEMeasurable
      (fun r ↦ ENNReal.ofReal C₁ * (‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p))
      (timeMeasure T) :=
    aemeasurable_const.mul (hm.aestronglyMeasurable.aemeasurable.eNorm.pow_const p)
  have hbound : ∫⁻ r, extPsi ψ (TauCeti.metricDerivative u r) ∂timeMeasure T < ∞ := by
    calc ∫⁻ r, extPsi ψ (TauCeti.metricDerivative u r) ∂timeMeasure T
        ≤ ∫⁻ r, ENNReal.ofReal C₁ * ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p +
            ENNReal.ofReal c_ψ⁻¹ ∂timeMeasure T := by
          refine lintegral_mono_ae (hae_fin.mono fun r hr ↦ ?_)
          rw [extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne]
          refine (ENNReal.ofReal_le_ofReal (psi_le_rpow hψ _)).trans_eq ?_
          rw [ENNReal.ofReal_add (mul_nonneg hC₁_nn (Real.rpow_nonneg (abs_nonneg _) _))
              (inv_nonneg.2 hψ.c_pos.le), ENNReal.ofReal_mul hC₁_nn, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      _ = ENNReal.ofReal C₁ * (∫⁻ r, ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p ∂timeMeasure T) +
            ENNReal.ofReal c_ψ⁻¹ * timeMeasure T univ := by
          rw [lintegral_add_left' hm_pow _,
            lintegral_const_mul'' _ (hm.aestronglyMeasurable.aemeasurable.eNorm.pow_const p),
            lintegral_const]
      _ < ∞ := ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_enorm,
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (timeMeasure T) univ)⟩
  exact hbound.ne

private lemma lintegral_Ioo_split_beyond (f : ℝ → ℝ≥0∞) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫⁻ r in Ioo 0 t, f r) + (∫⁻ r in Ioo t T, f r) = ∫⁻ r in Ioo 0 T, f r := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rcases eq_or_lt_of_le ht.2 with rfl | htT
    · simp
    · have hdisj : Disjoint (Ioo 0 t) (Ico t T) :=
        Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2.1
      rw [← Ioo_union_Ico_eq_Ioo ht0 htT.le, lintegral_union measurableSet_Ico hdisj,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ico]

/-- Shared Fenchel-Young / strong-upper-gradient deduction: any admissible curve `(α, u)` with
`localSlope φ (u r) ≤ ENNReal.ofReal (α r)` a.e. and `functionalF ψ φ T |∂φ|(u) u ≤ 0` is a
`ψ`-curve of maximal slope from `u₀`. -/
private lemma curveOfMaximalSlopePsi_of_functionalF_localSlope_le_zero {U : Type*} [MetricSpace U]
    {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ)
    (hsl_ug : TauCeti.IsStrongUpperGradient φ (localSlope φ)) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ) (hα_lp : MemLp α (ENNReal.ofReal p') (timeMeasure T))
    (hu_acp : MemACp p T u) (hu_init : u 0 = u₀)
    (hae_slope : ∀ᵐ r ∂timeMeasure T, 0 ≤ α r ∧ localSlope φ (u r) ≤ ENNReal.ofReal (α r))
    (hF_sl_le : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ 0) :
    IsCurveOfMaximalSlopePsi p T ψ φ u₀ u := by
  have hae_ext : (fun r ↦ extPsiStar ψ (localSlope φ (u r))) =ᵐ[timeMeasure T]
      fun r ↦ ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) := by
    filter_upwards [hae_slope] with r hr
    have hlt : localSlope φ (u r) < ∞ := hr.2.trans_lt ENNReal.ofReal_lt_top
    rw [extPsiStar_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hlt.ne]
  have hI_star : ∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) ≠ ∞ := by
    rw [lintegral_congr_ae hae_ext]
    refine ne_top_of_le_ne_top (lintegral_ofReal_psiStar_ne_top_beyond hψ hα_lp)
      (lintegral_mono_ae (hae_slope.mono fun r ⟨hα_nn, hsl_le⟩ ↦ ?_))
    have hsl_real : (localSlope φ (u r)).toReal ≤ α r :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsl_le).trans_eq (ENNReal.toReal_ofReal hα_nn)
    exact ENNReal.ofReal_le_ofReal
      ((strictMonoOn_psiStar_Ici hψ).monotoneOn ENNReal.toReal_nonneg hα_nn hsl_real)
  have hI_psi := lintegral_extPsi_metricDerivative_ne_top_beyond hψ hT hu_acp
  have hAC := hu_acp.absolutelyContinuousOnInterval hψ.one_lt_p.le hT.le
  have hm_psi_T : AEMeasurable (fun r ↦ extPsi ψ (TauCeti.metricDerivative u r)) (timeMeasure T) :=
    (continuous_extPsi hψ).measurable.comp_aemeasurable
      ((timeMeasure_eq_restrict_uIoc hT.le).symm ▸ hAC.aemeasurable_metricDerivative)
  have hI_prod : ∫⁻ r in Ioo 0 T, localSlope φ (u r) * TauCeti.metricDerivative u r ≠ ∞ := by
    have hle : ∫⁻ r in Ioo 0 T, localSlope φ (u r) * TauCeti.metricDerivative u r ≤
        ∫⁻ r in Ioo 0 T,
          (extPsi ψ (TauCeti.metricDerivative u r) + extPsiStar ψ (localSlope φ (u r))) :=
      lintegral_mono fun r ↦ by rw [mul_comm]; exact mul_le_extPsi_add_extPsiStar hψ _ _
    rw [lintegral_add_left' hm_psi_T] at hle
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hI_psi, hI_star⟩) hle
  obtain ⟨hdom, hbound, hAC_comp, hw11, -⟩ :=
    memW11_comp_of_isStrongUpperGradient_enorm hφ.ne_bot
      hsl_ug hψ.one_lt_p hT hu_acp (hu_init.symm ▸ hu₀) hI_prod
  have h_ede : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      φ (u s) ≤
        φ (u t) +
          ((∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
    intro s t hs hst ht
    have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs ht
    have hI1_st : ∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ :=
      ne_top_of_le_ne_top hI_psi (lintegral_mono_set hsub)
    have hI2_st : ∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r)) ≠ ∞ :=
      ne_top_of_le_ne_top hI_star (lintegral_mono_set hsub)
    have hprod_st : ∫⁻ r in Ioo s t, localSlope φ (u r) * TauCeti.metricDerivative u r ≤
        (∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r)) +
          (∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r))) := by
      rw [← lintegral_add_left' (hm_psi_T.mono_set hsub)]
      exact lintegral_mono fun r ↦ by rw [mul_comm]; exact mul_le_extPsi_add_extPsiStar hψ _ _
    have hreal_bound : (φ (u s)).toReal ≤
        (φ (u t)).toReal + (∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r)).toReal +
          (∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r))).toReal := by
      have h1 := (neg_le_abs ((φ (u t)).toReal - (φ (u s)).toReal)).trans (hbound hs hst ht)
      have h2 : (∫⁻ r in Ioo s t, localSlope φ (u r) * TauCeti.metricDerivative u r).toReal ≤
          (∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r)).toReal +
            (∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r))).toReal := by
        rw [← ENNReal.toReal_add hI1_st hI2_st]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hI1_st, hI2_st⟩) hprod_st
      linarith
    have hφs : φ (u s) = ((φ (u s)).toReal : EReal) :=
      (EReal.coe_toReal ((mem_effectiveDomain_iff φ (u s)).1 (hdom s ⟨hs, hst.trans ht⟩))
        (hφ.ne_bot _)).symm
    have hφt : φ (u t) = ((φ (u t)).toReal : EReal) :=
      (EReal.coe_toReal ((mem_effectiveDomain_iff φ (u t)).1 (hdom t ⟨hs.trans hst, ht⟩))
        (hφ.ne_bot _)).symm
    rw [hφs, hφt, ← EReal.coe_ennreal_toReal hI1_st, ← EReal.coe_ennreal_toReal hI2_st,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hreal_bound
  refine isCurveOfMaximalSlopePsi_iff.2
    ⟨hu_acp, hu_init, hdom, hAC_comp, ((exists_w1p_intervalRepresentativeL_iff hT _).1 hw11).2,
     fun t ht ↦ ?_⟩
  have hq1 := h_ede le_rfl ht.1 ht.2
  have hq2 := h_ede ht.1 ht.2 le_rfl
  have hφ0_top : φ (u 0) ≠ ⊤ := (mem_effectiveDomain_iff φ (u 0)).1 (hdom 0 ⟨le_rfl, hT.le⟩)
  have hφ0_coe : φ (u 0) = ((φ (u 0)).toReal : EReal) :=
    (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm
  have hsub_add : ∀ x : EReal, x ≠ ⊥ → x - φ (u 0) + φ (u 0) = x := fun x _ ↦ by
    rw [hφ0_coe, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add,
      neg_add_cancel, EReal.coe_zero, add_zero]
  have hF_tot : φ (u T) +
      ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
      ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) ≤ φ (u 0) := by
    have hF_add : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u + φ (u 0) =
        φ (u T) +
          ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
      rw [functionalF_def, ← lintegral_congr_ae hae_ext, add_assoc (φ (u T) - φ (u 0)),
        add_right_comm (φ (u T) - φ (u 0)), hsub_add _ (hφ.ne_bot _), add_assoc]
    calc φ (u T) +
          ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal)
        = functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u + φ (u 0) := hF_add.symm
      _ ≤ 0 + φ (u 0) := by gcongr
      _ = φ (u 0) := zero_add _
  have hsplit1 : ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) =
      ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
        ((∫⁻ r in Ioo t T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) := by
    rw [← EReal.coe_ennreal_add, lintegral_Ioo_split_beyond _ ht]
  have hsplit2 : ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
      ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) +
        ((∫⁻ r in Ioo t T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
    rw [← EReal.coe_ennreal_add, lintegral_Ioo_split_beyond _ ht]
  have hupper : φ (u t) +
      ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
      ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) ≤ φ (u 0) := by
    calc φ (u t) +
          ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal)
        ≤ (φ (u T) +
            ((∫⁻ r in Ioo t T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
            ((∫⁻ r in Ioo t T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal)) +
          ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
          gcongr
      _ = φ (u T) +
            ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
            ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
          rw [hsplit1, hsplit2]; ac_rfl
      _ ≤ φ (u 0) := hF_tot
  exact le_antisymm hupper hq1

/-- When `(α, u) ∈ admissibleTrajectories p p' T u₀` satisfies `tildeFunctionalE q φ h T α u = 0`,
we have `localSlope φ (u r) ≤ ENNReal.ofReal (α r)` almost everywhere on `(0, T)` and
`functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ functionalF ψ φ T α u`. -/
theorem functionalF_localSlope_le_of_tildeFunctionalE_eq_zero {U : Type*} [MetricSpace U]
    {p p' c_ψ q T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {h : ℝ≥0∞ → ℝ≥0∞} {u₀ : U}
    {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hh : IsPenaltyGauge h) (hT : 0 < T)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀)
    (hz : tildeFunctionalE q φ h T α u = 0) :
    (∀ᵐ r ∂timeMeasure T, localSlope φ (u r) ≤ ENNReal.ofReal (α r)) ∧
      functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ functionalF ψ φ T α u := by
  obtain ⟨hα_lp, hu_acp, -⟩ := hadm
  have hmeas := aemeasurable_tildeE_comp hφ (zero_lt_one.trans hq) hh hα_lp.aestronglyMeasurable
    (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hae_slope := ae_localSlope_le_of_tildeFunctionalE_eq_zero hq hφ hh hmeas hz
  refine ⟨hae_slope.mono fun _ hr ↦ hr.2, ?_⟩
  have hint_mono : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) ≤
      ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) := by
    refine lintegral_mono_ae (hae_slope.mono fun r ⟨hα_nn, hsl_le⟩ ↦ ?_)
    have hsl_real : (localSlope φ (u r)).toReal ≤ α r :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsl_le).trans_eq (ENNReal.toReal_ofReal hα_nn)
    exact ENNReal.ofReal_le_ofReal
      ((strictMonoOn_psiStar_Ici hψ).monotoneOn ENNReal.toReal_nonneg hα_nn hsl_real)
  rw [functionalF_def, functionalF_def]
  have hcoe_le : ((∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) : ℝ≥0∞) :
      EReal) ≤ ((∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 hint_mono
  gcongr

/-- Fenchel-Young energy inequality under strong upper gradient assumption `(6.1)`: whenever
`(α, u) ∈ admissibleTrajectories p p' T u₀` with `u₀ ∈ effectiveDomain φ` satisfies
`tildeFunctionalE q φ h T α u = 0`, we have
`0 ≤ functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u`. -/
theorem functionalF_localSlope_nonneg_of_strongUpperGradient {U : Type*} [MetricSpace U]
    {p p' c_ψ q T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {h : ℝ≥0∞ → ℝ≥0∞} {u₀ : U}
    {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hh : IsPenaltyGauge h) (hsl_ug : TauCeti.IsStrongUpperGradient φ (localSlope φ))
    (hT : 0 < T) (hu₀ : u₀ ∈ effectiveDomain φ)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀)
    (hz : tildeFunctionalE q φ h T α u = 0) :
    0 ≤ functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u := by
  by_contra! hneg
  obtain ⟨hα_lp, hu_acp, hu_init⟩ := hadm
  have hmeas := aemeasurable_tildeE_comp hφ (zero_lt_one.trans hq) hh
    hα_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hae_slope := ae_localSlope_le_of_tildeFunctionalE_eq_zero hq hφ hh hmeas hz
  have hcurve := curveOfMaximalSlopePsi_of_functionalF_localSlope_le_zero hφ hψ hsl_ug hT hu₀
    hα_lp hu_acp hu_init hae_slope hneg.le
  have hae_ext : (fun r ↦ ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal)) =ᵐ[
      timeMeasure T] fun r ↦ extPsiStar ψ (localSlope φ (u r)) := by
    filter_upwards [hae_slope] with r hr
    have hlt : localSlope φ (u r) < ∞ := hr.2.trans_lt ENNReal.ofReal_lt_top
    rw [extPsiStar_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hlt.ne]
  have hφ0_top : φ (u 0) ≠ ⊤ :=
    (mem_effectiveDomain_iff φ (u 0)).1 (hcurve.mem_effectiveDomain ⟨le_rfl, hT.le⟩)
  have hφ0_coe : φ (u 0) = ((φ (u 0)).toReal : EReal) :=
    (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm
  have hede := hcurve.ede_eq ⟨hT.le, le_rfl⟩
  have hF0 : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u = 0 := by
    calc functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u
        = (φ (u T) +
            ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
            ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal)) - φ (u 0) := by
          rw [functionalF_def, lintegral_congr_ae hae_ext, timeMeasure_eq_restrict_uIoc hT.le,
            Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            sub_eq_add_neg, sub_eq_add_neg, add_right_comm (φ (u T)),
            add_right_comm (φ (u T) + _)]
      _ = 0 := by rw [hede, hφ0_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  exact (hF0 ▸ hneg).false

/-- Nonnegativity of `tildeFunctionalG` on `admissibleTrajectories p p' T u₀` whenever
`u₀ ∈ effectiveDomain φ` and `localSlope φ` is a strong upper gradient for `φ`. -/
theorem tildeFunctionalG_nonneg_of_mem_admissibleTrajectories {U : Type*} [MetricSpace U]
    {p p' c_ψ q T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {h : ℝ≥0∞ → ℝ≥0∞} {u₀ : U}
    {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hh : IsPenaltyGauge h) (hsl_ug : TauCeti.IsStrongUpperGradient φ (localSlope φ))
    (hT : 0 < T) (hu₀ : u₀ ∈ effectiveDomain φ)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀) :
    0 ≤ tildeFunctionalG q ψ φ h T α u := by
  by_cases hz : tildeFunctionalE q φ h T α u = 0
  · rw [tildeFunctionalG_of_tildeFunctionalE_eq_zero _ _ _ _ _ _ _ hz]
    exact (functionalF_localSlope_nonneg_of_strongUpperGradient
        hφ hψ hq hh hsl_ug hT hu₀ hadm hz).trans
      (functionalF_localSlope_le_of_tildeFunctionalE_eq_zero hφ hψ hq hh hT hadm hz).2
  · rw [tildeFunctionalG_of_tildeFunctionalE_ne_zero _ _ _ _ _ _ _ hz]; exact le_top

/-- Proposition 6.3 (`\label{prop:BEN2}`, Null-minimization 2): without assuming `(2.5)`,
under the strong upper gradient hypothesis `(6.1)`, a curve `u : ℝ → U` is a `ψ`-curve of
maximal slope from `u₀` on `[0, T]` if and only if there exists `α ∈ L^{p'}(0, T)` such that
`(α, u) ∈ K(u⁰)` is a null-minimizer of `tildeFunctionalG` (equivalently of `tildeFunctionalH`)
on `K(u⁰)`. -/
theorem brezisEkelandNayroles_beyond_equiv {U : Type*} [MetricSpace U]
    {p p' c_ψ q T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {h : ℝ≥0∞ → ℝ≥0∞} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hh : IsPenaltyGauge h) (hsl_ug : TauCeti.IsStrongUpperGradient φ (localSlope φ))
    (hT : 0 < T) (hu₀ : u₀ ∈ effectiveDomain φ) (u : ℝ → U) :
    List.TFAE [
      IsCurveOfMaximalSlopePsi p T ψ φ u₀ u,
      ∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        tildeFunctionalG q ψ φ h T α u = 0 ∧
        IsMinOn (Function.uncurry (tildeFunctionalG q ψ φ h T))
          (admissibleTrajectories p p' T u₀) (α, u),
      ∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        tildeFunctionalH q ψ φ h T α u = 0 ∧
        IsMinOn (Function.uncurry (tildeFunctionalH q ψ φ h T))
          (admissibleTrajectories p p' T u₀) (α, u)
    ] := by
  have h_one_to_two_three : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u →
      (∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        tildeFunctionalG q ψ φ h T α u = 0 ∧
        IsMinOn (Function.uncurry (tildeFunctionalG q ψ φ h T))
          (admissibleTrajectories p p' T u₀) (α, u)) ∧
      (∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        tildeFunctionalH q ψ φ h T α u = 0 ∧
        IsMinOn (Function.uncurry (tildeFunctionalH q ψ φ h T))
          (admissibleTrajectories p p' T u₀) (α, u)) := by
    intro hcurve
    let α : ℝ → ℝ := fun r ↦ (localSlope φ (u r)).toReal
    have hmeas_sl : AEMeasurable (fun r ↦ localSlope φ (u r)) (timeMeasure T) :=
      aemeasurable_localSlope_comp hφ (hcurve.memACp.continuousOn hψ.one_lt_p.le hT.le)
    have hα_lp : MemLp α (ENNReal.ofReal p') (timeMeasure T) :=
      hcurve.memLp_localSlope hφ hψ hT hmeas_sl
    have hadm : (α, u) ∈ admissibleTrajectories p p' T u₀ :=
      ⟨hα_lp, hcurve.memACp, hcurve.init_eq⟩
    have hae_dom : ∀ᵐ r ∂timeMeasure T, localSlope φ (u r) < ∞ := by
      filter_upwards [hcurve.ae_mem_domLocalSlope hφ hψ hT hmeas_sl] with r hr
      exact (mem_domLocalSlope_iff φ (u r)).1 hr
    have hmeas_E := aemeasurable_tildeE_comp hφ (zero_lt_one.trans hq) hh
      hα_lp.aestronglyMeasurable (hcurve.memACp.continuousOn hψ.one_lt_p.le hT.le)
    have hE_zero : tildeFunctionalE q φ h T α u = 0 := by
      rw [tildeFunctionalE_eq_zero_iff hmeas_E]
      filter_upwards [hae_dom] with r hr
      rw [tildeE_eq_zero_iff hq hφ hh (α r) (u r)]
      exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hr.ne).ge⟩
    have hF_zero : functionalF ψ φ T α u = 0 := by
      have hede := hcurve.ede_eq ⟨hT.le, le_rfl⟩
      have hae_star : (fun r ↦ ENNReal.ofReal (psiStar ψ (α r))) =ᵐ[timeMeasure T]
          fun r ↦ extPsiStar ψ (localSlope φ (u r)) := by
        filter_upwards [hae_dom] with r hr
        rw [extPsiStar_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne]
      have hφ0_top : φ (u 0) ≠ ⊤ :=
        (mem_effectiveDomain_iff φ (u 0)).1 (hcurve.mem_effectiveDomain ⟨le_rfl, hT.le⟩)
      have hφ0_coe : φ (u 0) = ((φ (u 0)).toReal : EReal) :=
        (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm
      calc functionalF ψ φ T α u
          = (φ (u T) +
              ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
              ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal)) - φ (u 0) := by
            rw [functionalF_def, lintegral_congr_ae hae_star, timeMeasure_eq_restrict_uIoc hT.le,
              Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
              sub_eq_add_neg, sub_eq_add_neg, add_right_comm (φ (u T)),
              add_right_comm (φ (u T) + _)]
        _ = 0 := by rw [hede, hφ0_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    have hG_zero : tildeFunctionalG q ψ φ h T α u = 0 := by
      rw [tildeFunctionalG_of_tildeFunctionalE_eq_zero _ _ _ _ _ _ _ hE_zero, hF_zero]
    have hH_zero : tildeFunctionalH q ψ φ h T α u = 0 :=
      (tildeFunctionalH_eq_zero_iff q ψ φ h T α u).2 ⟨hF_zero.le, hE_zero⟩
    refine ⟨⟨α, hadm, hG_zero, fun pair hpair ↦ ?_⟩, ⟨α, hadm, hH_zero, fun pair hpair ↦ ?_⟩⟩
    · dsimp only [Function.uncurry_apply_pair]; rw [hG_zero]
      exact tildeFunctionalG_nonneg_of_mem_admissibleTrajectories
        hφ hψ hq hh hsl_ug hT hu₀ hpair
    · dsimp only [Function.uncurry_apply_pair]; rw [hH_zero]
      exact tildeFunctionalH_nonneg q ψ φ h T pair.1 pair.2
  have h_imp_one : ∀ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ →
      tildeFunctionalE q φ h T α u = 0 → functionalF ψ φ T α u ≤ 0 →
      IsCurveOfMaximalSlopePsi p T ψ φ u₀ u := by
    intro α hadm hE_zero hF_le
    obtain ⟨hα_lp, hu_acp, hu_init⟩ := hadm
    have hmeas := aemeasurable_tildeE_comp hφ (zero_lt_one.trans hq) hh
      hα_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
    have hae_slope := ae_localSlope_le_of_tildeFunctionalE_eq_zero hq hφ hh hmeas hE_zero
    have hF_sl_le : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ 0 :=
      (functionalF_localSlope_le_of_tildeFunctionalE_eq_zero
        hφ hψ hq hh hT ⟨hα_lp, hu_acp, hu_init⟩ hE_zero).2.trans hF_le
    exact curveOfMaximalSlopePsi_of_functionalF_localSlope_le_zero hφ hψ hsl_ug hT hu₀
      hα_lp hu_acp hu_init hae_slope hF_sl_le
  tfae_have 1 → 2 := fun h ↦ (h_one_to_two_three h).1
  tfae_have 1 → 3 := fun h ↦ (h_one_to_two_three h).2
  tfae_have 2 → 1 := by
    rintro ⟨α, hadm, hG, -⟩
    have hE : tildeFunctionalE q φ h T α u = 0 := by
      by_contra hnz
      rw [tildeFunctionalG_of_tildeFunctionalE_ne_zero _ _ _ _ _ _ _ hnz] at hG
      exact EReal.top_ne_zero hG
    have hF : functionalF ψ φ T α u = 0 := by
      rwa [tildeFunctionalG_of_tildeFunctionalE_eq_zero _ _ _ _ _ _ _ hE] at hG
    exact h_imp_one α hadm hE hF.le
  tfae_have 3 → 1 := by
    rintro ⟨α, hadm, hH, -⟩
    obtain ⟨hF, hE⟩ := (tildeFunctionalH_eq_zero_iff q ψ φ h T α u).1 hH
    exact h_imp_one α hadm hE hF
  tfae_finish

/-- Whenever `(α, u) ∈ admissibleTrajectories p p' T u₀` satisfies
`tildeFunctionalG q ψ φ h T α u = 0`, the control `α` coincides almost everywhere on `(0, T)`
with `r ↦ (localSlope φ (u r)).toReal`. -/
theorem ae_eq_localSlope_of_tildeFunctionalG_eq_zero {U : Type*} [MetricSpace U]
    {p p' c_ψ q T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {h : ℝ≥0∞ → ℝ≥0∞} {u₀ : U}
    {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hh : IsPenaltyGauge h) (hsl_ug : TauCeti.IsStrongUpperGradient φ (localSlope φ))
    (hT : 0 < T) (hu₀ : u₀ ∈ effectiveDomain φ)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀)
    (hG : tildeFunctionalG q ψ φ h T α u = 0) :
    α =ᵐ[timeMeasure T] fun r ↦ (localSlope φ (u r)).toReal := by
  have hE : tildeFunctionalE q φ h T α u = 0 := by
    by_contra hnz
    rw [tildeFunctionalG_of_tildeFunctionalE_ne_zero _ _ _ _ _ _ _ hnz] at hG
    exact EReal.top_ne_zero hG
  have hF_zero : functionalF ψ φ T α u = 0 := by
    rwa [tildeFunctionalG_of_tildeFunctionalE_eq_zero _ _ _ _ _ _ _ hE] at hG
  obtain ⟨hα_lp, hu_acp, hu_init⟩ := hadm
  have hmeas_E := aemeasurable_tildeE_comp hφ (zero_lt_one.trans hq) hh
    hα_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hae_slope := ae_localSlope_le_of_tildeFunctionalE_eq_zero hq hφ hh hmeas_E hE
  have hF_sl_eq : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u =
      functionalF ψ φ T α u :=
    (le_antisymm
      ((functionalF_localSlope_le_of_tildeFunctionalE_eq_zero
        hφ hψ hq hh hT ⟨hα_lp, hu_acp, hu_init⟩ hE).2.trans hF_zero.le)
      (functionalF_localSlope_nonneg_of_strongUpperGradient
        hφ hψ hq hh hsl_ug hT hu₀ ⟨hα_lp, hu_acp, hu_init⟩ hE)).trans hF_zero.symm
  have hI_star_α := lintegral_ofReal_psiStar_ne_top_beyond hψ hα_lp
  have hI_psi := lintegral_extPsi_metricDerivative_ne_top_beyond hψ hT hu_acp
  have hout :
      (∃ α' : ℝ → ℝ, (α', u) ∈ admissibleTrajectories p p' T u₀ ∧
        tildeFunctionalG q ψ φ h T α' u = 0 ∧
        IsMinOn (Function.uncurry (tildeFunctionalG q ψ φ h T))
          (admissibleTrajectories p p' T u₀) (α', u)) ↔
      IsCurveOfMaximalSlopePsi p T ψ φ u₀ u :=
    (brezisEkelandNayroles_beyond_equiv hφ hψ hq hh hsl_ug hT hu₀ u).out 2 1
  have hcurve : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u :=
    hout.mp
      ⟨α, ⟨hα_lp, hu_acp, hu_init⟩, hG, fun pair hpair ↦ by
        dsimp only [Function.uncurry_apply_pair]; rw [hG]
        exact tildeFunctionalG_nonneg_of_mem_admissibleTrajectories
          hφ hψ hq hh hsl_ug hT hu₀ hpair⟩
  have hφ0_top : φ (u 0) ≠ ⊤ :=
    (mem_effectiveDomain_iff φ (u 0)).1 (hcurve.mem_effectiveDomain ⟨le_rfl, hT.le⟩)
  have hφT_top : φ (u T) ≠ ⊤ :=
    (mem_effectiveDomain_iff φ (u T)).1 (hcurve.mem_effectiveDomain ⟨hT.le, le_rfl⟩)
  let B : ℝ := (φ (u T)).toReal - (φ (u 0)).toReal +
    (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)).toReal
  have hbase_eq : φ (u T) - φ (u 0) +
      ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) =
      (B : EReal) := by
    rw [(EReal.coe_toReal hφT_top (hφ.ne_bot _)).symm,
      (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm,
      ← EReal.coe_sub, ← EReal.coe_ennreal_toReal hI_psi, ← EReal.coe_add]
  have hpt_le : ∀ᵐ r ∂timeMeasure T,
      ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) ≤
        ENNReal.ofReal (psiStar ψ (α r)) := by
    filter_upwards [hae_slope] with r ⟨hα_nn, hsl_le⟩
    have hsl_real : (localSlope φ (u r)).toReal ≤ α r :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsl_le).trans_eq (ENNReal.toReal_ofReal hα_nn)
    exact ENNReal.ofReal_le_ofReal
      ((strictMonoOn_psiStar_Ici hψ).monotoneOn ENNReal.toReal_nonneg hα_nn hsl_real)
  have hI_star_sl : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) ≠ ∞ :=
    ne_top_of_le_ne_top hI_star_α (lintegral_mono_ae hpt_le)
  have hlint_eq : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) =
      ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) := by
    rw [functionalF_def, functionalF_def, hbase_eq, ← EReal.coe_ennreal_toReal hI_star_sl,
      ← EReal.coe_ennreal_toReal hI_star_α, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hF_sl_eq
    exact (ENNReal.toReal_eq_toReal_iff' hI_star_sl hI_star_α).1 (by linarith)
  have hmeas_α : AEMeasurable (fun r ↦ ENNReal.ofReal (psiStar ψ (α r))) (timeMeasure T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_psiStar hψ).measurable.comp_aemeasurable hα_lp.aestronglyMeasurable.aemeasurable)
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hpt_le hI_star_sl hmeas_α hlint_eq.ge,
    hae_slope] with r hr_eq ⟨hα_nn, _⟩
  have hpsi_eq : psiStar ψ (localSlope φ (u r)).toReal = psiStar ψ (α r) :=
    (ENNReal.ofReal_eq_ofReal_iff (psiStar_nonneg hψ _) (psiStar_nonneg hψ _)).1 hr_eq
  exact ((strictMonoOn_psiStar_Ici hψ).injOn ENNReal.toReal_nonneg hα_nn hpsi_eq).symm

end BeyondSlopeBENPrinciple

/-! ### Proposition 6.4: Reduction to `reducedE` and `functionalG` When `minimalSlopeMu q φ < ⊤` -/

section FiniteMinimalSlopeReduction

/-- Proposition 6.4 (pointwise zero-sublevel coincidence, lines 1386–1390): whenever
`minimalSlopeMu q φ < ⊤`, `tildeE q φ h` and `reducedE q (minimalSlopeMu q φ).toReal φ` have
identical zero sets. -/
theorem tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top {U : Type*} [MetricSpace U]
    {q : ℝ} (hq : 1 < q) {φ : U → EReal} (hφ : IsDrivingEnergy φ)
    {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) (hfin : minimalSlopeMu q φ < ⊤)
    (α : ℝ) (u : U) :
    tildeE q φ h α u = 0 ↔ reducedE q (minimalSlopeMu q φ).toReal φ α u = 0 := by
  rw [tildeE_eq_zero_iff hq hφ hh α u,
    reducedE_eq_zero_iff_localSlope_le hφ (zero_lt_one.trans hq) ENNReal.toReal_nonneg
      (localSlope_eq_muSlope_minimalSlopeMu_toReal hfin) α u]

/-- Proposition 6.4 (global constrained functional coincidence): whenever `minimalSlopeMu q φ < ⊤`,
`tildeFunctionalG q ψ φ h T α u = functionalG q (minimalSlopeMu q φ).toReal ψ φ T α u` for every
`AEStronglyMeasurable` control `α` and continuous curve `u` on `[0, T]`. -/
theorem tildeFunctionalG_eq_of_minimalSlopeMu_lt_top {U : Type*} [MetricSpace U]
    {q : ℝ} (hq : 1 < q) (ψ : ℝ → ℝ) {φ : U → EReal} (hφ : IsDrivingEnergy φ)
    {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) (hfin : minimalSlopeMu q φ < ⊤)
    {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hα : AEStronglyMeasurable α (timeMeasure T)) (hu : ContinuousOn u (Icc 0 T)) :
    tildeFunctionalG q ψ φ h T α u = functionalG q (minimalSlopeMu q φ).toReal ψ φ T α u := by
  have hmeas_tilde := aemeasurable_tildeE_comp hφ (zero_lt_one.trans hq) hh hα hu
  have hmeas_red := aemeasurable_reducedE_comp (minimalSlopeMu q φ).toReal hφ
    (zero_lt_one.trans hq) hα hu
  have hzero_iff : tildeFunctionalE q φ h T α u = 0 ↔
      functionalEMeas q (minimalSlopeMu q φ).toReal φ T α u = 0 := by
    rw [tildeFunctionalE_eq_zero_iff hmeas_tilde, functionalEMeas_eq_zero_iff hmeas_red]
    refine ⟨fun hae ↦ hae.mono fun r hr ↦ ?_, fun hae ↦ hae.mono fun r hr ↦ ?_⟩
    · exact (tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top
        hq hφ hh hfin (α r) (u r)).1 hr
    · exact (tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top
        hq hφ hh hfin (α r) (u r)).2 hr
  by_cases hz : tildeFunctionalE q φ h T α u = 0
  · rw [tildeFunctionalG_of_tildeFunctionalE_eq_zero _ _ _ _ _ _ _ hz,
      functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ (hzero_iff.1 hz)]
  · rw [tildeFunctionalG_of_tildeFunctionalE_ne_zero _ _ _ _ _ _ _ hz,
      functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ (mt hzero_iff.2 hz)]

/-- On `admissibleTrajectories p p' T u₀` with `1 ≤ p` and `0 ≤ T`, `tildeFunctionalG` and
`functionalG` with `μ₀ = (minimalSlopeMu q φ).toReal` coincide pointwise whenever
`minimalSlopeMu q φ < ⊤`. -/
theorem tildeFunctionalG_eq_on_admissibleTrajectories_of_minimalSlopeMu_lt_top
    {U : Type*} [MetricSpace U] {p p' q T : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T)
    (hq : 1 < q) (ψ : ℝ → ℝ) {φ : U → EReal} (hφ : IsDrivingEnergy φ)
    {h : ℝ≥0∞ → ℝ≥0∞} (hh : IsPenaltyGauge h) (hfin : minimalSlopeMu q φ < ⊤)
    {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀) :
    tildeFunctionalG q ψ φ h T α u = functionalG q (minimalSlopeMu q φ).toReal ψ φ T α u :=
  tildeFunctionalG_eq_of_minimalSlopeMu_lt_top hq ψ hφ hh hfin
    hadm.1.aestronglyMeasurable (hadm.2.1.continuousOn hp hT)

end FiniteMinimalSlopeReduction

/-! ### Non-Vacuity Witness: Double-Well Potential `(x² - 1)²` (`minimalSlopeMu = ⊤`) -/

section DoubleWellWitness

/-- The double-well potential `x ↦ (x² - 1)²` on `ℝ` is a driving energy. -/
theorem isDrivingEnergy_doubleWell :
    IsDrivingEnergy (fun x : ℝ ↦ ((((x ^ 2 - 1) ^ 2 : ℝ)) : EReal)) := by
  refine (isDrivingEnergy_iff _).2 ⟨fun c ↦ ?_, fun x ↦ ?_, ?_⟩
  · let R : ℝ := Real.sqrt (Real.sqrt (max c 0) + 1)
    have hsub : {x : ℝ | ((((x ^ 2 - 1) ^ 2 : ℝ)) : EReal) ≤ (c : EReal)} ⊆ Icc (-R) R := by
      intro x hx
      change ((((x ^ 2 - 1) ^ 2 : ℝ)) : EReal) ≤ (c : EReal) at hx
      rw [EReal.coe_le_coe_iff] at hx
      have habs1 : |x ^ 2 - 1| ≤ Real.sqrt (max c 0) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hx.trans (le_max_left c 0))
      have hx2 : x ^ 2 ≤ Real.sqrt (max c 0) + 1 := by linarith [le_abs_self (x ^ 2 - 1)]
      exact abs_le.1 (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx2)
    have hclosed : IsClosed {x : ℝ | ((((x ^ 2 - 1) ^ 2 : ℝ)) : EReal) ≤ (c : EReal)} := by
      have hcont : Continuous fun x : ℝ ↦ (x ^ 2 - 1) ^ 2 :=
        ((continuous_id.pow 2).sub continuous_const).pow 2
      have heq : {x : ℝ | ((((x ^ 2 - 1) ^ 2 : ℝ)) : EReal) ≤ (c : EReal)} =
          (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) ⁻¹' Iic c := by
        ext x; simp only [mem_ofPred_eq, mem_preimage, mem_Iic, EReal.coe_le_coe_iff]
      rw [heq]; exact (isClosed_Iic (a := c)).preimage hcont
    exact isCompact_Icc.of_isClosed_subset hclosed hsub
  · exact EReal.coe_nonneg.2 (sq_nonneg _)
  · exact ⟨1, by simp⟩

/-- Local descending slope of the double-well potential `x ↦ (x² - 1)²` on `ℝ` is
`ENNReal.ofReal |4 * x * (x² - 1)|`. -/
theorem localSlope_doubleWell (x : ℝ) :
    localSlope (fun y : ℝ ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal)) x =
      ENNReal.ofReal |4 * x * (x ^ 2 - 1)| := by
  rw [localSlope_of_ne_top (φ := fun y : ℝ ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal))
    (EReal.coe_ne_top _)]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * x) x := by
    convert ((hasDerivAt_id' x).pow 2).sub_const (1 : ℝ) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - 1) ^ 2) (4 * x * (x ^ 2 - 1)) x := by
    convert hd1.pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [hd2.descendingSlope_eq, Real.eNorm_eq_ofReal_abs]

/-- For the double-well potential `φ(x) = (x² - 1)²` with `q = 3`, `minimalSlopeMu 3 φ = ⊤`,
witnessing a genuine smooth driving energy outside the global `(2.5)` regime. -/
theorem minimalSlopeMu_doubleWell_eq_top :
    minimalSlopeMu 3 (fun y : ℝ ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal)) = ⊤ := by
  rw [minimalSlopeMu_eq_top_iff]
  intro μ hμ hEq
  let φ : ℝ → EReal := fun y ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal)
  have hmu0 : muSlope 3 μ φ 0 = 0 := by
    rw [← congrFun hEq 0, localSlope_doubleWell 0]; simp
  let v : ℝ := 1 / (μ + 2)
  have hv_pos : 0 < v := div_pos zero_lt_one (by linarith)
  have hv_lt_one : v < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hdist : dist (0 : ℝ) v = v := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hv_pos]
  have hnum : (φ 0).toReal - (φ v).toReal = v ^ 2 * (2 - v ^ 2) := by
    change ((0 : ℝ) ^ 2 - 1) ^ 2 - (v ^ 2 - 1) ^ 2 = v ^ 2 * (2 - v ^ 2); ring
  have hratio : ((φ 0).toReal - (φ v).toReal) / dist (0 : ℝ) v -
      μ * dist (0 : ℝ) v ^ ((3 : ℝ) - 1) = v * (2 - v ^ 2 - μ * v) := by
    rw [hnum, hdist, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hv_ne : v ≠ 0 := hv_pos.ne'
    field_simp [hv_ne]
  have hμv_lt : μ * v < 1 := by
    have h1 : μ * v = μ / (μ + 2) := by dsimp [v]; ring
    rw [h1, div_lt_one (by linarith)]; linarith
  have hpos_ratio : 0 < ((φ 0).toReal - (φ v).toReal) / dist (0 : ℝ) v -
      μ * dist (0 : ℝ) v ^ ((3 : ℝ) - 1) := by
    rw [hratio]; exact mul_pos hv_pos (by nlinarith)
  have hle_mu : ENNReal.ofReal
      (((φ 0).toReal - (φ v).toReal) / dist (0 : ℝ) v -
        μ * dist (0 : ℝ) v ^ ((3 : ℝ) - 1)) ≤ muSlope 3 μ φ 0 := by
    rw [muSlope_of_ne_top (φ := φ) 3 μ (EReal.coe_ne_top _)]
    have hmax : max ((φ 0).toReal - (φ v).toReal) 0 = (φ 0).toReal - (φ v).toReal :=
      max_eq_left (by rw [hnum]; nlinarith [sq_nonneg v])
    refine le_iSup₂_of_le v hv_pos.ne' ?_
    simp only [φ, EReal.coe_ne_top, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (by rw [hmax])
  rw [hmu0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle_mu
  linarith

/-- The local descending slope of `x ↦ (x² - 1)²` on `ℝ` is a strong upper gradient. -/
theorem isStrongUpperGradient_localSlope_doubleWell :
    TauCeti.IsStrongUpperGradient (fun y : ℝ ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal))
      (localSlope (fun y : ℝ ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal))) := by
  have heq : localSlope (fun y : ℝ ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal)) =
      TauCeti.descendingSlope (fun y : ℝ ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal)) := by
    ext y; exact localSlope_of_ne_top (EReal.coe_ne_top _)
  rw [heq]
  have hcd : ContDiff ℝ 1 (fun y : ℝ ↦ (y ^ 2 - 1) ^ 2) :=
    ((contDiff_id.pow 2).sub contDiff_const).pow 2
  exact hcd.locallyLipschitz.isStrongUpperGradient_descendingSlope

/-- Joint non-vacuity of Proposition 6.3 (`brezisEkelandNayroles_beyond_equiv`) on the
double-well potential `φ(x) = (x² - 1)²` with `q = 3` (where `minimalSlopeMu 3 φ = ⊤`),
stationary trajectory `u(t) = 1` on `[0, 1]`, quadratic dissipation `ψ = powerDissipation 2`,
and penalty gauge `h = indicatorZeroGauge`. -/
theorem brezisEkelandNayroles_beyond_doubleWell_nonvacuous :
    let φ : ℝ → EReal := fun y ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal)
    IsDrivingEnergy φ ∧
    minimalSlopeMu 3 φ = ⊤ ∧
    TauCeti.IsStrongUpperGradient φ (localSlope φ) ∧
    IsCurveOfMaximalSlopePsi 2 1 (powerDissipation 2) φ 1 (fun _ : ℝ ↦ (1 : ℝ)) ∧
    tildeFunctionalG 3 (powerDissipation 2) φ indicatorZeroGauge 1 (fun _ : ℝ ↦ (0 : ℝ))
      (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
  dsimp only
  set φ : ℝ → EReal := fun y ↦ ((((y ^ 2 - 1) ^ 2 : ℝ)) : EReal)
  have hφ : IsDrivingEnergy φ := isDrivingEnergy_doubleWell
  have hφ1 : φ 1 = 0 := by dsimp [φ]; norm_num
  have hsl1 : localSlope φ 1 = 0 := by rw [localSlope_doubleWell 1]; simp
  have hmd : ∀ r : ℝ, TauCeti.metricDerivative (fun _ : ℝ ↦ (1 : ℝ)) r = 0 := fun r ↦ by
    refine TauCeti.metricDerivative_eq_of_tendsto ?_
    simp only [edist_self, ENNReal.zero_div]
    exact tendsto_const_nhds
  have hpsi0 : extPsi (powerDissipation 2) 0 = 0 := by
    rw [← ENNReal.ofReal_zero, extPsi_ofReal le_rfl, powerDissipation_def]; simp
  have hstar0 : extPsiStar (powerDissipation 2) 0 = 0 := by
    rw [← ENNReal.ofReal_zero, extPsiStar_ofReal le_rfl,
      psiStar_powerDissipation Real.HolderConjugate.two_two]; simp
  have hcurve : IsCurveOfMaximalSlopePsi 2 1 (powerDissipation 2) φ 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hconst : (fun _ : ℝ ↦ (φ 1).toReal) = fun _ ↦ 0 := by ext; simp [hφ1]
    refine isCurveOfMaximalSlopePsi_iff.2 ⟨?_, rfl, ?_, ?_, ?_, fun t _ ↦ ?_⟩
    · exact (memACp_iff 2 1 (fun _ : ℝ ↦ (1 : ℝ))).2
        ⟨fun _ ↦ 0, memLp_const 0, fun _ _ _ _ _ ↦ by simp⟩
    · exact fun _ _ ↦ (mem_effectiveDomain_iff _ _).2 (by simp [hφ1])
    · rw [hconst]
      exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    · rw [hconst, deriv_const']; exact memLp_const 0
    · simp only [hφ1, hmd, hsl1, hpsi0, hstar0, lintegral_zero, EReal.coe_ennreal_zero, add_zero]
  have hG : tildeFunctionalG 3 (powerDissipation 2) φ indicatorZeroGauge 1
      (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    have hpt : tildeE 3 φ indicatorZeroGauge 0 1 = 0 := by
      rw [tildeE_eq_zero_iff (by norm_num) hφ isPenaltyGauge_indicatorZeroGauge 0 1]
      exact ⟨le_rfl, by simp [hsl1]⟩
    have hE : tildeFunctionalE 3 φ indicatorZeroGauge 1
        (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
      rw [tildeFunctionalE_def]; simp only [hpt, lintegral_zero]
    rw [tildeFunctionalG_of_tildeFunctionalE_eq_zero _ _ _ _ _ _ _ hE, functionalF_def]
    have hps0 : ENNReal.ofReal (psiStar (powerDissipation 2) 0) = 0 := by
      rw [psiStar_powerDissipation Real.HolderConjugate.two_two]; simp
    simp only [hφ1, hmd, hpsi0, hps0, lintegral_zero, EReal.coe_ennreal_zero, sub_zero, add_zero]
  exact ⟨hφ, minimalSlopeMu_doubleWell_eq_top, isStrongUpperGradient_localSlope_doubleWell,
    hcurve, hG⟩

end DoubleWellWitness

end Papers.arxiv_2606_14432

end

end
