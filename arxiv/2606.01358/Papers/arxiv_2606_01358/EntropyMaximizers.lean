module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2606_01358.RayleighJeansMoments

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Stationary Measure Entropy Maximizers and Condensation Thresholds

Formalizes Section 7.1.2 (`\label{section_rigorous_stationary}`, lines 2241–2331, Theorem 2
`\label{maintheorem}`) of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the
kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms.

## Main declarations

* Measure moments, extended-real entropy & Gibbs inequality: `measureMass`, `measureEnergy`,
  `posLogENNReal`, `negLogENNReal`, `measureEntropy`, `measureEntropy_le_gibbs`,
  `measureEntropy_eq_gibbs_iff`.
* Entropy maximizers across interior and condensation regimes (Theorem 2): `IsEntropyMaximizer`,
  `isEntropyMaximizer_interior_iff`, `existsUnique_entropyMaximizer_interior`,
  `isEntropyMaximizer_upperCondensation_iff`, `exists_entropyMaximizer_upperCondensation`,
  `isEntropyMaximizer_lowerCondensation_iff`, `exists_entropyMaximizer_lowerCondensation`.
* Concrete dispersions & source counterexamples: `isNormalizedDispersion_fputDispersion`,
  `lowerEnergyThreshold_fputDispersion`, `upperEnergyThreshold_fputDispersion`,
  `lowCuspDispersion`, `highCuspDispersion`,
  `counterexample_printed_lowerCondensation_singularMass`,
  `counterexample_printed_upperCondensation_singularMass`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_01358

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosEntropyMax : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private lemma brillouinMeasure_singleton (ξ₀ : T) : μB {ξ₀} = 0 := by
  rw [brillouinMeasure_def]; refine nonpos_iff_eq_zero.mp ((measure_mono (fun _ h ↦ by
    simp [mem_singleton_iff.mp h] : ({ξ₀} : Set T) ⊆ Metric.closedBall ξ₀ 0)).trans_eq ?_)
  rw [AddCircle.volume_closedBall, mul_zero, min_eq_right Real.two_pi_pos.le, ENNReal.ofReal_zero]
private lemma integral_const_brillouin (c : ℝ) : ∫ _ : T, c ∂μB = 2 * Real.pi * c := by
  rw [integral_const, Measure.real, brillouinMeasure_univ,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]

/-! ### 4. Measure Moments, Extended-Real Entropy, Gibbs Inequality, and Entropy Maximizers -/

/-- Total mass $\mathcal{M}(\mu) = \mu(\mathbb{T})$. -/
def measureMass (μ : Measure (AddCircle (2 * Real.pi))) : ℝ := (μ Set.univ).toReal
theorem measureMass_def (μ : Measure (AddCircle (2 * Real.pi))) :
    measureMass μ = (μ Set.univ).toReal := by rfl
/-- Total energy $\mathcal{E}(\mu) = \int_{\mathbb{T}} \omega\,\mathrm{d}\mu$. -/
def measureEnergy (ω : AddCircle (2 * Real.pi) → ℝ) (μ : Measure (AddCircle (2 * Real.pi))) : ℝ :=
  ∫ ξ, ω ξ ∂μ
theorem measureEnergy_def (ω : AddCircle (2 * Real.pi) → ℝ)
    (μ : Measure (AddCircle (2 * Real.pi))) : measureEnergy ω μ = ∫ ξ, ω ξ ∂μ := by rfl
/-- Necessary moment bounds `\eqref{admissible}`:
$a\mathcal{M}(\mu) \le \mathcal{E}(\mu) \le \mathcal{M}(\mu)$. -/
theorem measureEnergy_bounds {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) (μ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure μ] :
    a * measureMass μ ≤ measureEnergy ω μ ∧ measureEnergy ω μ ≤ measureMass μ := by
  have hint := hω.integrable μ
  have h1 : ∫ _ : T, (1 : ℝ) ∂μ = measureMass μ := by
    rw [integral_const, Measure.real, smul_eq_mul, mul_one, measureMass_def]
  have ha : ∫ _ : T, a ∂μ = a * measureMass μ := by
    rw [integral_const, Measure.real, smul_eq_mul, mul_comm, measureMass_def]
  exact ⟨ha ▸ integral_mono (integrable_const _) hint hω.2.2.1,
    h1 ▸ integral_mono hint (integrable_const _) hω.2.2.2.2.1⟩

private lemma integral_eq_zero_iff_measure_ne_zero {g : T → ℝ} (hg : Continuous g)
    (hnn : ∀ ξ, 0 ≤ g ξ) (μ : Measure T) [IsFiniteMeasure μ] :
    (∫ ξ, g ξ ∂μ = 0) ↔ μ {ξ | g ξ ≠ 0} = 0 := by
  rw [integral_eq_zero_iff_of_nonneg hnn
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)),
    Filter.EventuallyEq, ae_iff]; rfl

/-- Positive part of $\ln u$ in $[0, \infty]$. -/
def posLogENNReal (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (if 1 ≤ u then Real.log u else 0)
theorem posLogENNReal_def (u : ℝ) :
    posLogENNReal u = ENNReal.ofReal (if 1 ≤ u then Real.log u else 0) := by rfl
/-- Negative part of $\ln u$ in $[0, \infty]$ ($\top$ for $u \le 0$). -/
def negLogENNReal (u : ℝ) : ℝ≥0∞ :=
  if u ≤ 0 then ⊤ else ENNReal.ofReal (if u < 1 then -Real.log u else 0)
theorem negLogENNReal_def (u : ℝ) :
    negLogENNReal u = if u ≤ 0 then ⊤ else ENNReal.ofReal (if u < 1 then -Real.log u else 0) := by
  rfl
/-- Extended-real entropy $S(\mu) = \int_{\mathbb{T}} \ln(\mathrm{d}\mu/\mathrm{d}\xi)$. -/
def measureEntropy (μ : Measure (AddCircle (2 * Real.pi))) : EReal :=
  ((∫⁻ ξ, posLogENNReal ((μ.rnDeriv brillouinMeasure ξ).toReal)
    ∂brillouinMeasure).toReal : EReal) -
    ((∫⁻ ξ, negLogENNReal ((μ.rnDeriv brillouinMeasure ξ).toReal) ∂brillouinMeasure) : EReal)
theorem measureEntropy_def (μ : Measure (AddCircle (2 * Real.pi))) :
    measureEntropy μ =
      ((∫⁻ ξ, posLogENNReal ((μ.rnDeriv brillouinMeasure ξ).toReal)
        ∂brillouinMeasure).toReal : EReal) -
      ((∫⁻ ξ, negLogENNReal ((μ.rnDeriv brillouinMeasure ξ).toReal)
        ∂brillouinMeasure) : EReal) := by rfl

private lemma measurable_posLogENNReal : Measurable posLogENNReal :=
  ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_Ici (a := (1 : ℝ))) Real.measurable_log measurable_const)
private lemma measurable_negLogENNReal : Measurable negLogENNReal :=
  Measurable.ite (measurableSet_Iic (a := (0 : ℝ))) measurable_const
    (ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_Iio (a := (1 : ℝ))) Real.measurable_log.neg measurable_const))
private lemma integrable_rnDensity (μ : Measure T) [IsFiniteMeasure μ] :
    Integrable (fun ξ ↦ (μ.rnDeriv μB ξ).toReal) μB :=
  integrable_toReal_of_lintegral_ne_top (μ.measurable_rnDeriv μB).aemeasurable
    (μ.lintegral_rnDeriv_lt_top μB).ne
private lemma measureMass_lebesgue_split (μ : Measure T) [IsFiniteMeasure μ] :
    measureMass μ =
      phononMass (fun ξ ↦ (μ.rnDeriv μB ξ).toReal) + measureMass (μ.singularPart μB) := by
  have _ : IsFiniteMeasure (μ.singularPart μB) := isFiniteMeasure_of_le μ (μ.singularPart_le μB)
  have h1 : μ Set.univ = μ.singularPart μB Set.univ + ∫⁻ ξ, μ.rnDeriv μB ξ ∂μB := by
    conv_lhs => rw [μ.haveLebesgueDecomposition_add μB]
    rw [add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h2 : phononMass (fun ξ ↦ (μ.rnDeriv μB ξ).toReal) = (∫⁻ ξ, μ.rnDeriv μB ξ ∂μB).toReal := by
    rw [phononMass_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) (integrable_rnDensity μ).aestronglyMeasurable]
    exact congr_arg ENNReal.toReal
      (lintegral_congr_ae ((μ.rnDeriv_lt_top μB).mono fun _ h ↦ ENNReal.ofReal_toReal h.ne))
  rw [measureMass_def, measureMass_def, h1,
    ENNReal.toReal_add (measure_ne_top _ _) (μ.lintegral_rnDeriv_lt_top μB).ne, h2, add_comm]
private lemma measureEnergy_lebesgue_split {ω : T → ℝ} {a : ℝ} (hω : IsNormalizedDispersion ω a)
    (μ : Measure T) [IsFiniteMeasure μ] :
    measureEnergy ω μ = phononEnergy ω (fun ξ ↦ (μ.rnDeriv μB ξ).toReal) +
      measureEnergy ω (μ.singularPart μB) := by
  have _ : IsFiniteMeasure (μ.singularPart μB) := isFiniteMeasure_of_le μ (μ.singularPart_le μB)
  have _ : IsFiniteMeasure (brillouinMeasure.withDensity (μ.rnDeriv μB)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact μ.lintegral_rnDeriv_lt_top μB⟩
  have h1 : ∫ ξ, ω ξ ∂μ = ∫ ξ, ω ξ ∂(μ.singularPart μB) +
      ∫ ξ, ω ξ ∂(brillouinMeasure.withDensity (μ.rnDeriv μB)) := by
    conv_lhs => rw [μ.haveLebesgueDecomposition_add μB]
    exact integral_add_measure (hω.integrable _) (hω.integrable _)
  rw [measureEnergy_def, measureEnergy_def, h1, integral_withDensity_eq_integral_toReal_smul
    (μ.measurable_rnDeriv μB) (μ.rnDeriv_lt_top μB), phononEnergy_def, add_comm]
  simp_rw [smul_eq_mul, mul_comm]

/-- When $f = \mathrm{d}\mu/\mathrm{d}\xi > 0$ a.e. and $\ln f \in L^1$, `measureEntropy μ` equals
$\int_{\mathbb{T}} \ln f\,\mathrm{d}\xi$. -/
theorem measureEntropy_eq_integral_log {μ : Measure (AddCircle (2 * Real.pi))}
    (hpos : ∀ᵐ ξ ∂brillouinMeasure, 0 < (μ.rnDeriv brillouinMeasure ξ).toReal)
    (hint : Integrable (fun ξ ↦ Real.log ((μ.rnDeriv brillouinMeasure ξ).toReal))
      brillouinMeasure) :
    measureEntropy μ =
      ((∫ ξ, Real.log ((μ.rnDeriv brillouinMeasure ξ).toReal) ∂brillouinMeasure : ℝ) : EReal) := by
  let f : T → ℝ := fun ξ ↦ (μ.rnDeriv μB ξ).toReal
  have hpi : Integrable (fun ξ ↦ max (Real.log (f ξ)) 0) μB := hint.sup (integrable_const (0 : ℝ))
  have hni : Integrable (fun ξ ↦ max (-Real.log (f ξ)) 0) μB :=
    hint.neg.sup (integrable_const (0 : ℝ))
  have hP : (∫⁻ ξ, posLogENNReal (f ξ) ∂μB).toReal = ∫ ξ, max (Real.log (f ξ)) 0 ∂μB := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ξ ↦ le_max_right (Real.log (f ξ)) 0)
      hpi.aestronglyMeasurable]
    refine congr_arg ENNReal.toReal (lintegral_congr_ae (hpos.mono fun ξ hξ ↦ ?_))
    dsimp only; rw [posLogENNReal_def]; split_ifs with h1
    · rw [max_eq_left (Real.log_nonneg h1)]
    · rw [max_eq_right (Real.log_nonpos hξ.le (not_le.mp h1).le)]
  have hNeq : ∫⁻ ξ, negLogENNReal (f ξ) ∂μB = ∫⁻ ξ, ENNReal.ofReal (max (-Real.log (f ξ)) 0) ∂μB :=
    lintegral_congr_ae (hpos.mono fun ξ hξ ↦ by
      dsimp only; rw [negLogENNReal_def]; split_ifs with h0 h1
      · linarith
      · rw [max_eq_left (neg_nonneg.mpr (Real.log_nonpos hξ.le h1.le))]
      · rw [max_eq_right (neg_nonpos.mpr (Real.log_nonneg (not_lt.mp h1)))])
  have hNlt : ∫⁻ ξ, negLogENNReal (f ξ) ∂μB < ⊤ :=
    hNeq ▸ (lintegral_mono fun _ ↦ (Real.eNorm_eq_ofReal (le_max_right _ _)).ge).trans_lt hni.2
  have hN : (∫⁻ ξ, negLogENNReal (f ξ) ∂μB).toReal = ∫ ξ, max (-Real.log (f ξ)) 0 ∂μB := by
    rw [hNeq, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ξ ↦ le_max_right (-Real.log (f ξ)) 0) hni.aestronglyMeasurable]
  rw [measureEntropy_def]
  change ((∫⁻ ξ, posLogENNReal (f ξ) ∂μB).toReal : EReal) -
    ((∫⁻ ξ, negLogENNReal (f ξ) ∂μB) : EReal) = _
  rw [hP, ← ENNReal.ofReal_toReal hNlt.ne, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, hN, ← EReal.coe_sub, ← integral_sub hpi hni]
  refine congr_arg Real.toEReal (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
  dsimp only; rcases le_total 0 (Real.log (f ξ)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

private lemma measureEntropy_ne_bot_iff {μ : Measure T} [IsFiniteMeasure μ] :
    measureEntropy μ ≠ ⊥ ↔
      (∀ᵐ ξ ∂μB, 0 < (μ.rnDeriv μB ξ).toReal) ∧
        Integrable (fun ξ ↦ Real.log ((μ.rnDeriv μB ξ).toReal)) μB := by
  let f : T → ℝ := fun ξ ↦ (μ.rnDeriv μB ξ).toReal
  refine ⟨fun hne ↦ ?_, fun ⟨hp, hi⟩ ↦ measureEntropy_eq_integral_log hp hi ▸ EReal.coe_ne_bot _⟩
  have hNne : ∫⁻ ξ, negLogENNReal (f ξ) ∂μB ≠ ⊤ := fun ht ↦ hne (by
    rw [measureEntropy_def]; change _ - ((∫⁻ ξ, negLogENNReal (f ξ) ∂μB) : EReal) = ⊥
    rw [ht, EReal.coe_ennreal_top, EReal.sub_top])
  have hfm : Measurable f := (μ.measurable_rnDeriv μB).ennreal_toReal
  have hpos : ∀ᵐ ξ ∂μB, 0 < f ξ := by
    filter_upwards [ae_lt_top (measurable_negLogENNReal.comp hfm) hNne] with ξ hξ
    by_contra hle; dsimp only [Function.comp_apply] at hξ
    rw [negLogENNReal_def] at hξ; split_ifs at hξ <;> first | exact lt_irrefl _ hξ | linarith
  have hPlt : ∫⁻ ξ, posLogENNReal (f ξ) ∂μB < ⊤ := (lintegral_mono fun ξ ↦ (by
    rw [posLogENNReal_def]; split_ifs with h
    · exact ENNReal.ofReal_le_ofReal
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    · simp : posLogENNReal (f ξ) ≤ ENNReal.ofReal (f ξ)).trans ENNReal.ofReal_toReal_le).trans_lt
      (μ.lintegral_rnDeriv_lt_top μB)
  refine ⟨hpos, ⟨(Real.measurable_log.comp hfm).aestronglyMeasurable, ?_⟩⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hPlt, lt_top_iff_ne_top.mpr hNne⟩)
  rw [← lintegral_add_left (f := fun ξ ↦ posLogENNReal (f ξ)) (measurable_posLogENNReal.comp hfm)]
  refine lintegral_mono_ae (hpos.mono fun ξ hξ ↦ ?_); rw [posLogENNReal_def, negLogENNReal_def]
  rcases le_or_gt 1 (f ξ) with h1 | h1
  · simp [f, h1, not_le.mpr hξ, not_lt.mpr h1, Real.eNorm_eq_ofReal (Real.log_nonneg h1)]
  · simp only [not_le.mpr h1, not_le.mpr hξ, h1, ↓reduceIte, ENNReal.ofReal_zero, zero_add]
    rw [← Real.eNorm_eq_ofReal (neg_nonneg.mpr (Real.log_nonpos hξ.le h1.le)), eNorm_neg]
private lemma integrable_log_rjDensity {ω : T → ℝ} {a β γ : ℝ} (hω : IsNormalizedDispersion ω a)
    (hadm : IsAdmissibleRJParam a β γ) (hint : Integrable (rjDensity ω β γ) μB) :
    Integrable (fun ξ ↦ Real.log (rjDensity ω β γ ξ)) μB := by
  have hm : Measurable (rjDensity ω β γ) := by
    rw [show rjDensity ω β γ = fun ξ ↦ (β * ω ξ + γ)⁻¹ from funext (rjDensity_apply ω β γ)]
    have := hω.1.measurable; fun_prop
  refine ((integrable_const (|β| + |γ|)).add hint).mono'
    (Real.measurable_log.comp hm).aestronglyMeasurable ?_
  filter_upwards [(isAdmissibleRJParam_iff_ae_pos hω).mp hadm] with ξ hξ
  simp only [Pi.add_apply, rjDensity_apply, Real.norm_eq_abs]; have hip := inv_pos.mpr hξ
  have h1 : |β * ω ξ| ≤ |β| := by
    rw [abs_mul, abs_of_nonneg (hω.2.1.trans (hω.2.2.1 ξ))]
    exact mul_le_of_le_one_right (abs_nonneg _) (hω.2.2.2.2.1 ξ)
  rcases le_or_gt 1 (β * ω ξ + γ)⁻¹ with h1' | h1'
  · rw [abs_of_nonneg (Real.log_nonneg h1')]
    linarith [Real.log_le_sub_one_of_pos hip, abs_nonneg β, abs_nonneg γ]
  · rw [abs_of_nonpos (Real.log_nonpos hip.le h1'.le), Real.log_inv, neg_neg]
    linarith [Real.log_le_sub_one_of_pos hξ, le_abs_self (β * ω ξ), le_abs_self γ, hip]
private lemma gibbs_gap_identity {ω : T → ℝ} {a β γ : ℝ} (hω : IsNormalizedDispersion ω a)
    (hadm : IsAdmissibleRJParam a β γ) (hint : Integrable (rjDensity ω β γ) μB)
    (μ : Measure T) [IsFiniteMeasure μ] (hpos : ∀ᵐ ξ ∂μB, 0 < (μ.rnDeriv μB ξ).toReal)
    (hlog : Integrable (fun ξ ↦ Real.log ((μ.rnDeriv μB ξ).toReal)) μB) :
    let f : T → ℝ := fun ξ ↦ (μ.rnDeriv μB ξ).toReal
    let gap : T → ℝ := fun ξ ↦ f ξ * (β * ω ξ + γ) - 1 - Real.log (f ξ * (β * ω ξ + γ))
    Integrable gap μB ∧ (∀ᵐ ξ ∂μB, 0 ≤ gap ξ) ∧
      (∫ ξ, gap ξ ∂μB) + (∫ ξ, (β * ω ξ + γ) ∂(μ.singularPart μB)) =
        (∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB) +
          β * (measureEnergy ω μ - phononEnergy ω (rjDensity ω β γ)) +
          γ * (measureMass μ - phononMass (rjDensity ω β γ)) - ∫ ξ, Real.log (f ξ) ∂μB := by
  intro f gap
  have _ : IsFiniteMeasure (μ.singularPart μB) := isFiniteMeasure_of_le μ (μ.singularPart_le μB)
  have hfi := integrable_rnDensity μ; have hlg := integrable_log_rjDensity hω hadm hint
  have hfl : Integrable (fun ξ ↦ f ξ * (β * ω ξ + γ)) μB :=
    (((hω.integrable_mul hfi).const_mul β).add (hfi.const_mul γ)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)
  have hlp : (fun ξ ↦ Real.log (f ξ * (β * ω ξ + γ))) =ᵐ[μB]
      fun ξ ↦ Real.log (f ξ) - Real.log (rjDensity ω β γ ξ) :=
    (hpos.and ((isAdmissibleRJParam_iff_ae_pos hω).mp hadm)).mono fun ξ ⟨hξ, hp⟩ ↦ by
      dsimp only; rw [rjDensity_apply, Real.log_mul hξ.ne' hp.ne', Real.log_inv, sub_neg_eq_add]
  have hlpi := (hlog.sub hlg).congr hlp.symm
  have hs1 : Integrable (fun ξ ↦ f ξ * (β * ω ξ + γ) - 1) μB := hfl.sub (integrable_const (1 : ℝ))
  refine ⟨hs1.sub hlpi, (hpos.and ((isAdmissibleRJParam_iff_ae_pos hω).mp hadm)).mono
    fun _ ⟨hξ, hp⟩ ↦ sub_nonneg.mpr (Real.log_le_sub_one_of_pos (mul_pos hξ hp)), ?_⟩
  have hlinf : ∫ ξ, f ξ * (β * ω ξ + γ) ∂μB = β * phononEnergy ω f + γ * phononMass f := by
    rw [show (fun ξ ↦ f ξ * (β * ω ξ + γ)) = fun ξ ↦ β * (ω ξ * f ξ) + γ * f ξ from funext fun _ ↦
      by ring, integral_add ((hω.integrable_mul hfi).const_mul β) (hfi.const_mul γ),
      integral_const_mul, integral_const_mul, phononEnergy_def, phononMass_def]
  have hlins : ∫ ξ, (β * ω ξ + γ) ∂(μ.singularPart μB) =
      β * measureEnergy ω (μ.singularPart μB) + γ * measureMass (μ.singularPart μB) := by
    rw [integral_add ((hω.integrable _).const_mul β) (integrable_const γ), integral_const_mul,
      integral_const, Measure.real, smul_eq_mul, measureEnergy_def, measureMass_def]; ring
  have hge : ∫ ξ, gap ξ ∂μB = (β * phononEnergy ω f + γ * phononMass f) - 2 * Real.pi -
      ((∫ ξ, Real.log (f ξ) ∂μB) - ∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB) := by
    change ∫ ξ, (f ξ * (β * ω ξ + γ) - 1 - Real.log (f ξ * (β * ω ξ + γ))) ∂μB = _
    rw [integral_sub hs1 hlpi, integral_sub hfl (integrable_const (1 : ℝ)),
      integral_const_brillouin, mul_one, integral_congr_ae hlp, integral_sub hlog hlg, hlinf]
  have hid := rj_moment_linear_identity hω hadm hint
  rw [hge, hlins, measureEnergy_lebesgue_split hω μ, measureMass_lebesgue_split μ]; linarith

/-- Fundamental Gibbs entropy upper bound `\eqref{inegalitedebase}` in `EReal`. -/
theorem measureEntropy_le_gibbs {ω : AddCircle (2 * Real.pi) → ℝ} {a β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hadm : IsAdmissibleRJParam a β γ)
    (hint : Integrable (rjDensity ω β γ) brillouinMeasure)
    (μ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure μ] :
    measureEntropy μ ≤
      (((∫ ξ, Real.log (rjDensity ω β γ ξ) ∂brillouinMeasure) +
        β * (measureEnergy ω μ - phononEnergy ω (rjDensity ω β γ)) +
        γ * (measureMass μ - phononMass (rjDensity ω β γ)) : ℝ) : EReal) := by
  by_cases hbot : measureEntropy μ = ⊥; · exact hbot ▸ bot_le
  obtain ⟨hp, hl⟩ := (measureEntropy_ne_bot_iff (μ := μ)).mp hbot
  rw [measureEntropy_eq_integral_log hp hl, EReal.coe_le_coe_iff]
  obtain ⟨_, hgnn, hid⟩ := gibbs_gap_identity hω hadm hint μ hp hl
  have h1 := integral_nonneg_of_ae hgnn
  have h2 : 0 ≤ ∫ ξ, (β * ω ξ + γ) ∂(μ.singularPart μB) :=
    integral_nonneg ((isAdmissibleRJParam_iff_nonneg_and_exists_pos hω).mp hadm).1
  linarith

private lemma rnDensity_ae_eq_rj {ω : T → ℝ} {a β γ : ℝ} (hω : IsNormalizedDispersion ω a)
    (hadm : IsAdmissibleRJParam a β γ) {μ : Measure T}
    (hrn : μ.rnDeriv μB =ᵐ[μB] fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) :
    (fun ξ ↦ (μ.rnDeriv μB ξ).toReal) =ᵐ[μB] rjDensity ω β γ :=
  (hrn.and ((isAdmissibleRJParam_iff_ae_pos hω).mp hadm)).mono fun _ ⟨hξ, hp⟩ ↦ by
    dsimp only; rw [hξ, ENNReal.toReal_ofReal (by rw [rjDensity_apply]; exact (inv_pos.mpr hp).le)]

/-- Exact equality characterization in the Gibbs inequality `\eqref{inegalitedebase}`. -/
theorem measureEntropy_eq_gibbs_iff {ω : AddCircle (2 * Real.pi) → ℝ} {a β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hadm : IsAdmissibleRJParam a β γ)
    (hint : Integrable (rjDensity ω β γ) brillouinMeasure)
    (μ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure μ] :
    measureEntropy μ =
      (((∫ ξ, Real.log (rjDensity ω β γ ξ) ∂brillouinMeasure) +
        β * (measureEnergy ω μ - phononEnergy ω (rjDensity ω β γ)) +
        γ * (measureMass μ - phononMass (rjDensity ω β γ)) : ℝ) : EReal) ↔
      μ.rnDeriv brillouinMeasure =ᵐ[brillouinMeasure] (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) ∧
        ∫ ξ, (β * ω ξ + γ) ∂(μ.singularPart brillouinMeasure) = 0 := by
  have hdnn := ((isAdmissibleRJParam_iff_nonneg_and_exists_pos hω).mp hadm).1
  have hdae := (isAdmissibleRJParam_iff_ae_pos hω).mp hadm
  refine ⟨fun heq ↦ ?_, fun ⟨hrn, hs0⟩ ↦ ?_⟩
  · obtain ⟨hp, hl⟩ := (measureEntropy_ne_bot_iff (μ := μ)).mp (heq ▸ EReal.coe_ne_bot _)
    rw [measureEntropy_eq_integral_log hp hl, EReal.coe_eq_coe_iff] at heq
    obtain ⟨hgi, hgnn, hid⟩ := gibbs_gap_identity hω hadm hint μ hp hl
    have h1 := integral_nonneg_of_ae hgnn
    have h2 : 0 ≤ ∫ ξ, (β * ω ξ + γ) ∂(μ.singularPart μB) := integral_nonneg hdnn
    have hg0 : ∫ ξ, ((μ.rnDeriv μB ξ).toReal * (β * ω ξ + γ) - 1 -
        Real.log ((μ.rnDeriv μB ξ).toReal * (β * ω ξ + γ))) ∂μB = 0 := by linarith
    refine ⟨?_, by linarith⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hgnn hgi).mp hg0, hp, hdae,
      μ.rnDeriv_lt_top μB] with ξ hξ hfp hdp hlt
    change _ = (0 : ℝ) at hξ
    have hm1 : (μ.rnDeriv μB ξ).toReal * (β * ω ξ + γ) = 1 := by
      by_contra hne; exact (Real.log_lt_sub_one_of_pos (mul_pos hfp hdp) hne).ne (by linarith)
    rw [← show (μ.rnDeriv μB ξ).toReal = rjDensity ω β γ ξ by
      rw [rjDensity_apply]; exact eq_inv_of_mul_eq_one_left hm1, ENNReal.ofReal_toReal hlt.ne]
  · have hfeq := rnDensity_ae_eq_rj hω hadm hrn
    have hp : ∀ᵐ ξ ∂μB, 0 < (μ.rnDeriv μB ξ).toReal := (hfeq.and hdae).mono fun _ ⟨hξ, hdp⟩ ↦ by
      dsimp only at hξ; rw [hξ, rjDensity_apply]; exact inv_pos.mpr hdp
    have hl := (integrable_log_rjDensity hω hadm hint).congr
      (hfeq.symm.mono fun _ h ↦ congr_arg Real.log h)
    rw [measureEntropy_eq_integral_log hp hl, EReal.coe_eq_coe_iff]
    obtain ⟨_, _, hid⟩ := gibbs_gap_identity hω hadm hint μ hp hl
    have hg0 : ∫ ξ, ((μ.rnDeriv μB ξ).toReal * (β * ω ξ + γ) - 1 -
        Real.log ((μ.rnDeriv μB ξ).toReal * (β * ω ξ + γ))) ∂μB = 0 :=
      integral_eq_zero_of_ae ((hfeq.and hdae).mono fun _ ⟨hξ, hdp⟩ ↦ by
        dsimp only at hξ ⊢
        rw [hξ, rjDensity_apply, inv_mul_cancel₀ hdp.ne', sub_self, Real.log_one, sub_zero]; rfl)
    linarith

/-- Finite entropy maximizer with mass $M_0$, energy $E_0$, and non-bottom entropy. -/
def IsEntropyMaximizer (ω : AddCircle (2 * Real.pi) → ℝ) (M₀ E₀ : ℝ)
    (μ : Measure (AddCircle (2 * Real.pi))) : Prop :=
  IsFiniteMeasure μ ∧ measureMass μ = M₀ ∧ measureEnergy ω μ = E₀ ∧ measureEntropy μ ≠ ⊥ ∧
    ∀ ν : Measure (AddCircle (2 * Real.pi)),
      IsFiniteMeasure ν → measureMass ν = M₀ → measureEnergy ω ν = E₀ →
        measureEntropy ν ≤ measureEntropy μ
@[simp, grind =] theorem isEntropyMaximizer_iff (ω : AddCircle (2 * Real.pi) → ℝ) (M₀ E₀ : ℝ)
    (μ : Measure (AddCircle (2 * Real.pi))) : IsEntropyMaximizer ω M₀ E₀ μ ↔
      IsFiniteMeasure μ ∧ measureMass μ = M₀ ∧ measureEnergy ω μ = E₀ ∧ measureEntropy μ ≠ ⊥ ∧
        ∀ ν : Measure (AddCircle (2 * Real.pi)),
          IsFiniteMeasure ν → measureMass ν = M₀ → measureEnergy ω ν = E₀ →
            measureEntropy ν ≤ measureEntropy μ := Iff.rfl

private lemma rj_plus_dirac_maximizer {ω : T → ℝ} {a M₀ E₀ M_ac E_ac β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hrj : IsRJEquilibriumWithMoments ω a M_ac E_ac β γ)
    (hlin : β * (E₀ - E_ac) + γ * (M₀ - M_ac) = 0) (hs : 0 ≤ M₀ - M_ac) (ξ₀ : T)
    (hE₀ : E₀ = E_ac + (M₀ - M_ac) * ω ξ₀) (hzero₀ : (M₀ - M_ac) * (β * ω ξ₀ + γ) = 0) :
    let μ₀ := brillouinMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) +
      ENNReal.ofReal (M₀ - M_ac) • Measure.dirac ξ₀
    IsEntropyMaximizer ω M₀ E₀ μ₀ ∧
      measureEntropy μ₀ = ((∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB : ℝ) : EReal) := by
  intro μ₀; rcases hrj with ⟨hadm, hint, hMac, hEac⟩
  set μ_ac := brillouinMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ))
  set μ_s := ENNReal.ofReal (M₀ - M_ac) • Measure.dirac ξ₀
  have hmg : Measurable (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) := by
    rw [show (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) = fun ξ ↦ ENNReal.ofReal ((β * ω ξ + γ)⁻¹)
      from funext fun ξ ↦ by rw [rjDensity_apply]]; have := hω.1.measurable; fun_prop
  have hnng : ∀ᵐ ξ ∂μB, 0 ≤ rjDensity ω β γ ξ := ((isAdmissibleRJParam_iff_ae_pos hω).mp hadm).mono
    fun _ h ↦ by rw [rjDensity_apply]; exact (inv_pos.mpr h).le
  have _ : IsFiniteMeasure μ_ac := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono_ae (hnng.mono fun _ h ↦ by rw [Real.eNorm_eq_ofReal h])).trans_lt hint.2⟩
  have _ : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  have hmut : μ_s ⟂ₘ μB := ⟨{ξ₀}ᶜ, (measurableSet_singleton ξ₀).compl,
    by simp [μ_s, Measure.dirac_apply'], by simpa using brillouinMeasure_singleton ξ₀⟩
  have hrn : μ₀.rnDeriv μB =ᵐ[μB] fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ) :=
    (Measure.rnDeriv_add_of_mutuallySingular μ_ac μ_s μB hmut).trans
      (Measure.rnDeriv_withDensity μB hmg)
  have hsing : μ₀.singularPart μB = μ_s := by
    rw [Measure.singularPart_add, Measure.singularPart_withDensity, zero_add,
      Measure.singularPart_eq_self.mpr hmut]
  have hfeq := rnDensity_ae_eq_rj hω hadm hrn
  have hμM : measureMass μ₀ = M₀ := by
    rw [measureMass_lebesgue_split μ₀, hsing, measureMass_def, phononMass_def,
      integral_congr_ae hfeq, ← phononMass_def, hMac]; simp [μ_s, ENNReal.toReal_ofReal hs]
  have hμE : measureEnergy ω μ₀ = E₀ := by
    rw [measureEnergy_lebesgue_split hω μ₀, hsing, measureEnergy_def, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal hs, smul_eq_mul, phononEnergy_def,
      integral_congr_ae (hfeq.mono fun ξ h ↦ congr_arg (ω ξ * ·) h), ← phononEnergy_def, hEac, hE₀]
  have hgv : ∀ {ν : Measure T}, measureMass ν = M₀ → measureEnergy ω ν = E₀ →
      (∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB) +
        β * (measureEnergy ω ν - phononEnergy ω (rjDensity ω β γ)) +
        γ * (measureMass ν - phononMass (rjDensity ω β γ)) =
          ∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB :=
    fun hM hE ↦ by rw [hM, hE, hMac, hEac]; linarith
  have hS₀ : measureEntropy μ₀ = ((∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB : ℝ) : EReal) := by
    rw [← hgv hμM hμE]; exact (measureEntropy_eq_gibbs_iff hω hadm hint μ₀).mpr ⟨hrn, by
      rw [hsing, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hs,
        smul_eq_mul, hzero₀]⟩
  exact ⟨⟨inferInstance, hμM, hμE, hS₀ ▸ EReal.coe_ne_bot _, fun ν _ hνM hνE ↦
    hS₀ ▸ hgv hνM hνE ▸ measureEntropy_le_gibbs hω hadm hint ν⟩, hS₀⟩

/-- **Theorem 2(i)**: For $c_1 < E_0 / M_0 < c_2$ with $M_0 > 0$, $\mu$
maximizes entropy iff it is the unique absolutely continuous Rayleigh–Jeans measure. -/
theorem isEntropyMaximizer_interior_iff {ω : AddCircle (2 * Real.pi) → ℝ} {a M₀ E₀ β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (hc1 : lowerEnergyThreshold ω a < E₀ / M₀) (hc2 : E₀ / M₀ < upperEnergyThreshold ω)
    (hrj : IsRJEquilibriumWithMoments ω a M₀ E₀ β γ) (μ : Measure (AddCircle (2 * Real.pi))) :
    IsEntropyMaximizer ω M₀ E₀ μ ↔
      μ = brillouinMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) := by
  have hpall := (existsUnique_rjEquilibrium_interior hω hM₀ hc1 hc2).2 β γ hrj
  obtain ⟨hmax₀, hS₀⟩ := rj_plus_dirac_maximizer (M₀ := M₀) (E₀ := E₀) hω hrj
    (by ring) (by linarith) 0 (by ring) (by ring)
  set μ₀ := brillouinMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ))
  have heq0 : μ₀ + ENNReal.ofReal (M₀ - M₀) • Measure.dirac 0 = μ₀ := by simp [μ₀]
  rw [heq0] at hmax₀ hS₀; refine ⟨fun ⟨_, hμM, hμE, _, hle⟩ ↦ ?_, fun h ↦ h ▸ hmax₀⟩
  have hSe : measureEntropy μ = ((∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB : ℝ) : EReal) :=
    le_antisymm (by
      simpa [hμM, hμE, hrj.2.2.1, hrj.2.2.2] using measureEntropy_le_gibbs hω hrj.1 hrj.2.1 μ)
      (hS₀ ▸ hle μ₀ hmax₀.1 hmax₀.2.1 hmax₀.2.2.1)
  obtain ⟨hrn, hs0⟩ := (measureEntropy_eq_gibbs_iff hω hrj.1 hrj.2.1 μ).mp
    (by simpa [hμM, hμE, hrj.2.2.1, hrj.2.2.2] using hSe)
  have _ : IsFiniteMeasure (μ.singularPart μB) := isFiniteMeasure_of_le μ (μ.singularPart_le μB)
  have hωc := hω.1
  have hsp := (integral_eq_zero_iff_measure_ne_zero (by fun_prop : Continuous fun ξ ↦ β * ω ξ + γ)
    (fun ξ ↦ (hpall ξ).le) (μ.singularPart μB)).mp hs0
  rw [show {ξ | β * ω ξ + γ ≠ 0} = Set.univ from
    eq_univ_iff_forall.mpr fun ξ ↦ (hpall ξ).ne'] at hsp
  rw [μ.haveLebesgueDecomposition_add μB, Measure.measure_univ_eq_zero.mp hsp, zero_add]
  exact withDensity_congr_ae hrn

/-- Existence and uniqueness in Theorem 2(i) for $c_1 < E_0 / M_0 < c_2$ with $M_0 > 0$. -/
theorem existsUnique_entropyMaximizer_interior {ω : AddCircle (2 * Real.pi) → ℝ} {a M₀ E₀ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (hc1 : lowerEnergyThreshold ω a < E₀ / M₀) (hc2 : E₀ / M₀ < upperEnergyThreshold ω) :
    ∃! μ : Measure (AddCircle (2 * Real.pi)), IsEntropyMaximizer ω M₀ E₀ μ := by
  obtain ⟨⟨β, γ⟩, hrj, _⟩ := (existsUnique_rjEquilibrium_interior hω hM₀ hc1 hc2).1
  exact ⟨brillouinMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)),
    (isEntropyMaximizer_interior_iff hω hM₀ hc1 hc2 hrj _).mpr rfl,
    fun μ hμ ↦ (isEntropyMaximizer_interior_iff hω hM₀ hc1 hc2 hrj μ).mp hμ⟩

private lemma condensation_iff_core {ω : T → ℝ} {a M₀ E₀ M_ac E_ac β γ ω_ext : ℝ}
    (hω : IsNormalizedDispersion ω a) (hrj : IsRJEquilibriumWithMoments ω a M_ac E_ac β γ)
    (hlin : β * (E₀ - E_ac) + γ * (M₀ - M_ac) = 0)
    (hzero : ∀ ξ, β * ω ξ + γ = 0 ↔ ω ξ = ω_ext) (hs_nn : 0 ≤ M₀ - M_ac)
    (hE_s : E₀ - E_ac = (M₀ - M_ac) * ω_ext) (hex : ∃ ξ₀, ω ξ₀ = ω_ext) (μ : Measure T) :
    IsEntropyMaximizer ω M₀ E₀ μ ↔
      IsFiniteMeasure μ ∧ μ.rnDeriv μB =ᵐ[μB] (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) ∧
        (μ.singularPart μB) {ξ | ω ξ ≠ ω_ext} = 0 ∧ measureMass (μ.singularPart μB) = M₀ - M_ac ∧
        measureEnergy ω (μ.singularPart μB) = E₀ - E_ac := by
  rcases hex with ⟨ξ₀, hξ₀⟩
  obtain ⟨hmax₀, hS₀⟩ := rj_plus_dirac_maximizer hω hrj hlin hs_nn ξ₀ (by rw [hξ₀]; linarith)
    (by rw [(hzero ξ₀).mpr hξ₀, mul_zero])
  have hgv : ∀ {ν : Measure T}, measureMass ν = M₀ → measureEnergy ω ν = E₀ →
      (∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB) +
        β * (measureEnergy ω ν - phononEnergy ω (rjDensity ω β γ)) +
        γ * (measureMass ν - phononMass (rjDensity ω β γ)) =
          ∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB :=
    fun hM hE ↦ by rw [hM, hE, hrj.2.2.1, hrj.2.2.2]; linarith
  have hωc := hω.1; have hcd : Continuous fun ξ ↦ β * ω ξ + γ := by fun_prop
  have hseq : {ξ | β * ω ξ + γ ≠ 0} = {ξ | ω ξ ≠ ω_ext} := Set.ext fun ξ ↦ not_congr (hzero ξ)
  refine ⟨fun ⟨hfin, hμM, hμE, _, hle⟩ ↦ ?_, fun ⟨hfin, hrn, hsupp, hMs, hEs⟩ ↦ ?_⟩
  · have hSe : measureEntropy μ = ((∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB : ℝ) : EReal) :=
      le_antisymm (hgv hμM hμE ▸ measureEntropy_le_gibbs hω hrj.1 hrj.2.1 μ)
        (hS₀ ▸ hle _ hmax₀.1 hmax₀.2.1 hmax₀.2.2.1)
    obtain ⟨hrn, hs0⟩ := (measureEntropy_eq_gibbs_iff hω hrj.1 hrj.2.1 μ).mp (by rwa [hgv hμM hμE])
    have _ : IsFiniteMeasure (μ.singularPart μB) := isFiniteMeasure_of_le μ (μ.singularPart_le μB)
    have hfeq := rnDensity_ae_eq_rj hω hrj.1 hrn; have hM1 := measureMass_lebesgue_split μ
    rw [hμM, phononMass_def, integral_congr_ae hfeq, ← phononMass_def, hrj.2.2.1] at hM1
    have hE1 := measureEnergy_lebesgue_split hω μ
    rw [hμE, phononEnergy_def, integral_congr_ae (hfeq.mono fun ξ h ↦ congr_arg (ω ξ * ·) h),
      ← phononEnergy_def, hrj.2.2.2] at hE1
    exact ⟨hfin, hrn, hseq ▸ (integral_eq_zero_iff_measure_ne_zero hcd
      ((isAdmissibleRJParam_iff_nonneg_and_exists_pos hω).mp hrj.1).1 _).mp hs0,
      by linarith, by linarith⟩
  · have hfeq := rnDensity_ae_eq_rj hω hrj.1 hrn
    have hμM : measureMass μ = M₀ := by
      rw [measureMass_lebesgue_split μ, hMs, phononMass_def, integral_congr_ae hfeq,
        ← phononMass_def, hrj.2.2.1]; ring
    have hμE : measureEnergy ω μ = E₀ := by
      rw [measureEnergy_lebesgue_split hω μ, hEs, phononEnergy_def,
        integral_congr_ae (hfeq.mono fun ξ h ↦ congr_arg (ω ξ * ·) h),
        ← phononEnergy_def, hrj.2.2.2]
      ring
    have _ : IsFiniteMeasure (μ.singularPart μB) := isFiniteMeasure_of_le μ (μ.singularPart_le μB)
    have hSe : measureEntropy μ = ((∫ ξ, Real.log (rjDensity ω β γ ξ) ∂μB : ℝ) : EReal) := by
      rw [← hgv hμM hμE]; exact (measureEntropy_eq_gibbs_iff hω hrj.1 hrj.2.1 μ).mpr ⟨hrn,
        (integral_eq_zero_iff_measure_ne_zero hcd
          ((isAdmissibleRJParam_iff_nonneg_and_exists_pos hω).mp hrj.1).1 _).mpr
            (hseq.symm ▸ hsupp)⟩
    exact ⟨hfin, hμM, hμE, hSe ▸ EReal.coe_ne_bot _, fun ν _ hνM hνE ↦
      hSe ▸ hgv hνM hνE ▸ measureEntropy_le_gibbs hω hrj.1 hrj.2.1 ν⟩

/-- **Repaired Theorem 2(ii)**: Entropy maximizers for
$c_2 \le E_0 / M_0 < 1$. -/
theorem isEntropyMaximizer_upperCondensation_iff {ω : AddCircle (2 * Real.pi) → ℝ}
    {a M₀ E₀ β γ : ℝ} (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (hc2_le : upperEnergyThreshold ω ≤ E₀ / M₀) (hlt1 : E₀ / M₀ < 1)
    (hrj : IsRJEquilibriumWithMoments ω a ((M₀ - E₀) / (1 - upperEnergyThreshold ω))
      (upperEnergyThreshold ω * ((M₀ - E₀) / (1 - upperEnergyThreshold ω))) β γ)
    (μ : Measure (AddCircle (2 * Real.pi))) :
    IsEntropyMaximizer ω M₀ E₀ μ ↔
      IsFiniteMeasure μ ∧
        μ.rnDeriv brillouinMeasure =ᵐ[brillouinMeasure]
          (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) ∧
        (μ.singularPart brillouinMeasure) {ξ | ω ξ ≠ 1} = 0 ∧
        measureMass (μ.singularPart brillouinMeasure) =
          (E₀ - upperEnergyThreshold ω * M₀) / (1 - upperEnergyThreshold ω) ∧
        measureEnergy ω (μ.singularPart brillouinMeasure) =
          (E₀ - upperEnergyThreshold ω * M₀) / (1 - upperEnergyThreshold ω) := by
  set c₂ := upperEnergyThreshold ω; have h1c2 : 0 < 1 - c₂ := sub_pos.mpr (hc2_le.trans_lt hlt1)
  have hM : 0 < (M₀ - E₀) / (1 - c₂) := div_pos (by linarith [(div_lt_iff₀ hM₀).mp hlt1]) h1c2
  obtain ⟨hβγ, hγ⟩ := (existsUnique_rjEquilibrium_upperThreshold hω hM
    (by rw [mul_div_cancel_right₀ _ hM.ne']) (hc2_le.trans_lt hlt1)).2 β γ hrj
  have hM' : M₀ - (M₀ - E₀) / (1 - c₂) = (E₀ - c₂ * M₀) / (1 - c₂) := by field_simp [h1c2.ne']; ring
  have hE' : E₀ - c₂ * ((M₀ - E₀) / (1 - c₂)) = (E₀ - c₂ * M₀) / (1 - c₂) := by
    field_simp [h1c2.ne']; ring
  have hres := condensation_iff_core hω hrj (ω_ext := 1) (by rw [hM', hE', hβγ]; ring)
    (fun ξ ↦ by rw [hβγ, show -γ * ω ξ + γ = γ * (1 - ω ξ) by ring, mul_eq_zero,
      or_iff_right hγ.ne', sub_eq_zero, eq_comm])
    (by rw [hM']; exact div_nonneg (by linarith [(le_div_iff₀ hM₀).mp hc2_le]) h1c2.le)
    (by rw [hM', hE', mul_one]) hω.2.2.2.2.2.1 μ
  rwa [hM', hE'] at hres

/-- Existence of an entropy maximizer in the upper condensation regime $c_2 \le E_0 / M_0 < 1$. -/
theorem exists_entropyMaximizer_upperCondensation {ω : AddCircle (2 * Real.pi) → ℝ} {a M₀ E₀ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (hc2_le : upperEnergyThreshold ω ≤ E₀ / M₀) (hlt1 : E₀ / M₀ < 1) :
    ∃ μ : Measure (AddCircle (2 * Real.pi)), IsEntropyMaximizer ω M₀ E₀ μ := by
  set c₂ := upperEnergyThreshold ω; have h1c2 : 0 < 1 - c₂ := sub_pos.mpr (hc2_le.trans_lt hlt1)
  have hM : 0 < (M₀ - E₀) / (1 - c₂) := div_pos (by linarith [(div_lt_iff₀ hM₀).mp hlt1]) h1c2
  obtain ⟨⟨⟨β, γ⟩, hrj, _⟩, hp⟩ := existsUnique_rjEquilibrium_upperThreshold hω hM
    (by rw [mul_div_cancel_right₀ _ hM.ne']) (hc2_le.trans_lt hlt1)
  obtain ⟨hβγ, _⟩ := hp β γ hrj; rcases hω.2.2.2.2.2.1 with ⟨ξ₁, hξ₁⟩
  exact ⟨_, (rj_plus_dirac_maximizer hω hrj (by rw [hβγ]; field_simp [h1c2.ne']; ring)
    (by rw [show M₀ - (M₀ - E₀) / (1 - c₂) = (E₀ - c₂ * M₀) / (1 - c₂) by
          field_simp [h1c2.ne']; ring]
        exact div_nonneg (by linarith [(le_div_iff₀ hM₀).mp hc2_le]) h1c2.le)
    ξ₁ (by rw [hξ₁]; field_simp [h1c2.ne']; ring) (by rw [hξ₁, hβγ]; ring)).1⟩

/-- **Repaired Theorem 2(iii)**: Entropy maximizers for
$a < E_0 / M_0 \le c_1$. -/
theorem isEntropyMaximizer_lowerCondensation_iff {ω : AddCircle (2 * Real.pi) → ℝ}
    {a M₀ E₀ β γ : ℝ} (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (hgt_a : a < E₀ / M₀) (hle_c1 : E₀ / M₀ ≤ lowerEnergyThreshold ω a)
    (hrj : IsRJEquilibriumWithMoments ω a ((E₀ - a * M₀) / (lowerEnergyThreshold ω a - a))
      (lowerEnergyThreshold ω a * ((E₀ - a * M₀) / (lowerEnergyThreshold ω a - a))) β γ)
    (μ : Measure (AddCircle (2 * Real.pi))) :
    IsEntropyMaximizer ω M₀ E₀ μ ↔
      IsFiniteMeasure μ ∧
        μ.rnDeriv brillouinMeasure =ᵐ[brillouinMeasure]
          (fun ξ ↦ ENNReal.ofReal (rjDensity ω β γ ξ)) ∧
        (μ.singularPart brillouinMeasure) {ξ | ω ξ ≠ a} = 0 ∧
        measureMass (μ.singularPart brillouinMeasure) =
          (lowerEnergyThreshold ω a * M₀ - E₀) / (lowerEnergyThreshold ω a - a) ∧
        measureEnergy ω (μ.singularPart brillouinMeasure) =
          a * ((lowerEnergyThreshold ω a * M₀ - E₀) / (lowerEnergyThreshold ω a - a)) := by
  set c₁ := lowerEnergyThreshold ω a; have hc1a : 0 < c₁ - a := sub_pos.mpr (hgt_a.trans_le hle_c1)
  have hM : 0 < (E₀ - a * M₀) / (c₁ - a) := div_pos (by linarith [(lt_div_iff₀ hM₀).mp hgt_a]) hc1a
  obtain ⟨hγa, hβ⟩ := (existsUnique_rjEquilibrium_lowerThreshold hω hM
    (by rw [mul_div_cancel_right₀ _ hM.ne']) (hgt_a.trans_le hle_c1)).2 β γ hrj
  have hM' : M₀ - (E₀ - a * M₀) / (c₁ - a) = (c₁ * M₀ - E₀) / (c₁ - a) := by
    field_simp [hc1a.ne']; ring
  have hE' : E₀ - c₁ * ((E₀ - a * M₀) / (c₁ - a)) = a * ((c₁ * M₀ - E₀) / (c₁ - a)) := by
    field_simp [hc1a.ne']; ring
  have hres := condensation_iff_core hω hrj (ω_ext := a) (by rw [hM', hE', hγa]; ring)
    (fun ξ ↦ by rw [hγa, show β * ω ξ + -β * a = β * (ω ξ - a) by ring, mul_eq_zero,
      or_iff_right hβ.ne', sub_eq_zero])
    (by rw [hM']; exact div_nonneg (by linarith [(div_le_iff₀ hM₀).mp hle_c1]) hc1a.le)
    (by rw [hM', hE']; ring) hω.2.2.2.1 μ
  rwa [hM', hE'] at hres

/-- Existence of an entropy maximizer in the lower condensation regime $a < E_0 / M_0 \le c_1$. -/
theorem exists_entropyMaximizer_lowerCondensation {ω : AddCircle (2 * Real.pi) → ℝ} {a M₀ E₀ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (hgt_a : a < E₀ / M₀) (hle_c1 : E₀ / M₀ ≤ lowerEnergyThreshold ω a) :
    ∃ μ : Measure (AddCircle (2 * Real.pi)), IsEntropyMaximizer ω M₀ E₀ μ := by
  set c₁ := lowerEnergyThreshold ω a; have hc1a : 0 < c₁ - a := sub_pos.mpr (hgt_a.trans_le hle_c1)
  have hM : 0 < (E₀ - a * M₀) / (c₁ - a) := div_pos (by linarith [(lt_div_iff₀ hM₀).mp hgt_a]) hc1a
  obtain ⟨⟨⟨β, γ⟩, hrj, _⟩, hp⟩ := existsUnique_rjEquilibrium_lowerThreshold hω hM
    (by rw [mul_div_cancel_right₀ _ hM.ne']) (hgt_a.trans_le hle_c1)
  obtain ⟨hγa, _⟩ := hp β γ hrj; rcases hω.2.2.2.1 with ⟨ξ₀, hξ₀⟩
  exact ⟨_, (rj_plus_dirac_maximizer hω hrj (by rw [hγa]; field_simp [hc1a.ne']; ring)
    (by rw [show M₀ - (E₀ - a * M₀) / (c₁ - a) = (c₁ * M₀ - E₀) / (c₁ - a) by
          field_simp [hc1a.ne']; ring]
        exact div_nonneg (by linarith [(div_le_iff₀ hM₀).mp hle_c1]) hc1a.le)
    ξ₀ (by rw [hξ₀]; field_simp [hc1a.ne']; ring) (by rw [hξ₀, hγa]; ring)).1⟩

/-! ### 5. Concrete Dispersions on the Brillouin Torus and Condensation Counterexamples -/

private lemma fputDispersion_eq_one_iff (ξ : T) : fputDispersion ξ = 1 ↔ ξ = (Real.pi : T) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, fputDispersion_pi]⟩
  rw [fputDispersion_eq_sin_half] at h; have hm := toIcoTwoPi_mem_Ico ξ
  have hc0 : Real.cos (toIcoTwoPi ξ / 2) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (toIcoTwoPi ξ / 2)]
  have hh : toIcoTwoPi ξ / 2 = Real.pi / 2 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hlt⟩).ne' hc0
    · have hp := Real.cos_pos_of_mem_Ioo (x := Real.pi - toIcoTwoPi ξ / 2)
        ⟨by linarith [hm.2, Real.pi_pos], by linarith⟩
      rw [Real.cos_pi_sub] at hp; linarith
  rw [← coe_toIcoTwoPi ξ, show toIcoTwoPi ξ = Real.pi by linarith]

/-- The FPUT dispersion $\omega(\xi) = |\sin(\xi / 2)|$ satisfies `IsNormalizedDispersion`. -/
theorem isNormalizedDispersion_fputDispersion : IsNormalizedDispersion fputDispersion 0 :=
  ⟨continuous_fputDispersion, le_rfl, fputDispersion_nonneg, ⟨0, fputDispersion_zero⟩,
    fputDispersion_le_one, ⟨(Real.pi : T), fputDispersion_pi⟩,
    (Set.ext fputDispersion_eq_zero_iff : {ξ | fputDispersion ξ = 0} = {0}) ▸
      brillouinMeasure_singleton 0,
    (Set.ext fputDispersion_eq_one_iff : {ξ | fputDispersion ξ = 1} = {(Real.pi : T)}) ▸
      brillouinMeasure_singleton _⟩

private lemma integrable_brillouin_iff_Ioo_pi_of_even {f : T → ℝ} (hfm : Measurable f)
    (hfnn : ∀ ξ, 0 ≤ f ξ) (heven : ∀ ξ, f (-ξ) = f ξ) :
    Integrable f μB ↔ IntegrableOn (fun x : ℝ ↦ f (x : T)) (Ioo 0 Real.pi) volume := by
  have hmc : Measurable fun x : ℝ ↦ f (x : T) := hfm.comp QuotientAddGroup.continuous_mk.measurable
  have hfull : Integrable f μB ↔
      IntegrableOn (fun x : ℝ ↦ f (x : T)) (Ioo 0 (2 * Real.pi)) volume := by
    simp only [IntegrableOn, Integrable, HasFiniteIntegral, hfm.aestronglyMeasurable,
      hmc.aestronglyMeasurable, true_and]; simp_rw [Real.eNorm_eq_ofReal (hfnn _)]
    rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  rw [hfull]; refine ⟨fun h ↦ h.mono_set (Ioo_subset_Ioo_right (by linarith [Real.pi_pos])),
    fun hL ↦ ?_⟩
  have hR : IntegrableOn (fun x : ℝ ↦ f (x : T)) (Ioo Real.pi (2 * Real.pi)) volume := by
    have hc := (volume.measurePreserving_sub_left (2 * Real.pi)).integrableOn_comp_preimage
      (MeasurableEquiv.subLeft (2 * Real.pi)).measurableEmbedding (s := Ioo 0 Real.pi)
      (f := fun u : ℝ ↦ f (u : T))
    rw [show (fun x : ℝ ↦ 2 * Real.pi - x) ⁻¹' Ioo 0 Real.pi = Ioo Real.pi (2 * Real.pi) from
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩] at hc
    refine (hc.mpr hL).congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    simp only [Function.comp_apply, show ((2 * Real.pi - x : ℝ) : T) = -(x : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub], heven]
  have hu : Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume] (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun _ ⟨h, hn⟩ ↦ h.elim
      (fun h1 ↦ (hn ⟨h1.1, h1.2.trans (by linarith [Real.pi_pos])⟩).elim)
      (fun h2 ↦ (hn ⟨Real.pi_pos.trans h2.1, h2.2⟩).elim)) measure_empty⟩
    rw [show Ioo (0 : ℝ) (2 * Real.pi) \ (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) = {Real.pi}
      from Set.ext fun x ↦ ⟨fun ⟨⟨h0, h2⟩, hn⟩ ↦ by
        simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hn
        exact le_antisymm (not_lt.mp fun h ↦ not_le_of_gt h2 (hn.2 h)) (hn.1 h0),
      fun h ↦ by subst h; exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, by simp⟩⟩,
      Real.volume_singleton]
  rw [IntegrableOn, Measure.restrict_congr_set hu]; exact hL.union hR
private lemma integrableOn_pi_sub_rpow_iff (p : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Real.pi - x) ^ p) (Ioo 0 Real.pi) volume ↔ -1 < p := by
  have hc := (volume.measurePreserving_sub_left Real.pi).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft Real.pi).measurableEmbedding
      (s := Ioo 0 Real.pi) (f := fun u : ℝ ↦ u ^ p)
  rw [show (fun x : ℝ ↦ Real.pi - x) ⁻¹' Ioo 0 Real.pi = Ioo 0 Real.pi from Set.ext fun _ ↦
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩] at hc
  exact hc.trans (intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos)
private lemma one_sub_fputDispersion_Ioo_pi {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    1 - fputDispersion (x : T) = 2 * Real.sin ((Real.pi - x) / 4) ^ 2 := by
  rw [fputDispersion_eq_sin_half,
    toIcoTwoPi_coe_of_mem ⟨hx.1.le, hx.2.trans (by linarith [Real.pi_pos])⟩,
    show x / 2 = Real.pi / 2 - (Real.pi - x) / 2 by ring, Real.sin_pi_div_two_sub]
  have h2 := Real.cos_two_mul ((Real.pi - x) / 4)
  rw [show 2 * ((Real.pi - x) / 4) = (Real.pi - x) / 2 by ring] at h2
  nlinarith [Real.sin_sq_add_cos_sq ((Real.pi - x) / 4)]

/-- For the smooth FPUT dispersion, $c_1 = 0$. -/
theorem lowerEnergyThreshold_fputDispersion : lowerEnergyThreshold fputDispersion 0 = 0 := by
  refine le_antisymm ?_ (le_lowerEnergyThreshold _ 0); by_contra hgt
  have hm : Measurable fun ξ ↦ (fputDispersion ξ - 0)⁻¹ := by
    have := measurable_fputDispersion; fun_prop
  have hi := (integrable_brillouin_iff_Ioo_pi_of_even hm (fun ξ ↦ inv_nonneg.mpr (by
      linarith [fputDispersion_nonneg ξ])) (fun _ ↦ by simp [fputDispersion_neg])).mp
    ((lowerEnergyThreshold_gt_iff_integrable isNormalizedDispersion_fputDispersion).mp
      (not_le.mp hgt))
  have hr : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 Real.pi) volume := by
    refine hi.mono' (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hsp := Real.sin_pos_of_pos_of_lt_pi (x := x / 2) (by linarith [hx.1])
      (by linarith [hx.2, Real.pi_pos])
    rw [sub_zero, fputDispersion_eq_sin_half, toIcoTwoPi_coe_of_mem
      ⟨hx.1.le, hx.2.trans (by linarith [Real.pi_pos])⟩,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), Real.rpow_neg_one]
    exact inv_anti₀ hsp ((Real.sin_le (by linarith [hx.1])).trans (by linarith [hx.1]))
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mp hr; norm_num at this

/-- For the smooth FPUT dispersion, $c_2 = 1$. -/
theorem upperEnergyThreshold_fputDispersion : upperEnergyThreshold fputDispersion = 1 := by
  refine le_antisymm (upperEnergyThreshold_le_one _) ?_; by_contra hlt
  have hm : Measurable fun ξ ↦ (1 - fputDispersion ξ)⁻¹ := by
    have := measurable_fputDispersion; fun_prop
  have hi := (integrable_brillouin_iff_Ioo_pi_of_even hm
    (fun ξ ↦ inv_nonneg.mpr (sub_nonneg.mpr (fputDispersion_le_one ξ)))
    (fun _ ↦ by simp [fputDispersion_neg])).mp
    ((upperEnergyThreshold_lt_one_iff_integrable isNormalizedDispersion_fputDispersion).mp
      (not_le.mp hlt))
  have hr : IntegrableOn (fun x : ℝ ↦ (Real.pi - x) ^ (-2 : ℝ)) (Ioo 0 Real.pi) volume := by
    refine hi.mono'
      ((measurable_const.sub measurable_id).pow_const (-2 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hu : 0 < Real.pi - x := sub_pos.mpr hx.2; have h1 := one_sub_fputDispersion_Ioo_pi hx
    have hsp := Real.sin_pos_of_pos_of_lt_pi (x := (Real.pi - x) / 4) (by linarith)
      (by linarith [hx.1, Real.pi_pos])
    have hsl : Real.sin ((Real.pi - x) / 4) ≤ (Real.pi - x) / 4 := Real.sin_le (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.le _), Real.rpow_neg hu.le, Real.rpow_two]
    exact inv_anti₀ (by rw [h1]; positivity)
      (by rw [h1]; nlinarith [sq_nonneg (Real.sin ((Real.pi - x) / 4))])
  have := (integrableOn_pi_sub_rpow_iff (-2)).mp hr; norm_num at this

/-- Low-frequency cusp dispersion $\omega_{\mathrm{low}}(\xi) = \sqrt{|\sin(\xi / 2)|}$. -/
def lowCuspDispersion (ξ : AddCircle (2 * Real.pi)) : ℝ := Real.sqrt (fputDispersion ξ)
theorem lowCuspDispersion_def (ξ : AddCircle (2 * Real.pi)) :
    lowCuspDispersion ξ = Real.sqrt (fputDispersion ξ) := by rfl
/-- `lowCuspDispersion` satisfies `IsNormalizedDispersion` with $a = 0$. -/
theorem isNormalizedDispersion_lowCuspDispersion : IsNormalizedDispersion lowCuspDispersion 0 :=
  ⟨Real.continuous_sqrt.comp continuous_fputDispersion, le_rfl, fun _ ↦ Real.sqrt_nonneg _,
    ⟨0, by simp [lowCuspDispersion]⟩, fun ξ ↦ Real.sqrt_le_one.mpr (fputDispersion_le_one ξ),
    ⟨(Real.pi : T), by rw [lowCuspDispersion_def, fputDispersion_pi, Real.sqrt_one]⟩,
    (Set.ext fun ξ ↦ by rw [mem_ofPred_eq, mem_singleton_iff, lowCuspDispersion_def,
      Real.sqrt_eq_zero (fputDispersion_nonneg ξ), fputDispersion_eq_zero_iff] :
      {ξ | lowCuspDispersion ξ = 0} = {0}) ▸ brillouinMeasure_singleton 0,
    (Set.ext fun ξ ↦ by rw [mem_ofPred_eq, mem_singleton_iff, lowCuspDispersion_def,
      Real.sqrt_eq_one, fputDispersion_eq_one_iff] :
      {ξ | lowCuspDispersion ξ = 1} = {(Real.pi : T)}) ▸ brillouinMeasure_singleton _⟩
/-- The low-frequency cusp dispersion has strictly positive lower threshold $c_1 > 0$. -/
theorem lowerEnergyThreshold_lowCuspDispersion_pos :
    0 < lowerEnergyThreshold lowCuspDispersion 0 := by
  have hml := isNormalizedDispersion_lowCuspDispersion.1.measurable
  have hm : Measurable fun ξ ↦ (lowCuspDispersion ξ - 0)⁻¹ := by fun_prop
  rw [lowerEnergyThreshold_gt_iff_integrable isNormalizedDispersion_lowCuspDispersion,
    integrable_brillouin_iff_Ioo_pi_of_even hm
      (fun _ ↦ inv_nonneg.mpr (by simp [lowCuspDispersion]))
      (fun _ ↦ by simp [lowCuspDispersion, fputDispersion_neg])]
  refine (((intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mpr
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul (Real.sqrt Real.pi)).mono'
    (hm.comp QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hsg : x / Real.pi ≤ Real.sin (x / 2) := by
    have h1 := Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
    have h2 : 2 / Real.pi * (x / 2) = x / Real.pi := by field_simp [Real.pi_pos.ne']
    linarith
  rw [sub_zero, lowCuspDispersion_def, fputDispersion_eq_sin_half, toIcoTwoPi_coe_of_mem
    ⟨hx.1.le, hx.2.trans (by linarith [Real.pi_pos])⟩,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact (inv_anti₀ (Real.sqrt_pos.mpr (div_pos hx.1 Real.pi_pos)) (Real.sqrt_le_sqrt hsg)).trans_eq
    (by rw [Real.sqrt_div hx.1.le, inv_div, Real.rpow_neg hx.1.le,
          ← Real.sqrt_eq_rpow, div_eq_mul_inv])

/-- Disproof of the printed lower-condensation formula (`arXiv:2606.01358v1`, lines 2275–2280) on
`lowCuspDispersion` at $(M_0, E_0) = (1, c_1 / 2)$. -/
theorem counterexample_printed_lowerCondensation_singularMass :
    ∃ M₀ E₀ : ℝ, 0 < M₀ ∧ 0 < E₀ ∧ 0 < E₀ / M₀ ∧
      E₀ / M₀ ≤ lowerEnergyThreshold lowCuspDispersion 0 ∧
      (E₀ - lowerEnergyThreshold lowCuspDispersion 0 * M₀) /
        (1 - lowerEnergyThreshold lowCuspDispersion 0) < 0 ∧
      (∀ ν : Measure (AddCircle (2 * Real.pi)),
        measureMass ν ≠ (E₀ - lowerEnergyThreshold lowCuspDispersion 0 * M₀) /
          (1 - lowerEnergyThreshold lowCuspDispersion 0)) ∧
      ∃ μ : Measure (AddCircle (2 * Real.pi)),
        IsEntropyMaximizer lowCuspDispersion M₀ E₀ μ ∧
        0 < measureMass (μ.singularPart brillouinMeasure) ∧
        (μ.singularPart brillouinMeasure) {ξ | lowCuspDispersion ξ = 1} = 0 := by
  have hω := isNormalizedDispersion_lowCuspDispersion
  set c₁ := lowerEnergyThreshold lowCuspDispersion 0
  have hc1p : 0 < c₁ := lowerEnergyThreshold_lowCuspDispersion_pos
  have hc1_1 : c₁ < 1 :=
    (lowerEnergyThreshold_lt_upperEnergyThreshold hω).trans_le (upperEnergyThreshold_le_one _)
  have hneg : (c₁ / 2 - c₁ * 1) / (1 - c₁) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  refine ⟨1, c₁ / 2, zero_lt_one, half_pos hc1p, by simpa using half_pos hc1p,
    by simp; linarith, hneg, fun _ ↦ (hneg.trans_le ENNReal.toReal_nonneg).ne', ?_⟩
  obtain ⟨μ, hmax⟩ := exists_entropyMaximizer_lowerCondensation hω zero_lt_one (E₀ := c₁ / 2)
    (by simpa using half_pos hc1p) (by simp; linarith)
  have hM : 0 < (c₁ / 2 - 0 * 1) / (c₁ - 0) := by
    rw [mul_one, sub_zero, sub_zero, show c₁ / 2 / c₁ = 1 / 2 by field_simp [hc1p.ne']]; norm_num
  obtain ⟨⟨β, γ⟩, hrj, _⟩ := (existsUnique_rjEquilibrium_lowerThreshold hω hM
    (by rw [mul_div_cancel_right₀ _ hM.ne']) hc1p).1
  obtain ⟨_, _, hs0, hMs, _⟩ := (isEntropyMaximizer_lowerCondensation_iff hω zero_lt_one
    (by simpa using half_pos hc1p) (by simp; linarith) hrj μ).mp hmax
  exact ⟨μ, hmax, by rw [hMs, mul_one, sub_zero]; exact div_pos (by linarith) hc1p,
    measure_mono_null (fun _ (h1 : lowCuspDispersion _ = 1) ↦ show lowCuspDispersion _ ≠ 0
      from by rw [h1]; exact one_ne_zero) hs0⟩

/-- High-frequency cusp dispersion $\omega_{\mathrm{high}}(\xi) = 1 - (1 - |\sin(\xi/2)|)^{1/4}$. -/
def highCuspDispersion (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  1 - (1 - fputDispersion ξ) ^ (1 / 4 : ℝ)
theorem highCuspDispersion_def (ξ : AddCircle (2 * Real.pi)) :
    highCuspDispersion ξ = 1 - (1 - fputDispersion ξ) ^ (1 / 4 : ℝ) := by rfl
/-- `highCuspDispersion` satisfies `IsNormalizedDispersion` with $a = 0$. -/
theorem isNormalizedDispersion_highCuspDispersion :
    IsNormalizedDispersion highCuspDispersion 0 := by
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨continuous_const.sub ((continuous_const.sub continuous_fputDispersion).rpow_const
      fun _ ↦ Or.inr h14.le), le_rfl,
    fun ξ ↦ sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr (fputDispersion_le_one ξ))
      (by linarith [fputDispersion_nonneg ξ]) h14.le), ⟨0, by simp [highCuspDispersion]⟩,
    fun ξ ↦ sub_le_self 1 (Real.rpow_nonneg (sub_nonneg.mpr (fputDispersion_le_one ξ)) _),
    ⟨(Real.pi : T), by
      rw [highCuspDispersion_def, fputDispersion_pi, sub_self, Real.zero_rpow h14.ne', sub_zero]⟩,
    ?_, (Set.ext fun ξ ↦ by rw [mem_ofPred_eq, mem_singleton_iff, highCuspDispersion_def,
      sub_eq_self, Real.rpow_eq_zero (sub_nonneg.mpr (fputDispersion_le_one ξ)) h14.ne',
      sub_eq_zero, eq_comm, fputDispersion_eq_one_iff] :
      {ξ | highCuspDispersion ξ = 1} = {(Real.pi : T)}) ▸ brillouinMeasure_singleton _⟩
  refine (Set.ext fun ξ ↦ ?_ : {ξ | highCuspDispersion ξ = 0} = {0}) ▸ brillouinMeasure_singleton 0
  rw [mem_ofPred_eq, mem_singleton_iff, highCuspDispersion_def, sub_eq_zero, eq_comm,
    ← fputDispersion_eq_zero_iff]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_zero, Real.one_rpow]⟩
  have h1 : (1 - fputDispersion ξ) ^ ((1 / 4 : ℝ) * 4) = 1 := by
    rw [Real.rpow_mul (sub_nonneg.mpr (fputDispersion_le_one ξ)), h, Real.one_rpow]
  rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one] at h1; linarith
/-- The high-frequency cusp dispersion has strictly sub-unit upper threshold $c_2 < 1$. -/
theorem upperEnergyThreshold_highCuspDispersion_lt_one :
    upperEnergyThreshold highCuspDispersion < 1 := by
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hω := isNormalizedDispersion_highCuspDispersion
  have hmh := hω.1.measurable
  have hm : Measurable fun ξ ↦ (1 - highCuspDispersion ξ)⁻¹ := by fun_prop
  rw [upperEnergyThreshold_lt_one_iff_integrable hω, integrable_brillouin_iff_Ioo_pi_of_even hm
    (fun ξ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hω.2.2.2.2.1 ξ)))
    (fun _ ↦ by simp [highCuspDispersion, fputDispersion_neg])]
  refine (((integrableOn_pi_sub_rpow_iff (-(1 / 2))).mpr (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))).mono'
    (hm.comp QuotientAddGroup.continuous_mk.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hu : 0 < Real.pi - x := sub_pos.mpr hx.2
  have hsg : (Real.pi - x) / (2 * Real.pi) ≤ Real.sin ((Real.pi - x) / 4) := by
    have h1 := Real.mul_le_sin (x := (Real.pi - x) / 4) (by linarith)
      (by linarith [hx.1, Real.pi_pos])
    have h2 : 2 / Real.pi * ((Real.pi - x) / 4) = (Real.pi - x) / (2 * Real.pi) := by
      field_simp [Real.pi_pos.ne']; ring
    linarith
  have h1s : ((Real.pi - x) / (2 * Real.pi)) ^ (2 : ℝ) ≤ 1 - fputDispersion (x : T) := by
    rw [one_sub_fputDispersion_Ioo_pi hx, Real.rpow_two]
    have := sq_le_sq' (by linarith [div_pos hu Real.two_pi_pos]) hsg
    nlinarith [sq_nonneg (Real.sin ((Real.pi - x) / 4))]
  have hpg : ((Real.pi - x) / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≤
      (1 - fputDispersion (x : T)) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg hu.le Real.two_pi_pos.le) _) h1s h14.le
    rwa [← Real.rpow_mul (div_nonneg hu.le Real.two_pi_pos.le),
      show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num] at h1
  rw [highCuspDispersion_def, sub_sub_cancel, Real.norm_of_nonneg
    (inv_nonneg.mpr (Real.rpow_nonneg (sub_nonneg.mpr (fputDispersion_le_one _)) _))]
  exact (inv_anti₀ (Real.rpow_pos_of_pos (div_pos hu Real.two_pi_pos) _) hpg).trans_eq (by
    rw [Real.div_rpow hu.le Real.two_pi_pos.le, inv_div, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv])

/-- Disproof of the printed upper-condensation formula (`arXiv:2606.01358v1`, line 2273) on
`highCuspDispersion` at $(M_0, E_0) = (1, (c_2 + 1) / 2)$. -/
theorem counterexample_printed_upperCondensation_singularMass :
    ∃ M₀ E₀ β γ : ℝ, 0 < M₀ ∧ 0 < E₀ ∧
      upperEnergyThreshold highCuspDispersion ≤ E₀ / M₀ ∧ E₀ / M₀ < 1 ∧
      IsRJEquilibriumWithMoments highCuspDispersion 0
        ((M₀ - E₀) / (1 - upperEnergyThreshold highCuspDispersion))
        (upperEnergyThreshold highCuspDispersion *
          ((M₀ - E₀) / (1 - upperEnergyThreshold highCuspDispersion))) β γ ∧
      1 - β ≠ 0 ∧
      (∃ μ : Measure (AddCircle (2 * Real.pi)),
        IsEntropyMaximizer highCuspDispersion M₀ E₀ μ) ∧
      ∀ μ : Measure (AddCircle (2 * Real.pi)),
        IsEntropyMaximizer highCuspDispersion M₀ E₀ μ →
        measureMass (μ.singularPart brillouinMeasure) ≠ (E₀ - β * M₀) / (1 - β) := by
  have hω := isNormalizedDispersion_highCuspDispersion
  set c₂ := upperEnergyThreshold highCuspDispersion
  have hc2p : 0 < c₂ :=
    (le_lowerEnergyThreshold _ 0).trans_lt (lowerEnergyThreshold_lt_upperEnergyThreshold hω)
  have hc2_1 : c₂ < 1 := upperEnergyThreshold_highCuspDispersion_lt_one
  have h1c2 : 0 < 1 - c₂ := sub_pos.mpr hc2_1; set E₀ := (c₂ + 1) / 2
  have hM : 0 < (1 - E₀) / (1 - c₂) := div_pos (by dsimp only [E₀]; linarith) h1c2
  obtain ⟨⟨⟨β, γ⟩, hrj, _⟩, hp⟩ := existsUnique_rjEquilibrium_upperThreshold hω hM
    (by rw [mul_div_cancel_right₀ _ hM.ne']) hc2_1
  obtain ⟨hβγ, hγ⟩ := hp β γ hrj; have h1β : 0 < 1 - β := by linarith
  have hle : c₂ ≤ E₀ / 1 := by dsimp only [E₀]; simp; linarith
  have hlt : E₀ / 1 < 1 := by dsimp only [E₀]; simp; linarith
  refine ⟨1, E₀, β, γ, zero_lt_one, by dsimp only [E₀]; linarith, hle, hlt, hrj, h1β.ne',
    exists_entropyMaximizer_upperCondensation hω zero_lt_one hle hlt, fun μ hmax ↦ ?_⟩
  obtain ⟨_, _, _, hMs, _⟩ :=
    (isEntropyMaximizer_upperCondensation_iff hω zero_lt_one hle hlt hrj μ).mp hmax
  rw [hMs, mul_one, mul_one]; intro heq; change (E₀ - c₂) / (1 - c₂) = (E₀ - β) / (1 - β) at heq
  have hc := congr_arg (fun t ↦ t * ((1 - c₂) * (1 - β))) heq
  field_simp [h1c2.ne', h1β.ne'] at hc
  exact (mul_pos (by dsimp only [E₀]; linarith) (by linarith) :
    0 < (1 - E₀) * (c₂ - β)).ne' (by linarith)

end Papers.arxiv_2606_01358
end
end
