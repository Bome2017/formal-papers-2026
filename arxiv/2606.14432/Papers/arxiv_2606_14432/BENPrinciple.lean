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

public import Papers.arxiv_2606_14432.MaximalSlopeCurves
public import Papers.arxiv_2606_14432.VariationalSlope

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Metric Brezis-Ekeland-Nayroles Principle

This module formalizes the time-integrated action-error functional, admissible trajectory space,
global-in-time Brezis-Ekeland-Nayroles functionals `𝓕`, `𝓖`, `𝓖_δ`, and `𝓗`, nonnegativity on
admissible trajectories, the null-minimization equivalence characterizing `ψ`-curves of maximal
slope, and the quadratic one-dimensional example showing that `𝓖_δ` may take negative values for
`δ > 0`, following Section 4 (`\label{sec:BEN}`) of Aubin-Frankowski, Sodini, and Stefanelli
(`arXiv:2606.14432`), proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».functionalEMeas`:
  time-integrated action-error functional `𝓔(α, u) = ∫₀ᵀ E(α(r), u(r)) dr`, together with joint
  measurability, zero-set characterization, and almost-everywhere effective-domain and slope
  bounds.
* `Papers.«arxiv-2606.14432».admissibleTrajectories`:
  admissible trajectory set `K(u⁰) = {(α, u) ∈ L^{p'}(0, T) × AC^p([0, T]; U) : u(0) = u⁰}`.
* `Papers.«arxiv-2606.14432».functionalF`, `Papers.«arxiv-2606.14432».functionalG`,
  `Papers.«arxiv-2606.14432».functionalGDelta`, and `Papers.«arxiv-2606.14432».functionalH`:
  the global-in-time functionals `𝓕`, `𝓖`, `𝓖_δ`, and `𝓗` together with nonnegativity on
  `K(u⁰)`.
* `Papers.«arxiv-2606.14432».brezisEkelandNayroles_equiv` and
  `Papers.«arxiv-2606.14432».ae_eq_localSlope_of_functionalG_eq_zero`:
  null-minimization characterization of `ψ`-curves of maximal slope and almost-everywhere
  uniqueness of optimal slope controls.
* `Papers.«arxiv-2606.14432».isCurveOfMaximalSlopePsi_exp_quadraticIci`,
  `Papers.«arxiv-2606.14432».functionalGDelta_exp_quadraticIci_eq_zero`, and
  `Papers.«arxiv-2606.14432».functionalGDelta_exp_quadraticIci_lt_zero`:
  explicit quadratic example on `[0, ∞)` demonstrating joint non-vacuity and negativity of `𝓖_δ`
  for `δ > 0`.

## Source correspondence

* `AFSS26.tex`, Section 4 (`\label{sec:BEN}`, lines 713–735):
  `functionalEMeas`, `aemeasurable_reducedE_comp`, `functionalEMeas_eq_zero_iff`,
  `ae_mem_effectiveDomain_of_functionalEMeas_ne_top`, `ae_muSlope_le_of_functionalEMeas_eq_zero`,
  `ae_localSlope_le_of_functionalEMeas_eq_zero`.
* Equation `(4.1)` (`\label{eq:K}`, lines 739–760): `admissibleTrajectories`, `functionalF`,
  `functionalG`, `functionalGDelta`, `functionalH`.
* Nonnegativity preparation (lines 765–782): `functionalF_localSlope_le_of_functionalEMeas_eq_zero`,
  `functionalF_localSlope_nonneg`, `functionalG_nonneg_of_mem_admissibleTrajectories`.
* Theorem 4.1 (`\label{prop:BEN}`, equations `(4.2)`–`(4.3)`, lines 786–855):
  `brezisEkelandNayroles_equiv`, `ae_eq_localSlope_of_functionalG_eq_zero`.
* Remark 4.2 (lines 857–899): `isDrivingEnergy_quadraticIci`, `localSlope_quadraticIci`,
  `localSlope_quadraticIci_eq_muSlope`, `reducedE_quadraticIci`,
  `isCurveOfMaximalSlopePsi_exp_quadraticIci`, `functionalGDelta_exp_quadraticIci_eq_zero`,
  `functionalGDelta_exp_quadraticIci_lt_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### Time-Integrated Action-Error Functional `𝓔` -/

section ActionErrorFunctional

/-- Time-integrated action-error functional `𝓔(α, u) = ∫⁻ r in Ioo 0 T, reducedE q μ φ (α r) (u r)`
taking values in `[0, ∞]`. -/
@[expose] def functionalEMeas {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) : ℝ≥0∞ :=
  ∫⁻ r in Ioo 0 T, reducedE q μ φ (α r) (u r)

/-- Defining formula for `functionalEMeas`. -/
theorem functionalEMeas_def {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) :
    functionalEMeas q μ φ T α u = ∫⁻ r in Ioo 0 T, reducedE q μ φ (α r) (u r) :=
  rfl

/-- Nonnegativity of `functionalEMeas`. -/
theorem functionalEMeas_nonneg {U : Type*} [MetricSpace U] (q μ : ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) :
    0 ≤ functionalEMeas q μ φ T α u :=
  bot_le

/-- Joint almost-everywhere measurability of `r ↦ reducedE q μ φ (α r) (u r)` on `(0, T)` when
`α` is almost-everywhere strongly measurable and `u` is continuous on `[0, T]`. -/
theorem aemeasurable_reducedE_comp {U : Type*} [MetricSpace U] {q : ℝ} (μ : ℝ) {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hq : 0 < q) {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hα : AEStronglyMeasurable α (timeMeasure T)) (hu : ContinuousOn u (Icc 0 T)) :
    AEMeasurable (fun r ↦ reducedE q μ φ (α r) (u r)) (timeMeasure T) := by
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  have _ : OpensMeasurableSpace U := ⟨le_rfl⟩
  have hu_ae : AEMeasurable u (timeMeasure T) :=
    (hu.aemeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  exact (measurable_reducedE μ hφ hq).comp_aemeasurable (hα.aemeasurable.prodMk hu_ae)

/-- Vanishing of `functionalEMeas` is equivalent to almost-everywhere vanishing of the integrand
`r ↦ reducedE q μ φ (α r) (u r)` on `(0, T)`. -/
theorem functionalEMeas_eq_zero_iff {U : Type*} [MetricSpace U] {q μ : ℝ} {φ : U → EReal}
    {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hmeas : AEMeasurable (fun r ↦ reducedE q μ φ (α r) (u r)) (timeMeasure T)) :
    functionalEMeas q μ φ T α u = 0 ↔
      ∀ᵐ r ∂timeMeasure T, reducedE q μ φ (α r) (u r) = 0 :=
  lintegral_eq_zero_iff' hmeas

/-- Finiteness of `functionalEMeas q μ φ T α u` implies `u r ∈ effectiveDomain φ` for almost
every `r ∈ (0, T)`. -/
theorem ae_mem_effectiveDomain_of_functionalEMeas_ne_top {U : Type*} [MetricSpace U]
    {q μ : ℝ} {φ : U → EReal} (hφ : IsDrivingEnergy φ) {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hmeas : AEMeasurable (fun r ↦ reducedE q μ φ (α r) (u r)) (timeMeasure T))
    (hfin : functionalEMeas q μ φ T α u ≠ ∞) :
    ∀ᵐ r ∂timeMeasure T, u r ∈ effectiveDomain φ := by
  filter_upwards [ae_lt_top' hmeas hfin] with r hr
  rw [mem_effectiveDomain_iff]
  intro htop
  rw [reducedE_of_eq_top q μ hφ (α r) htop] at hr
  exact (lt_irrefl ∞) hr

/-- Vanishing of `functionalEMeas q μ φ T α u` implies `0 ≤ α r` and
`muSlope q μ φ (u r) ≤ ENNReal.ofReal (α r)` almost everywhere on `(0, T)`. -/
theorem ae_muSlope_le_of_functionalEMeas_eq_zero {U : Type*} [MetricSpace U]
    {q μ : ℝ} {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ : 0 ≤ μ)
    {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hmeas : AEMeasurable (fun r ↦ reducedE q μ φ (α r) (u r)) (timeMeasure T))
    (hz : functionalEMeas q μ φ T α u = 0) :
    ∀ᵐ r ∂timeMeasure T, 0 ≤ α r ∧ muSlope q μ φ (u r) ≤ ENNReal.ofReal (α r) := by
  filter_upwards [(functionalEMeas_eq_zero_iff hmeas).1 hz] with r hr
  exact (reducedE_eq_zero_iff hφ hq hμ (α r) (u r)).1 hr

/-- Under `localSlope φ = muSlope q μ₀ φ`, vanishing of `functionalEMeas q μ₀ φ T α u` implies
`0 ≤ α r` and `localSlope φ (u r) ≤ ENNReal.ofReal (α r)` almost everywhere on `(0, T)`. -/
theorem ae_localSlope_le_of_functionalEMeas_eq_zero {U : Type*} [MetricSpace U]
    {q μ₀ : ℝ} {φ : U → EReal} (hφ : IsDrivingEnergy φ) (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hA20 : localSlope φ = muSlope q μ₀ φ) {T : ℝ} {α : ℝ → ℝ} {u : ℝ → U}
    (hmeas : AEMeasurable (fun r ↦ reducedE q μ₀ φ (α r) (u r)) (timeMeasure T))
    (hz : functionalEMeas q μ₀ φ T α u = 0) :
    ∀ᵐ r ∂timeMeasure T, 0 ≤ α r ∧ localSlope φ (u r) ≤ ENNReal.ofReal (α r) := by
  filter_upwards [ae_muSlope_le_of_functionalEMeas_eq_zero hφ hq hμ₀ hmeas hz] with r hr
  exact ⟨hr.1, hA20 ▸ hr.2⟩

end ActionErrorFunctional

/-! ### Admissible Trajectories and Global Functionals `𝓕`, `𝓖`, `𝓖_δ`, `𝓗` -/

section GlobalFunctionals

/-- Set of admissible trajectories
`K(u⁰) = {(α, u) ∈ L^{p'}(0, T) × AC^p([0, T]; U) : u(0) = u⁰}`. -/
@[expose] def admissibleTrajectories {U : Type*} [PseudoMetricSpace U] (p p' T : ℝ) (u₀ : U) :
    Set ((ℝ → ℝ) × (ℝ → U)) :=
  {pair | MemLp pair.1 (ENNReal.ofReal p') (timeMeasure T) ∧
    MemACp p T pair.2 ∧ pair.2 0 = u₀}

/-- Defining formula for `admissibleTrajectories`. -/
theorem admissibleTrajectories_def {U : Type*} [PseudoMetricSpace U] (p p' T : ℝ) (u₀ : U) :
    admissibleTrajectories p p' T u₀ =
      {pair | MemLp pair.1 (ENNReal.ofReal p') (timeMeasure T) ∧
        MemACp p T pair.2 ∧ pair.2 0 = u₀} :=
  rfl

/-- Membership characterization for `admissibleTrajectories`. -/
@[simp, grind =]
theorem mem_admissibleTrajectories_iff {U : Type*} [PseudoMetricSpace U] (p p' T : ℝ) (u₀ : U)
    (pair : (ℝ → ℝ) × (ℝ → U)) :
    pair ∈ admissibleTrajectories p p' T u₀ ↔
      MemLp pair.1 (ENNReal.ofReal p') (timeMeasure T) ∧
        MemACp p T pair.2 ∧ pair.2 0 = u₀ :=
  Iff.rfl

/-- Energy-dissipation balance functional
`𝓕(α, u) = φ(u(T)) - φ(u(0)) + ∫₀ᵀ ψ(|u'|(r)) dr + ∫₀ᵀ ψ*(α(r)) dr`. -/
@[expose] def functionalF {U : Type*} [PseudoMetricSpace U] (ψ : ℝ → ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) : EReal :=
  φ (u T) - φ (u 0) +
    ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
    ((∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) : ℝ≥0∞) : EReal)

/-- Defining formula for `functionalF`. -/
theorem functionalF_def {U : Type*} [PseudoMetricSpace U] (ψ : ℝ → ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) :
    functionalF ψ φ T α u =
      φ (u T) - φ (u 0) +
        ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
        ((∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) : ℝ≥0∞) : EReal) :=
  rfl

/-- Constrained Brezis-Ekeland-Nayroles functional `𝓖(α, u)`, equal to `𝓕(α, u)` when
`𝓔(α, u) = 0` and `⊤` otherwise. -/
@[expose] def functionalG {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) : EReal :=
  if functionalEMeas q μ φ T α u = 0 then functionalF ψ φ T α u else ⊤

/-- Defining formula for `functionalG`. -/
theorem functionalG_def {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    functionalG q μ ψ φ T α u =
      if functionalEMeas q μ φ T α u = 0 then functionalF ψ φ T α u else ⊤ :=
  rfl

/-- When `functionalEMeas q μ φ T α u = 0`, `functionalG` reduces to `functionalF`. -/
@[simp, grind =]
theorem functionalG_of_functionalEMeas_eq_zero {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ)
    (φ : U → EReal) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U)
    (hz : functionalEMeas q μ φ T α u = 0) :
    functionalG q μ ψ φ T α u = functionalF ψ φ T α u := by
  simp [functionalG_def, hz]

/-- When `functionalEMeas q μ φ T α u ≠ 0`, `functionalG` takes the value `⊤`. -/
@[simp, grind =]
theorem functionalG_of_functionalEMeas_ne_zero {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ)
    (φ : U → EReal) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U)
    (hnz : functionalEMeas q μ φ T α u ≠ 0) :
    functionalG q μ ψ φ T α u = ⊤ := by
  simp [functionalG_def, hnz]

/-- Penalized Brezis-Ekeland-Nayroles functional
`𝓖_δ(α, u) = 𝓕(α, u) + (1 / δ) 𝓔(α, u)` for `δ > 0`. -/
@[expose] def functionalGDelta {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (T δ : ℝ) (α : ℝ → ℝ) (u : ℝ → U) : EReal :=
  functionalF ψ φ T α u +
    ((ENNReal.ofReal (1 / δ) * functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal)

/-- Defining formula for `functionalGDelta`. -/
theorem functionalGDelta_def {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (T δ : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    functionalGDelta q μ ψ φ T δ α u =
      functionalF ψ φ T α u +
        ((ENNReal.ofReal (1 / δ) * functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal) :=
  rfl

/-- Unconstrained nonnegative Brezis-Ekeland-Nayroles functional
`𝓗(α, u) = (𝓕(α, u))⁺ + 𝓔(α, u)`. -/
@[expose] def functionalH {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) : EReal :=
  max (functionalF ψ φ T α u) 0 + ((functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal)

/-- Defining formula for `functionalH`. -/
theorem functionalH_def {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal) (T : ℝ)
    (α : ℝ → ℝ) (u : ℝ → U) :
    functionalH q μ ψ φ T α u =
      max (functionalF ψ φ T α u) 0 + ((functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal) :=
  rfl

/-- Global nonnegativity of `functionalH`. -/
theorem functionalH_nonneg {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ) (φ : U → EReal)
    (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    0 ≤ functionalH q μ ψ φ T α u :=
  add_nonneg (le_max_right _ 0) (EReal.coe_ennreal_nonneg _)

/-- Vanishing of `functionalH` is equivalent to `functionalF ≤ 0` and `functionalEMeas = 0`. -/
theorem functionalH_eq_zero_iff {U : Type*} [MetricSpace U] (q μ : ℝ) (ψ : ℝ → ℝ)
    (φ : U → EReal) (T : ℝ) (α : ℝ → ℝ) (u : ℝ → U) :
    functionalH q μ ψ φ T α u = 0 ↔
      functionalF ψ φ T α u ≤ 0 ∧ functionalEMeas q μ φ T α u = 0 := by
  constructor
  · intro h
    have h1 : max (functionalF ψ φ T α u) 0 ≤ 0 := by
      calc max (functionalF ψ φ T α u) 0
          ≤ max (functionalF ψ φ T α u) 0 + ((functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal) :=
            le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
        _ = 0 := h
    have h2 : ((functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal) ≤ 0 := by
      calc ((functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal)
          ≤ max (functionalF ψ φ T α u) 0 + ((functionalEMeas q μ φ T α u : ℝ≥0∞) : EReal) :=
            le_add_of_nonneg_left (le_max_right _ 0)
        _ = 0 := h
    refine ⟨(le_max_left _ 0).trans h1, ?_⟩
    rw [← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero] at h2
    exact h2
  · rintro ⟨hF, hE⟩
    rw [functionalH_def, max_eq_right hF, hE, EReal.coe_ennreal_zero, add_zero]

end GlobalFunctionals

/-! ### Nonnegativity on `K(u⁰)` and Theorem 4.1 (Null-Minimization) -/

section NullMinimization

private lemma isFiniteMeasure_timeMeasure' (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma lintegral_ofReal_psiStar_ne_top_of_memLp {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsDissipationPotential p p' c_ψ ψ) {α : ℝ → ℝ}
    (hα : MemLp α (ENNReal.ofReal p') (timeMeasure T)) :
    ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) ≠ ∞ := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure' T
  have hp'_pos : 0 < p' := zero_lt_one.trans hψ.one_lt_p'
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.2 hp'_pos).ne'
  have hp'_real : 0 < (ENNReal.ofReal p').toReal := ENNReal.toReal_pos hp'0 ENNReal.ofReal_ne_top
  let C₁ : ℝ := (p' * (c_ψ * p) ^ (p' - 1))⁻¹
  have hC₁_nn : 0 ≤ C₁ := inv_nonneg.2 (mul_pos hψ.holderConjugate.symm.pos
    (Real.rpow_pos_of_pos (mul_pos hψ.c_pos hψ.holderConjugate.pos) (p' - 1))).le
  have hpt : ∀ r : ℝ, ENNReal.ofReal (psiStar ψ (α r)) ≤
      ENNReal.ofReal C₁ * ‖α r‖ₑ ^ p' + ENNReal.ofReal c_ψ⁻¹ := fun r ↦ by
    calc ENNReal.ofReal (psiStar ψ (α r))
        ≤ ENNReal.ofReal (C₁ * |α r| ^ p' + c_ψ⁻¹) :=
          ENNReal.ofReal_le_ofReal (psiStar_le_rpow hψ (α r))
      _ = ENNReal.ofReal C₁ * ‖α r‖ₑ ^ p' + ENNReal.ofReal c_ψ⁻¹ := by
          rw [ENNReal.ofReal_add (mul_nonneg hC₁_nn (Real.rpow_nonneg (abs_nonneg _) _))
              (inv_nonneg.2 hψ.c_pos.le),
            ENNReal.ofReal_mul hC₁_nn, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'_pos.le]
  have hint_enorm : ∫⁻ r, ‖α r‖ₑ ^ p' ∂timeMeasure T < ∞ := by
    have h1 := hα.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp'0 ENNReal.ofReal_ne_top hα.aestronglyMeasurable] at h1
    have h2 : eLpNorm' α (ENNReal.ofReal p').toReal (timeMeasure T) ^
        (ENNReal.ofReal p').toReal < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hp'_real.le h1.ne
    rwa [← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp'_real,
      ENNReal.toReal_ofReal hp'_pos.le] at h2
  have hbound : ∫⁻ r, ENNReal.ofReal (psiStar ψ (α r)) ∂timeMeasure T < ∞ := by
    have hm_pow : AEMeasurable (fun r ↦ ENNReal.ofReal C₁ * (‖α r‖ₑ ^ p')) (timeMeasure T) :=
      aemeasurable_const.mul (hα.aestronglyMeasurable.aemeasurable.eNorm.pow_const p')
    calc ∫⁻ r, ENNReal.ofReal (psiStar ψ (α r)) ∂timeMeasure T
        ≤ ∫⁻ r, ENNReal.ofReal C₁ * ‖α r‖ₑ ^ p' + ENNReal.ofReal c_ψ⁻¹ ∂timeMeasure T :=
          lintegral_mono hpt
      _ = (∫⁻ r, ENNReal.ofReal C₁ * ‖α r‖ₑ ^ p' ∂timeMeasure T) +
            ∫⁻ _ : ℝ, ENNReal.ofReal c_ψ⁻¹ ∂timeMeasure T :=
          lintegral_add_left' hm_pow _
      _ = ENNReal.ofReal C₁ * (∫⁻ r, ‖α r‖ₑ ^ p' ∂timeMeasure T) +
            ENNReal.ofReal c_ψ⁻¹ * timeMeasure T univ := by
          rw [lintegral_const_mul'' _ (hα.aestronglyMeasurable.aemeasurable.eNorm.pow_const p'),
            lintegral_const]
      _ < ∞ := ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_enorm,
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (timeMeasure T) univ)⟩
  exact hbound.ne

private lemma lintegral_extPsi_metricDerivative_ne_top_of_memACp {U : Type*} [PseudoMetricSpace U]
    {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    {u : ℝ → U} (hu : MemACp p T u) :
    ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure' T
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
  have hpt : ∀ᵐ r ∂timeMeasure T, extPsi ψ (TauCeti.metricDerivative u r) ≤
      ENNReal.ofReal C₁ * ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p + ENNReal.ofReal c_ψ⁻¹ := by
    filter_upwards [hae_fin] with r hr
    rw [extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne]
    calc ENNReal.ofReal (ψ (TauCeti.metricDerivative u r).toReal)
        ≤ ENNReal.ofReal (C₁ * |(TauCeti.metricDerivative u r).toReal| ^ p + c_ψ⁻¹) :=
          ENNReal.ofReal_le_ofReal (psi_le_rpow hψ (TauCeti.metricDerivative u r).toReal)
      _ = ENNReal.ofReal C₁ * ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p +
            ENNReal.ofReal c_ψ⁻¹ := by
          rw [ENNReal.ofReal_add (mul_nonneg hC₁_nn (Real.rpow_nonneg (abs_nonneg _) _))
              (inv_nonneg.2 hψ.c_pos.le),
            ENNReal.ofReal_mul hC₁_nn, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hint_enorm : ∫⁻ r, ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p ∂timeMeasure T < ∞ := by
    have h1 := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable] at h1
    have h2 : eLpNorm' (fun r ↦ (TauCeti.metricDerivative u r).toReal)
        (ENNReal.ofReal p).toReal (timeMeasure T) ^ (ENNReal.ofReal p).toReal < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hp_real.le h1.ne
    rwa [← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp_real,
      ENNReal.toReal_ofReal hp_pos.le] at h2
  have hbound : ∫⁻ r, extPsi ψ (TauCeti.metricDerivative u r) ∂timeMeasure T < ∞ := by
    have hm_pow : AEMeasurable
        (fun r ↦ ENNReal.ofReal C₁ * (‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p))
        (timeMeasure T) :=
      aemeasurable_const.mul (hm.aestronglyMeasurable.aemeasurable.eNorm.pow_const p)
    calc ∫⁻ r, extPsi ψ (TauCeti.metricDerivative u r) ∂timeMeasure T
        ≤ ∫⁻ r, ENNReal.ofReal C₁ * ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p +
            ENNReal.ofReal c_ψ⁻¹ ∂timeMeasure T :=
          lintegral_mono_ae hpt
      _ = (∫⁻ r, ENNReal.ofReal C₁ * ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p ∂timeMeasure T) +
            ∫⁻ _ : ℝ, ENNReal.ofReal c_ψ⁻¹ ∂timeMeasure T :=
          lintegral_add_left' hm_pow _
      _ = ENNReal.ofReal C₁ * (∫⁻ r, ‖(TauCeti.metricDerivative u r).toReal‖ₑ ^ p ∂timeMeasure T) +
            ENNReal.ofReal c_ψ⁻¹ * timeMeasure T univ := by
          rw [lintegral_const_mul'' _ (hm.aestronglyMeasurable.aemeasurable.eNorm.pow_const p),
            lintegral_const]
      _ < ∞ := ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_enorm,
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (timeMeasure T) univ)⟩
  exact hbound.ne

private lemma lintegral_Ioo_split (f : ℝ → ℝ≥0∞) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫⁻ r in Ioo 0 t, f r) + (∫⁻ r in Ioo t T, f r) = ∫⁻ r in Ioo 0 T, f r := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rcases eq_or_lt_of_le ht.2 with rfl | htT
    · simp
    · have hunion : Ioo 0 t ∪ Ico t T = Ioo 0 T := Ioo_union_Ico_eq_Ioo ht0 htT.le
      have hdisj : Disjoint (Ioo 0 t) (Ico t T) :=
        Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2.1
      have hcongr : ∫⁻ r in Ico t T, f r = ∫⁻ r in Ioo t T, f r := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
      rw [← hcongr, ← lintegral_union measurableSet_Ico hdisj, hunion]

private lemma interval_ede_lower_bound {U : Type*} [MetricSpace U] {p p' c_ψ q μ₀ T : ℝ}
    {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ) (hu : MemACp p T u) (hu_init : u 0 = u₀)
    (hI_star : ∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) ≠ ∞) :
    (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T ∧
    MemLp (deriv fun t ↦ (φ (u t)).toReal) 1 (timeMeasure T) ∧
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      φ (u s) ≤
        φ (u t) +
          ((∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
  have hI_psi : ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ :=
    lintegral_extPsi_metricDerivative_ne_top_of_memACp hψ hT hu
  have hI_prod : ∫⁻ r in Ioo 0 T, localSlope φ (u r) * TauCeti.metricDerivative u r ≠ ∞ := by
    have hle : ∫⁻ r in Ioo 0 T, localSlope φ (u r) * TauCeti.metricDerivative u r ≤
        ∫⁻ r in Ioo 0 T,
          (extPsi ψ (TauCeti.metricDerivative u r) + extPsiStar ψ (localSlope φ (u r))) :=
      lintegral_mono fun r ↦ by
        rw [mul_comm]
        exact mul_le_extPsi_add_extPsiStar hψ _ _
    have hAC := hu.absolutelyContinuousOnInterval hψ.one_lt_p.le hT.le
    have hm_psi : AEMeasurable (fun r ↦ extPsi ψ (TauCeti.metricDerivative u r)) (timeMeasure T) :=
      (continuous_extPsi hψ).measurable.comp_aemeasurable
        ((timeMeasure_eq_restrict_uIoc hT.le).symm ▸ hAC.aemeasurable_metricDerivative)
    rw [lintegral_add_left' hm_psi] at hle
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hI_psi, hI_star⟩) hle
  obtain ⟨hdom, hbound, hAC_comp, hw11, -⟩ :=
    memW11_comp_of_isStrongUpperGradient_enorm hφ.ne_bot
      (isStrongUpperGradient_localSlope_of_eq_muSlope hφ hq hμ₀ hA20)
      hψ.one_lt_p hT hu (hu_init.symm ▸ hu₀) hI_prod
  have hmem_deriv : MemLp (deriv fun t ↦ (φ (u t)).toReal) 1 (timeMeasure T) :=
    ((exists_w1p_intervalRepresentativeL_iff hT _).1 hw11).2
  refine ⟨hdom, hAC_comp, hmem_deriv, fun s t hs hst ht ↦ ?_⟩
  have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht_mem : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs ht
  have hI1_st_ne_top : ∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ :=
    ne_top_of_le_ne_top hI_psi (lintegral_mono_set hsub)
  have hI2_st_ne_top : ∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r)) ≠ ∞ :=
    ne_top_of_le_ne_top hI_star (lintegral_mono_set hsub)
  have hAC := hu.absolutelyContinuousOnInterval hψ.one_lt_p.le hT.le
  have hm_psi_T : AEMeasurable (fun r ↦ extPsi ψ (TauCeti.metricDerivative u r))
      (volume.restrict (Ioo 0 T)) := by
    have hm0 : AEMeasurable (fun r ↦ extPsi ψ (TauCeti.metricDerivative u r)) (timeMeasure T) :=
      (continuous_extPsi hψ).measurable.comp_aemeasurable
        ((timeMeasure_eq_restrict_uIoc hT.le).symm ▸ hAC.aemeasurable_metricDerivative)
    exact hm0
  have hm_psi_st : AEMeasurable (fun r ↦ extPsi ψ (TauCeti.metricDerivative u r))
      (volume.restrict (Ioo s t)) :=
    hm_psi_T.mono_set hsub
  have hprod_st : ∫⁻ r in Ioo s t, localSlope φ (u r) * TauCeti.metricDerivative u r ≤
      (∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r)) +
        (∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r))) := by
    rw [← lintegral_add_left' hm_psi_st]
    refine lintegral_mono fun r ↦ ?_
    rw [mul_comm]
    exact mul_le_extPsi_add_extPsiStar hψ _ _
  have hreal_bound : (φ (u s)).toReal ≤
      (φ (u t)).toReal + (∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r)).toReal +
        (∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r))).toReal := by
    have h1 := (neg_le_abs ((φ (u t)).toReal - (φ (u s)).toReal)).trans (hbound hs hst ht)
    have h2 : (∫⁻ r in Ioo s t, localSlope φ (u r) * TauCeti.metricDerivative u r).toReal ≤
        (∫⁻ r in Ioo s t, extPsi ψ (TauCeti.metricDerivative u r)).toReal +
          (∫⁻ r in Ioo s t, extPsiStar ψ (localSlope φ (u r))).toReal := by
      rw [← ENNReal.toReal_add hI1_st_ne_top hI2_st_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hI1_st_ne_top, hI2_st_ne_top⟩) hprod_st
    linarith
  have hφs : φ (u s) = ((φ (u s)).toReal : EReal) :=
    (EReal.coe_toReal ((mem_effectiveDomain_iff φ (u s)).1 (hdom s hs_mem)) (hφ.ne_bot _)).symm
  have hφt : φ (u t) = ((φ (u t)).toReal : EReal) :=
    (EReal.coe_toReal ((mem_effectiveDomain_iff φ (u t)).1 (hdom t ht_mem)) (hφ.ne_bot _)).symm
  rw [hφs, hφt, ← EReal.coe_ennreal_toReal hI1_st_ne_top,
    ← EReal.coe_ennreal_toReal hI2_st_ne_top, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  exact hreal_bound

/-- When `(α, u) ∈ admissibleTrajectories p p' T u₀` satisfies `functionalEMeas q μ₀ φ T α u = 0`,
we have `localSlope φ (u r) ≤ ENNReal.ofReal (α r)` almost everywhere on `(0, T)` and
`functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ functionalF ψ φ T α u`. -/
theorem functionalF_localSlope_le_of_functionalEMeas_eq_zero {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀)
    (hz : functionalEMeas q μ₀ φ T α u = 0) :
    (∀ᵐ r ∂timeMeasure T, localSlope φ (u r) ≤ ENNReal.ofReal (α r)) ∧
      functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ functionalF ψ φ T α u := by
  obtain ⟨hα_lp, hu_acp, -⟩ := hadm
  have hmeas := aemeasurable_reducedE_comp μ₀ hφ (zero_lt_one.trans hq) hα_lp.aestronglyMeasurable
    (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hae_slope :=
    ae_localSlope_le_of_functionalEMeas_eq_zero hφ (zero_lt_one.trans hq) hμ₀ hA20 hmeas hz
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

private lemma lintegral_extPsiStar_localSlope_ne_top_of_functionalEMeas_eq_zero
    {U : Type*} [MetricSpace U] {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    {α : ℝ → ℝ} {u : ℝ → U}
    (hα_lp : MemLp α (ENNReal.ofReal p') (timeMeasure T)) (hu_acp : MemACp p T u)
    (hz : functionalEMeas q μ₀ φ T α u = 0) :
    (fun r ↦ extPsiStar ψ (localSlope φ (u r))) =ᵐ[timeMeasure T]
      (fun r ↦ ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal)) ∧
    ∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) ≠ ∞ := by
  have hmeas := aemeasurable_reducedE_comp μ₀ hφ (zero_lt_one.trans hq)
    hα_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hae_slope :=
    ae_localSlope_le_of_functionalEMeas_eq_zero hφ (zero_lt_one.trans hq) hμ₀ hA20 hmeas hz
  have hae_ext : (fun r ↦ extPsiStar ψ (localSlope φ (u r))) =ᵐ[timeMeasure T]
      fun r ↦ ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) := by
    filter_upwards [hae_slope] with r hr
    have hlt : localSlope φ (u r) < ∞ := hr.2.trans_lt ENNReal.ofReal_lt_top
    rw [extPsiStar_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hlt.ne]
  refine ⟨hae_ext, ?_⟩
  rw [lintegral_congr_ae hae_ext]
  have hmono : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal) ≤
      ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_slope] with r ⟨hα_nn, hsl_le⟩
    have hsl_real : (localSlope φ (u r)).toReal ≤ α r :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsl_le).trans_eq (ENNReal.toReal_ofReal hα_nn)
    exact ENNReal.ofReal_le_ofReal
      ((strictMonoOn_psiStar_Ici hψ).monotoneOn ENNReal.toReal_nonneg hα_nn hsl_real)
  exact ne_top_of_le_ne_top (lintegral_ofReal_psiStar_ne_top_of_memLp hψ hα_lp) hmono

/-- Fenchel-Young energy inequality along admissible curves: whenever `(α, u) ∈ K(u⁰)` with
`u⁰ ∈ effectiveDomain φ` has `functionalEMeas q μ₀ φ T α u = 0`, we have
`0 ≤ functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u`. -/
theorem functionalF_localSlope_nonneg {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀)
    (hz : functionalEMeas q μ₀ φ T α u = 0) :
    0 ≤ functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u := by
  obtain ⟨hα_lp, hu_acp, hu_init⟩ := hadm
  obtain ⟨hae_ext, hI_star_sl⟩ :=
    lintegral_extPsiStar_localSlope_ne_top_of_functionalEMeas_eq_zero
      hφ hψ hq hμ₀ hA20 hT hα_lp hu_acp hz
  obtain ⟨hdom, -, -, h_ede⟩ := interval_ede_lower_bound hφ hψ hq hμ₀ hA20 hT hu₀ hu_acp hu_init
    hI_star_sl
  have h0T := h_ede le_rfl hT.le le_rfl
  rw [functionalF_def, ← lintegral_congr_ae hae_ext]
  have hφ0_top : φ (u 0) ≠ ⊤ := (mem_effectiveDomain_iff φ (u 0)).1 (hdom 0 ⟨le_rfl, hT.le⟩)
  have hφ0_coe : φ (u 0) = ((φ (u 0)).toReal : EReal) :=
    (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm
  have hsub_add : ∀ x : EReal, x ≠ ⊥ → x - φ (u 0) + φ (u 0) = x := fun x _ ↦ by
    rw [hφ0_coe, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add,
      neg_add_cancel, EReal.coe_zero, add_zero]
  have hF_add : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u + φ (u 0) =
      φ (u T) +
        ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
        ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
    rw [functionalF_def, ← lintegral_congr_ae hae_ext, add_assoc (φ (u T) - φ (u 0)),
      add_right_comm (φ (u T) - φ (u 0)), hsub_add _ (hφ.ne_bot _), add_assoc]
  rw [← hF_add] at h0T
  by_contra! hneg
  have hlt : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u + φ (u 0) <
      0 + φ (u 0) := by
    have hneg' : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u < 0 := by
      rwa [functionalF_def, ← lintegral_congr_ae hae_ext]
    rw [zero_add, hφ0_coe]
    cases hx : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u with
    | bot => simp
    | top => rw [hx] at hneg'; exact absurd hneg' (not_lt_of_ge le_top)
    | coe r =>
      rw [hx, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hneg'
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  rw [zero_add] at hlt
  exact (hlt.trans_le h0T).false

/-- Nonnegativity of `functionalG` on `admissibleTrajectories p p' T u₀` whenever
`u₀ ∈ effectiveDomain φ`. -/
theorem functionalG_nonneg_of_mem_admissibleTrajectories {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀) :
    0 ≤ functionalG q μ₀ ψ φ T α u := by
  by_cases hz : functionalEMeas q μ₀ φ T α u = 0
  · rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hz]
    exact (functionalF_localSlope_nonneg hφ hψ hq hμ₀ hA20 hT hu₀ hadm hz).trans
      (functionalF_localSlope_le_of_functionalEMeas_eq_zero hφ hψ hq hμ₀ hA20 hT hadm hz).2
  · rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hz]; exact le_top

/-- Metric Brezis-Ekeland-Nayroles principle (Theorem 4.1, Null-minimization):
a curve `u : ℝ → U` is a `ψ`-curve of maximal slope from `u₀` on `[0, T]` if and only if
there exists `α ∈ L^{p'}(0, T)` such that `(α, u) ∈ K(u⁰)` is a null-minimizer of `𝓖` (or
equivalently of `𝓗`) on `K(u⁰)`. -/
theorem brezisEkelandNayroles_equiv {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ) (u : ℝ → U) :
    List.TFAE [
      IsCurveOfMaximalSlopePsi p T ψ φ u₀ u,
      ∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        functionalG q μ₀ ψ φ T α u = 0 ∧
        IsMinOn (Function.uncurry (functionalG q μ₀ ψ φ T))
          (admissibleTrajectories p p' T u₀) (α, u),
      ∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        functionalH q μ₀ ψ φ T α u = 0 ∧
        IsMinOn (Function.uncurry (functionalH q μ₀ ψ φ T))
          (admissibleTrajectories p p' T u₀) (α, u)
    ] := by
  have h_one_to_two_three : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u →
      (∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        functionalG q μ₀ ψ φ T α u = 0 ∧
        IsMinOn (Function.uncurry (functionalG q μ₀ ψ φ T))
          (admissibleTrajectories p p' T u₀) (α, u)) ∧
      (∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        functionalH q μ₀ ψ φ T α u = 0 ∧
        IsMinOn (Function.uncurry (functionalH q μ₀ ψ φ T))
          (admissibleTrajectories p p' T u₀) (α, u)) := by
    intro hcurve
    let α : ℝ → ℝ := fun r ↦ (localSlope φ (u r)).toReal
    have hmeas_sl : AEMeasurable (fun r ↦ localSlope φ (u r)) (timeMeasure T) := by
      let _ : MeasurableSpace U := borel U
      have _ : BorelSpace U := ⟨rfl⟩
      have _ : OpensMeasurableSpace U := ⟨le_rfl⟩
      have hu_ae : AEMeasurable u (timeMeasure T) :=
        ((hcurve.memACp.continuousOn hψ.one_lt_p.le hT.le).aemeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      exact (lowerSemicontinuous_localSlope_of_eq_muSlope hφ hμ₀ hA20).measurable.comp_aemeasurable
        hu_ae
    have hα_lp : MemLp α (ENNReal.ofReal p') (timeMeasure T) :=
      hcurve.memLp_localSlope hφ hψ hT hmeas_sl
    have hadm : (α, u) ∈ admissibleTrajectories p p' T u₀ :=
      ⟨hα_lp, hcurve.memACp, hcurve.init_eq⟩
    have hae_dom : ∀ᵐ r ∂timeMeasure T, localSlope φ (u r) < ∞ := by
      filter_upwards [hcurve.ae_mem_domLocalSlope hφ hψ hT hmeas_sl] with r hr
      exact (mem_domLocalSlope_iff φ (u r)).1 hr
    have hmeas_E := aemeasurable_reducedE_comp μ₀ hφ (zero_lt_one.trans hq)
      hα_lp.aestronglyMeasurable (hcurve.memACp.continuousOn hψ.one_lt_p.le hT.le)
    have hE_zero : functionalEMeas q μ₀ φ T α u = 0 := by
      rw [functionalEMeas_eq_zero_iff hmeas_E]
      filter_upwards [hae_dom] with r hr
      rw [reducedE_eq_zero_iff_localSlope_le hφ (zero_lt_one.trans hq) hμ₀ hA20 (α r) (u r)]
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
          = φ (u T) - φ (u 0) +
              ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
              ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
            rw [functionalF_def, lintegral_congr_ae hae_star]
        _ = (φ (u T) +
              ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
              ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal)) - φ (u 0) := by
            rw [hφ0_coe, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
        _ = φ (u 0) - φ (u 0) := by rw [hede]
        _ = 0 := by rw [hφ0_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    have hG_zero : functionalG q μ₀ ψ φ T α u = 0 := by
      rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE_zero, hF_zero]
    have hH_zero : functionalH q μ₀ ψ φ T α u = 0 :=
      (functionalH_eq_zero_iff q μ₀ ψ φ T α u).2 ⟨hF_zero.le, hE_zero⟩
    refine ⟨⟨α, hadm, hG_zero, fun pair hpair ↦ ?_⟩, ⟨α, hadm, hH_zero, fun pair hpair ↦ ?_⟩⟩
    · dsimp only [Function.uncurry_apply_pair]; rw [hG_zero]
      exact functionalG_nonneg_of_mem_admissibleTrajectories hφ hψ hq hμ₀ hA20 hT hu₀ hpair
    · dsimp only [Function.uncurry_apply_pair]; rw [hH_zero]
      exact functionalH_nonneg q μ₀ ψ φ T pair.1 pair.2
  have h_imp_one : ∀ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ →
      functionalEMeas q μ₀ φ T α u = 0 → functionalF ψ φ T α u ≤ 0 →
      IsCurveOfMaximalSlopePsi p T ψ φ u₀ u := by
    intro α hadm hE_zero hF_le
    obtain ⟨hα_lp, hu_acp, hu_init⟩ := hadm
    obtain ⟨-, hF_mono⟩ := functionalF_localSlope_le_of_functionalEMeas_eq_zero
      hφ hψ hq hμ₀ hA20 hT ⟨hα_lp, hu_acp, hu_init⟩ hE_zero
    have hF_sl_le : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ 0 :=
      hF_mono.trans hF_le
    obtain ⟨hae_ext, hI_star_sl⟩ :=
      lintegral_extPsiStar_localSlope_ne_top_of_functionalEMeas_eq_zero
        hφ hψ hq hμ₀ hA20 hT hα_lp hu_acp hE_zero
    obtain ⟨hdom, hAC_comp, hmem_deriv, h_ede⟩ := interval_ede_lower_bound
      hφ hψ hq hμ₀ hA20 hT hu₀ hu_acp hu_init hI_star_sl
    refine isCurveOfMaximalSlopePsi_iff.2
      ⟨hu_acp, hu_init, hdom, hAC_comp, hmem_deriv, fun t ht ↦ ?_⟩
    have hq1 : φ (u 0) ≤
        φ (u t) +
          ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) :=
      h_ede le_rfl ht.1 ht.2
    have hq2 : φ (u t) ≤
        φ (u T) +
          ((∫⁻ r in Ioo t T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo t T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) :=
      h_ede ht.1 ht.2 le_rfl
    have hφ0_top : φ (u 0) ≠ ⊤ := (mem_effectiveDomain_iff φ (u 0)).1 (hdom 0 ⟨le_rfl, hT.le⟩)
    have hφ0_coe : φ (u 0) = ((φ (u 0)).toReal : EReal) :=
      (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm
    have hF_tot : φ (u T) +
        ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
        ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) ≤ φ (u 0) := by
      have hsub_add : ∀ x : EReal, x ≠ ⊥ → x - φ (u 0) + φ (u 0) = x := fun x _ ↦ by
        rw [hφ0_coe, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add,
          neg_add_cancel, EReal.coe_zero, add_zero]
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
      rw [← EReal.coe_ennreal_add, lintegral_Ioo_split _ ht]
    have hsplit2 : ((∫⁻ r in Ioo 0 T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
        ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo t T, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) := by
      rw [← EReal.coe_ennreal_add, lintegral_Ioo_split _ ht]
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
  tfae_have 1 → 2 := fun h ↦ (h_one_to_two_three h).1
  tfae_have 1 → 3 := fun h ↦ (h_one_to_two_three h).2
  tfae_have 2 → 1 := by
    rintro ⟨α, hadm, hG, -⟩
    have hE : functionalEMeas q μ₀ φ T α u = 0 := by
      by_contra hnz
      rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hnz] at hG
      exact EReal.top_ne_zero hG
    have hF : functionalF ψ φ T α u = 0 := by
      rwa [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE] at hG
    exact h_imp_one α hadm hE hF.le
  tfae_have 3 → 1 := by
    rintro ⟨α, hadm, hH, -⟩
    obtain ⟨hF, hE⟩ := (functionalH_eq_zero_iff q μ₀ ψ φ T α u).1 hH
    exact h_imp_one α hadm hE hF
  tfae_finish

/-- Whenever `(α, u) ∈ admissibleTrajectories p p' T u₀` satisfies `functionalG q μ₀ ψ φ T α u = 0`,
the control `α` coincides almost everywhere on `(0, T)` with `r ↦ (localSlope φ (u r)).toReal`. -/
theorem ae_eq_localSlope_of_functionalG_eq_zero {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ)
    (hadm : (α, u) ∈ admissibleTrajectories p p' T u₀)
    (hG : functionalG q μ₀ ψ φ T α u = 0) :
    α =ᵐ[timeMeasure T] fun r ↦ (localSlope φ (u r)).toReal := by
  have hE : functionalEMeas q μ₀ φ T α u = 0 := by
    by_contra hnz
    rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hnz] at hG
    exact EReal.top_ne_zero hG
  have hF_zero : functionalF ψ φ T α u = 0 := by
    rwa [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE] at hG
  obtain ⟨hα_lp, hu_acp, hu_init⟩ := hadm
  have hmeas_E := aemeasurable_reducedE_comp μ₀ hφ (zero_lt_one.trans hq)
    hα_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hae_slope :=
    ae_localSlope_le_of_functionalEMeas_eq_zero hφ (zero_lt_one.trans hq) hμ₀ hA20 hmeas_E hE
  have hF_sl_le : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u ≤ 0 :=
    (functionalF_localSlope_le_of_functionalEMeas_eq_zero
      hφ hψ hq hμ₀ hA20 hT ⟨hα_lp, hu_acp, hu_init⟩ hE).2.trans hF_zero.le
  have hF_sl_ge : 0 ≤ functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u :=
    functionalF_localSlope_nonneg hφ hψ hq hμ₀ hA20 hT hu₀ ⟨hα_lp, hu_acp, hu_init⟩ hE
  have hF_sl_eq : functionalF ψ φ T (fun r ↦ (localSlope φ (u r)).toReal) u =
      functionalF ψ φ T α u :=
    (le_antisymm hF_sl_le hF_sl_ge).trans hF_zero.symm
  have hI_star_α : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) ≠ ∞ :=
    lintegral_ofReal_psiStar_ne_top_of_memLp hψ hα_lp
  have hI_psi : ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ :=
    lintegral_extPsi_metricDerivative_ne_top_of_memACp hψ hT hu_acp
  have hcurve : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u := by
    have h2 : ∃ α : ℝ → ℝ, (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
        functionalG q μ₀ ψ φ T α u = 0 ∧
        IsMinOn (Function.uncurry (functionalG q μ₀ ψ φ T))
          (admissibleTrajectories p p' T u₀) (α, u) :=
      ⟨α, ⟨hα_lp, hu_acp, hu_init⟩, hG, fun pair hpair ↦ by
        dsimp only [Function.uncurry_apply_pair]; rw [hG]
        exact functionalG_nonneg_of_mem_admissibleTrajectories hφ hψ hq hμ₀ hA20 hT hu₀ hpair⟩
    exact ((brezisEkelandNayroles_equiv hφ hψ hq hμ₀ hA20 hT hu₀ u).out 2 1).mp h2
  have hφ0_top : φ (u 0) ≠ ⊤ :=
    (mem_effectiveDomain_iff φ (u 0)).1 (hcurve.mem_effectiveDomain ⟨le_rfl, hT.le⟩)
  have hφT_top : φ (u T) ≠ ⊤ :=
    (mem_effectiveDomain_iff φ (u T)).1 (hcurve.mem_effectiveDomain ⟨hT.le, le_rfl⟩)
  let B : ℝ := (φ (u T)).toReal - (φ (u 0)).toReal +
    (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)).toReal
  have hbase_eq : φ (u T) - φ (u 0) +
      ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) =
        (B : EReal) := by
    have hφ0 : φ (u 0) = ((φ (u 0)).toReal : EReal) := (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm
    have hφT : φ (u T) = ((φ (u T)).toReal : EReal) := (EReal.coe_toReal hφT_top (hφ.ne_bot _)).symm
    rw [hφT, hφ0, ← EReal.coe_sub, ← EReal.coe_ennreal_toReal hI_psi, ← EReal.coe_add]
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
    have htoReal :
        (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (localSlope φ (u r)).toReal)).toReal =
        (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r))).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' hI_star_sl hI_star_α).1 htoReal
  have hmeas_α : AEMeasurable (fun r ↦ ENNReal.ofReal (psiStar ψ (α r))) (timeMeasure T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_psiStar hψ).measurable.comp_aemeasurable hα_lp.aestronglyMeasurable.aemeasurable)
  have hae_enn_eq :=
    ae_eq_of_ae_le_of_lintegral_le hpt_le hI_star_sl hmeas_α hlint_eq.ge
  filter_upwards [hae_enn_eq, hae_slope] with r hr_eq ⟨hα_nn, _⟩
  have hpsi_eq : psiStar ψ (localSlope φ (u r)).toReal = psiStar ψ (α r) :=
    (ENNReal.ofReal_eq_ofReal_iff (psiStar_nonneg hψ _) (psiStar_nonneg hψ _)).1 hr_eq
  exact ((strictMonoOn_psiStar_Ici hψ).injOn ENNReal.toReal_nonneg hα_nn hpsi_eq).symm

end NullMinimization

/-! ### Remark 4.2: Quadratic Example on `[0, ∞)` Where `𝓖_δ` Takes Negative Values -/

section QuadraticExample

/-- The quadratic driving energy `u ↦ λ u² / 2` on `[0, ∞)` is a driving energy whenever `λ > 0`. -/
theorem isDrivingEnergy_quadraticIci {lam : ℝ} (hlam : 0 < lam) :
    IsDrivingEnergy (fun u : Ici (0 : ℝ) ↦ (((lam * (u : ℝ) ^ 2 / 2 : ℝ)) : EReal)) := by
  refine (isDrivingEnergy_iff _).2 ⟨fun c ↦ ?_, fun u ↦ ?_, ?_⟩
  · let R : ℝ := Real.sqrt (2 * max c 0 / lam)
    have hsub : {u : Ici (0 : ℝ) | (((lam * (u : ℝ) ^ 2 / 2 : ℝ)) : EReal) ≤ (c : EReal)} ⊆
        Subtype.val ⁻¹' Icc 0 R := by
      intro u hu
      change (((lam * (u : ℝ) ^ 2 / 2 : ℝ)) : EReal) ≤ (c : EReal) at hu
      rw [EReal.coe_le_coe_iff] at hu
      refine ⟨u.2, ?_⟩
      have hsq : (u : ℝ) ^ 2 ≤ 2 * max c 0 / lam := by
        rw [le_div_iff₀ hlam]
        have : lam * (u : ℝ) ^ 2 ≤ 2 * c := by linarith
        linarith [le_max_left c 0]
      calc (u : ℝ) = Real.sqrt ((u : ℝ) ^ 2) := (Real.sqrt_sq u.2).symm
        _ ≤ Real.sqrt (2 * max c 0 / lam) := Real.sqrt_le_sqrt hsq
    have hclosed : IsClosed
        {u : Ici (0 : ℝ) | (((lam * (u : ℝ) ^ 2 / 2 : ℝ)) : EReal) ≤ (c : EReal)} := by
      have hcont : Continuous fun u : Ici (0 : ℝ) ↦ lam * (u : ℝ) ^ 2 / 2 :=
        (continuous_const.mul (continuous_subtype_val.pow 2)).div_const 2
      have heq : {u : Ici (0 : ℝ) | (((lam * (u : ℝ) ^ 2 / 2 : ℝ)) : EReal) ≤ (c : EReal)} =
          (fun u : Ici (0 : ℝ) ↦ lam * (u : ℝ) ^ 2 / 2) ⁻¹' Iic c := by
        ext u; simp only [mem_ofPred_eq, mem_preimage, mem_Iic, EReal.coe_le_coe_iff]
      rw [heq]; exact (isClosed_Iic (a := c)).preimage hcont
    have hcomp_R : IsCompact (Subtype.val ⁻¹' Icc (0 : ℝ) R : Set (Ici (0 : ℝ))) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_val]
      exact isCompact_Icc.inter_left (isClosed_Ici (a := (0 : ℝ)))
    exact hcomp_R.of_isClosed_subset hclosed hsub
  · exact EReal.coe_nonneg.2 (by positivity)
  · refine ⟨⟨0, le_rfl⟩, ?_⟩
    simp only [mul_zero, zero_pow two_ne_zero, zero_div, EReal.coe_zero]

/-- Local descending slope of `u ↦ λ u² / 2` on `[0, ∞)` is `ENNReal.ofReal (λ u)`. -/
theorem localSlope_quadraticIci {lam : ℝ} (hlam : 0 < lam) (u : Ici (0 : ℝ)) :
    localSlope (fun w : Ici (0 : ℝ) ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)) u =
      ENNReal.ofReal (lam * (u : ℝ)) := by
  rw [localSlope_of_ne_top (φ := fun w : Ici (0 : ℝ) ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal))
      (EReal.coe_ne_top _), TauCeti.descendingSlope_coe]
  refine le_antisymm ?_ ?_
  · refine limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ (Eventually.of_forall fun v ↦ ?_)
    by_cases hvu : v = u
    · simp [hvu]
    · have hdist : edist u v = ENNReal.ofReal |(u : ℝ) - (v : ℝ)| := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      have hd_pos : 0 < |(u : ℝ) - (v : ℝ)| :=
        abs_pos.2 (sub_ne_zero.2 fun h ↦ hvu (Subtype.ext h.symm))
      rw [hdist, ← ENNReal.ofReal_div_of_pos hd_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (u : ℝ) (v : ℝ) with huv | hvu_le
      · have hnum_np : lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2 ≤ 0 := by
          have : (u : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 :=
            sq_le_sq.2 (by rw [abs_of_nonneg u.2, abs_of_nonneg v.2]; exact huv)
          nlinarith
        exact (div_nonpos_of_nonpos_of_nonneg hnum_np hd_pos.le).trans (mul_nonneg hlam.le u.2)
      · have habs : |(u : ℝ) - (v : ℝ)| = (u : ℝ) - (v : ℝ) := abs_of_nonneg (by linarith)
        have hdiff_pos : 0 < (u : ℝ) - (v : ℝ) := by linarith
        have hquot : (lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2) / ((u : ℝ) - (v : ℝ)) =
            lam * ((u : ℝ) + (v : ℝ)) / 2 := by
          field_simp [hdiff_pos.ne']; ring
        rw [habs, hquot]; nlinarith [v.2]
  · rcases eq_or_lt_of_le u.2 with hu0 | hu_pos
    · simp [← hu0]
    · have h_eps : ∀ ε : ℝ, 0 < ε →
          ENNReal.ofReal (lam * (u : ℝ) - ε) ≤
            limsup (fun v : Ici (0 : ℝ) ↦
              ENNReal.ofReal (lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2) / edist u v)
              (𝓝[≠] u) := by
        intro ε hε
        rw [le_limsup_iff]
        intro y hy
        rw [frequently_iff]
        intro U_nhds hU
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
        obtain ⟨W, hW_nhds, hW_sub⟩ := hU
        rw [Metric.mem_nhds_iff] at hW_nhds
        obtain ⟨r, hr_pos, hr_ball⟩ := hW_nhds
        let δ : ℝ := min ((u : ℝ) / 2) (min (r / 2) (ε / lam))
        have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (div_pos hε hlam))
        have h_sub_nn : 0 ≤ (u : ℝ) - δ :=
          sub_nonneg.2 ((min_le_left _ _).trans (half_le_self u.2))
        let v : Ici (0 : ℝ) := ⟨(u : ℝ) - δ, h_sub_nn⟩
        have hvu : v ≠ u := fun h ↦ hδ_pos.ne' (by
          have : (v : ℝ) = (u : ℝ) := congrArg Subtype.val h; dsimp [v] at this; linarith)
        have hv_ball : v ∈ Metric.ball u r := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; dsimp [v]
          have hsub_eq : (u : ℝ) - δ - (u : ℝ) = -δ := by ring
          rw [hsub_eq, abs_neg, abs_of_pos hδ_pos]
          have : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        refine ⟨v, hW_sub ⟨hr_ball hv_ball, hvu⟩, hy.trans_le ?_⟩
        have hdist : edist u v = ENNReal.ofReal δ := by
          rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
          dsimp [v]; rw [sub_sub_cancel, abs_of_pos hδ_pos]
        rw [hdist, ← ENNReal.ofReal_div_of_pos hδ_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        have hquot : (lam * (u : ℝ) ^ 2 / 2 - lam * ((u : ℝ) - δ) ^ 2 / 2) / δ =
            lam * (u : ℝ) - lam * δ / 2 := by
          field_simp [hδ_pos.ne']; ring
        dsimp [v]; rw [hquot]
        have hδ_eps : lam * δ ≤ ε := by
          have : δ ≤ ε / lam := (min_le_right _ _).trans (min_le_right _ _)
          have : δ * lam ≤ ε := (le_div_iff₀ hlam).1 this
          linarith
        linarith
      by_contra! hlt
      have hlt_top : limsup (fun v : Ici (0 : ℝ) ↦
          ENNReal.ofReal (lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2) / edist u v)
          (𝓝[≠] u) ≠ ∞ := (hlt.trans ENNReal.ofReal_lt_top).ne
      let L : ℝ := (limsup (fun v : Ici (0 : ℝ) ↦
        ENNReal.ofReal (lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2) / edist u v)
        (𝓝[≠] u)).toReal
      have hL_pos : 0 < L := ENNReal.toReal_pos (fun hz ↦ by
        have h1 := h_eps (lam * (u : ℝ) / 2) (by positivity)
        rw [hz] at h1
        have hpos_half : 0 < lam * (u : ℝ) - lam * (u : ℝ) / 2 := by linarith [mul_pos hlam hu_pos]
        exact (ENNReal.ofReal_pos.2 hpos_half).not_ge h1) hlt_top
      have hL_lt : L < lam * (u : ℝ) := by
        have hlt' : ENNReal.ofReal L < ENNReal.ofReal (lam * (u : ℝ)) := by
          dsimp [L]; rwa [ENNReal.ofReal_toReal hlt_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hlam hu_pos)).1 hlt'
      let ε : ℝ := (lam * (u : ℝ) - L) / 2
      have h1 := h_eps ε (by dsimp [ε]; linarith)
      rw [← ENNReal.ofReal_toReal hlt_top,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
      dsimp [ε] at h1; linarith

private lemma quadraticIci_quot_le {lam : ℝ} (hlam : 0 < lam) (u v : Ici (0 : ℝ)) (hvu : v ≠ u) :
    (lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2) / |(u : ℝ) - (v : ℝ)| ≤
      lam * (u : ℝ) := by
  have hd_pos : 0 < |(u : ℝ) - (v : ℝ)| :=
    abs_pos.2 (sub_ne_zero.2 fun h ↦ hvu (Subtype.ext h.symm))
  rcases le_total (u : ℝ) (v : ℝ) with huv | hvu_le
  · have hnum_np : lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2 ≤ 0 := by
      have : (u : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg u.2, abs_of_nonneg v.2]; exact huv)
      nlinarith
    exact (div_nonpos_of_nonpos_of_nonneg hnum_np hd_pos.le).trans (mul_nonneg hlam.le u.2)
  · have habs : |(u : ℝ) - (v : ℝ)| = (u : ℝ) - (v : ℝ) := abs_of_nonneg (by linarith)
    have hdiff_pos : 0 < (u : ℝ) - (v : ℝ) := by linarith
    have hquot : (lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2) / ((u : ℝ) - (v : ℝ)) =
        lam * ((u : ℝ) + (v : ℝ)) / 2 := by
      field_simp [hdiff_pos.ne']; ring
    rw [habs, hquot]; nlinarith [v.2]

/-- On `[0, ∞)` with `φ(u) = λ u² / 2`, the local slope coincides globally with `muSlope 2 0 φ`. -/
theorem localSlope_quadraticIci_eq_muSlope {lam : ℝ} (hlam : 0 < lam) :
    localSlope (fun w : Ici (0 : ℝ) ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)) =
      muSlope 2 0 (fun w : Ici (0 : ℝ) ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)) := by
  set φ : Ici (0 : ℝ) → EReal := fun w ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal) with hφ_def
  ext u
  rw [localSlope_quadraticIci hlam u, muSlope_zero_eq_globalSlope 2 (fun _ ↦ EReal.coe_ne_bot _) u,
    globalSlope_of_ne_top (φ := φ) (EReal.coe_ne_top _)]
  refine le_antisymm ?_ (iSup₂_le fun v hvu ↦ ?_)
  · rcases eq_or_lt_of_le u.2 with hu0 | hu_pos
    · simp [← hu0]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let δ : ℝ := min ((u : ℝ) / 2) ((ε : ℝ) / lam)
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε hlam)
      let w : Ici (0 : ℝ) :=
        ⟨(u : ℝ) - δ, sub_nonneg.2 ((min_le_left _ _).trans (half_le_self u.2))⟩
      have hwu : w ≠ u := fun h ↦ hδ_pos.ne' (by
        have : (w : ℝ) = (u : ℝ) := congrArg Subtype.val h; dsimp [w] at this; linarith)
      have hdist_w : edist u w = ENNReal.ofReal δ := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
        dsimp [w]; rw [sub_sub_cancel, abs_of_pos hδ_pos]
      have hnum_w : (φ u - φ w).toENNReal =
          ENNReal.ofReal (lam * (u : ℝ) ^ 2 / 2 - lam * ((u : ℝ) - δ) ^ 2 / 2) := by
        simp only [hφ_def, w, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      have hw_le : ENNReal.ofReal (lam * (u : ℝ) - lam * δ / 2) ≤
          ⨆ (z : Ici (0 : ℝ)) (_ : z ≠ u), (φ u - φ z).toENNReal / edist u z := by
        refine le_iSup₂_of_le w hwu ?_
        rw [hnum_w, hdist_w, ← ENNReal.ofReal_div_of_pos hδ_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        have hquot : (lam * (u : ℝ) ^ 2 / 2 - lam * ((u : ℝ) - δ) ^ 2 / 2) / δ =
            lam * (u : ℝ) - lam * δ / 2 := by
          field_simp [hδ_pos.ne']; ring
        linarith
      have hlam_δ : lam * δ / 2 ≤ (ε : ℝ) := by
        have h2 : δ * lam ≤ (ε : ℝ) := (le_div_iff₀ hlam).1 (min_le_right _ _)
        linarith [NNReal.coe_nonneg ε]
      calc ENNReal.ofReal (lam * (u : ℝ))
          ≤ ENNReal.ofReal ((lam * (u : ℝ) - lam * δ / 2) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (lam * (u : ℝ) - lam * δ / 2) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add_le
        _ ≤ (⨆ (z : Ici (0 : ℝ)) (_ : z ≠ u), (φ u - φ z).toENNReal / edist u z) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hw_le le_rfl
  · have hdist : edist u v = ENNReal.ofReal |(u : ℝ) - (v : ℝ)| := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    have hd_pos : 0 < |(u : ℝ) - (v : ℝ)| :=
      abs_pos.2 (sub_ne_zero.2 fun h ↦ hvu (Subtype.ext h.symm))
    have hnum : (φ u - φ v).toENNReal =
        ENNReal.ofReal (lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2) := by
      simp only [hφ_def, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    rw [hnum, hdist, ← ENNReal.ofReal_div_of_pos hd_pos]
    exact ENNReal.ofReal_le_ofReal (quadraticIci_quot_le hlam u v hvu)

/-- Explicit formula `E(α, u) = ((λ u - α)⁺)² / (2 λ)` for `φ(u) = λ u² / 2` on `[0, ∞)` and
`α ≥ 0` (Remark 4.2). -/
theorem reducedE_quadraticIci {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα : 0 ≤ α)
    (u : Ici (0 : ℝ)) :
    reducedE 2 0 (fun w : Ici (0 : ℝ) ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)) α u =
      ENNReal.ofReal ((max (lam * (u : ℝ) - α) 0) ^ 2 / (2 * lam)) := by
  set φ : Ici (0 : ℝ) → EReal := fun w ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal) with hφ_def
  have hφ : IsDrivingEnergy φ := isDrivingEnergy_quadraticIci hlam
  have hval_nn : 0 ≤ (max (lam * (u : ℝ) - α) 0) ^ 2 / (2 * lam) := by positivity
  rw [← EReal.coe_ennreal_eq_coe_ennreal_iff,
    coe_reducedE_eq_iSup 0 hφ zero_lt_two hα u, EReal.coe_ennreal_ofReal,
    max_eq_left hval_nn]
  refine le_antisymm (iSup₂_le fun v _ ↦ ?_) ?_
  · rw [barE_of_ne_top (φ := φ) 2 0 α (EReal.coe_ne_top _) (EReal.coe_ne_top _),
      EReal.coe_le_coe_iff]
    simp only [hφ_def, EReal.toReal_coe, zero_mul, sub_zero, Subtype.dist_eq, Real.dist_eq]
    rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
    · have hsq : (u : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg u.2, abs_of_nonneg v.2]; exact huv)
      have h1 : -α * |(u : ℝ) - (v : ℝ)| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hα) (abs_nonneg _)
      have h2 : lam * (u : ℝ) ^ 2 / 2 - lam * (v : ℝ) ^ 2 / 2 ≤ 0 := by nlinarith
      linarith
    · have habs : |(u : ℝ) - (v : ℝ)| = (u : ℝ) - (v : ℝ) := abs_of_nonneg (by linarith)
      rw [habs]
      let m : ℝ := max (lam * (u : ℝ) - α) 0
      have hm1 : lam * (u : ℝ) - α ≤ m := le_max_left _ _
      have hsq_nonneg : 0 ≤ (m - lam * ((u : ℝ) - (v : ℝ))) ^ 2 := sq_nonneg _
      have hid : 2 * lam * (-α * ((u : ℝ) - (v : ℝ)) + lam * (u : ℝ) ^ 2 / 2 -
          lam * (v : ℝ) ^ 2 / 2) =
          2 * lam * (lam * (u : ℝ) - α) * ((u : ℝ) - (v : ℝ)) -
            (lam * ((u : ℝ) - (v : ℝ))) ^ 2 := by ring
      have hub : 2 * lam * (-α * ((u : ℝ) - (v : ℝ)) + lam * (u : ℝ) ^ 2 / 2 -
          lam * (v : ℝ) ^ 2 / 2) ≤ m ^ 2 := by
        have hdiff : 0 ≤ (u : ℝ) - (v : ℝ) := by linarith
        have hsq_exp : (m - lam * ((u : ℝ) - (v : ℝ))) ^ 2 =
            m ^ 2 - 2 * lam * m * ((u : ℝ) - (v : ℝ)) + (lam * ((u : ℝ) - (v : ℝ))) ^ 2 := by ring
        have hcross : 0 ≤ 2 * lam * (m - (lam * (u : ℝ) - α)) * ((u : ℝ) - (v : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hm1)) hdiff
        linarith
      rw [le_div_iff₀ (by positivity : 0 < 2 * lam)]; linarith
  · rcases le_or_gt (lam * (u : ℝ) - α) 0 with hnp | hpos
    · have hmax0 : max (lam * (u : ℝ) - α) 0 = 0 := max_eq_right hnp
      rw [hmax0, zero_pow two_ne_zero, zero_div, EReal.coe_zero]
      refine le_iSup₂_of_le u ((mem_effectiveDomain_iff φ u).2 (EReal.coe_ne_top _)) ?_
      rw [barE_self (φ := φ) 0 α (EReal.coe_ne_top _) zero_lt_two]
    · have hmax_pos : max (lam * (u : ℝ) - α) 0 = lam * (u : ℝ) - α := max_eq_left hpos.le
      rw [hmax_pos]
      let v : Ici (0 : ℝ) := ⟨α / lam, div_nonneg hα hlam.le⟩
      refine le_iSup₂_of_le v ((mem_effectiveDomain_iff φ v).2 (EReal.coe_ne_top _)) ?_
      rw [barE_of_ne_top (φ := φ) 2 0 α (EReal.coe_ne_top _) (EReal.coe_ne_top _),
        EReal.coe_le_coe_iff]
      simp only [hφ_def, v, EReal.toReal_coe, zero_mul, sub_zero, Subtype.dist_eq, Real.dist_eq]
      have hdiff_nn : 0 ≤ (u : ℝ) - α / lam := by rw [sub_nonneg, div_le_iff₀ hlam]; linarith
      rw [abs_of_nonneg hdiff_nn]
      have hid : -α * ((u : ℝ) - α / lam) + lam * (u : ℝ) ^ 2 / 2 -
          lam * (α / lam) ^ 2 / 2 = (lam * (u : ℝ) - α) ^ 2 / (2 * lam) := by
        field_simp [hlam.ne']; ring
      rw [hid]

private lemma metricDerivative_exp_quadraticIci (lam t : ℝ) :
    TauCeti.metricDerivative (fun s : ℝ ↦
      (⟨Real.exp (-lam * s), (Real.exp_pos _).le⟩ : Ici (0 : ℝ))) t =
      ENNReal.ofReal (|lam| * Real.exp (-lam * t)) := by
  refine TauCeti.metricDerivative_eq_of_tendsto ?_
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam * 1)) t :=
      ((hasDerivAt_id t).const_mul (-lam)).exp
    convert h1 using 1; ring
  have hlim : Tendsto (fun s : ℝ ↦ ‖slope (fun r ↦ Real.exp (-lam * r)) t s‖ₑ)
      (𝓝[≠] t) (𝓝 ‖-lam * Real.exp (-lam * t)‖ₑ) :=
    (continuous_eNorm.tendsto _).comp hd.tendsto_slope
  have heq_t : ‖-lam * Real.exp (-lam * t)‖ₑ = ENNReal.ofReal (|lam| * Real.exp (-lam * t)) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [heq_t] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  have hst : s ≠ t := hs; dsimp only
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq, edist_dist, Real.dist_eq, slope_def_field,
    Real.eNorm_eq_ofReal_abs, abs_div, ENNReal.ofReal_div_of_pos (abs_pos.2 (sub_ne_zero.2 hst)),
    abs_sub_comm s t]

private lemma lintegral_ofReal_half_sq_exp {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (∫⁻ r in Ioo 0 t, ENNReal.ofReal ((lam ^ 2 / 2) * Real.exp (-2 * lam * r))) =
      ENNReal.ofReal ((lam / 4) * (1 - Real.exp (-2 * lam * t))) := by
  let g : ℝ → ℝ := fun r ↦ (lam ^ 2 / 2) * Real.exp (-2 * lam * r)
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_g : ∫ r in (0 : ℝ)..t, g r = (lam / 4) * (1 - Real.exp (-2 * lam * t)) := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -(lam / 4) * Real.exp (-2 * lam * x)) (g r) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * lam * x))
          (Real.exp (-2 * lam * r) * (-2 * lam * 1)) r :=
        ((hasDerivAt_id r).const_mul (-2 * lam)).exp
      convert h1.const_mul (-(lam / 4)) using 1; dsimp [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]; ring
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (hg_cont.intervalIntegrable 0 t))
      (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity),
    ← intervalIntegral.integral_of_le ht, hint_g]

/-- On `[0, ∞)` with `φ(u) = λ u² / 2` (`λ > 0`) and `ψ(t) = t² / 2`, the exponential curve
`ū(t) = exp(-λ t)` from `u₀ = 1` is a `ψ`-curve of maximal slope on `[0, T]` (Remark 4.2,
establishing joint non-vacuity of the standing assumptions and Theorem 4.1). -/
theorem isCurveOfMaximalSlopePsi_exp_quadraticIci {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    IsCurveOfMaximalSlopePsi 2 T (powerDissipation 2)
      (fun w : Ici (0 : ℝ) ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal))
      ⟨1, zero_le_one⟩
      (fun t : ℝ ↦ ⟨Real.exp (-lam * t), (Real.exp_pos _).le⟩) := by
  let φ : Ici (0 : ℝ) → EReal := fun w ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)
  let u_bar : ℝ → Ici (0 : ℝ) := fun t ↦ ⟨Real.exp (-lam * t), (Real.exp_pos _).le⟩
  let η : ℝ → ℝ := fun r ↦ lam * Real.exp (-lam * r)
  have hη_cont : Continuous η :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hu_acp : MemACp 2 T u_bar := by
    have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure' T
    have hη_lp : MemLp η (ENNReal.ofReal 2) (timeMeasure T) := by
      refine MemLp.of_bound hη_cont.aestronglyMeasurable lam ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      dsimp [η]; rw [abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.2 (by nlinarith [hr.1]))
    refine (memACp_iff 2 T u_bar).2 ⟨η, hη_lp, fun s t hs hst ht ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp [u_bar]
    have hanti : Real.exp (-lam * t) ≤ Real.exp (-lam * s) := Real.exp_le_exp.2 (by nlinarith)
    rw [abs_of_nonneg (sub_nonneg.2 hanti)]
    have hftc : ∫ r in s..t, η r = Real.exp (-lam * s) - Real.exp (-lam * t) := by
      have hd : ∀ r ∈ uIcc s t,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x)) (η r) r := fun r _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x))
            (Real.exp (-lam * r) * (-lam * 1)) r :=
          ((hasDerivAt_id r).const_mul (-lam)).exp
        convert h1.neg using 1; dsimp [η]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hη_cont.intervalIntegrable s t)]; ring
    linarith
  have hcomp_eq : ∀ t : ℝ, (φ (u_bar t)).toReal = (lam / 2) * Real.exp (-2 * lam * t) := fun t ↦ by
    have h1 : Real.exp (-lam * t) * Real.exp (-lam * t) = Real.exp (-2 * lam * t) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : (φ (u_bar t)).toReal = lam * (Real.exp (-lam * t)) ^ 2 / 2 := by
      change ((((lam * (Real.exp (-lam * t)) ^ 2 / 2 : ℝ)) : EReal)).toReal = _
      exact EReal.toReal_coe _
    calc (φ (u_bar t)).toReal = lam * (Real.exp (-lam * t)) ^ 2 / 2 := h2
      _ = (lam / 2) * (Real.exp (-lam * t) * Real.exp (-lam * t)) := by ring
      _ = (lam / 2) * Real.exp (-2 * lam * t) := by rw [h1]
  have hcomp_deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ (lam / 2) * Real.exp (-2 * lam * x))
        (-lam ^ 2 * Real.exp (-2 * lam * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * lam * x))
        (Real.exp (-2 * lam * t) * (-2 * lam * 1)) t :=
      ((hasDerivAt_id t).const_mul (-2 * lam)).exp
    convert h1.const_mul (lam / 2) using 1; ring
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ (φ (u_bar t)).toReal) 0 T := by
    have hlip : LipschitzOnWith ⟨lam ^ 2, sq_nonneg lam⟩
        (fun t ↦ (φ (u_bar t)).toReal) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le, funext hcomp_eq]
      refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t _ ↦ (hcomp_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
      change ‖-lam ^ 2 * Real.exp (-2 * lam * t)‖ ≤ lam ^ 2
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hlam),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (sq_nonneg lam) (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
    exact hlip.absolutelyContinuousOnInterval
  have hcomp_memLp : MemLp (deriv fun t ↦ (φ (u_bar t)).toReal) 1 (timeMeasure T) := by
    have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure' T
    have hderiv_eq : (deriv fun t : ℝ ↦ (φ (u_bar t)).toReal) =
        fun t ↦ -lam ^ 2 * Real.exp (-2 * lam * t) := funext fun t ↦ by
      rw [funext hcomp_eq]; exact (hcomp_deriv t).deriv
    have hcont_d : Continuous fun t : ℝ ↦ -lam ^ 2 * Real.exp (-2 * lam * t) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    rw [hderiv_eq]
    refine MemLp.of_bound hcont_d.aestronglyMeasurable (lam ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hlam),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (sq_nonneg lam) (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
  refine isCurveOfMaximalSlopePsi_iff.2
    ⟨hu_acp, by ext; simp, fun _ _ ↦ (mem_effectiveDomain_iff _ _).2 (EReal.coe_ne_top _),
     hcomp_ac, hcomp_memLp, fun t ht ↦ ?_⟩
  have hmd : ∀ r : ℝ, TauCeti.metricDerivative u_bar r = ENNReal.ofReal (η r) := fun r ↦ by
    dsimp [u_bar, η]; rw [metricDerivative_exp_quadraticIci lam r, abs_of_pos hlam]
  have hsl : ∀ r : ℝ, localSlope φ (u_bar r) = ENNReal.ofReal (η r) := fun r ↦ by
    rw [localSlope_quadraticIci hlam (u_bar r)]
  have hexp_sq : ∀ r : ℝ,
      (η r) ^ (2 : ℝ) / 2 = (lam ^ 2 / 2) * Real.exp (-2 * lam * r) := fun r ↦ by
    dsimp [η]
    have h1 : Real.exp (-lam * r) * Real.exp (-lam * r) = Real.exp (-2 * lam * r) := by
      rw [← Real.exp_add]; ring_nf
    calc (lam * Real.exp (-lam * r)) ^ (2 : ℝ) / 2
        = (lam * Real.exp (-lam * r)) ^ 2 / 2 := by rw [Real.rpow_two]
      _ = (lam ^ 2 / 2) * (Real.exp (-lam * r) * Real.exp (-lam * r)) := by ring
      _ = (lam ^ 2 / 2) * Real.exp (-2 * lam * r) := by rw [h1]
  have hpsi_val : ∀ r : ℝ,
      extPsi (powerDissipation 2) (TauCeti.metricDerivative u_bar r) =
        ENNReal.ofReal ((lam ^ 2 / 2) * Real.exp (-2 * lam * r)) := fun r ↦ by
    rw [hmd r, extPsi_ofReal (by dsimp [η]; positivity), powerDissipation_def,
      abs_of_nonneg (by dsimp [η]; positivity), hexp_sq r]
  have hstar_val : ∀ r : ℝ,
      extPsiStar (powerDissipation 2) (localSlope φ (u_bar r)) =
        ENNReal.ofReal ((lam ^ 2 / 2) * Real.exp (-2 * lam * r)) := fun r ↦ by
    rw [hsl r, extPsiStar_ofReal (by dsimp [η]; positivity),
      psiStar_powerDissipation Real.HolderConjugate.two_two,
      abs_of_nonneg (by dsimp [η]; positivity), hexp_sq r]
  have hnn_int : 0 ≤ (lam / 4) * (1 - Real.exp (-2 * lam * t)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [ht.1])))
  have hint_psi :
      (∫⁻ r in Ioo 0 t, extPsi (powerDissipation 2) (TauCeti.metricDerivative u_bar r)) =
      ENNReal.ofReal ((lam / 4) * (1 - Real.exp (-2 * lam * t))) := by
    rw [lintegral_congr hpsi_val]; exact lintegral_ofReal_half_sq_exp hlam ht.1
  have hint_star : (∫⁻ r in Ioo 0 t, extPsiStar (powerDissipation 2) (localSlope φ (u_bar r))) =
      ENNReal.ofReal ((lam / 4) * (1 - Real.exp (-2 * lam * t))) := by
    rw [lintegral_congr hstar_val]; exact lintegral_ofReal_half_sq_exp hlam ht.1
  rw [hint_psi, hint_star, EReal.coe_ennreal_ofReal, max_eq_left hnn_int]
  change (((lam * (Real.exp (-lam * t)) ^ 2 / 2 : ℝ)) : EReal) +
      (((lam / 4) * (1 - Real.exp (-2 * lam * t)) : ℝ) : EReal) +
      (((lam / 4) * (1 - Real.exp (-2 * lam * t)) : ℝ) : EReal) =
    (((lam * (Real.exp (-lam * 0)) ^ 2 / 2 : ℝ)) : EReal)
  have h1 : Real.exp (-lam * t) * Real.exp (-lam * t) = Real.exp (-2 * lam * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, sq, h1, mul_zero, Real.exp_zero]
  ring

/-- Along the maximal-slope curve `ū(t) = exp(-λ t)` with optimal slope control
`α(t) = λ ū(t)`, the penalized functional `𝓖_δ` vanishes for every `δ > 0` (Remark 4.2). -/
theorem functionalGDelta_exp_quadraticIci_eq_zero {lam T δ : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    let φ : Ici (0 : ℝ) → EReal := fun w ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)
    let u_bar : ℝ → Ici (0 : ℝ) := fun t ↦ ⟨Real.exp (-lam * t), (Real.exp_pos _).le⟩
    functionalGDelta 2 0 (powerDissipation 2) φ T δ (fun t ↦ lam * (u_bar t : ℝ)) u_bar = 0 := by
  intro φ u_bar
  have hφ : IsDrivingEnergy φ := isDrivingEnergy_quadraticIci hlam
  have hcurve := isCurveOfMaximalSlopePsi_exp_quadraticIci hlam hT
  have hsl : ∀ t : ℝ, localSlope φ (u_bar t) = ENNReal.ofReal (lam * (u_bar t : ℝ)) :=
    fun t ↦ localSlope_quadraticIci hlam (u_bar t)
  have hE_zero : functionalEMeas 2 0 φ T (fun t ↦ lam * (u_bar t : ℝ)) u_bar = 0 := by
    rw [functionalEMeas_def]
    have hpt : ∀ r : ℝ, reducedE 2 0 φ (lam * (u_bar r : ℝ)) (u_bar r) = 0 := fun r ↦ by
      rw [reducedE_quadraticIci hlam (mul_nonneg hlam.le (u_bar r).2) (u_bar r)]
      simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, ENNReal.ofReal_zero]
    simp only [hpt, lintegral_zero]
  have hF_zero : functionalF (powerDissipation 2) φ T (fun t ↦ lam * (u_bar t : ℝ)) u_bar = 0 := by
    have hede := hcurve.ede_eq ⟨hT.le, le_rfl⟩
    have hstar : ∀ r : ℝ, ENNReal.ofReal (psiStar (powerDissipation 2) (lam * (u_bar r : ℝ))) =
        extPsiStar (powerDissipation 2) (localSlope φ (u_bar r)) := fun r ↦ by
      rw [hsl r, extPsiStar_ofReal (mul_nonneg hlam.le (u_bar r).2)]
    have hφ0_top : φ (u_bar 0) ≠ ⊤ :=
      (mem_effectiveDomain_iff φ (u_bar 0)).1 (hcurve.mem_effectiveDomain ⟨le_rfl, hT.le⟩)
    have hφ0_coe : φ (u_bar 0) = ((φ (u_bar 0)).toReal : EReal) :=
      (EReal.coe_toReal hφ0_top (hφ.ne_bot _)).symm
    calc functionalF (powerDissipation 2) φ T (fun t ↦ lam * (u_bar t : ℝ)) u_bar
        = φ (u_bar T) - φ (u_bar 0) +
            ((∫⁻ r in Ioo 0 T,
              extPsi (powerDissipation 2) (TauCeti.metricDerivative u_bar r) : ℝ≥0∞) : EReal) +
            ((∫⁻ r in Ioo 0 T,
              extPsiStar (powerDissipation 2) (localSlope φ (u_bar r)) : ℝ≥0∞) : EReal) := by
          rw [functionalF_def, lintegral_congr hstar]
      _ = (φ (u_bar T) +
            ((∫⁻ r in Ioo 0 T,
              extPsi (powerDissipation 2) (TauCeti.metricDerivative u_bar r) : ℝ≥0∞) : EReal) +
            ((∫⁻ r in Ioo 0 T,
              extPsiStar (powerDissipation 2) (localSlope φ (u_bar r)) : ℝ≥0∞) : EReal)) -
            φ (u_bar 0) := by
          rw [hφ0_coe, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
      _ = φ (u_bar 0) - φ (u_bar 0) := by rw [hede]
      _ = 0 := by rw [hφ0_coe, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  rw [functionalGDelta_def, hF_zero, hE_zero, mul_zero, EReal.coe_ennreal_zero, add_zero]

/-- For every `δ > 0`, choosing `α_{ū}(t) = λ ū(t) / (1 + λ δ)` along `ū(t) = exp(-λ t)` gives
an admissible trajectory `(α_{ū}, ū) ∈ K(u⁰)` with `𝓖_δ(α_{ū}, ū) < 0` (Remark 4.2). -/
theorem functionalGDelta_exp_quadraticIci_lt_zero {lam T δ : ℝ}
    (hlam : 0 < lam) (hT : 0 < T) (hδ : 0 < δ) :
    let φ : Ici (0 : ℝ) → EReal := fun w ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)
    let u_bar : ℝ → Ici (0 : ℝ) := fun t ↦ ⟨Real.exp (-lam * t), (Real.exp_pos _).le⟩
    let α_u : ℝ → ℝ := fun t ↦ lam * (u_bar t : ℝ) / (1 + lam * δ)
    (α_u, u_bar) ∈ admissibleTrajectories 2 2 T ⟨1, zero_le_one⟩ ∧
      functionalGDelta 2 0 (powerDissipation 2) φ T δ α_u u_bar < 0 := by
  intro φ u_bar α_u
  have hcurve := isCurveOfMaximalSlopePsi_exp_quadraticIci hlam hT
  have hdenom_pos : 0 < 1 + lam * δ := by positivity
  have hα_cont : Continuous α_u := by
    dsimp [α_u, u_bar]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const _
  have hα_lp : MemLp α_u (ENNReal.ofReal 2) (timeMeasure T) := by
    have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure' T
    refine MemLp.of_bound hα_cont.aestronglyMeasurable (lam / (1 + lam * δ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    dsimp [α_u, u_bar]; rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.2 (by nlinarith [hr.1])))
      hdenom_pos.le
  refine ⟨⟨hα_lp, hcurve.memACp, hcurve.init_eq⟩, ?_⟩
  have hα_nn : ∀ r : ℝ, 0 ≤ α_u r := fun r ↦ by dsimp [α_u, u_bar]; positivity
  let α_opt : ℝ → ℝ := fun r ↦ lam * (u_bar r : ℝ)
  have hG0 := functionalGDelta_exp_quadraticIci_eq_zero (δ := δ) hlam hT
  let c_ratio : ℝ := 1 / (1 + lam * δ)
  have hc_pos : 0 < c_ratio := one_div_pos.2 hdenom_pos
  have hc_lt_one : c_ratio < 1 := (div_lt_one hdenom_pos).2 (by linarith [mul_pos hlam hδ])
  have hpt_id : ∀ r : ℝ,
      ENNReal.ofReal (psiStar (powerDissipation 2) (α_u r)) +
        ENNReal.ofReal (1 / δ) * reducedE 2 0 φ (α_u r) (u_bar r) =
      ENNReal.ofReal c_ratio * ENNReal.ofReal (psiStar (powerDissipation 2) (α_opt r)) := by
    intro r
    rw [reducedE_quadraticIci hlam (hα_nn r) (u_bar r),
      psiStar_powerDissipation Real.HolderConjugate.two_two,
      psiStar_powerDissipation Real.HolderConjugate.two_two,
      abs_of_nonneg (hα_nn r), abs_of_nonneg (mul_nonneg hlam.le (u_bar r).2),
      ← ENNReal.ofReal_mul (one_div_nonneg.2 hδ.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    have hdiff_nn : 0 ≤ lam * (u_bar r : ℝ) - α_u r := by
      dsimp [α_u]; rw [sub_nonneg, div_le_iff₀ hdenom_pos]
      nlinarith [mul_nonneg hlam.le (u_bar r).2, mul_pos hlam hδ]
    rw [max_eq_left hdiff_nn, Real.rpow_two, Real.rpow_two]
    dsimp [α_u, α_opt, c_ratio]
    set d : ℝ := 1 + lam * δ
    have hd : d ≠ 0 := hdenom_pos.ne'
    have hd_sub : lam * (u_bar r : ℝ) - lam * (u_bar r : ℝ) / d =
        lam * (u_bar r : ℝ) * (lam * δ) / d := by
      field_simp [hd]; dsimp [d]; ring
    rw [hd_sub]; field_simp [hlam.ne', hδ.ne', hd]; ring
  have hpsi_star_cont : Continuous (psiStar (powerDissipation 2)) :=
    continuous_psiStar (isDissipationPotential_powerDissipation Real.HolderConjugate.two_two)
  have hlint_id :
      (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar (powerDissipation 2) (α_u r))) +
        ENNReal.ofReal (1 / δ) * functionalEMeas 2 0 φ T α_u u_bar =
      ENNReal.ofReal c_ratio *
        ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar (powerDissipation 2) (α_opt r)) := by
    have hm1 : Measurable fun r : ℝ ↦ ENNReal.ofReal (psiStar (powerDissipation 2) (α_u r)) :=
      ENNReal.measurable_ofReal.comp (hpsi_star_cont.measurable.comp hα_cont.measurable)
    have hm2 : Measurable fun r : ℝ ↦ reducedE 2 0 φ (α_u r) (u_bar r) :=
      (measurable_reducedE 0 (isDrivingEnergy_quadraticIci hlam) zero_lt_two).comp
        (hα_cont.measurable.prodMk (Continuous.subtype_mk
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _).measurable)
    have hm3 : Measurable fun r : ℝ ↦ ENNReal.ofReal (psiStar (powerDissipation 2) (α_opt r)) :=
      ENNReal.measurable_ofReal.comp (hpsi_star_cont.measurable.comp
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).measurable)
    rw [functionalEMeas_def, ← lintegral_const_mul'' _ hm2.aemeasurable,
      ← lintegral_add_left' hm1.aemeasurable, ← lintegral_const_mul'' _ hm3.aemeasurable]
    exact lintegral_congr hpt_id
  let I_opt : ℝ≥0∞ := ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar (powerDissipation 2) (α_opt r))
  have hI_opt_val : I_opt = ENNReal.ofReal ((lam / 4) * (1 - Real.exp (-2 * lam * T))) := by
    dsimp [I_opt]
    have hpt : ∀ r : ℝ, ENNReal.ofReal (psiStar (powerDissipation 2) (α_opt r)) =
        ENNReal.ofReal ((lam ^ 2 / 2) * Real.exp (-2 * lam * r)) := fun r ↦ by
      rw [psiStar_powerDissipation Real.HolderConjugate.two_two,
        abs_of_nonneg (mul_nonneg hlam.le (u_bar r).2), Real.rpow_two]
      dsimp [α_opt, u_bar]
      have h1 : Real.exp (-lam * r) * Real.exp (-lam * r) = Real.exp (-2 * lam * r) := by
        rw [← Real.exp_add]; ring_nf
      have hexp_sq : (lam * Real.exp (-lam * r)) ^ 2 / 2 =
          (lam ^ 2 / 2) * Real.exp (-2 * lam * r) := by
        calc (lam * Real.exp (-lam * r)) ^ 2 / 2
            = (lam ^ 2 / 2) * (Real.exp (-lam * r) * Real.exp (-lam * r)) := by ring
          _ = (lam ^ 2 / 2) * Real.exp (-2 * lam * r) := by rw [h1]
      exact congrArg ENNReal.ofReal hexp_sq
    rw [lintegral_congr hpt]; exact lintegral_ofReal_half_sq_exp hlam hT.le
  have hI_opt_pos : 0 < I_opt := by
    rw [hI_opt_val, ENNReal.ofReal_pos]
    exact mul_pos (by positivity)
      (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hlam hT])))
  have hI_opt_ne_top : I_opt ≠ ∞ := by rw [hI_opt_val]; exact ENNReal.ofReal_ne_top
  have hc_lt_enn : ENNReal.ofReal c_ratio < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hc_lt_one
  have hstrict_I : ENNReal.ofReal c_ratio * I_opt < I_opt := by
    calc ENNReal.ofReal c_ratio * I_opt
        < 1 * I_opt := ENNReal.mul_lt_mul_left hI_opt_pos.ne' hI_opt_ne_top hc_lt_enn
      _ = I_opt := one_mul _
  have hG_u_lt : functionalGDelta 2 0 (powerDissipation 2) φ T δ α_u u_bar <
      functionalGDelta 2 0 (powerDissipation 2) φ T δ α_opt u_bar := by
    have hE_opt : functionalEMeas 2 0 φ T α_opt u_bar = 0 := by
      rw [functionalEMeas_def]
      have hpt : ∀ r : ℝ, reducedE 2 0 φ (α_opt r) (u_bar r) = 0 := fun r ↦ by
        rw [reducedE_quadraticIci hlam (mul_nonneg hlam.le (u_bar r).2) (u_bar r)]
        simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_div, ENNReal.ofReal_zero]
      simp only [hpt, lintegral_zero]
    rw [functionalGDelta_def, functionalGDelta_def, functionalF_def, functionalF_def,
      hE_opt, mul_zero, EReal.coe_ennreal_zero, add_zero, add_assoc, ← EReal.coe_ennreal_add]
    change _ + ((_ + _ : ℝ≥0∞) : EReal) < _ + (I_opt : EReal)
    rw [hlint_id]
    have hdiff_coe : φ (u_bar T) - φ (u_bar 0) =
        (((φ (u_bar T)).toReal - (φ (u_bar 0)).toReal : ℝ) : EReal) := by
      change ((lam * (u_bar T : ℝ) ^ 2 / 2 : ℝ) : EReal) -
          ((lam * (u_bar 0 : ℝ) ^ 2 / 2 : ℝ) : EReal) = _
      rw [← EReal.coe_sub]; congr 2
    have hI_psi_ne_top := lintegral_extPsi_metricDerivative_ne_top_of_memACp
      (isDissipationPotential_powerDissipation Real.HolderConjugate.two_two) hT hcurve.memACp
    have hI_prod_ne_top : ENNReal.ofReal c_ratio * I_opt ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_opt_ne_top
    rw [hdiff_coe, ← EReal.coe_ennreal_toReal hI_psi_ne_top, ← EReal.coe_add,
      ← EReal.coe_ennreal_toReal hI_prod_ne_top, ← EReal.coe_ennreal_toReal hI_opt_ne_top,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    have htoReal_lt : (ENNReal.ofReal c_ratio * I_opt).toReal < I_opt.toReal :=
      (ENNReal.toReal_lt_toReal hI_prod_ne_top hI_opt_ne_top).2 hstrict_I
    linarith
  rwa [hG0] at hG_u_lt

end QuadraticExample
end Papers.arxiv_2606_14432
end
end
