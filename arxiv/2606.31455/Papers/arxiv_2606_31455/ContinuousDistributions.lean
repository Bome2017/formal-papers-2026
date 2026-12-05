module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Continuous Bivariate Distributions (`arXiv:2606.31455`)

Formalizes Appendix A.1 (`\label{app:bivariate-distributions}`) of Leonidas Kordalis and Samis
Trevezas, *"Discrete time-multidimensional renewal theory and applications"* (`arXiv:2606.31455`,
`main.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:

- `moranDowntonDensity`, `moranDowntonMeasure`, `moranDowntonNNRealMeasure`: Moran--Downton
  bivariate exponential joint density (`\label{def:downton-exp}`, `\eqref{eq:downton-pdf}`),
  Bessel series expansion, Tonelli normalization and exponential marginals, probability measures on
  $\mathbb{R}^2$ and $\mathbb{R}_+^2$, coordinate means $\lambda_i^{-1}$, and zero origin atom.
- `fgmExpCDF`, `fgmExpDensity`, `expQuantile`, `fgmExpMeasure`, `fgmExpNNRealMeasure`:
  Farlie--Gumbel--Morgenstern (FGM) bivariate exponential joint cdf and density
  (`\label{def:fgm-exp}`, `\eqref{eq:fgm-cdf}`), double-integral recovery, copula pushforward via
  `Copula.fgm` and exponential quantiles, exponential marginals, probability measures on
  $\mathbb{R}^2$ and $\mathbb{R}_+^2$, coordinate means $\lambda_i^{-1}$, and zero origin atom.

## Source correspondence

- `\label{def:downton-exp}`, `\eqref{eq:downton-pdf}`: `moranDowntonDensity`,
  `moranDowntonDensity_eq_zero_of_not_mem`, `moranDowntonDensity_nonneg`,
  `moranDowntonDensity_zero_rho`, `hasSum_moranDowntonDensity`, `measurable_moranDowntonDensity`,
  `lintegral_moranDowntonDensity_right`, `lintegral_moranDowntonDensity_left`,
  `lintegral_moranDowntonDensity_eq_one`, `moranDowntonMeasure`, `fst_moranDowntonMeasure`,
  `snd_moranDowntonMeasure`, `moranDowntonNNRealMeasure`,
  `integral_coord_zero_moranDowntonNNRealMeasure`, `integral_coord_one_moranDowntonNNRealMeasure`.
- `\label{def:fgm-exp}`, `\eqref{eq:fgm-cdf}`: `fgmExpCDF`, `fgmExpDensity`,
  `fgmExpCDF_nonneg`, `fgmExpCDF_le_one`, `fgmExpDensity_nonneg`, `fgmExpCDF_zero_rho`,
  `fgmExpDensity_zero_rho`, `measurable_fgmExpDensity`, `fgmExp_double_integral_eq_cdf`,
  `fgmExpCDF_eq_copula_fgm`, `fgmExpCDF_eq_copula_fgm_expMeasure`, `expQuantile`,
  `jointCdf_map_expQuantile_copula_fgm`, `lintegral_fgmExpDensity_right`,
  `lintegral_fgmExpDensity_left`, `lintegral_fgmExpDensity_eq_one`, `fgmExpMeasure`,
  `fst_fgmExpMeasure`, `snd_fgmExpMeasure`, `jointCdf_fgmExpMeasure`, `fgmExpNNRealMeasure`,
  `integral_coord_zero_fgmExpNNRealMeasure`, `integral_coord_one_fgmExpNNRealMeasure`.
-/

public section

namespace Papers.arxiv_2606_31455

open Filter MeasureTheory Topology
open scoped ENNReal NNReal BigOperators

section SharedHelpers

private lemma fst_withDensity_ofReal {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hright : ∀ x₁ : ℝ, ∫⁻ x₂, ENNReal.ofReal (f (x₁, x₂)) = g x₁) :
    (volume.withDensity fun p ↦ ENNReal.ofReal (f p)).fst = volume.withDensity g := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, Measure.volume_eq_prod]
  have hpre : (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) = s ×ˢ (Set.univ : Set ℝ) := by ext p; simp
  rw [hpre, setLIntegral_prod _ hf.ennreal_ofReal.aemeasurable.restrict]
  refine setLIntegral_congr_fun hs fun x₁ _ ↦ ?_
  rw [Measure.restrict_univ]
  exact hright x₁

private lemma snd_withDensity_ofReal {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hleft : ∀ x₂ : ℝ, ∫⁻ x₁, ENNReal.ofReal (f (x₁, x₂)) = g x₂) :
    (volume.withDensity fun p ↦ ENNReal.ofReal (f p)).snd = volume.withDensity g := by
  ext s hs
  rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs, Measure.volume_eq_prod]
  have hpre : (Prod.snd ⁻¹' s : Set (ℝ × ℝ)) = (Set.univ : Set ℝ) ×ˢ s := by ext p; simp
  rw [hpre, setLIntegral_prod_symm _ hf.ennreal_ofReal.aemeasurable.restrict]
  refine setLIntegral_congr_fun hs fun x₂ _ ↦ ?_
  rw [Measure.restrict_univ]
  exact hleft x₂

private lemma ae_nonneg_withDensity_ofReal {f : ℝ × ℝ → ℝ}
    (hzero : ∀ p : ℝ × ℝ, ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) → f p = 0) :
    ∀ᵐ p ∂(volume.withDensity fun p ↦ ENNReal.ofReal (f p)), 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have hset : MeasurableSet {p : ℝ × ℝ | ¬ (0 ≤ p.1 ∧ 0 ≤ p.2)} :=
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)).compl
  rw [ae_iff, withDensity_apply _ hset]
  have hcongr : Set.EqOn (fun p ↦ ENNReal.ofReal (f p)) (fun _ ↦ (0 : ℝ≥0∞))
      {p : ℝ × ℝ | ¬ (0 ≤ p.1 ∧ 0 ≤ p.2)} := fun p hp ↦ by
    simp [hzero p hp]
  rw [setLIntegral_congr_fun hset hcongr, lintegral_zero]

private lemma measurable_toNNReal_pair :
    Measurable (fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal]) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact continuous_real_toNNReal.measurable.comp measurable_fst
  · exact continuous_real_toNNReal.measurable.comp measurable_snd

private lemma probReal_nnrealMap_zero {f : ℝ × ℝ → ℝ}
    (hzero : ∀ p : ℝ × ℝ, ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) → f p = 0) :
    ((volume.withDensity fun p ↦ ENNReal.ofReal (f p)).map
      (fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal])).real {0} = 0 := by
  have hmap : ((volume.withDensity fun p ↦ ENNReal.ofReal (f p)).map
      (fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal])) {0} = 0 := by
    rw [Measure.map_apply measurable_toNNReal_pair (measurableSet_singleton 0)]
    have hsub : (fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal]) ⁻¹' ({0} : Set (Fin 2 → ℝ≥0)) ⊆
        {p : ℝ × ℝ | p.1 < 0} ∪ ({(0 : ℝ)} ×ˢ Set.univ) := by
      intro p hp
      have hp0 : p.1.toNNReal = 0 := by
        have := congrFun hp 0
        simpa using this
      have hle : p.1 ≤ 0 := Real.toNNReal_eq_zero.mp hp0
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < 0} :=
        measurableSet_lt measurable_fst measurable_const
      rw [withDensity_apply _ hlt]
      have hcongr : Set.EqOn (fun p ↦ ENNReal.ofReal (f p)) (fun _ ↦ (0 : ℝ≥0∞))
          {p : ℝ × ℝ | p.1 < 0} := fun p hp ↦ by
        have hnot : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) := fun h ↦ not_lt_of_ge h.1 hp
        simp [hzero p hnot]
      rw [setLIntegral_congr_fun hlt hcongr, lintegral_zero]
    · have hvol : (volume : Measure (ℝ × ℝ)) ({(0 : ℝ)} ×ˢ Set.univ) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      exact withDensity_absolutelyContinuous _ _ hvol
  rw [measureReal_def, hmap, ENNReal.toReal_zero]

private lemma integrable_coord_nnrealMap {μ : Measure (ℝ × ℝ)} {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hfst : μ.fst = ProbabilityTheory.expMeasure lam₁)
    (hsnd : μ.snd = ProbabilityTheory.expMeasure lam₂)
    (hae : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ 0 ≤ p.2) (i : Fin 2) :
    Integrable (fun x : Fin 2 → ℝ≥0 ↦ (x i : ℝ))
      (μ.map fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal]) := by
  fin_cases i
  · change Integrable (fun x : Fin 2 → ℝ≥0 ↦ (x 0 : ℝ)) _
    have hmeas_coord : Measurable (fun x : Fin 2 → ℝ≥0 ↦ (x 0 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply 0)
    rw [integrable_map_measure hmeas_coord.aestronglyMeasurable
      measurable_toNNReal_pair.aemeasurable]
    have hcongr : (fun p : ℝ × ℝ ↦ ((![p.1.toNNReal, p.2.toNNReal] 0 : ℝ≥0) : ℝ)) =ᵐ[μ]
        (fun p : ℝ × ℝ ↦ p.1) := by
      filter_upwards [hae] with p hp
      simp [Real.coe_toNNReal p.1 hp.1]
    change Integrable (fun p : ℝ × ℝ ↦ ((![p.1.toNNReal, p.2.toNNReal] 0 : ℝ≥0) : ℝ)) μ
    rw [integrable_congr hcongr]
    change Integrable (id ∘ Prod.fst) μ
    rw [← integrable_map_measure measurable_id.aestronglyMeasurable measurable_fst.aemeasurable]
    change Integrable (fun x : ℝ ↦ x) μ.fst
    rw [hfst]
    simpa using TauCeti.Probability.integrable_pow_expMeasure h₁ 1
  · change Integrable (fun x : Fin 2 → ℝ≥0 ↦ (x 1 : ℝ)) _
    have hmeas_coord : Measurable (fun x : Fin 2 → ℝ≥0 ↦ (x 1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply 1)
    rw [integrable_map_measure hmeas_coord.aestronglyMeasurable
      measurable_toNNReal_pair.aemeasurable]
    have hcongr : (fun p : ℝ × ℝ ↦ ((![p.1.toNNReal, p.2.toNNReal] 1 : ℝ≥0) : ℝ)) =ᵐ[μ]
        (fun p : ℝ × ℝ ↦ p.2) := by
      filter_upwards [hae] with p hp
      simp [Real.coe_toNNReal p.2 hp.2]
    change Integrable (fun p : ℝ × ℝ ↦ ((![p.1.toNNReal, p.2.toNNReal] 1 : ℝ≥0) : ℝ)) μ
    rw [integrable_congr hcongr]
    change Integrable (id ∘ Prod.snd) μ
    rw [← integrable_map_measure measurable_id.aestronglyMeasurable measurable_snd.aemeasurable]
    change Integrable (fun x : ℝ ↦ x) μ.snd
    rw [hsnd]
    simpa using TauCeti.Probability.integrable_pow_expMeasure h₂ 1

private lemma integral_coord_zero_nnrealMap {μ : Measure (ℝ × ℝ)} {lam₁ : ℝ} (h₁ : 0 < lam₁)
    (hfst : μ.fst = ProbabilityTheory.expMeasure lam₁)
    (hae : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∫ x : Fin 2 → ℝ≥0, (x 0 : ℝ) ∂(μ.map fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal]) =
      lam₁⁻¹ := by
  have hmeas_coord : Measurable (fun x : Fin 2 → ℝ≥0 ↦ (x 0 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_pi_apply 0)
  rw [integral_map measurable_toNNReal_pair.aemeasurable hmeas_coord.aestronglyMeasurable]
  have hcongr : (fun p : ℝ × ℝ ↦ ((![p.1.toNNReal, p.2.toNNReal] 0 : ℝ≥0) : ℝ)) =ᵐ[μ]
      (fun p : ℝ × ℝ ↦ p.1) := by
    filter_upwards [hae] with p hp
    simp [Real.coe_toNNReal p.1 hp.1]
  rw [integral_congr_ae hcongr]
  change ∫ p : ℝ × ℝ, id (Prod.fst p) ∂μ = lam₁⁻¹
  rw [← integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable]
  change ∫ x : ℝ, x ∂μ.fst = lam₁⁻¹
  rw [hfst, TauCeti.Probability.integral_id_expMeasure h₁]

private lemma integral_coord_one_nnrealMap {μ : Measure (ℝ × ℝ)} {lam₂ : ℝ} (h₂ : 0 < lam₂)
    (hsnd : μ.snd = ProbabilityTheory.expMeasure lam₂)
    (hae : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∫ x : Fin 2 → ℝ≥0, (x 1 : ℝ) ∂(μ.map fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal]) =
      lam₂⁻¹ := by
  have hmeas_coord : Measurable (fun x : Fin 2 → ℝ≥0 ↦ (x 1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_pi_apply 1)
  rw [integral_map measurable_toNNReal_pair.aemeasurable hmeas_coord.aestronglyMeasurable]
  have hcongr : (fun p : ℝ × ℝ ↦ ((![p.1.toNNReal, p.2.toNNReal] 1 : ℝ≥0) : ℝ)) =ᵐ[μ]
      (fun p : ℝ × ℝ ↦ p.2) := by
    filter_upwards [hae] with p hp
    simp [Real.coe_toNNReal p.2 hp.2]
  rw [integral_congr_ae hcongr]
  change ∫ p : ℝ × ℝ, id (Prod.snd p) ∂μ = lam₂⁻¹
  rw [← integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable]
  change ∫ x : ℝ, x ∂μ.snd = lam₂⁻¹
  rw [hsnd, TauCeti.Probability.integral_id_expMeasure h₂]

end SharedHelpers

section MoranDownton

/-- Moran--Downton bivariate exponential joint density (`\label{def:downton-exp}`,
`\eqref{eq:downton-pdf}`) for rates $\lambda_1, \lambda_2 > 0$ and dependence parameter
$0 \le \rho < 1$, extended by `0` outside $\mathbb{R}_+^2$ or outside $0 \le \rho < 1$. -/
noncomputable def moranDowntonDensity (lam₁ lam₂ rho x₁ x₂ : ℝ) : ℝ :=
  if 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ rho ∧ rho < 1 then
    (lam₁ * lam₂ / (1 - rho)) *
      Real.exp (-(lam₁ * x₁ + lam₂ * x₂) / (1 - rho)) *
      Real.besselI 0 (2 * Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho))
  else 0

/-- Definitional unfolding of `moranDowntonDensity`. -/
theorem moranDowntonDensity_def (lam₁ lam₂ rho x₁ x₂ : ℝ) :
    moranDowntonDensity lam₁ lam₂ rho x₁ x₂ =
      if 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ rho ∧ rho < 1 then
        (lam₁ * lam₂ / (1 - rho)) *
          Real.exp (-(lam₁ * x₁ + lam₂ * x₂) / (1 - rho)) *
          Real.besselI 0 (2 * Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho))
      else 0 := (rfl)

/-- Outside `[0, ∞)² × [0, 1)`, `moranDowntonDensity` vanishes. -/
theorem moranDowntonDensity_eq_zero_of_not_mem {lam₁ lam₂ rho x₁ x₂ : ℝ}
    (h : ¬ (0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ rho ∧ rho < 1)) :
    moranDowntonDensity lam₁ lam₂ rho x₁ x₂ = 0 := by
  rw [moranDowntonDensity_def, ite_eq_right_iff.mpr fun hx ↦ absurd hx h]

/-- Coordinate-rate symmetry of `moranDowntonDensity`. -/
theorem moranDowntonDensity_comm (lam₁ lam₂ rho x₁ x₂ : ℝ) :
    moranDowntonDensity lam₁ lam₂ rho x₁ x₂ = moranDowntonDensity lam₂ lam₁ rho x₂ x₁ := by
  rw [moranDowntonDensity_def, moranDowntonDensity_def]
  by_cases h : 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ rho ∧ rho < 1
  · have h' : 0 ≤ x₂ ∧ 0 ≤ x₁ ∧ 0 ≤ rho ∧ rho < 1 := ⟨h.2.1, h.1, h.2.2⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, ite_eq_left_iff.mpr fun hn ↦ absurd h' hn]
    have hmul : lam₁ * lam₂ = lam₂ * lam₁ := mul_comm _ _
    have hsum : lam₁ * x₁ + lam₂ * x₂ = lam₂ * x₂ + lam₁ * x₁ := add_comm _ _
    have harg : rho * lam₁ * lam₂ * x₁ * x₂ = rho * lam₂ * lam₁ * x₂ * x₁ := by ring
    rw [hmul, hsum, harg]
  · have h' : ¬ (0 ≤ x₂ ∧ 0 ≤ x₁ ∧ 0 ≤ rho ∧ rho < 1) :=
      fun hx ↦ h ⟨hx.2.1, hx.1, hx.2.2⟩
    rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h, ite_eq_right_iff.mpr fun hn ↦ absurd hn h']

/-- Nonnegativity of `moranDowntonDensity` for positive rates and `0 ≤ rho < 1`. -/
theorem moranDowntonDensity_nonneg {lam₁ lam₂ rho : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (x₁ x₂ : ℝ) :
    0 ≤ moranDowntonDensity lam₁ lam₂ rho x₁ x₂ := by
  by_cases hx : 0 ≤ x₁ ∧ 0 ≤ x₂
  · rw [moranDowntonDensity_def, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hx.1, hx.2, hrho0, hrho1⟩ hn]
    have hden : 0 < 1 - rho := sub_pos.mpr hrho1
    have hpref : 0 ≤ lam₁ * lam₂ / (1 - rho) := by positivity
    have hexp : 0 ≤ Real.exp (-(lam₁ * x₁ + lam₂ * x₂) / (1 - rho)) := (Real.exp_pos _).le
    have hbes : 0 ≤ Real.besselI 0 (2 * Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho)) :=
      (Real.besselI_zero_left_pos _).le
    exact mul_nonneg (mul_nonneg hpref hexp) hbes
  · rw [moranDowntonDensity_eq_zero_of_not_mem fun h ↦ hx ⟨h.1, h.2.1⟩]

/-- At $\rho = 0$, the Moran--Downton density factors into independent exponential marginals. -/
@[simp]
theorem moranDowntonDensity_zero_rho (lam₁ lam₂ x₁ x₂ : ℝ) :
    moranDowntonDensity lam₁ lam₂ 0 x₁ x₂ =
      if 0 ≤ x₁ ∧ 0 ≤ x₂ then (lam₁ * Real.exp (-lam₁ * x₁)) * (lam₂ * Real.exp (-lam₂ * x₂))
      else 0 := by
  rw [moranDowntonDensity_def]
  by_cases hx : 0 ≤ x₁ ∧ 0 ≤ x₂
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hx.1, hx.2, le_rfl, zero_lt_one⟩ hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
    simp only [sub_zero, div_one, zero_mul, Real.sqrt_zero, mul_zero, Real.besselI_zero,
      ite_true, mul_one]
    have hexp : Real.exp (-(lam₁ * x₁ + lam₂ * x₂)) =
        Real.exp (-lam₁ * x₁) * Real.exp (-lam₂ * x₂) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd ⟨hn.1, hn.2.1⟩ hx,
      ite_eq_right_iff.mpr fun hn ↦ absurd hn hx]

/-- Power-series expansion of the Moran--Downton density (`\label{def:downton-exp}`). -/
theorem hasSum_moranDowntonDensity {lam₁ lam₂ rho x₁ x₂ : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    HasSum (fun m : ℕ ↦
      (lam₁ * lam₂ / (1 - rho)) *
        Real.exp (-(lam₁ * x₁ + lam₂ * x₂) / (1 - rho)) *
        (((Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho)) ^ (2 * m)) /
          ((m.factorial : ℝ) ^ 2)))
      (moranDowntonDensity lam₁ lam₂ rho x₁ x₂) := by
  rw [moranDowntonDensity_def, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hx₁, hx₂, hrho0, hrho1⟩ hn]
  have hbes := Real.hasSum_besselI_natCast 0
    (2 * Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho))
  have hcongr : (fun j : ℕ ↦
      (2 * Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho) / 2) ^ (2 * j + 0) /
        ((j.factorial : ℝ) * ((j + 0).factorial : ℝ))) =
      (fun m : ℕ ↦
        ((Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho)) ^ (2 * m)) /
          ((m.factorial : ℝ) ^ 2)) := by
    ext m
    simp only [add_zero, ← sq]
    congr 2
    ring
  rw [hcongr] at hbes
  simpa using hbes.mul_left _

/-- Joint measurability of `moranDowntonDensity`. -/
@[fun_prop]
theorem measurable_moranDowntonDensity (lam₁ lam₂ rho : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ moranDowntonDensity lam₁ lam₂ rho p.1 p.2) := by
  by_cases hrho : 0 ≤ rho ∧ rho < 1
  · have hcond : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
    have hfun : (fun p : ℝ × ℝ ↦ moranDowntonDensity lam₁ lam₂ rho p.1 p.2) =
        fun p : ℝ × ℝ ↦ if 0 ≤ p.1 ∧ 0 ≤ p.2 then
          (lam₁ * lam₂ / (1 - rho)) *
            Real.exp (-(lam₁ * p.1 + lam₂ * p.2) / (1 - rho)) *
            Real.besselI 0 (2 * Real.sqrt (rho * lam₁ * lam₂ * p.1 * p.2) / (1 - rho))
        else 0 := by
      ext p
      rw [moranDowntonDensity_def]
      by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hp.1, hp.2, hrho.1, hrho.2⟩ hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hp hn]
      · rw [ite_eq_right_iff.mpr fun hn ↦ absurd ⟨hn.1, hn.2.1⟩ hp,
          ite_eq_right_iff.mpr fun hn ↦ absurd hn hp]
    rw [hfun]
    refine Measurable.ite hcond ?_ measurable_const
    have hbes : Measurable (fun p : ℝ × ℝ ↦
        Real.besselI 0 (2 * Real.sqrt (rho * lam₁ * lam₂ * p.1 * p.2) / (1 - rho))) :=
      Real.measurable_besselI.comp (Measurable.prodMk measurable_const (by fun_prop))
    have hpref : Measurable (fun p : ℝ × ℝ ↦
        (lam₁ * lam₂ / (1 - rho)) * Real.exp (-(lam₁ * p.1 + lam₂ * p.2) / (1 - rho))) := by
      fun_prop
    exact hpref.mul hbes
  · have hfun : (fun p : ℝ × ℝ ↦ moranDowntonDensity lam₁ lam₂ rho p.1 p.2) = fun _ ↦ 0 := by
      ext p
      exact moranDowntonDensity_eq_zero_of_not_mem fun h ↦ hrho ⟨h.2.2.1, h.2.2.2⟩
    rw [hfun]
    exact measurable_const

private noncomputable def erlangPDFReal (m : ℕ) (a x : ℝ) : ℝ :=
  if 0 ≤ x then a ^ (m + 1) / (m.factorial : ℝ) * x ^ m * Real.exp (-a * x) else 0

private lemma erlangPDFReal_nonneg (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ erlangPDFReal m a x := by
  dsimp [erlangPDFReal]
  split_ifs <;> positivity

private lemma measurable_erlangPDFReal (m : ℕ) (a : ℝ) : Measurable (erlangPDFReal m a) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma erlangPDFReal_eq_gammaPDFReal (m : ℕ) (a x : ℝ) :
    erlangPDFReal m a x = ProbabilityTheory.gammaPDFReal ((m : ℝ) + 1) a x := by
  dsimp [erlangPDFReal, ProbabilityTheory.gammaPDFReal]
  split_ifs with hx
  · rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
    have ha : a ^ ((m : ℝ) + 1) = a ^ (m + 1) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    rw [ha]
    ring_nf
  · rfl

private lemma lintegral_erlangPDFReal_eq_one (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (erlangPDFReal m a x) = 1 := by
  simp_rw [erlangPDFReal_eq_gammaPDFReal]
  exact ProbabilityTheory.lintegral_gammaPDF_eq_one (by positivity) ha

private lemma moranDowntonDensity_term_eq_erlang {lam₁ lam₂ rho x₁ x₂ : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (m : ℕ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    (lam₁ * lam₂ / (1 - rho)) *
        Real.exp (-(lam₁ * x₁ + lam₂ * x₂) / (1 - rho)) *
        (((Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂) / (1 - rho)) ^ (2 * m)) /
          ((m.factorial : ℝ) ^ 2)) =
      (1 - rho) * rho ^ m * erlangPDFReal m (lam₁ / (1 - rho)) x₁ *
        erlangPDFReal m (lam₂ / (1 - rho)) x₂ := by
  have hden : 0 < 1 - rho := sub_pos.mpr hrho1
  have hden_ne : 1 - rho ≠ 0 := hden.ne'
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  have hrad : 0 ≤ rho * lam₁ * lam₂ * x₁ * x₂ := by positivity
  have hsqrt : (Real.sqrt (rho * lam₁ * lam₂ * x₁ * x₂)) ^ (2 * m) =
      (rho * lam₁ * lam₂ * x₁ * x₂) ^ m := by
    rw [pow_mul, Real.sq_sqrt hrad]
  have hexp : Real.exp (-(lam₁ * x₁ + lam₂ * x₂) / (1 - rho)) =
      Real.exp (-(lam₁ / (1 - rho)) * x₁) * Real.exp (-(lam₂ / (1 - rho)) * x₂) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hden_ne]
    ring
  dsimp [erlangPDFReal]
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx₁ hn, ite_eq_left_iff.mpr fun hn ↦ absurd hx₂ hn]
  have hpow2 : (1 - rho) ^ (2 * m) = (1 - rho) ^ m * (1 - rho) ^ m := by rw [two_mul, pow_add]
  have hpow1 : (1 - rho) ^ (m + 1) = (1 - rho) ^ m * (1 - rho) := pow_succ _ m
  simp_rw [div_pow]
  rw [hsqrt, hexp, hpow2, hpow1]
  field_simp [hden_ne, hfac_ne]
  ring

/-- Integrating out `x₂` from `moranDowntonDensity` yields the marginal exponential density of rate
`lam₁` (`\label{def:downton-exp}`). -/
theorem lintegral_moranDowntonDensity_right {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (x₁ : ℝ) :
    ∫⁻ x₂, ENNReal.ofReal (moranDowntonDensity lam₁ lam₂ rho x₁ x₂) =
      ProbabilityTheory.exponentialPDF lam₁ x₁ := by
  rcases lt_or_ge x₁ 0 with hx₁ | hx₁
  · have hzero : ∀ x₂ : ℝ, moranDowntonDensity lam₁ lam₂ rho x₁ x₂ = 0 := fun x₂ ↦
      moranDowntonDensity_eq_zero_of_not_mem fun h ↦ not_lt_of_ge h.1 hx₁
    simp [hzero, ProbabilityTheory.exponentialPDF_of_neg hx₁]
  · let a := lam₁ / (1 - rho)
    let b := lam₂ / (1 - rho)
    have hden : 0 < 1 - rho := sub_pos.mpr hrho1
    have ha : 0 < a := div_pos h₁ hden
    have hb : 0 < b := div_pos h₂ hden
    have hseries : ∀ x₂ : ℝ,
        ENNReal.ofReal (moranDowntonDensity lam₁ lam₂ rho x₁ x₂) =
          ∑' m : ℕ, ENNReal.ofReal ((1 - rho) * rho ^ m * erlangPDFReal m a x₁) *
            ENNReal.ofReal (erlangPDFReal m b x₂) := by
      intro x₂
      rcases lt_or_ge x₂ 0 with hx₂ | hx₂
      · have hzero : moranDowntonDensity lam₁ lam₂ rho x₁ x₂ = 0 :=
          moranDowntonDensity_eq_zero_of_not_mem fun h ↦ not_lt_of_ge h.2.1 hx₂
        have herr : ∀ m : ℕ, erlangPDFReal m b x₂ = 0 := fun m ↦ by
          dsimp [erlangPDFReal]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx₂)
        simp [hzero, herr]
      · have hsum := hasSum_moranDowntonDensity (lam₁ := lam₁) (lam₂ := lam₂)
          hrho0 hrho1 hx₁ hx₂
        have hsum' : HasSum (fun m : ℕ ↦
            (1 - rho) * rho ^ m * erlangPDFReal m a x₁ * erlangPDFReal m b x₂)
            (moranDowntonDensity lam₁ lam₂ rho x₁ x₂) :=
          hsum.congr_fun fun m ↦
            (moranDowntonDensity_term_eq_erlang hrho0 hrho1 hx₁ hx₂ m h₁ h₂).symm
        rw [← hsum'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
        · refine tsum_congr fun m ↦ ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hden.le (pow_nonneg hrho0 m))
            (erlangPDFReal_nonneg m ha.le x₁))]
        · intro m
          exact mul_nonneg (mul_nonneg (mul_nonneg hden.le (pow_nonneg hrho0 m))
            (erlangPDFReal_nonneg m ha.le x₁)) (erlangPDFReal_nonneg m hb.le x₂)
        · exact hsum'.summable
    simp_rw [hseries]
    have hmeas_term : ∀ m : ℕ, AEMeasurable (fun x₂ : ℝ ↦
        ENNReal.ofReal ((1 - rho) * rho ^ m * erlangPDFReal m a x₁) *
          ENNReal.ofReal (erlangPDFReal m b x₂)) volume := fun m ↦
      ((measurable_erlangPDFReal m b).ennreal_ofReal.const_mul _).aemeasurable
    rw [lintegral_tsum hmeas_term]
    have hterm : ∀ m : ℕ,
        ∫⁻ x₂ : ℝ, ENNReal.ofReal ((1 - rho) * rho ^ m * erlangPDFReal m a x₁) *
          ENNReal.ofReal (erlangPDFReal m b x₂) =
          ENNReal.ofReal ((1 - rho) * rho ^ m * erlangPDFReal m a x₁) := fun m ↦ by
      rw [lintegral_const_mul _ (measurable_erlangPDFReal m b).ennreal_ofReal,
        lintegral_erlangPDFReal_eq_one m hb, mul_one]
    simp_rw [hterm]
    have hmarg : HasSum (fun m : ℕ ↦ (1 - rho) * rho ^ m * erlangPDFReal m a x₁)
        (lam₁ * Real.exp (-(lam₁ * x₁))) := by
      have hexp := Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (rho * a * x₁)
      have hmul := hexp.mul_left (lam₁ * Real.exp (-a * x₁))
      have hval : lam₁ * Real.exp (-a * x₁) * Real.exp (rho * a * x₁) =
          lam₁ * Real.exp (-(lam₁ * x₁)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [a]
        field_simp [hden.ne']
        ring
      rw [hval] at hmul
      refine hmul.congr_fun fun m ↦ ?_
      dsimp [erlangPDFReal]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx₁ hn]
      dsimp [a]
      simp_rw [mul_pow, div_pow, pow_succ]
      field_simp [hden.ne', (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (mul_nonneg hden.le (pow_nonneg hrho0 m))
        (erlangPDFReal_nonneg m ha.le x₁))
      hmarg.summable, hmarg.tsum_eq, ProbabilityTheory.exponentialPDF_of_nonneg hx₁]

/-- Integrating out `x₁` from `moranDowntonDensity` yields the marginal exponential density of rate
`lam₂` (`\label{def:downton-exp}`). -/
theorem lintegral_moranDowntonDensity_left {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (x₂ : ℝ) :
    ∫⁻ x₁, ENNReal.ofReal (moranDowntonDensity lam₁ lam₂ rho x₁ x₂) =
      ProbabilityTheory.exponentialPDF lam₂ x₂ := by
  simp_rw [moranDowntonDensity_comm lam₁ lam₂ rho _ x₂]
  exact lintegral_moranDowntonDensity_right h₂ h₁ hrho0 hrho1 x₂

/-- The Moran--Downton density integrates to `1` over `ℝ × ℝ`. -/
theorem lintegral_moranDowntonDensity_eq_one {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (moranDowntonDensity lam₁ lam₂ rho p.1 p.2) = 1 := by
  rw [Measure.volume_eq_prod,
    lintegral_prod _ (measurable_moranDowntonDensity lam₁ lam₂ rho).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_moranDowntonDensity_right h₁ h₂ hrho0 hrho1]
  exact ProbabilityTheory.lintegral_exponentialPDF_eq_one h₁

/-- The Moran--Downton bivariate exponential probability measure on `ℝ × ℝ`
(`\label{def:downton-exp}`). -/
noncomputable def moranDowntonMeasure (lam₁ lam₂ rho : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (moranDowntonDensity lam₁ lam₂ rho p.1 p.2)

/-- Definitional unfolding of `moranDowntonMeasure`. -/
theorem moranDowntonMeasure_def (lam₁ lam₂ rho : ℝ) :
    moranDowntonMeasure lam₁ lam₂ rho =
      volume.withDensity fun p ↦ ENNReal.ofReal (moranDowntonDensity lam₁ lam₂ rho p.1 p.2) :=
  (rfl)

/-- `moranDowntonMeasure` is a probability measure for `lam₁ > 0`, `lam₂ > 0`, and `0 ≤ rho < 1`. -/
theorem isProbabilityMeasure_moranDowntonMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    IsProbabilityMeasure (moranDowntonMeasure lam₁ lam₂ rho) where
  measure_univ := by
    rw [moranDowntonMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_moranDowntonDensity_eq_one h₁ h₂ hrho0 hrho1

/-- The first marginal of `moranDowntonMeasure` is `expMeasure lam₁`
(`\label{def:downton-exp}`). -/
theorem fst_moranDowntonMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    (moranDowntonMeasure lam₁ lam₂ rho).fst = ProbabilityTheory.expMeasure lam₁ := by
  rw [moranDowntonMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  exact fst_withDensity_ofReal (measurable_moranDowntonDensity lam₁ lam₂ rho)
    (lintegral_moranDowntonDensity_right h₁ h₂ hrho0 hrho1)

/-- The second marginal of `moranDowntonMeasure` is `expMeasure lam₂`
(`\label{def:downton-exp}`). -/
theorem snd_moranDowntonMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    (moranDowntonMeasure lam₁ lam₂ rho).snd = ProbabilityTheory.expMeasure lam₂ := by
  rw [moranDowntonMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  exact snd_withDensity_ofReal (measurable_moranDowntonDensity lam₁ lam₂ rho)
    (lintegral_moranDowntonDensity_left h₁ h₂ hrho0 hrho1)

/-- `moranDowntonMeasure` is almost surely supported on `[0, ∞) × [0, ∞)`. -/
theorem ae_nonneg_moranDowntonMeasure (lam₁ lam₂ rho : ℝ) :
    ∀ᵐ p ∂moranDowntonMeasure lam₁ lam₂ rho, 0 ≤ p.1 ∧ 0 ≤ p.2 :=
  ae_nonneg_withDensity_ofReal
    fun _ hp ↦ moranDowntonDensity_eq_zero_of_not_mem fun h ↦ hp ⟨h.1, h.2.1⟩

/-- The Moran--Downton bivariate exponential measure transported to `Fin 2 → ℝ≥0`. -/
noncomputable def moranDowntonNNRealMeasure (lam₁ lam₂ rho : ℝ) : Measure (Fin 2 → ℝ≥0) :=
  (moranDowntonMeasure lam₁ lam₂ rho).map fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal]

/-- Definitional unfolding of `moranDowntonNNRealMeasure`. -/
theorem moranDowntonNNRealMeasure_def (lam₁ lam₂ rho : ℝ) :
    moranDowntonNNRealMeasure lam₁ lam₂ rho =
      (moranDowntonMeasure lam₁ lam₂ rho).map fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal] :=
  (rfl)

/-- `moranDowntonNNRealMeasure` is a probability measure on `Fin 2 → ℝ≥0`. -/
theorem isProbabilityMeasure_moranDowntonNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    IsProbabilityMeasure (moranDowntonNNRealMeasure lam₁ lam₂ rho) := by
  have := isProbabilityMeasure_moranDowntonMeasure h₁ h₂ hrho0 hrho1
  rw [moranDowntonNNRealMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_toNNReal_pair.aemeasurable).mpr
    inferInstance

/-- Each coordinate of a `moranDowntonNNRealMeasure` vector is integrable. -/
theorem integrable_coord_moranDowntonNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (i : Fin 2) :
    Integrable (fun x : Fin 2 → ℝ≥0 ↦ (x i : ℝ)) (moranDowntonNNRealMeasure lam₁ lam₂ rho) :=
  integrable_coord_nnrealMap h₁ h₂
    (fst_moranDowntonMeasure h₁ h₂ hrho0 hrho1)
    (snd_moranDowntonMeasure h₁ h₂ hrho0 hrho1)
    (ae_nonneg_moranDowntonMeasure lam₁ lam₂ rho) i

/-- The first coordinate mean of `moranDowntonNNRealMeasure` is `lam₁⁻¹`. -/
theorem integral_coord_zero_moranDowntonNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    ∫ x : Fin 2 → ℝ≥0, (x 0 : ℝ) ∂moranDowntonNNRealMeasure lam₁ lam₂ rho = lam₁⁻¹ :=
  integral_coord_zero_nnrealMap h₁ (fst_moranDowntonMeasure h₁ h₂ hrho0 hrho1)
    (ae_nonneg_moranDowntonMeasure lam₁ lam₂ rho)

/-- The second coordinate mean of `moranDowntonNNRealMeasure` is `lam₂⁻¹`. -/
theorem integral_coord_one_moranDowntonNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    ∫ x : Fin 2 → ℝ≥0, (x 1 : ℝ) ∂moranDowntonNNRealMeasure lam₁ lam₂ rho = lam₂⁻¹ :=
  integral_coord_one_nnrealMap h₂ (snd_moranDowntonMeasure h₁ h₂ hrho0 hrho1)
    (ae_nonneg_moranDowntonMeasure lam₁ lam₂ rho)

/-- `moranDowntonNNRealMeasure` assigns probability `0` to the origin `{0}`. -/
theorem probReal_moranDowntonNNRealMeasure_zero (lam₁ lam₂ rho : ℝ) :
    (moranDowntonNNRealMeasure lam₁ lam₂ rho).real {0} = 0 :=
  probReal_nnrealMap_zero
    fun _ hp ↦ moranDowntonDensity_eq_zero_of_not_mem fun h ↦ hp ⟨h.1, h.2.1⟩

end MoranDownton

section FGMExponential

/-- Farlie--Gumbel--Morgenstern (FGM) bivariate exponential joint cdf (`\label{def:fgm-exp}`,
`\eqref{eq:fgm-cdf}`), extended by `0` outside $\mathbb{R}_+^2$. -/
noncomputable def fgmExpCDF (lam₁ lam₂ rho x₁ x₂ : ℝ) : ℝ :=
  if 0 ≤ x₁ ∧ 0 ≤ x₂ then
    let fx := 1 - Real.exp (-lam₁ * x₁)
    let fy := 1 - Real.exp (-lam₂ * x₂)
    fx * fy * (1 + rho * (1 - fx) * (1 - fy))
  else 0

/-- Definitional unfolding of `fgmExpCDF`. -/
theorem fgmExpCDF_def (lam₁ lam₂ rho x₁ x₂ : ℝ) :
    fgmExpCDF lam₁ lam₂ rho x₁ x₂ =
      if 0 ≤ x₁ ∧ 0 ≤ x₂ then
        (1 - Real.exp (-lam₁ * x₁)) * (1 - Real.exp (-lam₂ * x₂)) *
          (1 + rho * Real.exp (-lam₁ * x₁) * Real.exp (-lam₂ * x₂))
      else 0 := by
  dsimp [fgmExpCDF]
  split_ifs <;> ring

/-- Farlie--Gumbel--Morgenstern (FGM) bivariate exponential joint density (`\label{def:fgm-exp}`),
extended by `0` outside $\mathbb{R}_+^2$. -/
noncomputable def fgmExpDensity (lam₁ lam₂ rho x₁ x₂ : ℝ) : ℝ :=
  if 0 ≤ x₁ ∧ 0 ≤ x₂ then
    lam₁ * lam₂ * Real.exp (-(lam₁ * x₁ + lam₂ * x₂)) *
      (1 + rho * (1 - 2 * Real.exp (-lam₁ * x₁)) * (1 - 2 * Real.exp (-lam₂ * x₂)))
  else 0

/-- Definitional unfolding of `fgmExpDensity`. -/
theorem fgmExpDensity_def (lam₁ lam₂ rho x₁ x₂ : ℝ) :
    fgmExpDensity lam₁ lam₂ rho x₁ x₂ =
      if 0 ≤ x₁ ∧ 0 ≤ x₂ then
        lam₁ * lam₂ * Real.exp (-(lam₁ * x₁ + lam₂ * x₂)) *
          (1 + rho * (1 - 2 * Real.exp (-lam₁ * x₁)) * (1 - 2 * Real.exp (-lam₂ * x₂)))
      else 0 := (rfl)

/-- Outside `[0, ∞)²`, `fgmExpDensity` vanishes. -/
theorem fgmExpDensity_eq_zero_of_not_mem {lam₁ lam₂ rho x₁ x₂ : ℝ}
    (h : ¬ (0 ≤ x₁ ∧ 0 ≤ x₂)) : fgmExpDensity lam₁ lam₂ rho x₁ x₂ = 0 := by
  rw [fgmExpDensity_def, ite_eq_right_iff.mpr fun hx ↦ absurd hx h]

/-- Coordinate-rate symmetry of `fgmExpCDF`. -/
theorem fgmExpCDF_comm (lam₁ lam₂ rho x₁ x₂ : ℝ) :
    fgmExpCDF lam₁ lam₂ rho x₁ x₂ = fgmExpCDF lam₂ lam₁ rho x₂ x₁ := by
  rw [fgmExpCDF_def, fgmExpCDF_def]
  by_cases h : 0 ≤ x₁ ∧ 0 ≤ x₂
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h.2, h.1⟩ hn]
    ring
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h,
      ite_eq_right_iff.mpr fun hn ↦ absurd ⟨hn.2, hn.1⟩ h]

/-- Coordinate-rate symmetry of `fgmExpDensity`. -/
theorem fgmExpDensity_comm (lam₁ lam₂ rho x₁ x₂ : ℝ) :
    fgmExpDensity lam₁ lam₂ rho x₁ x₂ = fgmExpDensity lam₂ lam₁ rho x₂ x₁ := by
  rw [fgmExpDensity_def, fgmExpDensity_def]
  by_cases h : 0 ≤ x₁ ∧ 0 ≤ x₂
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h.2, h.1⟩ hn]
    have hsum : lam₁ * x₁ + lam₂ * x₂ = lam₂ * x₂ + lam₁ * x₁ := add_comm _ _
    rw [hsum]
    ring
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h,
      ite_eq_right_iff.mpr fun hn ↦ absurd ⟨hn.2, hn.1⟩ h]

/-- Nonnegativity of `fgmExpCDF` for positive rates and `rho ∈ [-1, 1]`. -/
theorem fgmExpCDF_nonneg {lam₁ lam₂ rho : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ x₂ : ℝ) :
    0 ≤ fgmExpCDF lam₁ lam₂ rho x₁ x₂ := by
  rw [fgmExpCDF_def]
  split_ifs with hx
  · have he₁ : Real.exp (-lam₁ * x₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have he₂ : Real.exp (-lam₂ * x₂) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.2])
    have he₁p : 0 ≤ Real.exp (-lam₁ * x₁) := (Real.exp_pos _).le
    have he₂p : 0 ≤ Real.exp (-lam₂ * x₂) := (Real.exp_pos _).le
    have hprod : Real.exp (-lam₁ * x₁) * Real.exp (-lam₂ * x₂) ≤ 1 := by nlinarith
    have hmid : 0 ≤ 1 + rho * Real.exp (-lam₁ * x₁) * Real.exp (-lam₂ * x₂) := by
      have hbd : -(Real.exp (-lam₁ * x₁) * Real.exp (-lam₂ * x₂)) ≤
          rho * (Real.exp (-lam₁ * x₁) * Real.exp (-lam₂ * x₂)) := by
        nlinarith [hrho.1, mul_nonneg he₁p he₂p]
      linarith
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr he₁) (sub_nonneg.mpr he₂)) hmid
  · exact le_rfl

/-- Upper bound `fgmExpCDF ≤ 1` for positive rates and `rho ∈ [-1, 1]`. -/
theorem fgmExpCDF_le_one {lam₁ lam₂ rho : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ x₂ : ℝ) :
    fgmExpCDF lam₁ lam₂ rho x₁ x₂ ≤ 1 := by
  rw [fgmExpCDF_def]
  split_ifs with hx
  · set a := Real.exp (-lam₁ * x₁)
    set b := Real.exp (-lam₂ * x₂)
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hb0 : 0 ≤ b := (Real.exp_pos _).le
    have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.2])
    have hupper : (1 - a) * (1 - b) * (1 + rho * a * b) ≤ (1 - a) * (1 - b) * (1 + a * b) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1))
      nlinarith [hrho.2, mul_nonneg ha0 hb0]
    have hpoly : 1 - (1 - a) * (1 - b) * (1 + a * b) =
        a * (1 - b) + b * (1 - a) + a * b * (1 - (1 - a) * (1 - b)) := by ring
    have ha1' : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    have hb1' : 0 ≤ 1 - b := sub_nonneg.mpr hb1
    have h1ab : 0 ≤ 1 - (1 - a) * (1 - b) := by nlinarith
    have hnonneg : 0 ≤ a * (1 - b) + b * (1 - a) + a * b * (1 - (1 - a) * (1 - b)) := by
      positivity
    linarith
  · exact zero_le_one

/-- Nonnegativity of `fgmExpDensity` for positive rates and `rho ∈ [-1, 1]`. -/
theorem fgmExpDensity_nonneg {lam₁ lam₂ rho : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ x₂ : ℝ) :
    0 ≤ fgmExpDensity lam₁ lam₂ rho x₁ x₂ := by
  rw [fgmExpDensity_def]
  split_ifs with hx
  · have ha : |1 - 2 * Real.exp (-lam₁ * x₁)| ≤ 1 := by
      have h0 : 0 ≤ Real.exp (-lam₁ * x₁) := (Real.exp_pos _).le
      have h1 : Real.exp (-lam₁ * x₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
      rw [abs_le]; constructor <;> linarith
    have hb : |1 - 2 * Real.exp (-lam₂ * x₂)| ≤ 1 := by
      have h0 : 0 ≤ Real.exp (-lam₂ * x₂) := (Real.exp_pos _).le
      have h1 : Real.exp (-lam₂ * x₂) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.2])
      rw [abs_le]; constructor <;> linarith
    have hab : |rho * (1 - 2 * Real.exp (-lam₁ * x₁)) * (1 - 2 * Real.exp (-lam₂ * x₂))| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have hrho_abs : |rho| ≤ 1 := abs_le.mpr hrho
      have hp1 : |rho| * |1 - 2 * Real.exp (-lam₁ * x₁)| ≤ 1 :=
        (mul_le_of_le_one_right (abs_nonneg _) ha).trans hrho_abs
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hb).trans hp1
    have hfac : 0 ≤ 1 + rho * (1 - 2 * Real.exp (-lam₁ * x₁)) * (1 - 2 * Real.exp (-lam₂ * x₂)) :=
      by linarith [abs_le.mp hab]
    positivity
  · exact le_rfl

/-- At $\rho = 0$, the FGM exponential cdf reduces to the product of exponential cdfs. -/
@[simp]
theorem fgmExpCDF_zero_rho (lam₁ lam₂ x₁ x₂ : ℝ) :
    fgmExpCDF lam₁ lam₂ 0 x₁ x₂ =
      if 0 ≤ x₁ ∧ 0 ≤ x₂ then (1 - Real.exp (-lam₁ * x₁)) * (1 - Real.exp (-lam₂ * x₂))
      else 0 := by
  simp [fgmExpCDF_def]

/-- At $\rho = 0$, the FGM exponential density reduces to the product of exponential densities. -/
@[simp]
theorem fgmExpDensity_zero_rho (lam₁ lam₂ x₁ x₂ : ℝ) :
    fgmExpDensity lam₁ lam₂ 0 x₁ x₂ =
      if 0 ≤ x₁ ∧ 0 ≤ x₂ then (lam₁ * Real.exp (-lam₁ * x₁)) * (lam₂ * Real.exp (-lam₂ * x₂))
      else 0 := by
  rw [fgmExpDensity_def]
  split_ifs with hx
  · simp only [zero_mul, add_zero, mul_one]
    have hexp : Real.exp (-(lam₁ * x₁ + lam₂ * x₂)) =
        Real.exp (-lam₁ * x₁) * Real.exp (-lam₂ * x₂) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  · rfl

/-- Joint measurability of `fgmExpCDF`. -/
@[fun_prop]
theorem measurable_fgmExpCDF (lam₁ lam₂ rho : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ fgmExpCDF lam₁ lam₂ rho p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ fgmExpCDF lam₁ lam₂ rho p.1 p.2) = fun p ↦
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then
        (1 - Real.exp (-lam₁ * p.1)) * (1 - Real.exp (-lam₂ * p.2)) *
          (1 + rho * Real.exp (-lam₁ * p.1) * Real.exp (-lam₂ * p.2))
      else 0 := funext fun p ↦ fgmExpCDF_def lam₁ lam₂ rho p.1 p.2
  rw [hfun]
  have hcond : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  exact Measurable.ite hcond (by fun_prop) measurable_const

/-- Joint measurability of `fgmExpDensity`. -/
@[fun_prop]
theorem measurable_fgmExpDensity (lam₁ lam₂ rho : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ fgmExpDensity lam₁ lam₂ rho p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ fgmExpDensity lam₁ lam₂ rho p.1 p.2) = fun p ↦
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then
        lam₁ * lam₂ * Real.exp (-(lam₁ * p.1 + lam₂ * p.2)) *
          (1 + rho * (1 - 2 * Real.exp (-lam₁ * p.1)) * (1 - 2 * Real.exp (-lam₂ * p.2)))
      else 0 := funext fun p ↦ fgmExpDensity_def lam₁ lam₂ rho p.1 p.2
  rw [hfun]
  have hcond : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  exact Measurable.ite hcond (by fun_prop) measurable_const

private lemma fgmExpDensity_eq_split {lam₁ lam₂ rho s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    fgmExpDensity lam₁ lam₂ rho s t =
      (lam₁ * Real.exp (-lam₁ * s)) * (lam₂ * Real.exp (-lam₂ * t)) +
        rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
          (lam₂ * Real.exp (-lam₂ * t) - 2 * lam₂ * Real.exp (-2 * lam₂ * t)) := by
  rw [fgmExpDensity_def, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hs, ht⟩ hn]
  have h1 : Real.exp (-(lam₁ * s + lam₂ * t)) =
      Real.exp (-lam₁ * s) * Real.exp (-lam₂ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-2 * lam₁ * s) = Real.exp (-lam₁ * s) * Real.exp (-lam₁ * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-2 * lam₂ * t) = Real.exp (-lam₂ * t) * Real.exp (-lam₂ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3]
  ring

private lemma hasDerivAt_fgmExp_antideriv_t (lam₁ lam₂ rho s t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ (lam₁ * Real.exp (-lam₁ * s)) * (-Real.exp (-lam₂ * u)) +
        rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
          (-Real.exp (-lam₂ * u) + Real.exp (-2 * lam₂ * u)))
      ((lam₁ * Real.exp (-lam₁ * s)) * (lam₂ * Real.exp (-lam₂ * t)) +
        rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
          (lam₂ * Real.exp (-lam₂ * t) - 2 * lam₂ * Real.exp (-2 * lam₂ * t))) t := by
  have d1 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-lam₂ * u)) (lam₂ * Real.exp (-lam₂ * t)) t := by
    convert (((hasDerivAt_id t).const_mul (-lam₂)).exp).const_mul (-1 : ℝ) using 1
    · ext u; simp
    · simp; ring
  have d2 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-lam₂ * u) + Real.exp (-2 * lam₂ * u))
      (lam₂ * Real.exp (-lam₂ * t) - 2 * lam₂ * Real.exp (-2 * lam₂ * t)) t := by
    have d2b : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * lam₂ * u))
        (-2 * lam₂ * Real.exp (-2 * lam₂ * t)) t := by
      convert ((hasDerivAt_id t).const_mul (-2 * lam₂)).exp using 1
      · ext u; simp
      · simp; ring
    convert d1.add d2b using 1
    ring
  exact (d1.const_mul _).add (d2.const_mul _)

private lemma intervalIntegral_fgmExpDensity_t (lam₁ lam₂ rho : ℝ) {s x₂ : ℝ}
    (hs : 0 ≤ s) (hx₂ : 0 ≤ x₂) :
    (∫ t in (0 : ℝ)..x₂, fgmExpDensity lam₁ lam₂ rho s t) =
      (lam₁ * Real.exp (-lam₁ * s)) * (1 - Real.exp (-lam₂ * x₂)) +
        rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
          (-(Real.exp (-lam₂ * x₂) * (1 - Real.exp (-lam₂ * x₂)))) := by
  have hcongr : Set.EqOn (fgmExpDensity lam₁ lam₂ rho s)
      (fun t ↦ (lam₁ * Real.exp (-lam₁ * s)) * (lam₂ * Real.exp (-lam₂ * t)) +
        rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
          (lam₂ * Real.exp (-lam₂ * t) - 2 * lam₂ * Real.exp (-2 * lam₂ * t)))
      (Set.uIcc 0 x₂) := fun t ht ↦ by
    rw [Set.uIcc_of_le hx₂] at ht
    exact fgmExpDensity_eq_split hs ht.1
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_fgmExp_antideriv_t lam₁ lam₂ rho s t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hexp2 : Real.exp (-2 * lam₂ * x₂) = Real.exp (-lam₂ * x₂) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [mul_zero, Real.exp_zero, neg_add_cancel]
  rw [hexp2]
  ring

/-- Integration of `fgmExpDensity` over $[0, x_1] \times [0, x_2]$ recovers `fgmExpCDF`
(`\label{def:fgm-exp}`). -/
theorem fgmExp_double_integral_eq_cdf (lam₁ lam₂ rho : ℝ) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    (∫ s in (0 : ℝ)..x₁, ∫ t in (0 : ℝ)..x₂, fgmExpDensity lam₁ lam₂ rho s t) =
      fgmExpCDF lam₁ lam₂ rho x₁ x₂ := by
  have hcongr_s : Set.EqOn (fun s ↦ ∫ t in (0 : ℝ)..x₂, fgmExpDensity lam₁ lam₂ rho s t)
      (fun s ↦ (lam₁ * Real.exp (-lam₁ * s)) * (1 - Real.exp (-lam₂ * x₂)) +
        rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
          (-(Real.exp (-lam₂ * x₂) * (1 - Real.exp (-lam₂ * x₂)))))
      (Set.uIcc 0 x₁) := fun s hs ↦ by
    rw [Set.uIcc_of_le hx₁] at hs
    exact intervalIntegral_fgmExpDensity_t lam₁ lam₂ rho hs.1 hx₂
  rw [intervalIntegral.integral_congr hcongr_s]
  have hG : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ ↦ (-Real.exp (-lam₁ * u)) * (1 - Real.exp (-lam₂ * x₂)) +
        rho * (-Real.exp (-lam₁ * u) + Real.exp (-2 * lam₁ * u)) *
          (-(Real.exp (-lam₂ * x₂) * (1 - Real.exp (-lam₂ * x₂)))))
      ((lam₁ * Real.exp (-lam₁ * s)) * (1 - Real.exp (-lam₂ * x₂)) +
        rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
          (-(Real.exp (-lam₂ * x₂) * (1 - Real.exp (-lam₂ * x₂))))) s := by
    intro s
    have d1 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-lam₁ * u)) (lam₁ * Real.exp (-lam₁ * s)) s := by
      convert (((hasDerivAt_id s).const_mul (-lam₁)).exp).const_mul (-1 : ℝ) using 1
      · ext u; simp
      · simp; ring
    have d2 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-lam₁ * u) + Real.exp (-2 * lam₁ * u))
        (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) s := by
      have d2b : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * lam₁ * u))
          (-2 * lam₁ * Real.exp (-2 * lam₁ * s)) s := by
        convert ((hasDerivAt_id s).const_mul (-2 * lam₁)).exp using 1
        · ext u; simp
        · simp; ring
      convert d1.add d2b using 1
      ring
    exact (d1.mul_const _).add ((d2.const_mul rho).mul_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG s)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    fgmExpCDF_def, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hx₁, hx₂⟩ hn]
  have hexp1 : Real.exp (-2 * lam₁ * x₁) = Real.exp (-lam₁ * x₁) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [mul_zero, Real.exp_zero, neg_add_cancel, zero_mul, add_zero]
  rw [hexp1]
  ring

/-- The FGM exponential cdf equals `Copula.fgm` composed with exponential marginals
(`\label{def:fgm-exp}`, `\eqref{eq:fgm-cdf}`). -/
theorem fgmExpCDF_eq_copula_fgm {lam₁ lam₂ rho : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ x₂ : ℝ) :
    (ProbabilityTheory.Copula.fgm rho hrho).cdf
        (1 - Real.exp (-lam₁ * x₁)) (1 - Real.exp (-lam₂ * x₂)) =
      fgmExpCDF lam₁ lam₂ rho x₁ x₂ := by
  rcases le_or_gt x₁ 0 with hx₁ | hx₁
  · have hle : 1 - Real.exp (-lam₁ * x₁) ≤ 0 := by
      have hexp : 1 ≤ Real.exp (-lam₁ * x₁) := Real.one_le_exp (by nlinarith)
      linarith
    rw [ProbabilityTheory.Copula.cdf_of_nonpos_left _ hle, fgmExpCDF_def]
    split_ifs with hx
    · have hx0 : x₁ = 0 := le_antisymm hx₁ hx.1
      simp [hx0]
    · rfl
  · rcases le_or_gt x₂ 0 with hx₂ | hx₂
    · have hle : 1 - Real.exp (-lam₂ * x₂) ≤ 0 := by
        have hexp : 1 ≤ Real.exp (-lam₂ * x₂) := Real.one_le_exp (by nlinarith)
        linarith
      rw [ProbabilityTheory.Copula.cdf_of_nonpos_right _ _ hle, fgmExpCDF_def]
      split_ifs with hx
      · have hx0 : x₂ = 0 := le_antisymm hx₂ hx.2
        simp [hx0]
      · rfl
    · have hu : 1 - Real.exp (-lam₁ * x₁) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
          by linarith [Real.exp_pos (-lam₁ * x₁)]⟩
      have hv : 1 - Real.exp (-lam₂ * x₂) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
          by linarith [Real.exp_pos (-lam₂ * x₂)]⟩
      rw [ProbabilityTheory.Copula.cdf_of_mem_Icc _ hu hv,
        ProbabilityTheory.Copula.fgm_apply, fgmExpCDF_def,
        ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hx₁.le, hx₂.le⟩ hn]
      ring

/-- The FGM exponential cdf equals `Copula.fgm` evaluated on the `expMeasure` marginal cdfs. -/
theorem fgmExpCDF_eq_copula_fgm_expMeasure {lam₁ lam₂ rho : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ x₂ : ℝ) :
    (ProbabilityTheory.Copula.fgm rho hrho).cdf
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure lam₁) x₁)
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure lam₂) x₂) =
      fgmExpCDF lam₁ lam₂ rho x₁ x₂ := by
  rw [ProbabilityTheory.cdf_expMeasure_eq h₁ x₁, ProbabilityTheory.cdf_expMeasure_eq h₂ x₂]
  by_cases hx₁ : 0 ≤ x₁
  · by_cases hx₂ : 0 ≤ x₂
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx₁ hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hx₂ hn,
        show -(lam₁ * x₁) = -lam₁ * x₁ by ring,
        show -(lam₂ * x₂) = -lam₂ * x₂ by ring]
      exact fgmExpCDF_eq_copula_fgm h₁ h₂ hrho x₁ x₂
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hx₂,
        ProbabilityTheory.Copula.cdf_of_nonpos_right _ _ le_rfl, fgmExpCDF_def,
        ite_eq_right_iff.mpr fun hn ↦ absurd hn.2 hx₂]
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hx₁,
      ProbabilityTheory.Copula.cdf_of_nonpos_left _ le_rfl, fgmExpCDF_def,
      ite_eq_right_iff.mpr fun hn ↦ absurd hn.1 hx₁]

/-- Exponential quantile function $F^{-1}(u) = -\frac{\ln(1 - u)}{\lambda}$ for $u \in (0, 1)$. -/
noncomputable def expQuantile (lam u : ℝ) : ℝ := -Real.log (1 - u) / lam

/-- Definitional unfolding of `expQuantile`. -/
theorem expQuantile_def (lam u : ℝ) : expQuantile lam u = -Real.log (1 - u) / lam := (rfl)

/-- Measurability of `expQuantile lam`. -/
@[fun_prop]
theorem measurable_expQuantile (lam : ℝ) : Measurable (expQuantile lam) := by
  have hfun : expQuantile lam = fun u ↦ -Real.log (1 - u) / lam := funext (expQuantile_def lam)
  rw [hfun]
  exact (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const lam

private lemma expQuantile_le_iff {lam u x : ℝ} (hlam : 0 < lam) (hu : u < 1) :
    expQuantile lam u ≤ x ↔ u ≤ 1 - Real.exp (-lam * x) := by
  rw [expQuantile_def, div_le_iff₀ hlam, neg_le, Real.le_log_iff_exp_le (sub_pos.mpr hu),
    show -(x * lam) = -lam * x by ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Pushing `(Copula.fgm rho hrho).measure` forward by `(expQuantile lam₁, expQuantile lam₂)`
produces a bivariate probability measure with joint cdf `fgmExpCDF lam₁ lam₂ rho`
(`\label{def:fgm-exp}`). -/
theorem jointCdf_map_expQuantile_copula_fgm {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ x₂ : ℝ) :
    ProbabilityTheory.jointCdf
        ((ProbabilityTheory.Copula.fgm rho hrho).measure.map
          (fun p : ℝ × ℝ ↦ (expQuantile lam₁ p.1, expQuantile lam₂ p.2)))
        x₁ x₂ =
      fgmExpCDF lam₁ lam₂ rho x₁ x₂ := by
  let C := ProbabilityTheory.Copula.fgm rho hrho
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (expQuantile lam₁ p.1, expQuantile lam₂ p.2)
  have hΦ : Measurable Φ :=
    ((measurable_expQuantile lam₁).comp measurable_fst).prodMk
      ((measurable_expQuantile lam₂).comp measurable_snd)
  have hae_one₁ : ∀ᵐ p ∂C.measure, p.1 ≠ (1 : ℝ) := by
    have hnull : C.measure {p : ℝ × ℝ | p.1 = 1} = 0 := by
      have hset : {p : ℝ × ℝ | p.1 = 1} = Prod.fst ⁻¹' {(1 : ℝ)} := by ext p; simp
      rw [hset, ← Measure.fst_apply (measurableSet_singleton 1)]
      exact measure_singleton (1 : ℝ)
    exact ae_iff.mpr (by simpa using hnull)
  have hae_one₂ : ∀ᵐ p ∂C.measure, p.2 ≠ (1 : ℝ) := by
    have hnull : C.measure {p : ℝ × ℝ | p.2 = 1} = 0 := by
      have hset : {p : ℝ × ℝ | p.2 = 1} = Prod.snd ⁻¹' {(1 : ℝ)} := by ext p; simp
      rw [hset, ← Measure.snd_apply (measurableSet_singleton 1)]
      exact measure_singleton (1 : ℝ)
    exact ae_iff.mpr (by simpa using hnull)
  have hae_set :
      (Φ ⁻¹' (Set.Iic x₁ ×ˢ Set.Iic x₂) : Set (ℝ × ℝ)) =ᵐ[C.measure]
        Set.Iic (1 - Real.exp (-lam₁ * x₁)) ×ˢ Set.Iic (1 - Real.exp (-lam₂ * x₂)) := by
    filter_upwards [C.ae_mem_Icc_measure, hae_one₁, hae_one₂] with p hp hp1 hp2
    have hlt₁ : p.1 < 1 := lt_of_le_of_ne hp.1.2 hp1
    have hlt₂ : p.2 < 1 := lt_of_le_of_ne hp.2.2 hp2
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Φ,
      expQuantile_le_iff h₁ hlt₁, expQuantile_le_iff h₂ hlt₂]
  rw [ProbabilityTheory.jointCdf_def,
    MeasureTheory.map_measureReal_apply hΦ (measurableSet_Iic.prod measurableSet_Iic),
    MeasureTheory.measureReal_congr hae_set, ← ProbabilityTheory.jointCdf_def,
    C.jointCdf_measure]
  exact fgmExpCDF_eq_copula_fgm h₁ h₂ hrho x₁ x₂

/-- Integrating out `x₂` from `fgmExpDensity` yields the marginal exponential density of rate
`lam₁` (`\label{def:fgm-exp}`). -/
theorem lintegral_fgmExpDensity_right {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ : ℝ) :
    ∫⁻ x₂, ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho x₁ x₂) =
      ProbabilityTheory.exponentialPDF lam₁ x₁ := by
  rcases lt_or_ge x₁ 0 with hx₁ | hx₁
  · have hzero : ∀ x₂ : ℝ, fgmExpDensity lam₁ lam₂ rho x₁ x₂ = 0 := fun x₂ ↦
      fgmExpDensity_eq_zero_of_not_mem fun h ↦ not_lt_of_ge h.1 hx₁
    simp [hzero, ProbabilityTheory.exponentialPDF_of_neg hx₁]
  · let G : ℝ → ℝ := fun u ↦
      (lam₁ * Real.exp (-lam₁ * x₁)) * (-Real.exp (-lam₂ * u)) +
        rho * (lam₁ * Real.exp (-lam₁ * x₁) - 2 * lam₁ * Real.exp (-2 * lam₁ * x₁)) *
          (-Real.exp (-lam₂ * u) + Real.exp (-2 * lam₂ * u))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (fgmExpDensity lam₁ lam₂ rho x₁ t) t := by
      intro t ht
      rw [fgmExpDensity_eq_split hx₁ ht]
      exact hasDerivAt_fgmExp_antideriv_t lam₁ lam₂ rho x₁ t
    have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ fgmExpDensity lam₁ lam₂ rho x₁ t := fun t _ ↦
      fgmExpDensity_nonneg h₁ h₂ hrho x₁ t
    have hlim₁ : Tendsto (fun u : ℝ ↦ Real.exp (-lam₂ * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h₂))
    have hlim₂ : Tendsto (fun u : ℝ ↦ Real.exp (-2 * lam₂ * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : (-2 * lam₂ : ℝ) < 0))
    have hlimG : Tendsto G atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := lam₁ * Real.exp (-lam₁ * x₁))).mul hlim₁.neg).add
        ((tendsto_const_nhds (x := rho *
          (lam₁ * Real.exp (-lam₁ * x₁) - 2 * lam₁ * Real.exp (-2 * lam₁ * x₁)))).mul
          (hlim₁.neg.add hlim₂))
      simpa [G] using h
    have hint_on : IntegrableOn (fgmExpDensity lam₁ lam₂ rho x₁) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlimG
    have hint_eq : ∫ t in Set.Ioi 0, fgmExpDensity lam₁ lam₂ rho x₁ t =
        lam₁ * Real.exp (-(lam₁ * x₁)) := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlimG]
      simp [G]
    have hleft : ∫⁻ x₂ in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho x₁ x₂) =
        0 := by
      rw [Set.compl_Ioi]
      have hcongr : (volume.restrict (Set.Iic (0 : ℝ))) = volume.restrict (Set.Iio (0 : ℝ)) :=
        Measure.restrict_congr_set Iio_ae_eq_Iic.symm
      rw [hcongr]
      refine (setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_).trans lintegral_zero
      simp [fgmExpDensity_eq_zero_of_not_mem fun h ↦ not_lt_of_ge h.2 ht]
    rw [← lintegral_add_compl _ measurableSet_Ioi, hleft, add_zero,
      ← ofReal_integral_eq_lintegral_ofReal hint_on
        (Eventually.of_forall fun t ↦ fgmExpDensity_nonneg h₁ h₂ hrho x₁ t),
      hint_eq, ProbabilityTheory.exponentialPDF_of_nonneg hx₁]

/-- Integrating out `x₁` from `fgmExpDensity` yields the marginal exponential density of rate
`lam₂` (`\label{def:fgm-exp}`). -/
theorem lintegral_fgmExpDensity_left {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₂ : ℝ) :
    ∫⁻ x₁, ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho x₁ x₂) =
      ProbabilityTheory.exponentialPDF lam₂ x₂ := by
  simp_rw [fgmExpDensity_comm lam₁ lam₂ rho _ x₂]
  exact lintegral_fgmExpDensity_right h₂ h₁ hrho x₂

/-- The FGM exponential density integrates to `1` over `ℝ × ℝ`. -/
theorem lintegral_fgmExpDensity_eq_one {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho p.1 p.2) = 1 := by
  rw [Measure.volume_eq_prod,
    lintegral_prod _ (measurable_fgmExpDensity lam₁ lam₂ rho).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_fgmExpDensity_right h₁ h₂ hrho]
  exact ProbabilityTheory.lintegral_exponentialPDF_eq_one h₁

/-- The FGM bivariate exponential probability measure on `ℝ × ℝ` (`\label{def:fgm-exp}`). -/
noncomputable def fgmExpMeasure (lam₁ lam₂ rho : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho p.1 p.2)

/-- Definitional unfolding of `fgmExpMeasure`. -/
theorem fgmExpMeasure_def (lam₁ lam₂ rho : ℝ) :
    fgmExpMeasure lam₁ lam₂ rho =
      volume.withDensity fun p ↦ ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho p.1 p.2) :=
  (rfl)

/-- `fgmExpMeasure` is a probability measure for `lam₁ > 0`, `lam₂ > 0`, and `rho ∈ [-1, 1]`. -/
theorem isProbabilityMeasure_fgmExpMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (fgmExpMeasure lam₁ lam₂ rho) where
  measure_univ := by
    rw [fgmExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_fgmExpDensity_eq_one h₁ h₂ hrho

/-- The first marginal of `fgmExpMeasure` is `expMeasure lam₁` (`\label{def:fgm-exp}`). -/
theorem fst_fgmExpMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    (fgmExpMeasure lam₁ lam₂ rho).fst = ProbabilityTheory.expMeasure lam₁ := by
  rw [fgmExpMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  exact fst_withDensity_ofReal (measurable_fgmExpDensity lam₁ lam₂ rho)
    (lintegral_fgmExpDensity_right h₁ h₂ hrho)

/-- The second marginal of `fgmExpMeasure` is `expMeasure lam₂` (`\label{def:fgm-exp}`). -/
theorem snd_fgmExpMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    (fgmExpMeasure lam₁ lam₂ rho).snd = ProbabilityTheory.expMeasure lam₂ := by
  rw [fgmExpMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  exact snd_withDensity_ofReal (measurable_fgmExpDensity lam₁ lam₂ rho)
    (lintegral_fgmExpDensity_left h₁ h₂ hrho)

/-- The joint cdf of `fgmExpMeasure` equals `fgmExpCDF` everywhere on `ℝ × ℝ`. -/
theorem jointCdf_fgmExpMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x₁ x₂ : ℝ) :
    ProbabilityTheory.jointCdf (fgmExpMeasure lam₁ lam₂ rho) x₁ x₂ =
      fgmExpCDF lam₁ lam₂ rho x₁ x₂ := by
  have hprob := isProbabilityMeasure_fgmExpMeasure h₁ h₂ hrho
  rw [ProbabilityTheory.jointCdf_def, measureReal_def, fgmExpMeasure_def,
    withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic)]
  rcases lt_or_ge x₁ 0 with hx₁ | hx₁
  · have hzero : Set.EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho p.1 p.2))
        (fun _ ↦ (0 : ℝ≥0∞)) (Set.Iic x₁ ×ˢ Set.Iic x₂) := fun p hp ↦ by
      have hnot : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) := fun h ↦ not_lt_of_ge (h.1.trans hp.1) hx₁
      simp [fgmExpDensity_eq_zero_of_not_mem hnot]
    rw [setLIntegral_congr_fun (measurableSet_Iic.prod measurableSet_Iic) hzero, lintegral_zero,
      ENNReal.toReal_zero, fgmExpCDF_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le_of_gt hx₁)]
  · rcases lt_or_ge x₂ 0 with hx₂ | hx₂
    · have hzero : Set.EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho p.1 p.2))
          (fun _ ↦ (0 : ℝ≥0∞)) (Set.Iic x₁ ×ˢ Set.Iic x₂) := fun p hp ↦ by
        have hnot : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) := fun h ↦ not_lt_of_ge (h.2.trans hp.2) hx₂
        simp [fgmExpDensity_eq_zero_of_not_mem hnot]
      rw [setLIntegral_congr_fun (measurableSet_Iic.prod measurableSet_Iic) hzero, lintegral_zero,
        ENNReal.toReal_zero, fgmExpCDF_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hx₂)]
    · have hbox : (Set.Iic x₁ ×ˢ Set.Iic x₂ : Set (ℝ × ℝ)) =
          ((Set.Iic x₁ ×ˢ Set.Iic x₂) \ (Set.Icc 0 x₁ ×ˢ Set.Icc 0 x₂)) ∪
            (Set.Icc 0 x₁ ×ˢ Set.Icc 0 x₂) := by
        ext p
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
        tauto
      have hdisj : Disjoint ((Set.Iic x₁ ×ˢ Set.Iic x₂) \ (Set.Icc 0 x₁ ×ˢ Set.Icc 0 x₂))
          (Set.Icc 0 x₁ ×ˢ Set.Icc 0 x₂) := disjoint_sdiff_self_left
      have hleft_zero : ∫⁻ p in (Set.Iic x₁ ×ˢ Set.Iic x₂) \ (Set.Icc 0 x₁ ×ˢ Set.Icc 0 x₂),
          ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho p.1 p.2) = 0 := by
        refine (setLIntegral_congr_fun
          ((measurableSet_Iic.prod measurableSet_Iic).diff
            (measurableSet_Icc.prod measurableSet_Icc))
          fun p hp ↦ ?_).trans lintegral_zero
        have hnot : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) := fun h ↦ hp.2 ⟨⟨h.1, hp.1.1⟩, ⟨h.2, hp.1.2⟩⟩
        simp [fgmExpDensity_eq_zero_of_not_mem hnot]
      rw [hbox, lintegral_union (measurableSet_Icc.prod measurableSet_Icc) hdisj,
        hleft_zero, zero_add]
      rw [Measure.volume_eq_prod, setLIntegral_prod _
        (measurable_fgmExpDensity lam₁ lam₂ rho).ennreal_ofReal.aemeasurable.restrict]
      have hinner : ∀ s ∈ Set.Icc (0 : ℝ) x₁,
          ∫⁻ t in Set.Icc 0 x₂, ENNReal.ofReal (fgmExpDensity lam₁ lam₂ rho s t) =
            ENNReal.ofReal (∫ t in (0 : ℝ)..x₂, fgmExpDensity lam₁ lam₂ rho s t) := by
        intro s hs
        have hcont : ContinuousOn (fgmExpDensity lam₁ lam₂ rho s) (Set.Icc 0 x₂) := by
          refine (Continuous.continuousOn (f := fun t ↦ (lam₁ * Real.exp (-lam₁ * s)) *
            (lam₂ * Real.exp (-lam₂ * t)) +
            rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
              (lam₂ * Real.exp (-lam₂ * t) - 2 * lam₂ * Real.exp (-2 * lam₂ * t)))
            (by fun_prop)).congr fun t ht ↦ fgmExpDensity_eq_split hs.1 ht.1
        have hint : IntegrableOn (fgmExpDensity lam₁ lam₂ rho s) (Set.Icc 0 x₂) :=
          hcont.integrableOn_Icc
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun t ↦ fgmExpDensity_nonneg h₁ h₂ hrho s t),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₂]
      rw [setLIntegral_congr_fun measurableSet_Icc hinner]
      have houter_cont : ContinuousOn
          (fun s ↦ ∫ t in (0 : ℝ)..x₂, fgmExpDensity lam₁ lam₂ rho s t) (Set.Icc 0 x₁) := by
        refine (Continuous.continuousOn (f := fun s ↦
          (lam₁ * Real.exp (-lam₁ * s)) * (1 - Real.exp (-lam₂ * x₂)) +
            rho * (lam₁ * Real.exp (-lam₁ * s) - 2 * lam₁ * Real.exp (-2 * lam₁ * s)) *
              (-(Real.exp (-lam₂ * x₂) * (1 - Real.exp (-lam₂ * x₂))))) (by fun_prop)).congr
          fun s hs ↦ intervalIntegral_fgmExpDensity_t lam₁ lam₂ rho hs.1 hx₂
      have houter_int : IntegrableOn
          (fun s ↦ ∫ t in (0 : ℝ)..x₂, fgmExpDensity lam₁ lam₂ rho s t) (Set.Icc 0 x₁) :=
        houter_cont.integrableOn_Icc
      have houter_nonneg : ∀ s : ℝ,
          0 ≤ ∫ t in (0 : ℝ)..x₂, fgmExpDensity lam₁ lam₂ rho s t := fun s ↦
        intervalIntegral.integral_nonneg hx₂ fun t _ ↦ fgmExpDensity_nonneg h₁ h₂ hrho s t
      rw [← ofReal_integral_eq_lintegral_ofReal houter_int (Eventually.of_forall houter_nonneg),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₁,
        fgmExp_double_integral_eq_cdf lam₁ lam₂ rho hx₁ hx₂,
        ENNReal.toReal_ofReal (fgmExpCDF_nonneg h₁ h₂ hrho x₁ x₂)]

/-- `fgmExpMeasure` is almost surely supported on `[0, ∞) × [0, ∞)`. -/
theorem ae_nonneg_fgmExpMeasure (lam₁ lam₂ rho : ℝ) :
    ∀ᵐ p ∂fgmExpMeasure lam₁ lam₂ rho, 0 ≤ p.1 ∧ 0 ≤ p.2 :=
  ae_nonneg_withDensity_ofReal
    fun _ hp ↦ fgmExpDensity_eq_zero_of_not_mem hp

/-- The FGM bivariate exponential measure transported to `Fin 2 → ℝ≥0`. -/
noncomputable def fgmExpNNRealMeasure (lam₁ lam₂ rho : ℝ) : Measure (Fin 2 → ℝ≥0) :=
  (fgmExpMeasure lam₁ lam₂ rho).map fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal]

/-- Definitional unfolding of `fgmExpNNRealMeasure`. -/
theorem fgmExpNNRealMeasure_def (lam₁ lam₂ rho : ℝ) :
    fgmExpNNRealMeasure lam₁ lam₂ rho =
      (fgmExpMeasure lam₁ lam₂ rho).map fun p : ℝ × ℝ ↦ ![p.1.toNNReal, p.2.toNNReal] :=
  (rfl)

/-- `fgmExpNNRealMeasure` is a probability measure on `Fin 2 → ℝ≥0`. -/
theorem isProbabilityMeasure_fgmExpNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (fgmExpNNRealMeasure lam₁ lam₂ rho) := by
  have := isProbabilityMeasure_fgmExpMeasure h₁ h₂ hrho
  rw [fgmExpNNRealMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_toNNReal_pair.aemeasurable).mpr
    inferInstance

/-- Each coordinate of an `fgmExpNNRealMeasure` vector is integrable. -/
theorem integrable_coord_fgmExpNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 2) :
    Integrable (fun x : Fin 2 → ℝ≥0 ↦ (x i : ℝ)) (fgmExpNNRealMeasure lam₁ lam₂ rho) :=
  integrable_coord_nnrealMap h₁ h₂
    (fst_fgmExpMeasure h₁ h₂ hrho)
    (snd_fgmExpMeasure h₁ h₂ hrho)
    (ae_nonneg_fgmExpMeasure lam₁ lam₂ rho) i

/-- The first coordinate mean of `fgmExpNNRealMeasure` is `lam₁⁻¹`. -/
theorem integral_coord_zero_fgmExpNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ x : Fin 2 → ℝ≥0, (x 0 : ℝ) ∂fgmExpNNRealMeasure lam₁ lam₂ rho = lam₁⁻¹ :=
  integral_coord_zero_nnrealMap h₁ (fst_fgmExpMeasure h₁ h₂ hrho)
    (ae_nonneg_fgmExpMeasure lam₁ lam₂ rho)

/-- The second coordinate mean of `fgmExpNNRealMeasure` is `lam₂⁻¹`. -/
theorem integral_coord_one_fgmExpNNRealMeasure {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ x : Fin 2 → ℝ≥0, (x 1 : ℝ) ∂fgmExpNNRealMeasure lam₁ lam₂ rho = lam₂⁻¹ :=
  integral_coord_one_nnrealMap h₂ (snd_fgmExpMeasure h₁ h₂ hrho)
    (ae_nonneg_fgmExpMeasure lam₁ lam₂ rho)

/-- `fgmExpNNRealMeasure` assigns probability `0` to the origin `{0}`. -/
theorem probReal_fgmExpNNRealMeasure_zero (lam₁ lam₂ rho : ℝ) :
    (fgmExpNNRealMeasure lam₁ lam₂ rho).real {0} = 0 :=
  probReal_nnrealMap_zero
    fun _ hp ↦ fgmExpDensity_eq_zero_of_not_mem hp

end FGMExponential

end Papers.arxiv_2606_31455
