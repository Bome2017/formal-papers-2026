module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Chang C. Y.
   Dorea, "Unified formulas for conditional quantities and transportation functionals",
   arXiv:2606.06346, https://arxiv.org/abs/2606.06346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2606_06346.MomentBounds

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Quantile Representations, Coupling Sandwiches, and Normalized Dependence Coefficient

Formalization of the second half of Section 4.1 (`\label{Moment bounds via coupling functionals}`,
lines 1992–2284) of Vila, Nakano, and Dorea (*Unified formulas for conditional quantities and
transportation functionals*, `arXiv:2606.06346`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.06346»`:

* `wassersteinEDist_rpow_eq_lintegral_quantile_sub`,
  `wassersteinDist_rpow_eq_quantile_sub`,
  `upperWassersteinEDist_rpow_eq_lintegral_quantile_sub_one_sub`,
  `wassersteinEDist_one_eq_lintegral_cdf_sub`,
  `wassersteinDist_one_eq_integral_abs_cdf_sub`,
  `upperWassersteinDist_one_eq_integral_one_sub_abs_cdf_add`,
  `wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow_of_hasLaw`:
  quantile representations (`1 ≤ r`), `L¹` CDF/survival formulas, and transportation sandwiches.
* `quantile_bernoulliMeasure_one_zero`,
  `wassersteinDist_rpow_bernoulliMeasure`,
  `upperWassersteinDist_rpow_bernoulliMeasure`,
  `integral_rpow_abs_sub_bernoulliMeasure_bounds`,
  `integral_rpow_abs_sub_bernoulliMeasure_two_tenths_six_tenths`: Bernoulli
  quantile/transportation formulas and explicit `p = 2/10`, `q = 6/10` bounds.
* `transportDependenceCoeff`, `transportDependenceCoeffRV`,
  `transportDependenceCoeff_mem_Icc`,
  `integral_rpow_abs_sub_eq_convex_comb`,
  `transportDependenceCoeff_eq_zero_iff`,
  `transportDependenceCoeff_eq_one_iff`,
  `transportDependenceCoeff_eq_half_iff`,
  `transportDependenceCoeff_lt_half_iff`,
  `half_lt_transportDependenceCoeff_iff`,
  `witness_bernoulli_half_transportDependenceCoeff`,
  `witness_bernoulli_bivariateGiniIndex`,
  `witness_exp_bivariateGiniIndex`: normalized dependence coefficient `\rho_r`,
  characterizations, and joint non-vacuity witnesses.

## Source correspondence

* `On_conditional_expectations.tex` (`arXiv:2606.06346`),
  Section 4.1 (`\label{Moment bounds via coupling functionals}`, L1992–2284):
  * Theorems `\label{Wasserstein distance}` & `\label{Wasserstein distance-1}` and Proposition
    `\label{bounds-expectation-1}` (L1992–2126): `wassersteinEDist_rpow_eq_lintegral_quantile_sub`,
    `upperWassersteinEDist_rpow_eq_lintegral_quantile_sub_one_sub`,
    `wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow_of_hasLaw`.
  * Example 2 & `\eqref{rho}` (L2132–2283): `quantile_bernoulliMeasure_one_zero`,
    `wassersteinDist_rpow_bernoulliMeasure`, `upperWassersteinDist_rpow_bernoulliMeasure`,
    `transportDependenceCoeff`, `transportDependenceCoeffRV`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2606_06346

private lemma isCoupling_map_prodMk_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {μ ν : Measure ℝ} (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    TauCeti.IsCoupling (P.map fun ω ↦ (X ω, Y ω)) μ ν where
  fst_eq := by
    rw [Measure.fst,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]
    exact hX.map_eq
  snd_eq := by
    rw [Measure.snd,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]
    exact hY.map_eq

private lemma integral_fst_snd_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) :
    (∫ z : ℝ × ℝ, z.1 ∂π) = (∫ x : ℝ, x ∂μ) ∧ (∫ z : ℝ × ℝ, z.2 ∂π) = ∫ y : ℝ, y ∂ν :=
  ⟨by rw [← hπ.fst_eq, Measure.fst]; exact (integral_map measurable_fst.aemeasurable
      aestronglyMeasurable_id).symm,
    by rw [← hπ.snd_eq, Measure.snd]; exact (integral_map measurable_snd.aemeasurable
      aestronglyMeasurable_id).symm⟩

private lemma integrable_fst_snd_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable Prod.fst π ∧ Integrable Prod.snd π :=
  ⟨(integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by rwa [← Measure.fst, hπ.fst_eq]),
    (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by rwa [← Measure.snd, hπ.snd_eq])⟩

/-! ### 4. Quantile and `L¹` Representations and Coupling Sandwich (`\label{Wasserstein distance}`,
`\label{Wasserstein distance-1}`, `\label{bounds-expectation-1}`) -/

section TransportationIdentities

/-- **Theorem `\label{Wasserstein distance}` (unconditional `ℝ≥0∞` quantile representation)**:
for every `1 ≤ r` and probability measures `μ, ν` on `ℝ`,
`TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ^ r =
∫⁻ u in Ioo 0 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r`, deduced from
`lintegral_quantile_enorm_sub_rpow_le_of_hasLaw` and the comonotone coupling. -/
theorem wassersteinEDist_rpow_eq_lintegral_quantile_sub {r : ℝ} (hr : 1 ≤ r)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ^ r =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r := by
  have hr0 : 0 < r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  refine le_antisymm ?_ ?_
  · have hq := μ.isCoupling_quantileCoupling ν
    have hpow := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp0
      ENNReal.ofReal_ne_top hq
    rw [ENNReal.toReal_ofReal hr0.le] at hpow
    refine hpow.trans_eq ?_
    rw [Measure.quantileCoupling_def, lintegral_map (measurable_edist.pow_const r) (by fun_prop)]
    exact lintegral_congr fun u ↦ by simp [eDist_eq_eNorm_sub]
  · have hle : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r) ^ (1 / r) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν := by
      refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
      have _ := hπ.isProbabilityMeasure
      have hX : HasLaw Prod.fst μ π := ⟨measurable_fst.aemeasurable, hπ.fst_eq⟩
      have hY : HasLaw Prod.snd ν π := ⟨measurable_snd.aemeasurable, hπ.snd_eq⟩
      have hbd := (lintegral_quantile_enorm_sub_rpow_le_of_hasLaw hX hY hr).1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        measurable_edist.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
      refine ENNReal.rpow_le_rpow (hbd.trans_eq ?_) (by positivity)
      exact lintegral_congr fun z ↦ by simp [eDist_eq_eNorm_sub]
    calc (∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r)
        = ((∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ r) ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ^ r :=
          ENNReal.rpow_le_rpow hle hr0.le

/-- **Theorem `\label{Wasserstein distance}` (Bochner quantile representation)**: for `1 ≤ r`
and probability measures `μ, ν` in `L^r`,
`wassersteinDist r μ ν ^ r = ∫ u in 0..1, |μ.quantile u - ν.quantile u| ^ r`. -/
theorem wassersteinDist_rpow_eq_quantile_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    wassersteinDist r μ ν ^ r = ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r := by
  rw [wassersteinDist_def]
  exact wassersteinDist_rpow_eq_intervalIntegral_quantile_sub hr hμ hν

/-- **Theorem `\label{Wasserstein distance-1}` (unconditional `ℝ≥0∞` quantile representation)**:
for every `1 ≤ r` and probability measures `μ, ν` on `ℝ`,
`upperWassersteinEDist (ENNReal.ofReal r) μ ν ^ r =
∫⁻ u in Ioo 0 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r`, deduced from
`lintegral_quantile_enorm_sub_rpow_le_of_hasLaw` and the antithetic coupling. -/
theorem upperWassersteinEDist_rpow_eq_lintegral_quantile_sub_one_sub {r : ℝ} (hr : 1 ≤ r)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    upperWassersteinEDist (ENNReal.ofReal r) μ ν ^ r =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r := by
  have hr0 : 0 < r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  refine le_antisymm ?_ ?_
  · have hle : upperWassersteinEDist (ENNReal.ofReal r) μ ν ≤
        (∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r) ^ (1 / r) := by
      refine upperWassersteinEDist_le fun π hπ ↦ ?_
      have _ := hπ.isProbabilityMeasure
      have hX : HasLaw Prod.fst μ π := ⟨measurable_fst.aemeasurable, hπ.fst_eq⟩
      have hY : HasLaw Prod.snd ν π := ⟨measurable_snd.aemeasurable, hπ.snd_eq⟩
      have hbd := (lintegral_quantile_enorm_sub_rpow_le_of_hasLaw hX hY hr).2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        measurable_edist.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
      refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) hbd) (by positivity)
      exact lintegral_congr fun z ↦ by simp [eDist_eq_eNorm_sub]
    calc upperWassersteinEDist (ENNReal.ofReal r) μ ν ^ r
        ≤ ((∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r) ^ (1 / r)) ^ r :=
          ENNReal.rpow_le_rpow hle hr0.le
      _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  · have ha := μ.isCoupling_antitheticCoupling ν
    have hha := le_upperWassersteinEDist ha (ENNReal.ofReal r)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      measurable_edist.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le] at hha
    simp only [eNorm_eq_self] at hha
    have hpow := ENNReal.rpow_le_rpow hha hr0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hpow
    refine le_trans ?_ hpow
    rw [Measure.antitheticCoupling_def, lintegral_map (measurable_edist.pow_const r) (by fun_prop)]
    exact le_of_eq (lintegral_congr fun u ↦ by simp [eDist_eq_eNorm_sub])

/-- Unconditional `L¹` CDF representation for `TauCeti.wassersteinEDist 1`. -/
theorem wassersteinEDist_one_eq_lintegral_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν = ∫⁻ t, ‖cdf μ t - cdf ν t‖ₑ :=
  TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν

/-- Unconditional `L¹` survival representation for `TauCeti.wassersteinEDist 1`. -/
theorem wassersteinEDist_one_eq_lintegral_survival_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν = ∫⁻ t, ‖(1 - cdf μ t) - (1 - cdf ν t)‖ₑ := by
  rw [wassersteinEDist_one_eq_lintegral_cdf_sub]
  exact lintegral_congr fun t ↦ by
    rw [show (1 - cdf μ t) - (1 - cdf ν t) = -(cdf μ t - cdf ν t) by ring, eNorm_neg]

/-- Unconditional `L¹` survival representation for `upperWassersteinEDist 1`. -/
theorem upperWassersteinEDist_one_eq_lintegral_one_sub_survival (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    upperWassersteinEDist 1 μ ν =
      ∫⁻ t, ENNReal.ofReal (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  rw [upperWassersteinEDist_one_eq_lintegral_one_sub_cdf_add]
  exact lintegral_congr fun t ↦ by
    rw [show (1 - cdf μ t) + (1 - cdf ν t) - 1 = -(cdf μ t + cdf ν t - 1) by ring, abs_neg]

/-- Bochner `L¹` CDF representation for `wassersteinDist 1`. -/
theorem wassersteinDist_one_eq_integral_abs_cdf_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    wassersteinDist 1 μ ν = ∫ t, |cdf μ t - cdf ν t| := by
  have hμ1 : MemLp id (ENNReal.ofReal 1) μ := by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hν1 : MemLp id (ENNReal.ofReal 1) ν := by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have h := wassersteinDist_rpow_eq_quantile_sub le_rfl hμ1 hν1
  simp only [Real.rpow_one] at h
  exact h.trans (intervalIntegral_abs_quantile_sub_eq_integral_abs_cdf_sub hμ hν)

/-- Bochner `L¹` survival representation for `wassersteinDist 1`. -/
theorem wassersteinDist_one_eq_integral_abs_survival_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    wassersteinDist 1 μ ν = ∫ t, |(1 - cdf μ t) - (1 - cdf ν t)| := by
  rw [wassersteinDist_one_eq_integral_abs_cdf_sub hμ hν]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; rw [show (1 - cdf μ t) - (1 - cdf ν t) = -(cdf μ t - cdf ν t) by ring, abs_neg])

/-- Bochner `L¹` CDF representation for `upperWassersteinDist 1`. -/
theorem upperWassersteinDist_one_eq_integral_one_sub_abs_cdf_add {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    upperWassersteinDist 1 μ ν = ∫ t, (1 - |cdf μ t + cdf ν t - 1|) := by
  have hμ1 : MemLp id (ENNReal.ofReal 1) μ := by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hν1 : MemLp id (ENNReal.ofReal 1) ν := by rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have h := upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub le_rfl hμ1 hν1
  simp only [Real.rpow_one] at h
  exact h.trans (intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_cdf_add hμ hν)

/-- Bochner `L¹` survival representation for `upperWassersteinDist 1`. -/
theorem upperWassersteinDist_one_eq_integral_one_sub_abs_survival {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    upperWassersteinDist 1 μ ν = ∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  rw [upperWassersteinDist_one_eq_integral_one_sub_abs_cdf_add hμ hν]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; rw [show (1 - cdf μ t) + (1 - cdf ν t) - 1 = -(cdf μ t + cdf ν t - 1) by ring,
      abs_neg])

/-- **Proposition `\label{bounds-expectation-1}` (coupling Bochner form)**: for `1 ≤ r` and any
coupling `π` of `μ, ν` in `L^r`,
`wassersteinDist r μ ν ^ r ≤ ∫ z, |z.1 - z.2| ^ r ∂π ≤ upperWassersteinDist r μ ν ^ r`. -/
theorem wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ}
    (hr : 1 ≤ r) (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν) :
    wassersteinDist r μ ν ^ r ≤ (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) ∧
      (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) ≤ upperWassersteinDist r μ ν ^ r := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  have hX : HasLaw Prod.fst μ π := ⟨measurable_fst.aemeasurable, hπ.fst_eq⟩
  have hY : HasLaw Prod.snd ν π := ⟨measurable_snd.aemeasurable, hπ.snd_eq⟩
  have hq := integral_quantile_rpow_abs_sub_le_of_hasLaw hX hY hr (hX.memLp hμ) (hY.memLp hν)
  rwa [← wassersteinDist_rpow_eq_quantile_sub hr hμ hν,
    ← upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub hr hμ hν] at hq

/-- **Proposition `\label{bounds-expectation-1}` (random-variable Bochner form)**: for `1 ≤ r`
and random variables `X, Y` in `L^r(P)` with laws `μ, ν`,
`wassersteinDist r μ ν ^ r ≤ ∫ ω, |X ω - Y ω| ^ r ∂P ≤ upperWassersteinDist r μ ν ^ r`. -/
theorem wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow_of_hasLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) {r : ℝ} (hr : 1 ≤ r)
    (hXLp : MemLp X (ENNReal.ofReal r) P) (hYLp : MemLp Y (ENNReal.ofReal r) P) :
    wassersteinDist r μ ν ^ r ≤ (∫ ω, |X ω - Y ω| ^ r ∂P) ∧
      (∫ ω, |X ω - Y ω| ^ r ∂P) ≤ upperWassersteinDist r μ ν ^ r := by
  have _ := hX.isProbabilityMeasure_iff.mp inferInstance
  have _ := hY.isProbabilityMeasure_iff.mp inferInstance
  have hμ := hX.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hXLp
  have hν := hY.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mpr hYLp
  have hq := integral_quantile_rpow_abs_sub_le_of_hasLaw hX hY hr hXLp hYLp
  rwa [← wassersteinDist_rpow_eq_quantile_sub hr hμ hν,
    ← upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub hr hμ hν] at hq

/-- **Proposition `\label{bounds-expectation-1}` (unconditional `ℝ≥0∞` form)**: for every `1 ≤ r`
and random variables `X, Y` with laws `μ, ν`,
`TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ^ r ≤ ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P ≤
upperWassersteinEDist (ENNReal.ofReal r) μ ν ^ r`. -/
theorem wassersteinEDist_rpow_le_lintegral_le_upperWassersteinEDist_rpow_of_hasLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) {r : ℝ} (hr : 1 ≤ r) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ^ r ≤ (∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P) ∧
      (∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P) ≤ upperWassersteinEDist (ENNReal.ofReal r) μ ν ^ r := by
  have _ := hX.isProbabilityMeasure_iff.mp inferInstance
  have _ := hY.isProbabilityMeasure_iff.mp inferInstance
  have hq := lintegral_quantile_enorm_sub_rpow_le_of_hasLaw hX hY hr
  rwa [← wassersteinEDist_rpow_eq_lintegral_quantile_sub hr μ ν,
    ← upperWassersteinEDist_rpow_eq_lintegral_quantile_sub_one_sub hr μ ν] at hq

end TransportationIdentities

/-! ### 5. Bernoulli Example (Example 2, L2132–2198) -/

section BernoulliExample

/-- Cumulative distribution function of the real Bernoulli law `Ber((1 : ℝ), 0, p)`. -/
theorem cdf_bernoulliMeasure_one_zero (p : I) (x : ℝ) :
    cdf Ber((1 : ℝ), 0, p) x = if x < 0 then 0 else if x < 1 then 1 - (p : ℝ) else 1 := by
  rw [cdf_eq_real]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p measurableSet_Iic
      (by simp; linarith) (by simp [hx0])]
    simp [hx0]
  · rcases lt_or_ge x 1 with hx1 | hx1
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem p measurableSet_Iic
        (by simp [hx1]) (by simp [hx0])]
      simp [not_lt.mpr hx0, hx1]
    · rw [bernoulliMeasure_real_apply_of_mem_of_mem p measurableSet_Iic
        (by simp [hx1]) (by simp; linarith)]
      simp [not_lt.mpr hx0, not_lt.mpr hx1]

/-- Exact quantile formula for `Ber((1 : ℝ), 0, p)` when `0 < (p : ℝ) < 1` and `u ∈ Ioo 0 1`
(Example 2, L2140–2152). -/
theorem quantile_bernoulliMeasure_one_zero {p : I} (hp1 : (p : ℝ) < 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Ber((1 : ℝ), 0, p).quantile u = if u ≤ 1 - (p : ℝ) then 0 else 1 := by
  by_cases hu : u ≤ 1 - (p : ℝ)
  · rw [ite_eq_left hu]
    refine le_antisymm ((Measure.quantile_le_iff _ hu0 hu1).mpr ?_) ?_
    · rw [cdf_bernoulliMeasure_one_zero]; norm_num [hu]
    · by_contra! hlt
      have hc : cdf Ber((1 : ℝ), 0, p) (Ber((1 : ℝ), 0, p).quantile u) = 0 := by
        rw [cdf_bernoulliMeasure_one_zero]; simp [hlt]
      exact hu0.not_ge (hc ▸ Measure.le_cdf_quantile _ hu1)
  · push Not at hu
    rw [ite_eq_right (not_le.mpr hu)]
    refine le_antisymm ((Measure.quantile_le_iff _ hu0 hu1).mpr ?_) ?_
    · rw [cdf_bernoulliMeasure_one_zero]; norm_num [hu1.le]
    · by_contra! hlt
      have hc : cdf Ber((1 : ℝ), 0, p) (Ber((1 : ℝ), 0, p).quantile u) ≤ 1 - (p : ℝ) := by
        rw [cdf_bernoulliMeasure_one_zero]
        split_ifs <;> linarith [p.2.1, hp1]
      exact hu.not_ge ((Measure.le_cdf_quantile _ hu1).trans hc)

private lemma ae_mem_zero_one_bernoulliMeasure (p : I) :
    ∀ᵐ x ∂Ber((1 : ℝ), 0, p), x ∈ ({0, 1} : Set ℝ) := by
  rw [ae_iff, show {x : ℝ | x ∉ ({0, 1} : Set ℝ)} = ({0, 1} : Set ℝ)ᶜ from rfl,
    bernoulliMeasure_apply_of_notMem_of_notMem p
      (MeasurableSet.insert (measurableSet_singleton 1) 0).compl] <;> simp

/-- Every real Bernoulli law `Ber((1 : ℝ), 0, p)` belongs to `L^q` for every `q : ℝ≥0∞`. -/
theorem memLp_id_bernoulliMeasure (p : I) (q : ℝ≥0∞) :
    MemLp id q Ber((1 : ℝ), 0, p) :=
  MemLp.of_bound aestronglyMeasurable_id 1
    ((ae_mem_zero_one_bernoulliMeasure p).mono fun x hx ↦ by
      rcases hx with rfl | rfl <;> norm_num)

private lemma integral_unitUniform_indicator_Ioc (a b : ℝ) :
    ∫ u, (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u ∂unitUniformMeasure =
      max 0 (min 1 b - max 0 a) := by
  rw [integral_unitUniformMeasure, intervalIntegral.integral_of_le zero_le_one,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    setIntegral_const, smul_eq_mul, mul_one, Set.Ioc_inter_Ioc,
    Real.volume_real_Ioc, max_comm, min_comm b 1, max_comm a 0]

/-- Exact lower transportation functional `wassersteinDist r Ber(1, 0, p) Ber(1, 0, q) ^ r = q - p`
for `0 < p ≤ q < 1` and `1 ≤ r` (Example 2, L2155–2162). -/
theorem wassersteinDist_rpow_bernoulliMeasure {p q : I} (hp : 0 < (p : ℝ))
    (hpq : (p : ℝ) ≤ (q : ℝ)) (hq : (q : ℝ) < 1) {r : ℝ} (hr : 1 ≤ r) :
    wassersteinDist r Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) ^ r = (q : ℝ) - p := by
  have hp1 : (p : ℝ) < 1 := hpq.trans_lt hq
  rw [wassersteinDist_rpow_eq_quantile_sub hr
    (memLp_id_bernoulliMeasure p _) (memLp_id_bernoulliMeasure q _),
    ← integral_unitUniformMeasure]
  have hae : (fun u : ℝ ↦ |Ber((1 : ℝ), 0, p).quantile u - Ber((1 : ℝ), 0, q).quantile u| ^ r)
      =ᵐ[unitUniformMeasure]
      (Set.Ioc (1 - (q : ℝ)) (1 - (p : ℝ))).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    rw [quantile_bernoulliMeasure_one_zero hp1 hu.1 hu.2,
      quantile_bernoulliMeasure_one_zero hq hu.1 hu.2]
    rcases le_or_gt u (1 - (q : ℝ)) with huq | hqu
    · simp [huq, show u ≤ 1 - (p : ℝ) by linarith, Real.zero_rpow (by linarith : r ≠ 0),
        not_lt.mpr huq]
    · rcases le_or_gt u (1 - (p : ℝ)) with hup | hpu
      · simp [not_le.mpr hqu, hup, Real.one_rpow, hqu]
      · simp [not_le.mpr hqu, not_le.mpr hpu, Real.zero_rpow (by linarith : r ≠ 0)]
  rw [integral_congr_ae hae, integral_unitUniform_indicator_Ioc,
    min_eq_right (by linarith [hp.le]), max_eq_right (a := 0) (b := 1 - (q : ℝ))
      (by linarith [hq.le]), max_eq_right (by linarith)]
  ring

/-- Exact upper transportation functional
`upperWassersteinDist r Ber(1, 0, p) Ber(1, 0, q) ^ r = min (p + q) (2 - (p + q))`
for `0 < p ≤ q < 1` and `1 ≤ r` (Example 2, L2164–2174). -/
theorem upperWassersteinDist_rpow_bernoulliMeasure {p q : I} (hp : 0 < (p : ℝ))
    (hpq : (p : ℝ) ≤ (q : ℝ)) (hq : (q : ℝ) < 1) {r : ℝ} (hr : 1 ≤ r) :
    upperWassersteinDist r Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) ^ r =
      min ((p : ℝ) + q) (2 - ((p : ℝ) + q)) := by
  have hp1 : (p : ℝ) < 1 := hpq.trans_lt hq
  have hq0 : 0 < (q : ℝ) := hp.trans_le hpq
  rw [upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub hr
    (memLp_id_bernoulliMeasure p _) (memLp_id_bernoulliMeasure q _),
    ← integral_unitUniformMeasure]
  have hae : (fun u : ℝ ↦ |Ber((1 : ℝ), 0, p).quantile u -
      Ber((1 : ℝ), 0, q).quantile (1 - u)| ^ r) =ᵐ[unitUniformMeasure]
      fun u ↦ (Set.Ioc (0 : ℝ) (min (q : ℝ) (1 - p))).indicator (fun _ ↦ (1 : ℝ)) u +
        (Set.Ioc (max (q : ℝ) (1 - p)) 1).indicator (fun _ ↦ (1 : ℝ)) u := by
    have hnot_q : ∀ᵐ u ∂unitUniformMeasure, u ≠ (q : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_mem_Ioo_unitUniformMeasure, hnot_q] with u hu huq
    rw [quantile_bernoulliMeasure_one_zero hp1 hu.1 hu.2,
      quantile_bernoulliMeasure_one_zero hq (by linarith [hu.2]) (by linarith [hu.1])]
    rcases le_or_gt ((p : ℝ) + q) 1 with hpq1 | hpq1
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rcases lt_or_gt_of_ne huq with hlt | hgt
      · simp [show u ≤ 1 - (p : ℝ) by linarith, show ¬ (1 - u ≤ 1 - (q : ℝ)) by linarith,
          hu.1, hlt.le, show u ∉ Set.Ioc (1 - (p : ℝ)) 1 from fun h ↦ by linarith [h.1],
          Real.one_rpow]
      · rcases le_or_gt u (1 - (p : ℝ)) with hup | hpu
        · simp [hup, show 1 - u ≤ 1 - (q : ℝ) by linarith,
            show u ∉ Set.Ioc 0 (q : ℝ) from fun h ↦ by linarith [h.2],
            show u ∉ Set.Ioc (1 - (p : ℝ)) 1 from fun h ↦ by linarith [h.1],
            Real.zero_rpow (by linarith : r ≠ 0)]
        · simp [not_le.mpr hpu, show 1 - u ≤ 1 - (q : ℝ) by linarith,
            show u ∉ Set.Ioc 0 (q : ℝ) from fun h ↦ by linarith [h.2],
            hpu, hu.2.le, Real.one_rpow]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rcases le_or_gt u (1 - (p : ℝ)) with hup | hpu
      · simp [hup, show ¬ (1 - u ≤ 1 - (q : ℝ)) by linarith, hu.1,
          show u ∉ Set.Ioc (q : ℝ) 1 from fun h ↦ by linarith [h.1], Real.one_rpow]
      · rcases lt_or_gt_of_ne huq with hlt | hgt
        · simp [not_le.mpr hpu, show ¬ (1 - u ≤ 1 - (q : ℝ)) by linarith,
            show u ∉ Set.Ioc 0 (1 - (p : ℝ)) from fun h ↦ by linarith [h.2],
            show u ∉ Set.Ioc (q : ℝ) 1 from fun h ↦ by linarith [h.1],
            Real.zero_rpow (by linarith : r ≠ 0)]
        · simp [not_le.mpr hpu, show 1 - u ≤ 1 - (q : ℝ) by linarith,
            show u ∉ Set.Ioc 0 (1 - (p : ℝ)) from fun h ↦ by linarith [h.2],
            hgt, hu.2.le, Real.one_rpow]
  rw [integral_congr_ae hae,
    integral_add ((integrable_const 1).indicator measurableSet_Ioc)
      ((integrable_const 1).indicator measurableSet_Ioc),
    integral_unitUniform_indicator_Ioc, integral_unitUniform_indicator_Ioc,
    min_eq_right (le_trans (min_le_left _ _) hq.le), max_eq_right le_rfl, sub_zero,
    max_eq_right (le_min hq0.le (by linarith [hp1.le])), min_eq_right le_rfl,
    max_eq_right (le_max_of_le_left hq0.le),
    max_eq_right (sub_nonneg.mpr (max_le hq.le (by linarith [hp.le])))]
  rcases le_or_gt ((p : ℝ) + q) 1 with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-- Exact coupling moment bounds for `Ber((1 : ℝ), 0, p)` and `Ber((1 : ℝ), 0, q)` when
`0 < p ≤ q < 1` and `1 ≤ r` (Example 2, L2176–2186). -/
theorem integral_rpow_abs_sub_bernoulliMeasure_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {p q : I}
    (hp : 0 < (p : ℝ)) (hpq : (p : ℝ) ≤ (q : ℝ)) (hq : (q : ℝ) < 1)
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) (hY : HasLaw Y Ber((1 : ℝ), 0, q) P)
    {r : ℝ} (hr : 1 ≤ r) :
    (q : ℝ) - p ≤ (∫ ω, |X ω - Y ω| ^ r ∂P) ∧
      (∫ ω, |X ω - Y ω| ^ r ∂P) ≤ min ((p : ℝ) + q) (2 - ((p : ℝ) + q)) := by
  have hXLp : MemLp X (ENNReal.ofReal r) P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
      (hX.map_eq.symm ▸ memLp_id_bernoulliMeasure p _)
  have hYLp : MemLp Y (ENNReal.ofReal r) P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mp
      (hY.map_eq.symm ▸ memLp_id_bernoulliMeasure q _)
  have hbd := wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow_of_hasLaw
    hX hY hr hXLp hYLp
  rwa [wassersteinDist_rpow_bernoulliMeasure hp hpq hq hr,
    upperWassersteinDist_rpow_bernoulliMeasure hp hpq hq hr] at hbd

/-- Concrete Bernoulli example `p = 2 / 10`, `q = 6 / 10`: for any coupling `(X, Y)` of
`Ber(1, 0, 2/10)` and `Ber(1, 0, 6/10)` and every `1 ≤ r`, `4 / 10 ≤ ∫ |X - Y|^r ≤ 8 / 10`
(Example 2, L2188–2195). -/
theorem integral_rpow_abs_sub_bernoulliMeasure_two_tenths_six_tenths {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : HasLaw X Ber((1 : ℝ), 0, ⟨2 / 10, by norm_num, by norm_num⟩) P)
    (hY : HasLaw Y Ber((1 : ℝ), 0, ⟨6 / 10, by norm_num, by norm_num⟩) P)
    {r : ℝ} (hr : 1 ≤ r) :
    (4 / 10 : ℝ) ≤ (∫ ω, |X ω - Y ω| ^ r ∂P) ∧
      (∫ ω, |X ω - Y ω| ^ r ∂P) ≤ (8 / 10 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := integral_rpow_abs_sub_bernoulliMeasure_bounds
    (by norm_num) (by norm_num) (by norm_num) hX hY hr
  exact ⟨by linarith, (hhi.trans (min_le_left _ _)).trans (by norm_num)⟩

end BernoulliExample

/-! ### 6. Transportation Dependence Coefficient `\rho_r` (`\eqref{rho}` & Remark, L2201–2283) -/

section DependenceCoefficient

/-- **Normalized transportation dependence coefficient** `\rho_r(π)` (`\eqref{rho}`, L2208–2215):
measures the relative position of `∫ z, |z.1 - z.2| ^ r ∂π` between
`wassersteinDist r π.fst π.snd ^ r` and `upperWassersteinDist r π.fst π.snd ^ r`. -/
def transportDependenceCoeff (r : ℝ) (π : Measure (ℝ × ℝ)) : ℝ :=
  ((∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) - wassersteinDist r π.fst π.snd ^ r) /
    (upperWassersteinDist r π.fst π.snd ^ r - wassersteinDist r π.fst π.snd ^ r)

/-- Definitional unfolding of `ProbabilityTheory.transportDependenceCoeff`. -/
theorem transportDependenceCoeff_def (r : ℝ) (π : Measure (ℝ × ℝ)) :
    transportDependenceCoeff r π =
      ((∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) - wassersteinDist r π.fst π.snd ^ r) /
        (upperWassersteinDist r π.fst π.snd ^ r - wassersteinDist r π.fst π.snd ^ r) := (rfl)

private lemma integral_rpow_abs_sub_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (r : ℝ) :
    (∫ ω, |X ω - Y ω| ^ r ∂P) = ∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂(P.map fun ω ↦ (X ω, Y ω)) := by
  have hf : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r)
      (P.map fun ω ↦ (X ω, Y ω)) :=
    ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
      r).aestronglyMeasurable
  exact (integral_map (hX.prodMk hY) hf).symm

/-- Coordinate-swap invariance of `ProbabilityTheory.transportDependenceCoeff`. -/
theorem transportDependenceCoeff_map_swap (r : ℝ) (π : Measure (ℝ × ℝ)) :
    transportDependenceCoeff r (π.map Prod.swap) = transportDependenceCoeff r π := by
  have hfst : (π.map Prod.swap).fst = π.snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have hsnd : (π.map Prod.swap).snd = π.fst := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; rfl
  have hint : (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂(π.map Prod.swap)) =
      ∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π := by
    rw [show (Prod.swap : ℝ × ℝ → ℝ × ℝ) = fun ω ↦ (ω.2, ω.1) from rfl,
      ← integral_rpow_abs_sub_map measurable_snd.aemeasurable measurable_fst.aemeasurable r]
    exact integral_congr_ae (ae_of_all _ fun z : ℝ × ℝ ↦ by dsimp only; rw [abs_sub_comm])
  rw [transportDependenceCoeff_def, transportDependenceCoeff_def, hfst, hsnd, hint,
    wassersteinDist_comm r π.snd π.fst, upperWassersteinDist_comm r π.snd π.fst]

/-- Random-variable **normalized transportation dependence coefficient**
`transportDependenceCoeffRV r P X Y` (`\eqref{rho}`, L2208–2215). -/
def transportDependenceCoeffRV {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (P : Measure Ω)
    (X Y : Ω → ℝ) : ℝ :=
  ((∫ ω, |X ω - Y ω| ^ r ∂P) - wassersteinDist r (P.map X) (P.map Y) ^ r) /
    (upperWassersteinDist r (P.map X) (P.map Y) ^ r -
      wassersteinDist r (P.map X) (P.map Y) ^ r)

/-- Definitional unfolding of `ProbabilityTheory.transportDependenceCoeffRV`. -/
theorem transportDependenceCoeffRV_def {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (P : Measure Ω)
    (X Y : Ω → ℝ) :
    transportDependenceCoeffRV r P X Y =
      ((∫ ω, |X ω - Y ω| ^ r ∂P) - wassersteinDist r (P.map X) (P.map Y) ^ r) /
        (upperWassersteinDist r (P.map X) (P.map Y) ^ r -
          wassersteinDist r (P.map X) (P.map Y) ^ r) := (rfl)

/-- Symmetry of `ProbabilityTheory.transportDependenceCoeffRV`. -/
theorem transportDependenceCoeffRV_comm {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (P : Measure Ω)
    (X Y : Ω → ℝ) :
    transportDependenceCoeffRV r P X Y = transportDependenceCoeffRV r P Y X := by
  have hint : (∫ ω, |X ω - Y ω| ^ r ∂P) = ∫ ω, |Y ω - X ω| ^ r ∂P :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [abs_sub_comm])
  rw [transportDependenceCoeffRV_def, transportDependenceCoeffRV_def, hint,
    wassersteinDist_comm r (P.map X) (P.map Y), upperWassersteinDist_comm r (P.map X) (P.map Y)]

/-- Bridge from `transportDependenceCoeffRV` to `transportDependenceCoeff` of the joint law. -/
theorem transportDependenceCoeffRV_eq_map {Ω : Type*} [MeasurableSpace Ω] {r : ℝ}
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    transportDependenceCoeffRV r P X Y =
      transportDependenceCoeff r (P.map fun ω ↦ (X ω, Y ω)) := by
  have hcoup := isCoupling_map_prodMk_of_hasLaw (⟨hX, rfl⟩ : HasLaw X (P.map X) P)
    (⟨hY, rfl⟩ : HasLaw Y (P.map Y) P)
  rw [transportDependenceCoeffRV_def, transportDependenceCoeff_def, hcoup.fst_eq, hcoup.snd_eq,
    integral_rpow_abs_sub_map hX hY r]

private lemma rpow_sub_pos_of_lt {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    0 < b ^ r - a ^ r :=
  sub_pos.mpr (Real.rpow_lt_rpow ha hab hr)

/-- Range `[0, 1]` of `transportDependenceCoeff r π` (`\eqref{rho}`, L2208–2215). -/
theorem transportDependenceCoeff_mem_Icc {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    transportDependenceCoeff r π ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow hπ hr hμ hν
  have hden : 0 < upperWassersteinDist r μ ν ^ r - wassersteinDist r μ ν ^ r :=
    rpow_sub_pos_of_lt (by linarith) (wassersteinDist_nonneg r μ ν) hlt
  rw [transportDependenceCoeff_def, hπ.fst_eq, hπ.snd_eq]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_one hden).mpr (sub_le_sub_right hhi _)⟩

/-- Convex-combination identity (`L2218–2226`):
`∫ z, |z.1 - z.2| ^ r ∂π = (1 - ρ_r) * W_r^r + ρ_r * \overline{W}_r^r`. -/
theorem integral_rpow_abs_sub_eq_convex_comb {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 0 < r)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) =
      (1 - transportDependenceCoeff r π) * wassersteinDist r μ ν ^ r +
        transportDependenceCoeff r π * upperWassersteinDist r μ ν ^ r := by
  have hden : upperWassersteinDist r μ ν ^ r - wassersteinDist r μ ν ^ r ≠ 0 :=
    (rpow_sub_pos_of_lt hr (wassersteinDist_nonneg r μ ν) hlt).ne'
  rw [transportDependenceCoeff_def, hπ.fst_eq, hπ.snd_eq]
  field_simp [hden]
  ring

/-- `transportDependenceCoeff r π = 0` iff `π` attains `W_r^r` (Remark, L2281–2283). -/
theorem transportDependenceCoeff_eq_zero_iff {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 0 < r)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    transportDependenceCoeff r π = 0 ↔
      (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) = wassersteinDist r μ ν ^ r := by
  have hden := (rpow_sub_pos_of_lt hr (wassersteinDist_nonneg r μ ν) hlt).ne'
  rw [transportDependenceCoeff_def, hπ.fst_eq, hπ.snd_eq, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hden, Or.inl⟩

/-- `transportDependenceCoeff r π = 1` iff `π` attains `\overline{W}_r^r` (Remark, L2281–2283). -/
theorem transportDependenceCoeff_eq_one_iff {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 0 < r)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    transportDependenceCoeff r π = 1 ↔
      (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) = upperWassersteinDist r μ ν ^ r := by
  have hden := (rpow_sub_pos_of_lt hr (wassersteinDist_nonneg r μ ν) hlt).ne'
  rw [transportDependenceCoeff_def, hπ.fst_eq, hπ.snd_eq, div_eq_one_iff_eq hden]
  constructor <;> intro h <;> linarith

/-- `transportDependenceCoeff r π = 1 / 2` iff `∫ |z.1 - z.2|^r ∂π` is the midpoint
`(W_r^r + \overline{W}_r^r) / 2` (Remark, L2281–2283). -/
theorem transportDependenceCoeff_eq_half_iff {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 0 < r)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    transportDependenceCoeff r π = 1 / 2 ↔
      (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) =
        (wassersteinDist r μ ν ^ r + upperWassersteinDist r μ ν ^ r) / 2 := by
  have hden := (rpow_sub_pos_of_lt hr (wassersteinDist_nonneg r μ ν) hlt).ne'
  rw [transportDependenceCoeff_def, hπ.fst_eq, hπ.snd_eq, div_eq_div_iff hden two_ne_zero]
  constructor <;> intro h <;> linarith

/-- `transportDependenceCoeff r π < 1 / 2` iff `∫ |z.1 - z.2|^r ∂π` is strictly closer to `W_r^r`
than to `\overline{W}_r^r` (Remark, L2282–2283). -/
theorem transportDependenceCoeff_lt_half_iff {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    transportDependenceCoeff r π < 1 / 2 ↔
      |(∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) - wassersteinDist r μ ν ^ r| <
        |upperWassersteinDist r μ ν ^ r - (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π)| := by
  obtain ⟨hlo, hhi⟩ := wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow hπ hr hμ hν
  have hden := rpow_sub_pos_of_lt (by linarith : 0 < r) (wassersteinDist_nonneg r μ ν) hlt
  rw [transportDependenceCoeff_def, hπ.fst_eq, hπ.snd_eq, div_lt_iff₀ hden,
    abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg (sub_nonneg.mpr hhi)]
  constructor <;> intro h <;> linarith

/-- `1 / 2 < transportDependenceCoeff r π` iff `∫ |z.1 - z.2|^r ∂π` is strictly closer to
`\overline{W}_r^r` than to `W_r^r` (Remark, L2282–2283). -/
theorem half_lt_transportDependenceCoeff_iff {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    1 / 2 < transportDependenceCoeff r π ↔
      |upperWassersteinDist r μ ν ^ r - (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π)| <
        |(∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) - wassersteinDist r μ ν ^ r| := by
  obtain ⟨hlo, hhi⟩ := wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow hπ hr hμ hν
  have hden := rpow_sub_pos_of_lt (by linarith : 0 < r) (wassersteinDist_nonneg r μ ν) hlt
  rw [transportDependenceCoeff_def, hπ.fst_eq, hπ.snd_eq, lt_div_iff₀ hden,
    abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg (sub_nonneg.mpr hhi)]
  constructor <;> intro h <;> linarith

/-- Random-variable range `[0, 1]` and convex-combination identity for
`transportDependenceCoeffRV`. -/
theorem transportDependenceCoeffRV_mem_Icc_and_convex_comb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) {r : ℝ} (hr : 1 ≤ r)
    (hXLp : MemLp X (ENNReal.ofReal r) P) (hYLp : MemLp Y (ENNReal.ofReal r) P)
    (hlt : wassersteinDist r μ ν < upperWassersteinDist r μ ν) :
    transportDependenceCoeffRV r P X Y ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ ω, |X ω - Y ω| ^ r ∂P) =
        (1 - transportDependenceCoeffRV r P X Y) * wassersteinDist r μ ν ^ r +
          transportDependenceCoeffRV r P X Y * upperWassersteinDist r μ ν ^ r := by
  have _ := hX.isProbabilityMeasure_iff.mp inferInstance
  have hμ := hX.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hXLp
  have hν := hY.map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mpr hYLp
  have hcoup := isCoupling_map_prodMk_of_hasLaw hX hY
  rw [transportDependenceCoeffRV_eq_map hX.aemeasurable hY.aemeasurable,
    integral_rpow_abs_sub_map hX.aemeasurable hY.aemeasurable r]
  exact ⟨transportDependenceCoeff_mem_Icc hcoup hr hμ hν hlt,
    integral_rpow_abs_sub_eq_convex_comb hcoup (by linarith) hlt⟩

end DependenceCoefficient

/-! ### 7. Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- **Joint Bernoulli witness for `transportDependenceCoeff`**: on independent
`Ber((1 : ℝ), 0, 1/2) × Ber((1 : ℝ), 0, 1/2)` at `r = 2`, `W_2 = 0 < 1 = \overline{W}_2`,
`ρ_2 = 1 / 2`, while comonotone and antithetic couplings achieve `ρ_2 = 0` and `ρ_2 = 1`. -/
theorem witness_bernoulli_half_transportDependenceCoeff :
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := Ber((1 : ℝ), 0, p)
    wassersteinDist 2 μ μ = 0 ∧ upperWassersteinDist 2 μ μ = 1 ∧
      wassersteinDist 2 μ μ < upperWassersteinDist 2 μ μ ∧
      transportDependenceCoeff 2 (μ.prod μ) = 1 / 2 ∧
      transportDependenceCoeff 2 (μ.quantileCoupling μ) = 0 ∧
      transportDependenceCoeff 2 (μ.antitheticCoupling μ) = 1 := by
  intro p μ
  have hw0 : wassersteinDist 2 μ μ = 0 := wassersteinDist_self 2 μ
  have hu_pow : upperWassersteinDist 2 μ μ ^ (2 : ℝ) = 1 := by
    have h := upperWassersteinDist_rpow_bernoulliMeasure (p := p) (q := p)
      (by norm_num [p]) le_rfl (by norm_num [p]) one_le_two
    rw [show (p : ℝ) + p = 1 by norm_num [p], show (2 : ℝ) - 1 = 1 by norm_num, min_self] at h
    exact h
  have hu1 : upperWassersteinDist 2 μ μ = 1 :=
    (sq_eq_one_iff.mp (by simpa [Real.rpow_two] using hu_pow)).resolve_right
      (by linarith [upperWassersteinDist_nonneg 2 μ μ])
  have hlt : wassersteinDist 2 μ μ < upperWassersteinDist 2 μ μ := by linarith
  have hind : (∫ z : ℝ × ℝ, |z.1 - z.2| ^ (2 : ℝ) ∂(μ.prod μ)) = 1 / 2 := by
    have hm := memLp_id_bernoulliMeasure p 2
    have hsub : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) 2 (μ.prod μ) :=
      ((hm.comp_measurePreserving (TauCeti.isCoupling_prod μ μ).measurePreserving_fst).sub
        (hm.comp_measurePreserving (TauCeti.isCoupling_prod μ μ).measurePreserving_snd)).congr_norm
        ((measurable_fst.sub measurable_snd).aestronglyMeasurable) (ae_of_all _ fun _ ↦ rfl)
    have hf : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ (2 : ℝ)) (μ.prod μ) := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    rw [MeasureTheory.integral_prod (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ (2 : ℝ)) hf]
    have h1 : ∀ x : ℝ, ∫ y, |x - y| ^ (2 : ℝ) ∂μ =
        (p : ℝ) • |x - 1| ^ (2 : ℝ) + (1 - (p : ℝ)) • |x - 0| ^ (2 : ℝ) := fun x ↦
      integral_bernoulliMeasure (1 : ℝ) 0 p (fun y ↦ |x - y| ^ (2 : ℝ))
    simp_rw [h1]; rw [show μ = Ber((1 : ℝ), 0, p) from rfl, integral_bernoulliMeasure]; norm_num [p]
  refine ⟨hw0, hu1, hlt, ?_, ?_, ?_⟩
  · rw [transportDependenceCoeff_eq_half_iff (TauCeti.isCoupling_prod μ μ) zero_lt_two hlt,
      hind, hw0, hu1]; norm_num
  · rw [transportDependenceCoeff_eq_zero_iff (μ.isCoupling_quantileCoupling μ) zero_lt_two hlt,
      integral_rpow_abs_sub_quantileCoupling, hw0]; simp
  · rw [transportDependenceCoeff_eq_one_iff (μ.isCoupling_antitheticCoupling μ) zero_lt_two hlt,
      integral_rpow_abs_sub_antitheticCoupling,
      ← upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub one_le_two
        (memLp_id_bernoulliMeasure p _) (memLp_id_bernoulliMeasure p _)]

/-- **Nonnegative Bernoulli witness for `bivariateGiniIndex`**: on independent
`Ber((1 : ℝ), 0, 1/2) × Ber((1 : ℝ), 0, 1/2)`, all hypotheses of
`bivariateGiniIndex_bounds_of_survival` hold with `bivariateGiniIndex = 1 / 2`. -/
theorem witness_bernoulli_bivariateGiniIndex :
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := Ber((1 : ℝ), 0, p)
    let π := μ.prod μ
    (0 ≤ᵐ[π] Prod.fst) ∧ (0 ≤ᵐ[π] Prod.snd) ∧
      0 < ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) ∧
      bivariateGmd π = 1 / 2 ∧ bivariateGiniIndex π = 1 / 2 ∧
      ((∫ t, |(1 - cdf μ t) - (1 - cdf μ t)|) /
          ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) ≤ bivariateGiniIndex π ∧
        bivariateGiniIndex π ≤
          (∫ t, (1 - |(1 - cdf μ t) + (1 - cdf μ t) - 1|)) /
            ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π)) := by
  intro p μ π
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := (ae_mem_zero_one_bernoulliMeasure p).mono fun x hx ↦ by
    rcases hx with rfl | rfl <;> norm_num
  have hcoup := TauCeti.isCoupling_prod μ μ
  have h1 : 0 ≤ᵐ[π] Prod.fst := hcoup.measurePreserving_fst.quasiMeasurePreserving.ae hμ_nn
  have h2 : 0 ≤ᵐ[π] Prod.snd := hcoup.measurePreserving_snd.quasiMeasurePreserving.ae hμ_nn
  have hmean : ∫ x : ℝ, x ∂μ = 1 / 2 := by
    rw [show μ = Ber((1 : ℝ), 0, p) from rfl, integral_bernoulliMeasure]; norm_num [p]
  obtain ⟨hfst_int, hsnd_int⟩ := integral_fst_snd_of_isCoupling hcoup
  rw [hmean] at hfst_int hsnd_int
  have hpos : 0 < ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) := by linarith
  have hm := integrable_bernoulliMeasure (1 : ℝ) 0 p id
  obtain ⟨hi1, hi2⟩ := integrable_fst_snd_of_isCoupling hcoup hm hm
  have hgmd : bivariateGmd π = 1 / 2 := by
    rw [bivariateGmd_def]
    have hf : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod μ) := (hi1.sub hi2).abs
    change (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ)) = 1 / 2
    rw [MeasureTheory.integral_prod (fun z : ℝ × ℝ ↦ |z.1 - z.2|) hf]
    have hinner : ∀ x : ℝ, ∫ y, |x - y| ∂μ = (p : ℝ) • |x - 1| + (1 - (p : ℝ)) • |x - 0| :=
      fun x ↦ integral_bernoulliMeasure (1 : ℝ) 0 p (fun y ↦ |x - y|)
    simp_rw [hinner]; rw [show μ = Ber((1 : ℝ), 0, p) from rfl, integral_bernoulliMeasure]
    norm_num [p]
  have hgini : bivariateGiniIndex π = 1 / 2 := by
    rw [bivariateGiniIndex_def, hgmd, hfst_int, hsnd_int]; norm_num
  exact ⟨h1, h2, hpos, hgmd, hgini,
    (bivariateGiniIndex_bounds_of_survival hcoup h1 h2 hm hm hpos).1⟩

/-- **Atomless nonnegative Exponential witness for `bivariateGiniIndex`**: on independent
`expMeasure 1 × expMeasure 1`, all hypotheses of `bivariateGiniIndex_bounds_of_survival` hold on an
unbounded continuous nonnegative law with `bivariateGmd = 1` and `bivariateGiniIndex = 1 / 2`. -/
theorem witness_exp_bivariateGiniIndex :
    let μ := expMeasure 1
    let π := μ.prod μ
    (0 ≤ᵐ[π] Prod.fst) ∧ (0 ≤ᵐ[π] Prod.snd) ∧
      0 < ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) ∧
      bivariateGmd π = 1 ∧ bivariateGiniIndex π = 1 / 2 ∧ bivariateGiniIndex π ∈ Set.Icc (0 : ℝ) 1 ∧
      ((∫ t, |(1 - cdf μ t) - (1 - cdf μ t)|) /
          ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) ≤ bivariateGiniIndex π ∧
        bivariateGiniIndex π ≤
          (∫ t, (1 - |(1 - cdf μ t) + (1 - cdf μ t) - 1|)) /
            ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π)) := by
  intro μ π
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have hcoup := TauCeti.isCoupling_prod μ μ
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  have h1 : 0 ≤ᵐ[π] Prod.fst := hcoup.measurePreserving_fst.quasiMeasurePreserving.ae hμ_nn
  have h2 : 0 ≤ᵐ[π] Prod.snd := hcoup.measurePreserving_snd.quasiMeasurePreserving.ae hμ_nn
  have hμ_int : Integrable id μ :=
    (TauCeti.Probability.integrable_pow_expMeasure (r := 1) zero_lt_one 1).congr
      (ae_of_all _ fun x ↦ pow_one x)
  have hmean : ∫ x : ℝ, x ∂μ = 1 := by
    rw [show μ = expMeasure 1 from rfl, TauCeti.Probability.integral_id_expMeasure zero_lt_one]
    norm_num
  obtain ⟨hfst_int, hsnd_int⟩ := integral_fst_snd_of_isCoupling hcoup
  rw [hmean] at hfst_int hsnd_int
  have hpos : 0 < ((∫ z : ℝ × ℝ, z.1 ∂π) + ∫ z : ℝ × ℝ, z.2 ∂π) := by linarith
  have hmap_min : π.map (fun z : ℝ × ℝ ↦ min z.1 z.2) = expMeasure (1 + 1) :=
    TauCeti.Probability.map_min_expMeasure zero_lt_one zero_lt_one
  have hmin_int : (∫ z : ℝ × ℝ, min z.1 z.2 ∂π) = 1 / 2 := by
    have hmap := integral_map (μ := π) (φ := fun z : ℝ × ℝ ↦ min z.1 z.2) (f := fun x : ℝ ↦ x)
      (measurable_fst.min measurable_snd).aemeasurable aestronglyMeasurable_id
    rw [← hmap, hmap_min, TauCeti.Probability.integral_id_expMeasure (by norm_num)]; norm_num
  obtain ⟨hi1, hi2⟩ := integrable_fst_snd_of_isCoupling hcoup hμ_int hμ_int
  have himin : Integrable (fun z : ℝ × ℝ ↦ min z.1 z.2) π := by
    refine (integrable_map_measure aestronglyMeasurable_id
      (measurable_fst.min measurable_snd).aemeasurable).mp ?_
    rw [hmap_min]
    exact (TauCeti.Probability.integrable_pow_expMeasure (by norm_num) 1).congr
      (ae_of_all _ fun x ↦ pow_one x)
  have hgmd : bivariateGmd π = 1 := by
    rw [bivariateGmd_def]
    have hfun : (fun z : ℝ × ℝ ↦ |z.1 - z.2|) =
        fun z ↦ (z.1 + z.2) - 2 * min z.1 z.2 := funext fun z ↦ by
      rcases le_total z.1 z.2 with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [hfun, integral_sub (f := fun z : ℝ × ℝ ↦ z.1 + z.2) (g := fun z ↦ 2 * min z.1 z.2)
        (hi1.add hi2) (himin.const_mul 2),
      integral_add (f := Prod.fst) (g := Prod.snd) hi1 hi2, integral_const_mul,
      hfst_int, hsnd_int, hmin_int]; norm_num
  have hgini : bivariateGiniIndex π = 1 / 2 := by
    rw [bivariateGiniIndex_def, hgmd, hfst_int, hsnd_int]; norm_num
  obtain ⟨hsurv, hmem⟩ := bivariateGiniIndex_bounds_of_survival hcoup h1 h2 hμ_int hμ_int hpos
  exact ⟨h1, h2, hpos, hgmd, hgini, hmem, hsurv⟩

end Witnesses

end Papers.arxiv_2606_06346
end
end
