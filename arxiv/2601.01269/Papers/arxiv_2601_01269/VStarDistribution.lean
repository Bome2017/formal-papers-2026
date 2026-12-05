module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerii Kremnev, "Critical volatility
   threshold for log-normal to power-law transition", arXiv:2601.01269 (v1),
   https://arxiv.org/abs/2601.01269. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianMillsRatio
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2601_01269.IteratedChainAndThreshold
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Selective Survival, Critical Threshold Drop, and the V* Power-Law Distribution (Sections 6.2–6.6)

Formalization of Sections 6.2–6.6 of Valerii Kremnev's *Critical Volatility Threshold for
Log-Normal to Power-Law Transition* (`arXiv:2601.01269v1`):

1. **Survival probability and multi-stage survival (Section 6.2)**: defines
   `survivalProb σ kTh = 1 - Φ(kTh / σ)`, proves `P(X ≥ kTh * w) = survivalProb σ kTh` for
   `X ~ N(0, (σw)²)`, and establishes `P(∀ i < n, X_i ≥ kTh * w_i) = p^n` for `n` independent
   stages.
2. **Conditional expected growth `β_eff` and threshold drop (Section 6.2 & 6.4)**: defines
   `betaEff σ kTh = σ * invMillsRatio (kTh / σ)`, proves `𝔼[X / w | X ≥ kTh * w] = betaEff σ kTh`
   (and `𝔼[max(X, 0) / w | X ≥ kTh * w] = betaEff σ kTh` when `kTh ≥ 0`), and establishes that
   as `kTh → 0⁺` the critical volatility drops discontinuously by a factor of `2` from
   `σ* = √(2π)` to `σ_th^* = √(π / 2)`.
3. **Critical curve and phase-space characterization (Sections 6.2 & 6.5)**: defines the parametric
   critical curve `(σ_crit(z), k_{th,crit}(z)) = (M(z), z * M(z))` on which `β_eff = 1`, proves
   strict monotonicity/antitonicity and the upper asymptote `k_{th,crit}(z) < 1`, and
   characterizes the subcritical (`β_eff < 1`), critical (`β_eff = 1`), and supercritical
   (`β_eff > 1`) regimes.
4. **The V* Distribution and Pareto tail equivalence (Sections 6.3 & 6.6)**: defines the power-law
   exponent `α = -log(p) / log(β_eff)`, proves `α > 0` in the supercritical regime (`β_eff > 1`),
   derives the exact power-law identity `p^(log v / log β_eff) = v^(-α)` matching
   `TauCeti.Probability.paretoMeasure 1 α` on `[1, ∞)`, and proves the formal separation between
   unconditional expectation divergence (`σ > √(2π)`) and power-law emergence (`β_eff > 1`).

## Main declarations

* `Papers.arxiv_2601_01269.survivalProb`: per-stage survival probability `1 - Φ(kTh / σ)`.
* `Papers.arxiv_2601_01269.measureReal_survive_stages`:
  `n`-stage i.i.d. survival probability `p^n`.
* `Papers.arxiv_2601_01269.betaEff`: conditional expected growth `σ * λ(kTh / σ)`.
* `Papers.arxiv_2601_01269.condIntegral_div_wealth_eq_betaEff`:
  `𝔼[X / w | X ≥ kTh * w] = betaEff σ kTh`.
* `Papers.arxiv_2601_01269.criticalVolatilityThreshold`: `σ_th^* = √(π / 2)`.
* `Papers.arxiv_2601_01269.criticalCurveSigma`, `Papers.arxiv_2601_01269.criticalCurveKTh`:
  parametric critical curve `β_eff = 1`.
* `Papers.arxiv_2601_01269.vStarExponent`: power-law exponent `α = -log(p) / log(β_eff)`.
* `Papers.arxiv_2601_01269.vStarTailProb_eq_rpow_neg_alpha`:
  `p^(log v / log β_eff) = v^(-α)`.
* `Papers.arxiv_2601_01269.vStarTailProb_eq_pareto_survival`: equivalence with
  `paretoMeasure 1 α` on `[1, ∞)`.

## Source correspondence

* `main.tex`:
  - Section 6.2 (`#survival-condition-and-power-law-emergence`): `survivalProb`,
    `measureReal_survive_single`, `measureReal_survive_stages`, `betaEff`,
    `condIntegral_div_wealth_eq_betaEff`, `criticalVolatilityThreshold`,
    `tendsto_betaEff_zero_threshold`, `criticalCurveSigma`, `criticalCurveKTh`,
    `betaEff_on_criticalCurve`.
  - Section 6.3 (`#the-v-distribution-critical-volatility-distribution`): `vStarExponent`,
    `vStarExponent_pos`, `vStarTailProb`, `vStarTailProb_eq_rpow_neg_alpha`,
    `vStarTailProb_at_stage_value`, `vStarTailProb_eq_pareto_survival`.
  - Section 6.4 (`#at-the-value-extending-to-negative-thresholds`):
    `condIntegral_rectified_div_wealth_eq_betaEff_of_nonneg`.
  - Section 6.5 (`#phase-space-characterization`): `strictMono_betaEff_right`,
    `one_lt_betaEff_iff_critSigma_lt`, `one_lt_betaEff_of_one_le_threshold`.
  - Section 6.6 (`#divergence-versus-power-law-the-role-of-selection`):
    `exists_supercritical_uncond_subcritical_vStar`,
    `exists_subcritical_uncond_supercritical_vStar`.

## Formalization notes

See `Papers/arxiv_2601_01269/README.md` (`## Formalization Notes`) and
`CriticalIntersectionAndExamples.lean` for the distinction between linear return `X / w` and
rectified payoff `max(X, 0) / w` when `kTh < 0` (Section 6.4).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_01269

/-! ### Section 6.2 & 6.4: Survival Probability, Conditional Growth, and Threshold Drop -/

section SurvivalAndConditionalGrowth

/-- **Section 6.2**: single-stage survival probability `p = 1 - Φ(kTh / σ)` for `σ > 0`. -/
def survivalProb (σ kTh : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) (kTh / σ)

/-- Definitional unfolding of `survivalProb`. -/
theorem survivalProb_def (σ kTh : ℝ) :
    survivalProb σ kTh = 1 - cdf (gaussianReal 0 1) (kTh / σ) := by
  unfold survivalProb
  rfl

/-- `survivalProb σ kTh = Φ(-kTh / σ)`. -/
theorem survivalProb_eq_cdf_neg (σ kTh : ℝ) :
    survivalProb σ kTh = cdf (gaussianReal 0 1) (-(kTh / σ)) := by
  rw [survivalProb_def, cdf_gaussianReal_zero_one_neg]

/-- `survivalProb σ kTh` is strictly positive for all `σ, kTh : ℝ`. -/
theorem survivalProb_pos (σ kTh : ℝ) : 0 < survivalProb σ kTh := by
  rw [survivalProb_def]
  exact one_sub_cdf_gaussianReal_pos (kTh / σ)

/-- `survivalProb σ kTh` is strictly less than `1` for all `σ, kTh : ℝ`. -/
theorem survivalProb_lt_one (σ kTh : ℝ) : survivalProb σ kTh < 1 := by
  rw [survivalProb_def]
  linarith [cdf_gaussianReal_pos 0 one_ne_zero (kTh / σ)]

/-- At zero threshold `kTh = 0`, `survivalProb σ 0 = 1 / 2`. -/
@[simp]
theorem survivalProb_zero_threshold (σ : ℝ) : survivalProb σ 0 = 1 / 2 := by
  rw [survivalProb_def, zero_div, cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- **Section 6.2 (single-stage survival)**: for `X ~ N(0, (σ * w)²)` with `σ > 0` and `w > 0`,
`P(X ≥ kTh * w) = 1 - Φ(kTh / σ) = survivalProb σ kTh`. -/
theorem measureReal_survive_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ w : ℝ} (hσ : 0 < σ) (hw : 0 < w)
    (hX : HasLaw X (gaussianReal 0 ⟨(σ * w) ^ 2, sq_nonneg (σ * w)⟩) P) (kTh : ℝ) :
    P.real {ω | kTh * w ≤ X ω} = survivalProb σ kTh := by
  let v : ℝ≥0 := ⟨(σ * w) ^ 2, sq_nonneg (σ * w)⟩
  have hv : v ≠ 0 := by
    intro h
    have : (σ * w) ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith [mul_pos hσ hw]
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hmeas : MeasurableSet (Set.Ici (kTh * w)) := measurableSet_Ici
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ kTh * w ≤ x) hmeas]
  change (gaussianReal 0 v).real (Set.Ici (kTh * w)) = survivalProb σ kTh
  have hunion : Set.Ici (kTh * w) = Set.Ioi (kTh * w) ∪ {kTh * w} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hsqrt : √(v : ℝ) = σ * w := Real.sqrt_sq (mul_pos hσ hw).le
  have hdiv : (0 - kTh * w) / (σ * w) = -(kTh / σ) := by
    field_simp [hσ.ne', hw.ne']
    ring
  rw [hunion,
    measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton _) (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  rw [← measureReal_def, measureReal_Ioi_gaussianReal_eq_cdf 0 hv (kTh * w), hsqrt, hdiv,
    survivalProb_eq_cdf_neg]

/-- **Section 6.2 (`n`-stage survival probability)**: for `n` independent standardized shocks
`Z_0, ..., Z_{n-1} ~ N(0, 1)`, the probability of surviving all `n` stages (`Z_i ≥ kTh / σ` for all
`i < n`) is `p^n`. -/
theorem measureReal_survive_stages {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) P) (hind : iIndepFun Z P)
    (σ kTh : ℝ) (n : ℕ) :
    P.real {ω | ∀ i ∈ Finset.range n, kTh / σ ≤ Z i ω} = (survivalProb σ kTh) ^ n := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hevent : {ω | ∀ i ∈ Finset.range n, kTh / σ ≤ Z i ω} =
      ⋂ i ∈ Finset.range n, Z i ⁻¹' Set.Ici (kTh / σ) := by
    ext ω
    simp
  have hprod : P (⋂ i ∈ Finset.range n, Z i ⁻¹' Set.Ici (kTh / σ)) =
      ∏ i ∈ Finset.range n, P (Z i ⁻¹' Set.Ici (kTh / σ)) :=
    hind.meas_biInter fun _ _ ↦ ⟨Set.Ici (kTh / σ), measurableSet_Ici, rfl⟩
  have hsingle : ∀ i : ℕ, P.real (Z i ⁻¹' Set.Ici (kTh / σ)) = survivalProb σ kTh := by
    intro i
    have hpre : P.real (Z i ⁻¹' Set.Ici (kTh / σ)) = P.real {ω | kTh / σ ≤ Z i ω} := rfl
    rw [hpre, (hZ i).measureReal_eq (p := fun x : ℝ ↦ kTh / σ ≤ x) measurableSet_Ici]
    change (gaussianReal 0 1).real (Set.Ici (kTh / σ)) = survivalProb σ kTh
    have hunion : Set.Ici (kTh / σ) = Set.Ioi (kTh / σ) ∪ {kTh / σ} := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    rw [hunion, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton _) (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
    rw [← measureReal_def, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (kTh / σ)]
    simp [survivalProb_eq_cdf_neg]
  rw [hevent, measureReal_def, hprod, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, hsingle, Finset.prod_const, Finset.card_range]

/-- **Section 6.2**: conditional expected wealth multiplier given survival
`β_eff = σ * φ(kTh / σ) / (1 - Φ(kTh / σ)) = σ * invMillsRatio (kTh / σ)`. -/
def betaEff (σ kTh : ℝ) : ℝ :=
  σ * invMillsRatio (kTh / σ)

/-- Definitional unfolding of `betaEff`. -/
theorem betaEff_def (σ kTh : ℝ) :
    betaEff σ kTh = σ * invMillsRatio (kTh / σ) := by
  unfold betaEff
  rfl

/-- Explicit PDF/CDF ratio form `β_eff = σ * φ(kTh / σ) / survivalProb σ kTh`. -/
theorem betaEff_eq_pdf_div_survival (σ kTh : ℝ) :
    betaEff σ kTh = σ * (gaussianPDFReal 0 1 (kTh / σ) / survivalProb σ kTh) := by
  rw [betaEff_def, invMillsRatio_def, survivalProb_def]

/-- For `σ > 0`, `betaEff σ kTh > 0`. -/
theorem betaEff_pos {σ : ℝ} (hσ : 0 < σ) (kTh : ℝ) : 0 < betaEff σ kTh := by
  rw [betaEff_def]
  exact mul_pos hσ (invMillsRatio_pos (kTh / σ))

/-- **Section 6.2 (Conditional growth identity)**: for `X ~ N(0, (σ * w)²)` with `σ > 0` and
`w > 0`, `𝔼[X / w | X ≥ kTh * w] = β_eff`. -/
theorem condIntegral_div_wealth_eq_betaEff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ w : ℝ} (hσ : 0 < σ) (hw : 0 < w)
    (hX : HasLaw X (gaussianReal 0 ⟨(σ * w) ^ 2, sq_nonneg (σ * w)⟩) P) (kTh : ℝ) :
    ∫ ω, X ω / w ∂(P[|{ω | kTh * w ≤ X ω}]) = betaEff σ kTh := by
  have hrew : (fun ω : Ω ↦ X ω / w) = fun ω : Ω ↦ w⁻¹ * X ω := by
    ext ω
    ring
  have hdiv : (kTh * w) / (σ * w) = kTh / σ := by
    field_simp [hσ.ne', hw.ne']
  rw [hrew, integral_const_mul,
    condIntegral_id_of_hasLaw_gaussianReal_zero_Ici (mul_pos hσ hw) hX (kTh * w), hdiv,
    betaEff_def]
  field_simp [hw.ne']

/-- **Section 6.2 & 6.4**: when `kTh ≥ 0` (`σ > 0`, `w > 0`), the conditional expectation of the
rectified return `max(X, 0) / w` given survival `{X ≥ kTh * w}` equals `β_eff`. -/
theorem condIntegral_rectified_div_wealth_eq_betaEff_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σ w kTh : ℝ} (hσ : 0 < σ) (hw : 0 < w) (hk : 0 ≤ kTh)
    (hX : HasLaw X (gaussianReal 0 ⟨(σ * w) ^ 2, sq_nonneg (σ * w)⟩) P) :
    ∫ ω, max (X ω) 0 / w ∂(P[|{ω | kTh * w ≤ X ω}]) = betaEff σ kTh := by
  have hrew : (fun ω : Ω ↦ max (X ω) 0 / w) = fun ω : Ω ↦ w⁻¹ * max (X ω) 0 := by
    ext ω
    ring
  have hdiv : (kTh * w) / (σ * w) = kTh / σ := by
    field_simp [hσ.ne', hw.ne']
  rw [hrew, integral_const_mul,
    condIntegral_max_zero_of_hasLaw_gaussianReal_Ici (mul_pos hσ hw) hX (kTh * w)]
  simp only [mul_nonneg hk hw.le, ↓reduceIte, zero_add, sub_zero, hdiv, betaEff_def]
  field_simp [hw.ne']

/-- **Section 6.2 & 6.8**: the threshold critical volatility `σ_th^* = √(π / 2)` as `kTh → 0⁺`. -/
def criticalVolatilityThreshold : ℝ := √(π / 2)

/-- Definitional unfolding of `criticalVolatilityThreshold`. -/
theorem criticalVolatilityThreshold_def : criticalVolatilityThreshold = √(π / 2) := by
  unfold criticalVolatilityThreshold
  rfl

/-- `criticalVolatilityThreshold` is strictly positive. -/
theorem criticalVolatilityThreshold_pos : 0 < criticalVolatilityThreshold := by
  rw [criticalVolatilityThreshold_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Section 6.8 ratio**: `σ* / σ_th^* = 2`, i.e., `√(2π) = 2 * √(π / 2)`. -/
theorem criticalVolatility_eq_two_mul_threshold :
    criticalVolatility = 2 * criticalVolatilityThreshold := by
  rw [criticalVolatility_def, criticalVolatilityThreshold_def, Real.sqrt_mul zero_le_two,
    Real.sqrt_div (by positivity)]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  nlinarith [h2]

/-- At `kTh = 0`, `betaEff σ 0 = σ / √(π / 2)`. -/
theorem betaEff_zero_threshold (σ : ℝ) :
    betaEff σ 0 = σ / criticalVolatilityThreshold := by
  rw [betaEff_def, zero_div, invMillsRatio_zero, criticalVolatilityThreshold_def,
    Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  field_simp

/-- Continuity limit `lim_{kTh → 0} β_eff(σ, kTh) = σ / √(π / 2)`. -/
theorem tendsto_betaEff_zero_threshold (σ : ℝ) :
    Tendsto (fun kTh : ℝ ↦ betaEff σ kTh) (𝓝 0) (𝓝 (σ / criticalVolatilityThreshold)) := by
  rw [← betaEff_zero_threshold σ]
  have hcont : Continuous (fun kTh : ℝ ↦ betaEff σ kTh) := by
    simp_rw [betaEff_def]
    exact continuous_const.mul (continuous_invMillsRatio.comp (continuous_id.div_const σ))
  exact hcont.continuousAt

/-- At `kTh = 0`, supercriticality `1 < β_eff` holds iff `σ > √(π / 2)`. -/
theorem one_lt_betaEff_zero_threshold_iff (σ : ℝ) :
    1 < betaEff σ 0 ↔ criticalVolatilityThreshold < σ := by
  rw [betaEff_zero_threshold, one_lt_div criticalVolatilityThreshold_pos]

/-- **Section 6.2 parametric critical curve** `σ_crit(z) = M(z) = (1 - Φ(z)) / φ(z)`. -/
def criticalCurveSigma (z : ℝ) : ℝ := millsRatio z

/-- Definitional unfolding of `criticalCurveSigma`. -/
theorem criticalCurveSigma_def (z : ℝ) : criticalCurveSigma z = millsRatio z := by
  unfold criticalCurveSigma
  rfl

/-- **Section 6.2 parametric critical curve** `k_{th,crit}(z) = z * M(z)`. -/
def criticalCurveKTh (z : ℝ) : ℝ := z * millsRatio z

/-- Definitional unfolding of `criticalCurveKTh`. -/
theorem criticalCurveKTh_def (z : ℝ) : criticalCurveKTh z = z * millsRatio z := by
  unfold criticalCurveKTh
  rfl

/-- Along `(σ_crit(z), k_{th,crit}(z))`, `k_{th,crit}(z) / σ_crit(z) = z` and `β_eff = 1`
for every `z : ℝ` (`Section 6.2`). -/
theorem betaEff_on_criticalCurve (z : ℝ) :
    0 < criticalCurveSigma z ∧
      criticalCurveKTh z / criticalCurveSigma z = z ∧
      betaEff (criticalCurveSigma z) (criticalCurveKTh z) = 1 := by
  rw [criticalCurveSigma_def, criticalCurveKTh_def]
  have hpos : 0 < millsRatio z := millsRatio_pos z
  have hdiv : z * millsRatio z / millsRatio z = z := by
    field_simp [hpos.ne']
  refine ⟨hpos, hdiv, ?_⟩
  rw [betaEff_def, hdiv, millsRatio_mul_invMillsRatio]

/-- At `z = 0`, the critical curve passes through `(√(π / 2), 0)`. -/
theorem criticalCurve_zero :
    criticalCurveSigma 0 = criticalVolatilityThreshold ∧ criticalCurveKTh 0 = 0 := by
  rw [criticalCurveSigma_def, criticalCurveKTh_def, criticalVolatilityThreshold_def]
  simp

/-- `criticalCurveSigma` is strictly decreasing: higher standardized threshold `z` lowers
critical volatility (`Section 6.2`). -/
theorem strictAnti_criticalCurveSigma : StrictAnti criticalCurveSigma := by
  have hfn : criticalCurveSigma = millsRatio := funext criticalCurveSigma_def
  rw [hfn]
  exact strictAnti_millsRatio

/-- `criticalCurveKTh` is strictly increasing on `ℝ` and strictly bounded above by `1`. -/
theorem strictMono_criticalCurveKTh : StrictMono criticalCurveKTh := by
  have hfn : criticalCurveKTh = fun z : ℝ ↦ z * millsRatio z := funext criticalCurveKTh_def
  rw [hfn]
  exact strictMono_mul_millsRatio

/-- Every point on the critical curve satisfies `k_{th,crit}(z) < 1` (`k^*_{\max} = 1`). -/
theorem criticalCurveKTh_lt_one (z : ℝ) : criticalCurveKTh z < 1 := by
  rw [criticalCurveKTh_def]
  exact mul_millsRatio_lt_one z

/-- As `z → +∞`, `criticalCurveKTh z → 1`. -/
theorem tendsto_criticalCurveKTh_atTop :
    Tendsto criticalCurveKTh atTop (𝓝 1) := by
  have hfn : criticalCurveKTh = fun z : ℝ ↦ z * millsRatio z := funext criticalCurveKTh_def
  rw [hfn]
  exact tendsto_mul_millsRatio_atTop

end SurvivalAndConditionalGrowth

/-! ### Section 6.3, 6.5 & 6.6: Phase Space, V* Power-Law Distribution, and Role of Selection -/

section VStarPowerLaw

/-- **Section 6.5**: for fixed `σ > 0`, `kTh ↦ betaEff σ kTh` is strictly increasing. -/
theorem strictMono_betaEff_right {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (fun kTh : ℝ ↦ betaEff σ kTh) := by
  intro a b hab
  dsimp only
  rw [betaEff_def, betaEff_def]
  exact mul_lt_mul_of_pos_left (strictMono_invMillsRatio ((div_lt_div_iff_of_pos_right hσ).mpr hab))
    hσ

/-- **Section 6.5**: along ray `kTh = z * σ`, `β_eff > 1 ↔ σ > σ_crit(z)`. -/
theorem one_lt_betaEff_iff_critSigma_lt {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    1 < betaEff σ (z * σ) ↔ criticalCurveSigma z < σ := by
  have hdiv : z * σ / σ = z := mul_div_cancel_right₀ z hσ.ne'
  rw [betaEff_def, hdiv, invMillsRatio_eq_inv_millsRatio, criticalCurveSigma_def,
    ← div_eq_mul_inv, one_lt_div (millsRatio_pos z)]

/-- **Section 6.5**: whenever `1 ≤ kTh` and `σ > 0`, `β_eff(σ, kTh) > 1` unconditionally
(every point above `kTh = 1` lies in the supercritical V* regime). -/
theorem one_lt_betaEff_of_one_le_threshold {σ kTh : ℝ} (hσ : 0 < σ) (hk : 1 ≤ kTh) :
    1 < betaEff σ kTh := by
  have h1 : kTh / σ < invMillsRatio (kTh / σ) := lt_invMillsRatio (kTh / σ)
  have h2 : kTh < σ * invMillsRatio (kTh / σ) := (div_lt_iff₀' hσ).mp h1
  rw [betaEff_def]
  linarith

/-- **Section 6.3**: the V* power-law exponent `α = -log(p) / log(β_eff)`. -/
def vStarExponent (σ kTh : ℝ) : ℝ :=
  -Real.log (survivalProb σ kTh) / Real.log (betaEff σ kTh)

/-- Definitional unfolding of `vStarExponent`. -/
theorem vStarExponent_def (σ kTh : ℝ) :
    vStarExponent σ kTh = -Real.log (survivalProb σ kTh) / Real.log (betaEff σ kTh) := by
  unfold vStarExponent
  rfl

/-- **Section 6.3 positivity of exponent**: in the supercritical regime (`β_eff > 1`),
the power-law exponent `α` is strictly positive (`α > 0`). -/
theorem vStarExponent_pos {σ kTh : ℝ} (hβ : 1 < betaEff σ kTh) :
    0 < vStarExponent σ kTh := by
  have hp_pos : 0 < survivalProb σ kTh := survivalProb_pos σ kTh
  have hp_lt : survivalProb σ kTh < 1 := survivalProb_lt_one σ kTh
  have hlogp : Real.log (survivalProb σ kTh) < 0 := Real.log_neg hp_pos hp_lt
  have hlogβ : 0 < Real.log (betaEff σ kTh) := Real.log_pos hβ
  rw [vStarExponent_def]
  exact div_pos (neg_pos.mpr hlogp) hlogβ

/-- **Section 6.3**: the V* survival tail function
`P(V > v) = (1 - Φ(kTh / σ))^(log v / log β_eff)`. -/
def vStarTailProb (σ kTh v : ℝ) : ℝ :=
  (survivalProb σ kTh) ^ (Real.log v / Real.log (betaEff σ kTh))

/-- Definitional unfolding of `vStarTailProb`. -/
theorem vStarTailProb_def (σ kTh v : ℝ) :
    vStarTailProb σ kTh v =
      (survivalProb σ kTh) ^ (Real.log v / Real.log (betaEff σ kTh)) := by
  unfold vStarTailProb
  rfl

/-- **Section 6.3 Power-Law Identity**: for `β_eff > 1` and `v > 0`,
`p^(log v / log β_eff) = v^(-α)` where `α = -log(p) / log(β_eff)`. -/
theorem vStarTailProb_eq_rpow_neg_alpha {σ kTh v : ℝ}
    (hβ : 1 < betaEff σ kTh) (hv : 0 < v) :
    vStarTailProb σ kTh v = v ^ (-vStarExponent σ kTh) := by
  have hp_pos : 0 < survivalProb σ kTh := survivalProb_pos σ kTh
  have hlogβ : Real.log (betaEff σ kTh) ≠ 0 := (Real.log_pos hβ).ne'
  rw [vStarTailProb_def, vStarExponent_def, Real.rpow_def_of_pos hp_pos,
    Real.rpow_def_of_pos hv]
  congr 1
  field_simp [hlogβ]

/-- At `v = β_eff ^ n` (`n : ℕ`), `vStarTailProb σ kTh (β_eff ^ n) = p ^ n` (`Section 6.3`). -/
theorem vStarTailProb_at_stage_value {σ kTh : ℝ}
    (hβ : 1 < betaEff σ kTh) (n : ℕ) :
    vStarTailProb σ kTh ((betaEff σ kTh) ^ n) = (survivalProb σ kTh) ^ n := by
  have hlogβ : Real.log (betaEff σ kTh) ≠ 0 := (Real.log_pos hβ).ne'
  rw [vStarTailProb_def, Real.log_pow, mul_div_cancel_right₀ _ hlogβ, Real.rpow_natCast]

/-- **Section 6.3 Pareto Equivalence**: on `[1, ∞)`, the V* survival function coincides with the
canonical Pareto survival function `1 - cdf (paretoMeasure 1 α) v`. -/
theorem vStarTailProb_eq_pareto_survival {σ kTh v : ℝ}
    (hβ : 1 < betaEff σ kTh) (hv : 1 ≤ v) :
    vStarTailProb σ kTh v = 1 - cdf (paretoMeasure 1 (vStarExponent σ kTh)) v := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hα : 0 < vStarExponent σ kTh := vStarExponent_pos hβ
  rw [vStarTailProb_eq_rpow_neg_alpha hβ hv_pos, cdf_paretoMeasure_eq zero_lt_one hα v]
  simp only [not_lt.mpr hv, ↓reduceIte, one_div, Real.inv_rpow hv_pos.le, Real.rpow_neg hv_pos.le]
  ring

/-- **Section 6.6 (Supercritical unconditional, subcritical V*)**: even above the unconditional
divergence threshold (`σ > √(2π)`), weak selection (`kTh < 0`) can yield `β_eff < 1`. -/
theorem exists_supercritical_uncond_subcritical_vStar :
    ∃ σ kTh : ℝ, criticalVolatility < σ ∧ 0 < betaEff σ kTh ∧ betaEff σ kTh < 1 := by
  refine ⟨3, -9, ?_, betaEff_pos (by norm_num) _, ?_⟩
  · rw [criticalVolatility_def, Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_four]
  · have hz : (-9 : ℝ) / 3 = -3 := by norm_num
    rw [betaEff_def, hz]
    have hcdf : 1 / 2 ≤ 1 - cdf (gaussianReal 0 1) (-3) := by
      rw [cdf_gaussianReal_zero_one_neg]
      have hmono : cdf (gaussianReal 0 1) 0 ≤ cdf (gaussianReal 0 1) 3 :=
        monotone_cdf _ (by norm_num)
      rw [cdf_gaussianReal_self 0 one_ne_zero] at hmono
      linarith
    have hpdf : gaussianPDFReal 0 1 (-3) < 1 / 6 := by
      rw [gaussianPDFReal_zero_one]
      have hexp : Real.exp (-((-3 : ℝ) ^ 2 / 2)) < 1 / 3 := by
        have h1 : Real.exp (9 / 2 : ℝ) > 3 := by
          have := Real.add_one_lt_exp (show (9 / 2 : ℝ) ≠ 0 by norm_num)
          linarith
        rw [show -((-3 : ℝ) ^ 2 / 2) = -(9 / 2 : ℝ) by ring, Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using h1)
      have hsqrt : (√(2 * π))⁻¹ < 1 / 2 := by
        refine inv_lt_of_inv_lt₀ (by norm_num) ?_
        have h4 : (2 : ℝ) < √(2 * π) := by
          rw [Real.lt_sqrt (by norm_num)]
          nlinarith [Real.pi_gt_three]
        simpa using h4
      have h16 : (√(2 * π))⁻¹ * Real.exp (-((-3 : ℝ) ^ 2 / 2)) < 1 / 6 := by
        nlinarith [hsqrt, hexp, inv_nonneg.mpr (Real.sqrt_nonneg (2 * π)),
          Real.exp_pos (-((-3 : ℝ) ^ 2 / 2))]
      linarith
    rw [invMillsRatio_def]
    have htail_pos : 0 < 1 - cdf (gaussianReal 0 1) (-3) := one_sub_cdf_gaussianReal_pos (-3)
    have hdiv_lt : gaussianPDFReal 0 1 (-3) / (1 - cdf (gaussianReal 0 1) (-3)) < 1 / 3 := by
      rw [div_lt_iff₀ htail_pos]
      linarith
    linarith

/-- **Section 6.6 (Subcritical unconditional, supercritical V*)**: below the unconditional
divergence threshold (`0 < σ < √(2π)`), sufficiently selective thresholds yield `β_eff > 1`. -/
theorem exists_subcritical_uncond_supercritical_vStar :
    ∃ σ kTh : ℝ, 0 < σ ∧ σ < criticalVolatility ∧ 1 < betaEff σ kTh := by
  refine ⟨2, 2, by norm_num, ?_, ?_⟩
  · rw [criticalVolatility_def, Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_three]
  · exact one_lt_betaEff_of_one_le_threshold (by norm_num) (by norm_num)

end VStarPowerLaw

end Papers.arxiv_2601_01269
