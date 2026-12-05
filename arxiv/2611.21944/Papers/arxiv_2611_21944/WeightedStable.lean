module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitris Bertsimas, Danique de Moor, Dick den Hertog, Federica Donnini, "Decision-Weighted Limit
Theorems: Less Conservative Robust Optimization", arXiv:2611.21944 (v2),
https://arxiv.org/abs/2611.21944v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2611_21944/README.md. -/

public import PaperLib.Optimization.Conic.PowerCone
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.Normed.Lp.PiLp
public import TauCeti.Probability.Distributions.Stable.Operations
public import TauCeti.Probability.Quantile

import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Decision-Weighted Stable Limit Theorems and Power-Cone Reformulations

This module formalizes Section 3 (`\label{sec:weighted stable limit thms}`, lines 369–419) of
Dimitris Bertsimas, Danique de Moor, Dick den Hertog, and Federica Donnini,
*Decision-Weighted Limit Theorems: Less Conservative Robust Optimization* (`arXiv:2611.21944v2`).

1. **Exact stability of decision-weighted sums**: For mutually independent standard symmetric
   `α`-stable random variables `Z j` (`1 < α < 2`) and weights `γ j * x j`, the weighted sum
   `∑ j, γ j * x j * Z j` is centered symmetric `α`-stable with scale
   `stableDiagScaleNorm α γ x = ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖`, and
   `∑ j, (μ j + γ j * Z j) * x j` has the corresponding shifted stable law.
2. **Symmetry and exact chance-constraint equivalence**: By symmetry of the standard symmetric
   `α`-stable law, its cdf at `0` equals `1 / 2` and its `(1 - ε)`-quantile is positive for
   `ε ∈ (0, 1 / 2)`. Consequently, the chance constraint `ℙ(aᵀ x ≤ b) ≥ 1 - ε` is equivalent to
   `μᵀ x + q_{1 - ε}^{(α)} * ‖Γ x‖_α ≤ b`.
3. **Convexity and 3D power-cone representation**: The deterministic feasible set is convex, and
   the canonical closed convex power cone `ProperCone.powerCone` yields an exact 3D power-cone
   epigraph reformulation of `μᵀ x + q * ‖Γ x‖_α ≤ b`.
4. **Domain-of-attraction asymptotic chance-constraint guarantee**: The ratio
   `stableWeightRatio α γ x = ‖Γ x‖_∞ / ‖Γ x‖_α` lies in `[n ^ (-α⁻¹), 1]`. Whenever the
   normalized weighted sum converges in distribution to a standard symmetric `α`-stable law, the
   deterministic power-cone constraint guarantees asymptotic satisfaction of the chance constraint
   at level `1 - ε`.
5. **Intended-domain witness**: Explicit construction of independent `3 / 2`-stable variables on
   `Fin 2 → ℝ` verifying non-vacuity of the chance-constraint equivalence and 3D power-cone
   reformulation.

## Main declarations

- `Papers.arxiv_2611_21944.stableDiagScaleNorm`,
  `Papers.arxiv_2611_21944.stableDiagScaleNorm_eq_rpow`
- `Papers.arxiv_2611_21944.hasLaw_weightedSum_stableMeasure`,
  `Papers.arxiv_2611_21944.hasLaw_weightedDot_stableMeasure`,
  `Papers.arxiv_2611_21944.hasLaw_weightedDot_map_stableMeasure`
- `Papers.arxiv_2611_21944.cdf_stableMeasure_zero_skew_zero`,
  `Papers.arxiv_2611_21944.quantile_stableMeasure_zero_skew_pos`,
  `Papers.arxiv_2611_21944.chanceConstraint_iff_powerNorm_of_stable`
- `Papers.arxiv_2611_21944.convex_weightedStableFeasible`,
  `Papers.arxiv_2611_21944.norm_toLp_le_iff_exists_powerCone`,
  `Papers.arxiv_2611_21944.mem_weightedStableFeasible_iff_powerCone`
- `Papers.arxiv_2611_21944.stableWeightRatio`,
  `Papers.arxiv_2611_21944.stableWeightRatio_le_one`,
  `Papers.arxiv_2611_21944.rpow_neg_inv_le_stableWeightRatio`,
  `Papers.arxiv_2611_21944.chanceConstraint_eventually_of_stableLimit`,
  `Papers.arxiv_2611_21944.chanceConstraint_and_powerCone_stableWitness`

## Source correspondence

Formalizes compiled Section 3 (`\label{sec:weighted stable limit thms}`, lines 369–419) of
`sn-article-12pages.tex` (`arXiv:2611.21944v2`):
- Lines 372–389 (stability of `∑ γ_j x_j Z_j` and `aᵀ x`):
  `Papers.arxiv_2611_21944.stableDiagScaleNorm`,
  `Papers.arxiv_2611_21944.stableDiagScaleNorm_eq_rpow`,
  `Papers.arxiv_2611_21944.hasLaw_weightedSum_stableMeasure`,
  `Papers.arxiv_2611_21944.hasLaw_weightedDot_stableMeasure`,
  `Papers.arxiv_2611_21944.hasLaw_weightedDot_map_stableMeasure`.
- Lines 390–405 (`\eqref{eq:chance constraint}`, `\eqref{eq:chance constraint eq}`, positivity of
  `q_{1 - ε}^{(α)}`): `Papers.arxiv_2611_21944.cdf_stableMeasure_zero_skew_zero`,
  `Papers.arxiv_2611_21944.quantile_stableMeasure_zero_skew_pos`,
  `Papers.arxiv_2611_21944.chanceConstraint_iff_powerNorm_of_stable`.
- Line 405 (convexity and power-cone epigraph reformulation via `ProperCone.powerCone`):
  `Papers.arxiv_2611_21944.convex_weightedStableFeasible`,
  `Papers.arxiv_2611_21944.norm_toLp_le_iff_exists_powerCone`,
  `Papers.arxiv_2611_21944.mem_weightedStableFeasible_iff_powerCone`.
- Lines 409–418 (domain-of-attraction limit and weight ratio `R_α(x) ∈ [n^{-1/α}, 1]`):
  `Papers.arxiv_2611_21944.stableWeightRatio`,
  `Papers.arxiv_2611_21944.stableWeightRatio_le_one`,
  `Papers.arxiv_2611_21944.rpow_neg_inv_le_stableWeightRatio`,
  `Papers.arxiv_2611_21944.chanceConstraint_eventually_of_stableLimit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2611_21944

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Exact stability of decision-weighted stable sums -/

/-- The decision-weighted `ℓ_α` scale norm `‖Γ x‖_α = ‖WithLp.toLp (ENNReal.ofReal α) (γ * x)‖`
for diagonal scale parameters `γ` and decision vector `x`. -/
noncomputable def stableDiagScaleNorm {n : ℕ} (α : ℝ) (γ x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖

/-- Definitional equality for `Papers.arxiv_2611_21944.stableDiagScaleNorm`. -/
lemma stableDiagScaleNorm_def {n : ℕ} (α : ℝ) (γ x : Fin n → ℝ) :
    stableDiagScaleNorm α γ x =
      ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ := by rfl

/-- The decision-weighted scale norm `Papers.arxiv_2611_21944.stableDiagScaleNorm` is
nonnegative. -/
lemma stableDiagScaleNorm_nonneg {n : ℕ} (α : ℝ) (γ x : Fin n → ℝ) :
    0 ≤ stableDiagScaleNorm α γ x :=
  PiLp.norm_nonneg' _

/-- For `1 ≤ α` (and indeed any `0 < α`), `Papers.arxiv_2611_21944.stableDiagScaleNorm α γ x`
equals `(∑ j, |γ j * x j| ^ α) ^ α⁻¹`. -/
theorem stableDiagScaleNorm_eq_rpow {n : ℕ} {α : ℝ} (hα : 1 ≤ α) (γ x : Fin n → ℝ) :
    stableDiagScaleNorm α γ x = (∑ j, |γ j * x j| ^ α) ^ α⁻¹ := by
  have hpos : 0 < (ENNReal.ofReal α).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith
  rw [stableDiagScaleNorm_def, PiLp.norm_eq_sum hpos, ENNReal.toReal_ofReal (by linarith)]
  simp [Real.norm_eq_abs]

private lemma stableDiagScaleNorm_rpow {n : ℕ} {α : ℝ} (hα : 1 ≤ α) (γ x : Fin n → ℝ) :
    (stableDiagScaleNorm α γ x) ^ α = ∑ j, |γ j * x j| ^ α := by
  rw [stableDiagScaleNorm_eq_rpow hα]
  exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (by linarith)

private lemma stableDiagScaleNorm_pos_of_ne_zero {n : ℕ} {α : ℝ} (hα : 1 < α)
    {γ x : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) (hx : x ≠ 0) :
    0 < stableDiagScaleNorm α γ x := by
  rw [stableDiagScaleNorm_eq_rpow hα.le]
  obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hterm : 0 < |γ j₀ * x j₀| ^ α :=
    Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero (hγ j₀).ne' hj₀)) α
  have hsum : 0 < ∑ j, |γ j * x j| ^ α :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun j ↦ |γ j * x j| ^ α)
        (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α) (Finset.mem_univ j₀))
  exact Real.rpow_pos_of_pos hsum α⁻¹

private lemma charFun_stableMeasure_zero_skew_zero_loc {α : ℝ} (hα : α ∈ Set.Ioc 0 2)
    (s : ℝ≥0) (t : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 s 0) t =
      Complex.exp ((-|(s : ℝ) * t| ^ α : ℝ) : ℂ) := by
  rw [TauCeti.Probability.charFun_stableMeasure hα (by simp)]
  have hψ : TauCeti.Probability.stableCharacteristicExponent α 0 ((s : ℝ) * t) =
      ((-|(s : ℝ) * t| ^ α : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [TauCeti.Probability.stableCharacteristicExponent_re hα.1.ne']
    · rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]
      simp
  rw [hψ]
  simp only [zero_mul, Complex.ofReal_zero, zero_add]

/-- A finite weighted sum `∑ j, γ j * x j * Z j` of mutually independent standard symmetric
`α`-stable random variables (`α ∈ (1, 2)`) has the centered symmetric `α`-stable law with scale
`stableDiagScaleNorm α γ x`. -/
theorem hasLaw_weightedSum_stableMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioo 1 2) (γ x : Fin n → ℝ)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ j, HasLaw (Z j) (TauCeti.Probability.stableMeasure α 0 1 0) P) :
    HasLaw (fun ω ↦ ∑ j, γ j * x j * Z j ω)
      (TauCeti.Probability.stableMeasure α 0
        ⟨stableDiagScaleNorm α γ x, stableDiagScaleNorm_nonneg α γ x⟩ 0) P := by
  have hα' : α ∈ Set.Ioc 0 2 := ⟨one_pos.trans hα.1, hα.2.le⟩
  let _ : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (α := α) (β := 0) hα'
    (by norm_num) ⟨stableDiagScaleNorm α γ x, stableDiagScaleNorm_nonneg α γ x⟩ 0
  have hmeas : ∀ j, AEMeasurable (fun ω ↦ γ j * x j * Z j ω) P := fun j ↦
    (hZ_law j).aemeasurable.const_mul _
  refine ⟨Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hmeas j, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  have hindep_w : iIndepFun (fun j ω ↦ γ j * x j * Z j ω) P :=
    hZ_indep.comp (fun j z ↦ γ j * x j * z) (fun j ↦ measurable_const.mul measurable_id)
  have hcf := congrFun (hindep_w.charFun_map_fun_sum_eq_prod hmeas) t
  simp only [Finset.prod_apply] at hcf
  rw [hcf, charFun_stableMeasure_zero_skew_zero_loc hα'
    (⟨stableDiagScaleNorm α γ x, stableDiagScaleNorm_nonneg α γ x⟩ : ℝ≥0) t]
  have hterm : ∀ j : Fin n,
      charFun (P.map (fun ω ↦ γ j * x j * Z j ω)) t =
        Complex.exp ((-|γ j * x j * t| ^ α : ℝ) : ℂ) := by
    intro j
    have haff : HasLaw (fun ω ↦ 0 + (γ j * x j) * Z j ω)
        (TauCeti.Probability.stableMeasure α (Real.sign (γ j * x j) * 0)
          (‖γ j * x j‖₊ * 1) (0 + (γ j * x j) * 0)) P :=
      TauCeti.Probability.hasLaw_affine_stableMeasure 0 (γ j * x j)
        (Or.inr ⟨⟨one_pos.trans hα.1, hα.2.le⟩, by simp⟩) (hZ_law j)
    have heq : (fun ω ↦ 0 + (γ j * x j) * Z j ω) = fun ω ↦ γ j * x j * Z j ω := by
      funext ω; ring
    rw [heq, mul_zero, mul_one, mul_zero, add_zero] at haff
    rw [haff.map_eq, charFun_stableMeasure_zero_skew_zero_loc hα']
    congr 2
    simp [Real.norm_eq_abs, abs_mul, mul_assoc]
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  norm_cast
  have hrpow : (stableDiagScaleNorm α γ x) ^ α = ∑ j, |γ j * x j| ^ α :=
    stableDiagScaleNorm_rpow hα.1.le γ x
  calc ∑ j : Fin n, -|γ j * x j * t| ^ α
      = -∑ j : Fin n, |γ j * x j * t| ^ α := by rw [Finset.sum_neg_distrib]
    _ = -∑ j : Fin n, (|γ j * x j| ^ α * |t| ^ α) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    _ = -((∑ j : Fin n, |γ j * x j| ^ α) * |t| ^ α) := by rw [← Finset.sum_mul]
    _ = -((stableDiagScaleNorm α γ x) ^ α * |t| ^ α) := by rw [hrpow]
    _ = -|stableDiagScaleNorm α γ x * t| ^ α := by
        rw [abs_mul, abs_of_nonneg (stableDiagScaleNorm_nonneg α γ x),
          Real.mul_rpow (stableDiagScaleNorm_nonneg α γ x) (abs_nonneg t)]

/-- For `a j ω = μ j + γ j * Z j ω` with `Z j` independent standard symmetric `α`-stable
(`α ∈ (1, 2)`), the inner product `∑ j, a j ω * x j` has the symmetric `α`-stable law with scale
`stableDiagScaleNorm α γ x` and location `∑ j, μ j * x j`. -/
theorem hasLaw_weightedDot_stableMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioo 1 2) (μ γ x : Fin n → ℝ)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ j, HasLaw (Z j) (TauCeti.Probability.stableMeasure α 0 1 0) P)
    {a : Fin n → Ω → ℝ} (ha : ∀ j ω, a j ω = μ j + γ j * Z j ω) :
    HasLaw (fun ω ↦ ∑ j, a j ω * x j)
      (TauCeti.Probability.stableMeasure α 0
        ⟨stableDiagScaleNorm α γ x, stableDiagScaleNorm_nonneg α γ x⟩ (∑ j, μ j * x j)) P := by
  let s : ℝ≥0 := ⟨stableDiagScaleNorm α γ x, stableDiagScaleNorm_nonneg α γ x⟩
  have hsum : HasLaw (fun ω ↦ ∑ j, γ j * x j * Z j ω)
      (TauCeti.Probability.stableMeasure α 0 s 0) P :=
    hasLaw_weightedSum_stableMeasure hα γ x hZ_indep hZ_law
  have haff := TauCeti.Probability.hasLaw_affine_stableMeasure (∑ j, μ j * x j) 1
    (Or.inl one_ne_zero) hsum
  have heq : (fun ω ↦ ∑ j, μ j * x j + 1 * ∑ j, γ j * x j * Z j ω) =
      fun ω ↦ ∑ j, a j ω * x j := by
    funext ω
    simp only [one_mul, ha, add_mul, Finset.sum_add_distrib]
    refine congrArg (∑ j, μ j * x j + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [heq] at haff
  simpa using haff

/-- The inner product `∑ j, a j ω * x j` also has law equal to the affine pushforward
`(stableMeasure α 0 1 0).map (fun z ↦ ∑ j, μ j * x j + stableDiagScaleNorm α γ x * z)`. -/
theorem hasLaw_weightedDot_map_stableMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioo 1 2) (μ γ x : Fin n → ℝ)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ j, HasLaw (Z j) (TauCeti.Probability.stableMeasure α 0 1 0) P)
    {a : Fin n → Ω → ℝ} (ha : ∀ j ω, a j ω = μ j + γ j * Z j ω) :
    HasLaw (fun ω ↦ ∑ j, a j ω * x j)
      ((TauCeti.Probability.stableMeasure α 0 1 0).map
        (fun z ↦ ∑ j, μ j * x j + stableDiagScaleNorm α γ x * z)) P := by
  have hlaw := hasLaw_weightedDot_stableMeasure hα μ γ x hZ_indep hZ_law ha
  let s : ℝ≥0 := ⟨stableDiagScaleNorm α γ x, stableDiagScaleNorm_nonneg α γ x⟩
  change HasLaw (fun ω ↦ ∑ j, a j ω * x j)
    ((TauCeti.Probability.stableMeasure α 0 1 0).map
      (fun z ↦ ∑ j, μ j * x j + (s : ℝ) * z)) P
  rwa [TauCeti.Probability.stableMeasure_one_zero_map_affine]

/-! ### Symmetry and exact chance-constraint equivalence -/

private lemma continuous_cdf_standardStable {α : ℝ} (hα : α ∈ Set.Ioc 0 2) :
    Continuous (cdf (TauCeti.Probability.stableMeasure α 0 1 0)) := by
  let ν := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) 1 0
  have _ : NullSingletonClass ν := by
    refine ⟨fun x ↦ ?_⟩
    have hwd : ν = volume.withDensity (TauCeti.Probability.stablePDF α 0 1 0) :=
      TauCeti.Probability.stableMeasure_eq_withDensity α 0 one_pos 0
    rw [hwd]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton x)
  exact Measure.continuous_cdf_of_noAtoms ν

private lemma strictMono_cdf_standardStable {α : ℝ} (hα : α ∈ Set.Ioc 0 2) :
    StrictMono (cdf (TauCeti.Probability.stableMeasure α 0 1 0)) := by
  let ν := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) 1 0
  have hmono := Measure.strictMonoOn_cdf_of_subset_support ν ordConnected_univ (by
    rw [TauCeti.Probability.support_stableMeasure_of_abs_lt_one hα (by norm_num) one_pos 0])
  exact fun _ _ hxy ↦ hmono (Set.mem_univ _) (Set.mem_univ _) hxy

private lemma quantile_standardStable_eq_iff {α u x : ℝ} (hα : α ∈ Set.Ioc 0 2)
    (hu : u ∈ Set.Ioo 0 1) :
    (TauCeti.Probability.stableMeasure α 0 1 0).quantile u = x ↔
      cdf (TauCeti.Probability.stableMeasure α 0 1 0) x = u := by
  let ν := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) 1 0
  simpa using Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn ν ordConnected_univ
    (ae_of_all _ Set.mem_univ) (continuous_cdf_standardStable hα)
    ((strictMono_cdf_standardStable hα).strictMonoOn _) hu

/-- By symmetry (`stableMeasure_map_neg`) and continuity of its cdf, the standard symmetric
`α`-stable law (`α ∈ (0, 2]`) has cumulative probability `1 / 2` at `0`. -/
theorem cdf_stableMeasure_zero_skew_zero {α : ℝ} (hα : α ∈ Set.Ioc 0 2) :
    cdf (TauCeti.Probability.stableMeasure α 0 1 0) 0 = 1 / 2 := by
  let ν := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) 1 0
  have hcont : Continuous (cdf ν) := continuous_cdf_standardStable hα
  have hzero : ν {0} = 0 :=
    (Measure.continuousAt_cdf_iff ν 0).mp hcont.continuousAt
  have hneg : ν.neg = ν := by
    rw [Measure.neg_def]
    simp [ν]
  have hcdf := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := ν) (x := 0)
    (by simpa using hzero)
  rw [hneg, neg_zero] at hcdf
  linarith

/-- For `α ∈ (0, 2]` and `ε ∈ (0, 1 / 2)`, the `(1 - ε)`-quantile of the standard symmetric
`α`-stable law is strictly positive. -/
theorem quantile_stableMeasure_zero_skew_pos {α ε : ℝ} (hα : α ∈ Set.Ioc 0 2)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    0 < (TauCeti.Probability.stableMeasure α 0 1 0).quantile (1 - ε) := by
  let ν := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα (by simp) 1 0
  have hhalf : ν.quantile (1 / 2) = 0 :=
    (quantile_standardStable_eq_iff hα ⟨by norm_num, by norm_num⟩).mpr
      (cdf_stableMeasure_zero_skew_zero hα)
  have hmono : StrictMonoOn ν.quantile (Set.Ioo 0 1) :=
    Measure.strictMonoOn_quantile ν (continuous_cdf_standardStable hα)
  conv_lhs => rw [← hhalf]
  exact hmono (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
    (show 1 - ε ∈ Set.Ioo 0 1 from ⟨by linarith [hε.2], by linarith [hε.1]⟩)
    (by linarith [hε.2])

/-- Exact deterministic equivalent of the chance constraint `ℙ(aᵀ x ≤ b) ≥ 1 - ε` when
`a j = μ j + γ j * Z j` with mutually independent standard symmetric `α`-stable variables
`Z j` (`α ∈ (1, 2)`) and `ε ∈ (0, 1 / 2)`. -/
theorem chanceConstraint_iff_powerNorm_of_stable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioo 1 2) (μ γ : Fin n → ℝ)
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ j, HasLaw (Z j) (TauCeti.Probability.stableMeasure α 0 1 0) P)
    {a : Fin n → Ω → ℝ} (ha : ∀ j ω, a j ω = μ j + γ j * Z j ω)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) (x : Fin n → ℝ) (b : ℝ) :
    1 - ε ≤ P.real {ω | ∑ j, a j ω * x j ≤ b} ↔
      ∑ j, μ j * x j +
        (TauCeti.Probability.stableMeasure α 0 1 0).quantile (1 - ε) *
          ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ ≤ b := by
  have hα' : α ∈ Set.Ioc 0 2 := ⟨one_pos.trans hα.1, hα.2.le⟩
  let _ : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let ν := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα' (by simp) 1 0
  let m : ℝ := ∑ j, μ j * x j
  let s : ℝ := stableDiagScaleNorm α γ x
  have hs0 : 0 ≤ s := stableDiagScaleNorm_nonneg α γ x
  have hlaw := hasLaw_weightedDot_map_stableMeasure hα μ γ x hZ_indep hZ_law ha
  have hpre : P.real {ω | ∑ j, a j ω * x j ≤ b} =
      (ν.map (fun z ↦ m + s * z)).real (Set.Iic b) := by
    change P.real ((fun ω ↦ ∑ j, a j ω * x j) ⁻¹' Set.Iic b) = _
    rw [← Measure.cdf_map P (fun ω ↦ ∑ j, a j ω * x j) hlaw.aemeasurable b,
      hlaw.map_eq, cdf_eq_real]
  rw [hpre]
  rcases hs0.eq_or_lt with hs_eq | hs_pos
  · have hs_zero : s = 0 := hs_eq.symm
    have hmap_const : ν.map (fun z ↦ m + s * z) = Measure.dirac m := by
      rw [hs_zero, show (fun z : ℝ ↦ m + 0 * z) = fun _ ↦ m from by funext _; ring,
        Measure.map_const, measure_univ, one_smul]
    rw [hmap_const, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    change (if m ∈ Set.Iic b then (1 : ℝ≥0∞) else 0).toReal ≥ 1 - ε ↔
      m + ν.quantile (1 - ε) * s ≤ b
    by_cases hmb : m ≤ b
    · simp only [Set.mem_Iic, hmb, ↓reduceIte, ENNReal.toReal_one, hs_zero, mul_zero, add_zero,
        iff_true]
      linarith [hε.1]
    · simp only [Set.mem_Iic, hmb, ↓reduceIte, ENNReal.toReal_zero, hs_zero, mul_zero, add_zero,
        iff_false]
      linarith [hε.2]
  · have hmap_cdf : (ν.map (fun z ↦ m + s * z)).real (Set.Iic b) = cdf ν ((b - m) / s) := by
      rw [← cdf_eq_real, Measure.cdf_map ν (fun z ↦ m + s * z) (by fun_prop) b, cdf_eq_real]
      congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun h ↦ (le_div_iff₀ hs_pos).mpr (by linarith),
        fun h ↦ by linarith [(le_div_iff₀ hs_pos).mp h]⟩
    rw [hmap_cdf, ← Measure.quantile_le_iff ν (by linarith [hε.2]) (by linarith [hε.1])]
    change ν.quantile (1 - ε) ≤ (b - m) / s ↔ m + ν.quantile (1 - ε) * s ≤ b
    rw [le_div_iff₀ hs_pos]
    constructor <;> intro h <;> linarith

/-! ### Convexity and 3D power-cone representation -/

/-- The deterministic weighted-stable feasible set
`{x | μᵀ x + q * ‖Γ x‖_α ≤ b}` is convex whenever `1 < α` and `0 ≤ q`. -/
theorem convex_weightedStableFeasible {n : ℕ} {α : ℝ} (hα : 1 < α)
    (μ γ : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q) (b : ℝ) :
    Convex ℝ {x : Fin n → ℝ |
      ∑ j, μ j * x j +
        q * ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ ≤ b} := by
  have hp : Fact (1 ≤ ENNReal.ofReal α) := ⟨ENNReal.one_le_ofReal.mpr hα.le⟩
  intro x hx y hy c d hc hd hcd
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hlin : ∑ j, μ j * (c • x + d • y) j =
      c * ∑ j, μ j * x j + d * ∑ j, μ j * y j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hvec : WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * (c • x + d • y) j) =
      c • WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j) +
        d • WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * y j) := by
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm : ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * (c • x + d • y) j)‖ ≤
      c * ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ +
        d * ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * y j)‖ := by
    rw [hvec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]
  have hqmul := mul_le_mul_of_nonneg_left hnorm hq
  have hcomb : c * (∑ j, μ j * x j + q * ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖) +
      d * (∑ j, μ j * y j + q * ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * y j)‖) ≤
      c * b + d * b :=
    add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
  rw [hlin]
  linarith [show c * b + d * b = b by rw [← add_mul, hcd, one_mul]]

/-- Epigraph characterization of the `α`-norm (`1 < α`) via the 3D power cone
`ProperCone.powerCone (1 / α)`. -/
theorem norm_toLp_le_iff_exists_powerCone {n : ℕ} {α : ℝ} (hα : 1 < α)
    (w : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖WithLp.toLp (ENNReal.ofReal α) w‖ ≤ s ↔
      ∃ t : Fin n → ℝ, (∑ j, t j ≤ s) ∧
        ∀ j, ProperCone.powTriple (t j) s (w j) ∈
          ProperCone.powerCone (1 / α) (by positivity)
            (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hα) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hpos_p : 0 < (ENNReal.ofReal α).toReal := by
    rw [ENNReal.toReal_ofReal hα0.le]
    exact hα0
  have hnorm_eq : ‖WithLp.toLp (ENNReal.ofReal α) w‖ = (∑ j, |w j| ^ α) ^ α⁻¹ := by
    rw [PiLp.norm_eq_sum hpos_p, ENNReal.toReal_ofReal hα0.le]
    simp [Real.norm_eq_abs]
  rw [hnorm_eq]
  rcases hs.eq_or_lt with rfl | hs_pos
  · constructor
    · intro hle
      have hsum_le : (∑ j, |w j| ^ α) ^ α⁻¹ = 0 :=
        le_antisymm hle (Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      have hsum0 : ∑ j, |w j| ^ α = 0 := by
        rw [← Real.rpow_inv_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα0.ne',
          hsum_le, Real.zero_rpow hα0.ne']
      have hw0 : ∀ j, w j = 0 := by
        intro j
        have hj : |w j| ^ α = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) |>.mp hsum0 j (Finset.mem_univ j)
        exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hα0.ne').mp hj)
      refine ⟨fun _ ↦ 0, by simp, fun j ↦ (ProperCone.powTriple_mem_powerCone_inv_iff hα).mpr ?_⟩
      simp [hw0 j, Real.zero_rpow hα0.ne']
    · rintro ⟨t, _, ht⟩
      have hw0 : ∀ j, w j = 0 := by
        intro j
        have hj := (ProperCone.powTriple_mem_powerCone_inv_iff hα).mp (ht j)
        have h1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
        simp only [Real.zero_rpow h1, mul_zero] at hj
        exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hα0.ne').mp
          (le_antisymm hj.2.2 (Real.rpow_nonneg (abs_nonneg _) _)))
      simp [hw0, Real.zero_rpow hα0.ne', Real.zero_rpow (inv_ne_zero hα0.ne')]
  · constructor
    · intro hle
      have hsum_le : ∑ j, |w j| ^ α ≤ s ^ α := by
        calc ∑ j, |w j| ^ α
            = ((∑ j, |w j| ^ α) ^ α⁻¹) ^ α :=
              (Real.rpow_inv_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα0.ne').symm
          _ ≤ s ^ α := Real.rpow_le_rpow
              (Real.rpow_nonneg
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
              hle hα0.le
      refine ⟨fun j ↦ |w j| ^ α / s ^ (α - 1), ?_,
        fun j ↦ (ProperCone.powTriple_mem_powerCone_inv_iff hα).mpr ?_⟩
      · have hs_pow : s ^ (α - 1) > 0 := Real.rpow_pos_of_pos hs_pos _
        rw [← Finset.sum_div, div_le_iff₀ hs_pow]
        calc ∑ j, |w j| ^ α
            ≤ s ^ α := hsum_le
          _ = s ^ (1 + (α - 1)) := by ring_nf
          _ = s * s ^ (α - 1) := by rw [Real.rpow_add hs_pos, Real.rpow_one]
      · refine ⟨div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg hs_pos.le _), hs_pos.le, ?_⟩
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs_pos _).ne']
    · rintro ⟨t, htsum, ht⟩
      have hterm : ∀ j, |w j| ^ α ≤ t j * s ^ (α - 1) := fun j ↦
        ((ProperCone.powTriple_mem_powerCone_inv_iff hα).mp (ht j)).2.2
      have hsum_le : ∑ j, |w j| ^ α ≤ s ^ α := by
        calc ∑ j, |w j| ^ α
            ≤ ∑ j, t j * s ^ (α - 1) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (∑ j, t j) * s ^ (α - 1) := by rw [← Finset.sum_mul]
          _ ≤ s * s ^ (α - 1) := mul_le_mul_of_nonneg_right htsum (Real.rpow_nonneg hs_pos.le _)
          _ = s ^ α := by
              conv_rhs => rw [show α = 1 + (α - 1) by ring]
              rw [Real.rpow_add hs_pos, Real.rpow_one]
      calc (∑ j, |w j| ^ α) ^ α⁻¹
          ≤ (s ^ α) ^ α⁻¹ := Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hsum_le (inv_pos.mpr hα0).le
        _ = s := Real.rpow_rpow_inv hs_pos.le hα0.ne'

/-- Exact 3D power-cone reformulation of the deterministic weighted-stable constraint
`∑ j, μ j * x j + q * ‖Γ x‖_α ≤ b` for `1 < α` and `0 ≤ q`. -/
theorem mem_weightedStableFeasible_iff_powerCone {n : ℕ} {α : ℝ} (hα : 1 < α)
    (μ γ : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q) (b : ℝ) (x : Fin n → ℝ) :
    ∑ j, μ j * x j +
        q * ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ ≤ b ↔
      ∃ (s : ℝ) (t : Fin n → ℝ), 0 ≤ s ∧ ∑ j, t j ≤ s ∧
        ∑ j, μ j * x j + q * s ≤ b ∧
        ∀ j, ProperCone.powTriple (t j) s (γ j * x j) ∈
          ProperCone.powerCone (1 / α) (by positivity)
            (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hα) := by
  constructor
  · intro hx
    let s : ℝ := ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖
    have hs : 0 ≤ s := PiLp.norm_nonneg' _
    obtain ⟨t, htsum, ht⟩ :=
      (norm_toLp_le_iff_exists_powerCone hα (fun j ↦ γ j * x j) hs).mp (le_rfl : s ≤ s)
    exact ⟨s, t, hs, htsum, hx, ht⟩
  · rintro ⟨s, t, hs, htsum, hlin, ht⟩
    have hnorm : ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ ≤ s :=
      (norm_toLp_le_iff_exists_powerCone hα (fun j ↦ γ j * x j) hs).mpr ⟨t, htsum, ht⟩
    have hqnorm := mul_le_mul_of_nonneg_left hnorm hq
    linarith

/-! ### Domain-of-attraction analogue and weight ratio -/

/-- The ratio `R_α(x) = ‖Γ x‖_∞ / ‖Γ x‖_α` measuring the contribution of the largest weighted
coefficient relative to the `ℓ_α` scale. -/
noncomputable def stableWeightRatio {n : ℕ} (α : ℝ) (γ x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ /
    ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖

/-- Definitional equality for `Papers.arxiv_2611_21944.stableWeightRatio`. -/
lemma stableWeightRatio_def {n : ℕ} (α : ℝ) (γ x : Fin n → ℝ) :
    stableWeightRatio α γ x =
      ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ /
        ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ := by rfl

/-- The weight ratio `Papers.arxiv_2611_21944.stableWeightRatio` is nonnegative. -/
lemma stableWeightRatio_nonneg {n : ℕ} (α : ℝ) (γ x : Fin n → ℝ) :
    0 ≤ stableWeightRatio α γ x :=
  div_nonneg (PiLp.norm_nonneg' _) (PiLp.norm_nonneg' _)

/-- Upper bound `R_α(x) ≤ 1` for the weight ratio when `1 < α`. -/
theorem stableWeightRatio_le_one {n : ℕ} {α : ℝ} (hα : 1 < α) (γ x : Fin n → ℝ) :
    stableWeightRatio α γ x ≤ 1 := by
  have hα0 : 0 < α := by linarith
  have hle : ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ ≤
      ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ := by
    rw [PiLp.norm_eq_ciSup, ← stableDiagScaleNorm_def, stableDiagScaleNorm_eq_rpow hα.le]
    refine Real.iSup_le (fun j ↦ ?_)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hterm : |γ j * x j| ^ α ≤ ∑ k, |γ k * x k| ^ α :=
      Finset.single_le_sum (f := fun k ↦ |γ k * x k| ^ α)
        (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) α) (Finset.mem_univ j)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) α) hterm (inv_pos.mpr hα0).le
    rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hα0.ne', Real.rpow_one] at hrpow
    simpa [Real.norm_eq_abs] using hrpow
  exact div_le_one_of_le₀ hle (PiLp.norm_nonneg' _)

/-- Lower bound `n ^ (-α⁻¹) ≤ R_α(x)` for the weight ratio when `1 ≤ n`, `1 < α`, `γ > 0`, and
`x ≠ 0`. -/
theorem rpow_neg_inv_le_stableWeightRatio {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 < α)
    {γ x : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) (hx : x ≠ 0) :
    (n : ℝ) ^ (-α⁻¹) ≤ stableWeightRatio α γ x := by
  have hα0 : 0 < α := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ :=
    stableDiagScaleNorm_pos_of_ne_zero hα hγ hx
  have hsup_nonneg : 0 ≤ ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ := PiLp.norm_nonneg' _
  have hcoord : ∀ j : Fin n, |γ j * x j| ≤ ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ := by
    intro j
    rw [PiLp.norm_eq_ciSup]
    exact le_ciSup (Set.finite_range (fun k : Fin n ↦ ‖γ k * x k‖)).bddAbove j
  have hsum : ∑ j : Fin n, |γ j * x j| ^ α ≤
      (n : ℝ) * ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ ^ α := by
    calc ∑ j : Fin n, |γ j * x j| ^ α
        ≤ ∑ _j : Fin n, ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ ^ α :=
          Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hcoord j) hα0.le
      _ = (n : ℝ) * ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ ^ α := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hnorm_le : ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ j * x j)‖ ≤
      (n : ℝ) ^ α⁻¹ * ‖WithLp.toLp ⊤ (fun j ↦ γ j * x j)‖ := by
    rw [← stableDiagScaleNorm_def, stableDiagScaleNorm_eq_rpow hα.le]
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum (inv_pos.mpr hα0).le
    rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hsup_nonneg _),
      ← Real.rpow_mul hsup_nonneg, mul_inv_cancel₀ hα0.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hnpow_pos : 0 < (n : ℝ) ^ α⁻¹ := Real.rpow_pos_of_pos hn_pos _
  rw [stableWeightRatio_def, Real.rpow_neg hn_pos.le, ← one_div, div_le_div_iff₀ hnpow_pos hs_pos]
  linarith

/-- Asymptotic chance-constraint guarantee in the domain of attraction of a standard symmetric
`α`-stable law: if the decision-normalized weighted sum converges in distribution to a standard
symmetric `α`-stable random variable and the deterministic power-cone constraint holds along the
sequence, then the chance constraint is asymptotically satisfied at level `1 - ε`. -/
theorem chanceConstraint_eventually_of_stableLimit
    {n : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α : ℝ} (hα : α ∈ Set.Ioo 1 2) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2))
    {a : ∀ k, Fin (n k) → Ω k → ℝ} {μ γ x : ∀ k, Fin (n k) → ℝ} {b : ℕ → ℝ}
    {Z : Ω' → ℝ} (hZ : HasLaw Z (TauCeti.Probability.stableMeasure α 0 1 0) P')
    (hγ : ∀ k j, 0 < γ k j) (hx : ∀ k, x k ≠ 0)
    (hconv : TendstoInDistribution
      (fun k ω ↦ (∑ j, x k j * (a k j ω - μ k j)) /
        ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ k j * x k j)‖)
      atTop Z P P')
    (hfeas : ∀ k, ∑ j, μ k j * x k j +
      (TauCeti.Probability.stableMeasure α 0 1 0).quantile (1 - ε) *
        ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ k j * x k j)‖ ≤ b k) :
    (∀ δ > 0, ∀ᶠ k in atTop,
      1 - ε - δ ≤ (P k).real {ω | ∑ j, a k j ω * x k j ≤ b k}) ∧
      1 - ε ≤ Filter.liminf (fun k ↦ (P k).real {ω | ∑ j, a k j ω * x k j ≤ b k}) atTop := by
  have hα' : α ∈ Set.Ioc 0 2 := ⟨one_pos.trans hα.1, hα.2.le⟩
  let ν := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα' (by simp) 1 0
  let q : ℝ := ν.quantile (1 - ε)
  have hcont : ContinuousAt (cdf (P'.map Z)) q := by
    rw [hZ.map_eq]
    exact (continuous_cdf_standardStable hα').continuousAt
  have hcdf_q : cdf (P'.map Z) q = 1 - ε := by
    rw [hZ.map_eq]
    exact (quantile_standardStable_eq_iff hα'
      ⟨by linarith [hε.2], by linarith [hε.1]⟩).mp rfl
  have htend := hconv.tendsto_cdf_of_continuousAt hcont
  rw [hcdf_q] at htend
  have hcdf_le : ∀ k,
      cdf ((P k).map (fun ω ↦ (∑ j, x k j * (a k j ω - μ k j)) /
        ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ k j * x k j)‖)) q ≤
      (P k).real {ω | ∑ j, a k j ω * x k j ≤ b k} := by
    intro k
    have hs_pos : 0 < ‖WithLp.toLp (ENNReal.ofReal α) (fun j ↦ γ k j * x k j)‖ :=
      stableDiagScaleNorm_pos_of_ne_zero hα.1 (hγ k) (hx k)
    rw [Measure.cdf_map (P k) _ (hconv.forall_aemeasurable k) q]
    refine measureReal_mono (fun ω hω ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq] at hω ⊢
    have hmul := (div_le_iff₀ hs_pos).mp hω
    have hsum : ∑ j, a k j ω * x k j - ∑ j, μ k j * x k j =
        ∑ j, x k j * (a k j ω - μ k j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hfeas k]
  have hev : ∀ δ > 0, ∀ᶠ k in atTop,
      1 - ε - δ ≤ (P k).real {ω | ∑ j, a k j ω * x k j ≤ b k} := by
    intro δ hδ
    filter_upwards [(tendsto_order.1 htend).1 (1 - ε - δ) (by linarith)] with k hk
    exact hk.le.trans (hcdf_le k)
  refine ⟨hev, ?_⟩
  refine (Filter.le_liminf_iff'
    (isCoboundedUnder_ge_of_le atTop fun k ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (Filter.isBoundedUnder_of ⟨0, fun k ↦ measureReal_nonneg⟩)).mpr fun y hy ↦ ?_
  simpa [sub_sub_cancel] using hev (1 - ε - y) (sub_pos.mpr hy)

/-! ### Non-vacuity intended-domain witness -/

/-- Product probability measure of two independent standard `(3 / 2)`-stable random variables on
`Fin 2 → ℝ`. -/
noncomputable def stableWitnessMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.stableMeasure (3 / 2) 0 1 0)

private lemma isProbabilityMeasure_threeHalves :
    IsProbabilityMeasure (TauCeti.Probability.stableMeasure (3 / 2) 0 1 0) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨by norm_num, by norm_num⟩
    (by norm_num) 1 0

private lemma isProbabilityMeasure_stableWitness :
    IsProbabilityMeasure stableWitnessMeasure := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure (3 / 2) 0 1 0) :=
    isProbabilityMeasure_threeHalves
  exact Measure.pi.instIsProbabilityMeasure _

/-- Coordinate projections on `stableWitnessMeasure` are mutually independent. -/
theorem iIndepFun_stableWitness :
    iIndepFun (fun (j : Fin 2) (ω : Fin 2 → ℝ) ↦ ω j) stableWitnessMeasure := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure (3 / 2) 0 1 0) :=
    isProbabilityMeasure_threeHalves
  let _ := isProbabilityMeasure_stableWitness
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Each coordinate projection on `stableWitnessMeasure` has the standard `(3 / 2)`-stable law. -/
theorem hasLaw_stableWitness (j : Fin 2) :
    HasLaw (fun ω : Fin 2 → ℝ ↦ ω j)
      (TauCeti.Probability.stableMeasure (3 / 2) 0 1 0) stableWitnessMeasure := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure (3 / 2) 0 1 0) :=
    isProbabilityMeasure_threeHalves
  let _ := isProbabilityMeasure_stableWitness
  exact (measurePreserving_eval
    (fun _ : Fin 2 ↦ TauCeti.Probability.stableMeasure (3 / 2) 0 1 0) j).hasLaw

/-- Concrete intended-domain non-vacuity witness for `chanceConstraint_iff_powerNorm_of_stable`
and `mem_weightedStableFeasible_iff_powerCone` at `α = 3 / 2`, `ε = 1 / 4`, `μ = 0`,
`γ = ![1, 1]`, and `x = ![1, 1]`. -/
theorem chanceConstraint_and_powerCone_stableWitness :
    let q := (TauCeti.Probability.stableMeasure (3 / 2) 0 1 0).quantile (1 - 1 / 4)
    let x : Fin 2 → ℝ := ![1, 1]
    let b := q * ‖WithLp.toLp (ENNReal.ofReal (3 / 2)) (fun j : Fin 2 ↦ x j * x j)‖
    1 - (1 / 4 : ℝ) ≤ stableWitnessMeasure.real
        {ω : Fin 2 → ℝ | ∑ j : Fin 2, ((0 : Fin 2 → ℝ) j + x j * ω j) * x j ≤ b} ∧
      ∃ (s : ℝ) (t : Fin 2 → ℝ), 0 ≤ s ∧ ∑ j, t j ≤ s ∧
        ∑ j : Fin 2, (0 : Fin 2 → ℝ) j * x j + q * s ≤ b ∧
        ∀ j : Fin 2, ProperCone.powTriple (t j) s (x j * x j) ∈
          ProperCone.powerCone (1 / (3 / 2 : ℝ)) (by norm_num) (by norm_num) := by
  intro q x b
  have hα : (3 / 2 : ℝ) ∈ Set.Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hq : 0 ≤ q :=
    (quantile_stableMeasure_zero_skew_pos ⟨by norm_num, by norm_num⟩ hε).le
  have hfeas : ∑ j : Fin 2, (0 : Fin 2 → ℝ) j * x j +
      q * ‖WithLp.toLp (ENNReal.ofReal (3 / 2)) (fun j ↦ x j * x j)‖ ≤ b := by
    simp [b]
  have hcc := (chanceConstraint_iff_powerNorm_of_stable hα (0 : Fin 2 → ℝ) x
    iIndepFun_stableWitness hasLaw_stableWitness
    (a := fun j ω ↦ (0 : Fin 2 → ℝ) j + x j * ω j) (fun _ _ ↦ rfl) hε x b).mpr hfeas
  have hcone := (mem_weightedStableFeasible_iff_powerCone hα.1 (0 : Fin 2 → ℝ) x hq b x).mp hfeas
  exact ⟨hcc, hcone⟩

end Papers.arxiv_2611_21944
