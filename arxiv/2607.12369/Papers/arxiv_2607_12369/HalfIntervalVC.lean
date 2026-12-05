module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2607_12369.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Half-Interval Vapnik–Chervonenkis Covering Bounds and Population Risk Unimodality

Formalizes the single-change-point population clustering-variance unimodality analysis, the exact
rational-threshold supremum reductions for half-interval and empirical cumulative distribution
discrepancies, the Vapnik–Chervonenkis (`VC`) dimension and growth function of rational open
half-intervals on `[0, 1]`, and the `L²(Q)` covering-number bound for `ℱ_{[0, 1] ∩ ℚ}` from
Banerjee, Lei, and Mehrotra, *"Nonparametric Multi Change Point Detection for Markov Chains via
Adaptive Clustering"* (`arXiv:2607.12369v1`), under standard Lean axioms.

## Main declarations

- `popSingleChangeClusterVar_self`, `popSingleChangeClusterVar_of_le`,
  `popSingleChangeClusterVar_of_ge`, `popSingleChangeClusterVar_self_le`,
  `popSingleChangeClusterVar_mono_right`, `popSingleChangeClusterVar_strictMono_right`,
  `popSingleChangeClusterVar_anti_left`, `popSingleChangeClusterVar_strictAnti_left`: exact excess
  quadratic formulas and strict unimodality of the population clustering variance around the true
  change point `θ`.
- `halfIntervalDiscrepancy_nonneg`, `halfIntervalDiscrepancy_le_one`,
  `mul_halfIntervalDiscrepancy_eq_ratHalfIntervalSumDiscrepancy`,
  `measurable_ratHalfIntervalSumDiscrepancy`, `measurable_halfIntervalDiscrepancy`: exact reduction
  of `n * halfIntervalDiscrepancy n Y π` to the countable rational-threshold sum discrepancy
  `ratHalfIntervalSumDiscrepancy n Y π`, together with measurability.
- `ratCdfSumDiscrepancy`, `mul_kolmogorovSmirnovDist_eq_ratCdfSumDiscrepancy`: whole-line rational
  closed-half-ray sum discrepancy and exact Kolmogorov–Smirnov identity.
- `toLpClass`, `IsVCTypeClass`: canonical `L²(Q)` (`MeasureTheory.Lp ℝ 2 Q`) covering-number
  formulation of Vapnik–Chervonenkis-type function classes.
- `shattersSet_openLeftHalfRaysOn_unitRat_zero`, `not_hasVCDimLe_openLeftHalfRaysOn_unitRat_zero`,
  `hasVCDimLe_openLeftHalfRaysOn_unitRat_one`, `growthFunction_openLeftHalfRaysOn_unitRat`: exact
  VC dimension `1` and growth function `n + 1` of `openLeftHalfRaysOn ([0, 1] ∩ ℚ)`.
- `lemma_vc_halfInterval`: verification that `halfIntervalClass ([0, 1] ∩ ℚ)` is `IsVCTypeClass`
  with constant envelope `1`, exponent `v = 2`, and universal constant `κ > 4 * Real.exp 1`.

## Source correspondence

- `preprint.tex` (`arXiv:2607.12369v1`):
  - Section 1 (`lines 118–131`): `popSingleChangeClusterVar_of_le`,
    `popSingleChangeClusterVar_of_ge`, `popSingleChangeClusterVar_self_le`,
    `popSingleChangeClusterVar_mono_right`, `popSingleChangeClusterVar_anti_left`.
  - Appendix A.2 (`\label{sec:prf-tal-scaled}`, `lines 1529–1536`):
    `mul_halfIntervalDiscrepancy_eq_ratHalfIntervalSumDiscrepancy`,
    `mul_kolmogorovSmirnovDist_eq_ratCdfSumDiscrepancy`.
  - Appendix A.3–A.4 (`\label{lemma:VC-halfinterval}`,
    `lines 1646–1648, 1684–1736`): `IsVCTypeClass`,
    `shattersSet_openLeftHalfRaysOn_unitRat_zero`, `hasVCDimLe_openLeftHalfRaysOn_unitRat_one`,
    `growthFunction_openLeftHalfRaysOn_unitRat`, `lemma_vc_halfInterval`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Population Single-Change-Point Variance Formulas and Unimodality -/

section PopulationVarianceUnimodality

lemma popSingleChangeCdfLeft_def (θ θhat f1 f2 : ℝ) :
    popSingleChangeCdfLeft θ θhat f1 f2 =
      (min θhat θ * f1 + max (θhat - θ) 0 * f2) / θhat :=
  rfl

lemma popSingleChangeCdfRight_def (θ θhat f1 f2 : ℝ) :
    popSingleChangeCdfRight θ θhat f1 f2 =
      (max (θ - θhat) 0 * f1 + min (1 - θhat) (1 - θ) * f2) / (1 - θhat) :=
  rfl

lemma popSingleChangeClusterVar_def (θ θhat f1 f2 : ℝ) :
    popSingleChangeClusterVar θ θhat f1 f2 =
      θhat * popSingleChangeCdfLeft θ θhat f1 f2 * (1 - popSingleChangeCdfLeft θ θhat f1 f2) +
        (1 - θhat) * popSingleChangeCdfRight θ θhat f1 f2 *
          (1 - popSingleChangeCdfRight θ θhat f1 f2) :=
  rfl

/-- At the true scaled change point `θhat = θ ∈ (0, 1)`, the population clustering variance equals
the weighted Bernoulli variance `θ * f1 * (1 - f1) + (1 - θ) * f2 * (1 - f2)`. -/
theorem popSingleChangeClusterVar_self {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (f1 f2 : ℝ) :
    popSingleChangeClusterVar θ θ f1 f2 =
      θ * f1 * (1 - f1) + (1 - θ) * f2 * (1 - f2) := by
  have hne0 : θ ≠ 0 := hθ0.ne'
  have hne1 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.ne'
  rw [popSingleChangeClusterVar_def, popSingleChangeCdfLeft_def, popSingleChangeCdfRight_def]
  simp only [min_self, sub_self, max_self, zero_mul, add_zero, zero_add]
  field_simp

/-- When `0 < θ ≤ θhat < 1`, the population single-change-point clustering variance exceeds its
value at `θ` by `θ * (θhat - θ) / θhat * (f1 - f2) ^ 2`. -/
theorem popSingleChangeClusterVar_of_le {θ θhat : ℝ} (hθ0 : 0 < θ) (hle : θ ≤ θhat)
    (hθhat1 : θhat < 1) (f1 f2 : ℝ) :
    popSingleChangeClusterVar θ θhat f1 f2 =
      popSingleChangeClusterVar θ θ f1 f2 + θ * (θhat - θ) / θhat * (f1 - f2) ^ 2 := by
  have hθ1 : θ < 1 := lt_of_le_of_lt hle hθhat1
  have hθhat0 : θhat ≠ 0 := (lt_of_lt_of_le hθ0 hle).ne'
  have h1θhat : 1 - θhat ≠ 0 := sub_ne_zero.mpr hθhat1.ne'
  rw [popSingleChangeClusterVar_self hθ0 hθ1, popSingleChangeClusterVar_def,
    popSingleChangeCdfLeft_def, popSingleChangeCdfRight_def,
    min_eq_right hle, max_eq_left (sub_nonneg.mpr hle),
    max_eq_right (sub_nonpos.mpr hle), min_eq_left (sub_le_sub_left hle 1)]
  field_simp
  ring

/-- When `0 < θhat ≤ θ < 1`, the population single-change-point clustering variance exceeds its
value at `θ` by `(1 - θ) * (θ - θhat) / (1 - θhat) * (f1 - f2) ^ 2`. -/
theorem popSingleChangeClusterVar_of_ge {θ θhat : ℝ} (hθhat0 : 0 < θhat) (hle : θhat ≤ θ)
    (hθ1 : θ < 1) (f1 f2 : ℝ) :
    popSingleChangeClusterVar θ θhat f1 f2 =
      popSingleChangeClusterVar θ θ f1 f2 +
        (1 - θ) * (θ - θhat) / (1 - θhat) * (f1 - f2) ^ 2 := by
  have hθ0 : 0 < θ := lt_of_lt_of_le hθhat0 hle
  have hθhat_ne : θhat ≠ 0 := hθhat0.ne'
  have h1θhat : 1 - θhat ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt hle hθ1).ne'
  rw [popSingleChangeClusterVar_self hθ0 hθ1, popSingleChangeClusterVar_def,
    popSingleChangeCdfLeft_def, popSingleChangeCdfRight_def,
    min_eq_left hle, max_eq_right (sub_nonpos.mpr hle),
    max_eq_left (sub_nonneg.mpr hle), min_eq_right (sub_le_sub_left hle 1)]
  field_simp
  ring

/-- For every `θ ∈ (0, 1)` and candidate `θhat ∈ (0, 1)`, the population clustering variance is
globally minimized at `θhat = θ`. -/
theorem popSingleChangeClusterVar_self_le {θ θhat : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hθhat : θhat ∈ Set.Ioo 0 1) (f1 f2 : ℝ) :
    popSingleChangeClusterVar θ θ f1 f2 ≤ popSingleChangeClusterVar θ θhat f1 f2 := by
  rcases le_total θ θhat with hle | hge
  · rw [popSingleChangeClusterVar_of_le hθ.1 hle hθhat.2]
    have hnn : 0 ≤ θ * (θhat - θ) / θhat * (f1 - f2) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hθ.1.le (sub_nonneg.mpr hle)) hθhat.1.le) (sq_nonneg _)
    linarith
  · rw [popSingleChangeClusterVar_of_ge hθhat.1 hge hθ.2]
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
    have h1θhat : 0 ≤ 1 - θhat := sub_nonneg.mpr hθhat.2.le
    have hnn : 0 ≤ (1 - θ) * (θ - θhat) / (1 - θhat) * (f1 - f2) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg h1θ (sub_nonneg.mpr hge)) h1θhat) (sq_nonneg _)
    linarith

/-- On `[θ, 1)`, `popSingleChangeClusterVar θ θhat f1 f2` is monotone nondecreasing in `θhat`
(equivalently, decreases as `θhat → θ` from the right). -/
theorem popSingleChangeClusterVar_mono_right {θ θ₁ θ₂ : ℝ} (hθ0 : 0 < θ) (h₁ : θ ≤ θ₁)
    (h₁₂ : θ₁ ≤ θ₂) (h₂1 : θ₂ < 1) (f1 f2 : ℝ) :
    popSingleChangeClusterVar θ θ₁ f1 f2 ≤ popSingleChangeClusterVar θ θ₂ f1 f2 := by
  have hθ₁0 : 0 < θ₁ := lt_of_lt_of_le hθ0 h₁
  have hθ₂0 : 0 < θ₂ := lt_of_lt_of_le hθ₁0 h₁₂
  rw [popSingleChangeClusterVar_of_le hθ0 h₁ (lt_of_le_of_lt h₁₂ h₂1),
    popSingleChangeClusterVar_of_le hθ0 (h₁.trans h₁₂) h₂1]
  have hdiff : θ * (θ₂ - θ) / θ₂ - θ * (θ₁ - θ) / θ₁ =
      θ ^ 2 * (θ₂ - θ₁) / (θ₁ * θ₂) := by
    have := hθ₁0.ne'
    have := hθ₂0.ne'
    field_simp
    ring
  have hcoef : 0 ≤ θ * (θ₂ - θ) / θ₂ - θ * (θ₁ - θ) / θ₁ := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr h₁₂))
      (mul_nonneg hθ₁0.le hθ₂0.le)
  have hmul := mul_nonneg hcoef (sq_nonneg (f1 - f2))
  linarith

/-- Strict right monotonicity of `popSingleChangeClusterVar θ · f1 f2` on `[θ, 1)` whenever
`f1 ≠ f2`. -/
theorem popSingleChangeClusterVar_strictMono_right {θ θ₁ θ₂ f1 f2 : ℝ} (hθ0 : 0 < θ)
    (h₁ : θ ≤ θ₁) (h₁₂ : θ₁ < θ₂) (h₂1 : θ₂ < 1) (hne : f1 ≠ f2) :
    popSingleChangeClusterVar θ θ₁ f1 f2 < popSingleChangeClusterVar θ θ₂ f1 f2 := by
  have hθ₁0 : 0 < θ₁ := lt_of_lt_of_le hθ0 h₁
  have hθ₂0 : 0 < θ₂ := lt_trans hθ₁0 h₁₂
  rw [popSingleChangeClusterVar_of_le hθ0 h₁ (lt_trans h₁₂ h₂1),
    popSingleChangeClusterVar_of_le hθ0 (h₁.trans h₁₂.le) h₂1]
  have hdiff : θ * (θ₂ - θ) / θ₂ - θ * (θ₁ - θ) / θ₁ =
      θ ^ 2 * (θ₂ - θ₁) / (θ₁ * θ₂) := by
    have := hθ₁0.ne'
    have := hθ₂0.ne'
    field_simp
    ring
  have hcoef : 0 < θ * (θ₂ - θ) / θ₂ - θ * (θ₁ - θ) / θ₁ := by
    rw [hdiff]
    exact div_pos (mul_pos (sq_pos_of_pos hθ0) (sub_pos.mpr h₁₂)) (mul_pos hθ₁0 hθ₂0)
  have hmul : 0 < (θ * (θ₂ - θ) / θ₂ - θ * (θ₁ - θ) / θ₁) * (f1 - f2) ^ 2 :=
    mul_pos hcoef (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- On `(0, θ]`, `popSingleChangeClusterVar θ θhat f1 f2` is antitone in `θhat`
(equivalently, decreases as `θhat → θ` from the left). -/
theorem popSingleChangeClusterVar_anti_left {θ θ₁ θ₂ : ℝ} (h₁0 : 0 < θ₁) (h₁₂ : θ₁ ≤ θ₂)
    (h₂ : θ₂ ≤ θ) (hθ1 : θ < 1) (f1 f2 : ℝ) :
    popSingleChangeClusterVar θ θ₂ f1 f2 ≤ popSingleChangeClusterVar θ θ₁ f1 f2 := by
  have h1θ₂ : 0 < 1 - θ₂ := sub_pos.mpr (lt_of_le_of_lt h₂ hθ1)
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr (lt_of_le_of_lt (h₁₂.trans h₂) hθ1)
  rw [popSingleChangeClusterVar_of_ge (lt_of_lt_of_le h₁0 h₁₂) h₂ hθ1,
    popSingleChangeClusterVar_of_ge h₁0 (h₁₂.trans h₂) hθ1]
  have hdiff : (1 - θ) * (θ - θ₁) / (1 - θ₁) - (1 - θ) * (θ - θ₂) / (1 - θ₂) =
      (1 - θ) ^ 2 * (θ₂ - θ₁) / ((1 - θ₁) * (1 - θ₂)) := by
    have := h1θ₁.ne'
    have := h1θ₂.ne'
    field_simp
    ring
  have hcoef : 0 ≤ (1 - θ) * (θ - θ₁) / (1 - θ₁) - (1 - θ) * (θ - θ₂) / (1 - θ₂) := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (sq_nonneg (1 - θ)) (sub_nonneg.mpr h₁₂))
      (mul_nonneg h1θ₁.le h1θ₂.le)
  have hmul := mul_nonneg hcoef (sq_nonneg (f1 - f2))
  linarith

/-- Strict left anti-monotonicity of `popSingleChangeClusterVar θ · f1 f2` on `(0, θ]` whenever
`f1 ≠ f2`. -/
theorem popSingleChangeClusterVar_strictAnti_left {θ θ₁ θ₂ f1 f2 : ℝ} (h₁0 : 0 < θ₁)
    (h₁₂ : θ₁ < θ₂) (h₂ : θ₂ ≤ θ) (hθ1 : θ < 1) (hne : f1 ≠ f2) :
    popSingleChangeClusterVar θ θ₂ f1 f2 < popSingleChangeClusterVar θ θ₁ f1 f2 := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1θ₂ : 0 < 1 - θ₂ := sub_pos.mpr (lt_of_le_of_lt h₂ hθ1)
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr (lt_trans h₁₂ (lt_of_le_of_lt h₂ hθ1))
  rw [popSingleChangeClusterVar_of_ge (lt_trans h₁0 h₁₂) h₂ hθ1,
    popSingleChangeClusterVar_of_ge h₁0 (h₁₂.le.trans h₂) hθ1]
  have hdiff : (1 - θ) * (θ - θ₁) / (1 - θ₁) - (1 - θ) * (θ - θ₂) / (1 - θ₂) =
      (1 - θ) ^ 2 * (θ₂ - θ₁) / ((1 - θ₁) * (1 - θ₂)) := by
    have := h1θ₁.ne'
    have := h1θ₂.ne'
    field_simp
    ring
  have hcoef : 0 < (1 - θ) * (θ - θ₁) / (1 - θ₁) - (1 - θ) * (θ - θ₂) / (1 - θ₂) := by
    rw [hdiff]
    exact div_pos (mul_pos (sq_pos_of_pos h1θ) (sub_pos.mpr h₁₂)) (mul_pos h1θ₁ h1θ₂)
  have hmul : 0 < ((1 - θ) * (θ - θ₁) / (1 - θ₁) - (1 - θ) * (θ - θ₂) / (1 - θ₂)) *
      (f1 - f2) ^ 2 :=
    mul_pos hcoef (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

end PopulationVarianceUnimodality

/-! ### 2. Rational-Threshold Discrepancy Bridges and Measurability -/

section RationalDiscrepancyBridges

theorem measurable_halfIntervalInd (t : ℝ) : Measurable (halfIntervalInd t) := by
  rw [halfIntervalInd_def]
  exact measurable_const.indicator measurableSet_Iio

theorem halfIntervalInd_nonneg (t x : ℝ) : 0 ≤ halfIntervalInd t x := by
  rw [halfIntervalInd_apply]
  split_ifs <;> norm_num

theorem halfIntervalInd_le_one (t x : ℝ) : halfIntervalInd t x ≤ 1 := by
  rw [halfIntervalInd_apply]
  split_ifs <;> norm_num

theorem abs_halfIntervalInd_le_one (t x : ℝ) : |halfIntervalInd t x| ≤ 1 :=
  abs_le.mpr ⟨( by linarith [halfIntervalInd_nonneg t x]), halfIntervalInd_le_one t x⟩

/-- For any measure `π` on `ℝ`, the integral of `halfIntervalInd t` equals
`π.real (Set.Iio t)`. -/
theorem integral_halfIntervalInd (π : Measure ℝ) (t : ℝ) :
    ∫ y, halfIntervalInd t y ∂π = π.real (Set.Iio t) := by
  rw [halfIntervalInd_def, Pi.one_def, integral_indicator_const 1 measurableSet_Iio, smul_eq_mul,
    mul_one]

private lemma abs_sub_le_one_of_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_emp_halfInterval_sub_le_one {n : ℕ} (hn : 1 ≤ n) (Y : ℕ → ℝ) (π : Measure ℝ)
    [IsProbabilityMeasure π] (t : ℝ) :
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, halfIntervalInd t (Y i)) -
      ∫ y, halfIntervalInd t y ∂π| ≤ 1 := by
  rw [integral_halfIntervalInd]
  refine abs_sub_le_one_of_unit ?_ ?_ measureReal_nonneg measureReal_le_one
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ halfIntervalInd_nonneg t (Y i))
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [inv_mul_le_iff₀ hpos, mul_one]
    calc ∑ i ∈ Finset.range n, halfIntervalInd t (Y i)
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ halfIntervalInd_le_one t (Y i)
      _ = (n : ℝ) := by simp

private lemma abs_sum_halfInterval_sub_le (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ)
    [IsProbabilityMeasure π] (t : ℝ) :
    |∑ i ∈ Finset.range n, (halfIntervalInd t (Y i) - ∫ y, halfIntervalInd t y ∂π)| ≤ n := by
  calc |∑ i ∈ Finset.range n, (halfIntervalInd t (Y i) - ∫ y, halfIntervalInd t y ∂π)|
      ≤ ∑ i ∈ Finset.range n, |halfIntervalInd t (Y i) - ∫ y, halfIntervalInd t y ∂π| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [integral_halfIntervalInd]
        exact abs_sub_le_one_of_unit (halfIntervalInd_nonneg t (Y i))
          (halfIntervalInd_le_one t (Y i)) measureReal_nonneg measureReal_le_one
    _ = (n : ℝ) := by simp

/-- `halfIntervalDiscrepancy n Y π` is always nonnegative. -/
theorem halfIntervalDiscrepancy_nonneg (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) :
    0 ≤ halfIntervalDiscrepancy n Y π := by
  rw [halfIntervalDiscrepancy_def]
  exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- For any probability measure `π` on `ℝ` and `1 ≤ n`, `halfIntervalDiscrepancy n Y π ≤ 1`. -/
theorem halfIntervalDiscrepancy_le_one {n : ℕ} (hn : 1 ≤ n) (Y : ℕ → ℝ) (π : Measure ℝ)
    [IsProbabilityMeasure π] :
    halfIntervalDiscrepancy n Y π ≤ 1 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  rw [halfIntervalDiscrepancy_def]
  exact ciSup_le fun t ↦ abs_emp_halfInterval_sub_le_one hn Y π (t : ℝ)

/-- `ratHalfIntervalSumDiscrepancy n Y π` is always nonnegative. -/
theorem ratHalfIntervalSumDiscrepancy_nonneg (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) :
    0 ≤ ratHalfIntervalSumDiscrepancy n Y π := by
  rw [ratHalfIntervalSumDiscrepancy_def]
  exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Deterministic bound `ratHalfIntervalSumDiscrepancy n Y π ≤ n` for any probability measure
`π`. -/
theorem ratHalfIntervalSumDiscrepancy_le (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ)
    [IsProbabilityMeasure π] :
    ratHalfIntervalSumDiscrepancy n Y π ≤ n := by
  rw [ratHalfIntervalSumDiscrepancy_def]
  exact ciSup_le fun q ↦ abs_sum_halfInterval_sub_le n Y π (q.1 : ℝ)

private lemma tendsto_measureReal_Iio_left (π : Measure ℝ) [IsFiniteMeasure π] {t : ℝ}
    (ht0 : 0 < t) :
    Tendsto (fun m : ℕ ↦ π.real (Set.Iio (t - t / ((m : ℝ) + 2)))) atTop
      (𝓝 (π.real (Set.Iio t))) := by
  let s : ℕ → Set ℝ := fun m ↦ Set.Iio (t - t / ((m : ℝ) + 2))
  have hmono : Monotone s := fun m₁ m₂ hm ↦ Set.Iio_subset_Iio <| sub_le_sub_left
    (div_le_div_of_nonneg_left ht0.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2))
    t
  have hiUnion : (⋃ m : ℕ, s m) = Set.Iio t := by
    ext x
    simp only [mem_iUnion, s, Set.mem_Iio]
    refine ⟨fun ⟨m, hm⟩ ↦ hm.trans_le (sub_le_self t (by positivity)), fun hxt ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (t / (t - x))
    have htx : 0 < t - x := sub_pos.mpr hxt
    have hdiv : t / ((m : ℝ) + 2) < t - x := by
      rw [div_lt_iff₀ (by positivity)]
      have hm' : t < (m : ℝ) * (t - x) := (div_lt_iff₀ htx).mp hm
      nlinarith
    exact ⟨m, by linarith⟩
  have htend := tendsto_measure_iUnion_atTop (μ := π) hmono
  rw [hiUnion] at htend
  exact (ENNReal.continuousAt_toReal (measure_ne_top π _)).tendsto.comp htend

private lemma tendsto_sum_range {n : ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hfg : ∀ i < n, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ Finset.range n, f i m) atTop (𝓝 (∑ i ∈ Finset.range n, g i)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi)).add (hfg k (Nat.lt_succ_self k))

/-- Exact rational threshold reduction: for every probability measure `π` on `ℝ`, sample size `n`,
and trajectory `Y : ℕ → ℝ`, `(n : ℝ) * halfIntervalDiscrepancy n Y π` equals the countable
rational sum discrepancy `ratHalfIntervalSumDiscrepancy n Y π`. -/
theorem mul_halfIntervalDiscrepancy_eq_ratHalfIntervalSumDiscrepancy (n : ℕ) (Y : ℕ → ℝ)
    (π : Measure ℝ) [IsProbabilityMeasure π] :
    (n : ℝ) * halfIntervalDiscrepancy n Y π = ratHalfIntervalSumDiscrepancy n Y π := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ratHalfIntervalSumDiscrepancy_def]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
  have habs_mul (x : ℝ) : (n : ℝ) * |x| = |(n : ℝ) * x| := by
    rw [abs_mul, abs_of_pos hnpos]
  let D : ℝ → ℝ := fun t ↦
    |∑ i ∈ Finset.range n, (halfIntervalInd t (Y i) - ∫ y, halfIntervalInd t y ∂π)|
  have hmul_eq (t : ℝ) :
      (n : ℝ) * |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, halfIntervalInd t (Y i)) -
        ∫ y, halfIntervalInd t y ∂π| = D t := by
    rw [habs_mul]
    congr 1
    rw [mul_sub, mul_inv_cancel_left₀ hnne, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [halfIntervalDiscrepancy_def, Real.mul_iSup_of_nonneg hnpos.le,
    ratHalfIntervalSumDiscrepancy_def]
  simp_rw [hmul_eq]
  have hbdd_rat : BddAbove (Set.range fun q : UnitRat ↦ D (q.1 : ℝ)) :=
    ⟨n, by rintro _ ⟨q, rfl⟩; exact abs_sum_halfInterval_sub_le n Y π (q.1 : ℝ)⟩
  have hbdd_icc : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ D (t : ℝ)) :=
    ⟨n, by rintro _ ⟨t, rfl⟩; exact abs_sum_halfInterval_sub_le n Y π (t : ℝ)⟩
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun q ↦ ?_)
  · rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · let q0 : UnitRat := ⟨0, by simp, by norm_num⟩
      have h0 : (t : ℝ) = (q0.1 : ℝ) := by simp [q0, ← ht0]
      rw [h0]
      exact le_ciSup hbdd_rat q0
    · let a : ℕ → ℝ := fun m ↦ (t : ℝ) - (t : ℝ) / ((m : ℝ) + 2)
      have ha_lt (m : ℕ) : a m < (t : ℝ) := sub_lt_self _ (by positivity)
      have ha_pos (m : ℕ) : 0 < a m := by
        dsimp [a]
        have hle : (t : ℝ) / ((m : ℝ) + 2) ≤ (t : ℝ) / 2 :=
          div_le_div_of_nonneg_left ht0.le (by norm_num : (0 : ℝ) < 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith
      choose q hq_gt hq_lt using fun m ↦ exists_rat_btwn (ha_lt m)
      let qr : ℕ → UnitRat := fun m ↦
        ⟨q m, (ha_pos m).le.trans (hq_gt m).le, (hq_lt m).le.trans t.2.2⟩
      have htend_a : Tendsto a atTop (𝓝 (t : ℝ)) := by
        rw [show ((t : ℝ) : ℝ) = (t : ℝ) - 0 from (sub_zero _).symm]
        exact tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have htend_q : Tendsto (fun m ↦ ((qr m).1 : ℝ)) atTop (𝓝 (t : ℝ)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le htend_a tendsto_const_nhds
          (fun m ↦ (hq_gt m).le) (fun m ↦ (hq_lt m).le)
      have htend_pi : Tendsto (fun m ↦ π.real (Set.Iio ((qr m).1 : ℝ))) atTop
          (𝓝 (π.real (Set.Iio (t : ℝ)))) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_measureReal_Iio_left π ht0)
          tendsto_const_nhds
          (fun m ↦ measureReal_mono (Set.Iio_subset_Iio (hq_gt m).le))
          (fun m ↦ measureReal_mono (Set.Iio_subset_Iio (hq_lt m).le))
      have htend_ind (i : ℕ) :
          Tendsto (fun m ↦ halfIntervalInd ((qr m).1 : ℝ) (Y i)) atTop
            (𝓝 (halfIntervalInd (t : ℝ) (Y i))) := by
        by_cases hi : Y i < (t : ℝ)
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [htend_q.eventually (lt_mem_nhds hi)] with m hm
          simp [halfIntervalInd_apply, hi, hm]
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
          have hm : ¬ Y i < ((qr m).1 : ℝ) := fun h ↦ hi (h.trans (hq_lt m))
          simp [halfIntervalInd_apply, hi, hm]
      have htend_D : Tendsto (fun m ↦ D ((qr m).1 : ℝ)) atTop (𝓝 (D (t : ℝ))) := by
        dsimp only [D]
        simp_rw [integral_halfIntervalInd]
        exact (tendsto_sum_range fun i _ ↦ (htend_ind i).sub htend_pi).abs
      exact le_of_tendsto htend_D (Eventually.of_forall fun m ↦ le_ciSup hbdd_rat (qr m))
  · exact le_ciSup_of_le hbdd_icc ⟨(q.1 : ℝ), q.2⟩ le_rfl

/-- Measurability of `ratHalfIntervalSumDiscrepancy n · π` on path space `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_ratHalfIntervalSumDiscrepancy (n : ℕ) (π : Measure ℝ) :
    Measurable (fun Y : ℕ → ℝ ↦ ratHalfIntervalSumDiscrepancy n Y π) := by
  simp_rw [ratHalfIntervalSumDiscrepancy_def]
  refine Measurable.iSup fun q ↦
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact ((measurable_halfIntervalInd (q.1 : ℝ)).comp (measurable_pi_apply i)).sub measurable_const

/-- Measurability of `halfIntervalDiscrepancy n · π` on path space `ℕ → ℝ` for any probability
measure `π`. -/
@[fun_prop]
theorem measurable_halfIntervalDiscrepancy (n : ℕ) (π : Measure ℝ) [IsProbabilityMeasure π] :
    Measurable (fun Y : ℕ → ℝ ↦ halfIntervalDiscrepancy n Y π) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : (fun Y : ℕ → ℝ ↦ halfIntervalDiscrepancy 0 Y π) =
        fun _ ↦ ⨆ t : Set.Icc (0 : ℝ) 1, |0 - ∫ y, halfIntervalInd (t : ℝ) y ∂π| := by
      ext Y
      simp [halfIntervalDiscrepancy_def]
    rw [hconst]
    exact measurable_const
  · have hnne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have heq : (fun Y : ℕ → ℝ ↦ halfIntervalDiscrepancy n Y π) =
        fun Y ↦ (n : ℝ)⁻¹ * ratHalfIntervalSumDiscrepancy n Y π := by
      ext Y
      rw [← mul_halfIntervalDiscrepancy_eq_ratHalfIntervalSumDiscrepancy n Y π,
        inv_mul_cancel_left₀ hnne]
    rw [heq]
    exact measurable_const.mul (measurable_ratHalfIntervalSumDiscrepancy n π)

/-- Whole-line rational-threshold closed-half-ray sum discrepancy
`sup_{q : ℚ} |∑_{i < n} (1[Y_i ≤ q] - cdf π q)|`. -/
def ratCdfSumDiscrepancy (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) : ℝ :=
  ⨆ q : ℚ, |∑ i ∈ Finset.range n, ((if Y i ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf π (q : ℝ))|

lemma ratCdfSumDiscrepancy_def (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) :
    ratCdfSumDiscrepancy n Y π =
      ⨆ q : ℚ, |∑ i ∈ Finset.range n, ((if Y i ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf π (q : ℝ))| :=
  rfl

/-- `ratCdfSumDiscrepancy n Y π` is nonnegative. -/
theorem ratCdfSumDiscrepancy_nonneg (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) :
    0 ≤ ratCdfSumDiscrepancy n Y π := by
  rw [ratCdfSumDiscrepancy_def]
  exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Deterministic bound `ratCdfSumDiscrepancy n Y π ≤ n`. -/
theorem ratCdfSumDiscrepancy_le (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) :
    ratCdfSumDiscrepancy n Y π ≤ n := by
  rw [ratCdfSumDiscrepancy_def]
  refine ciSup_le fun q ↦ ?_
  calc |∑ i ∈ Finset.range n, ((if Y i ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf π (q : ℝ))|
      ≤ ∑ i ∈ Finset.range n, |(if Y i ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf π (q : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        abs_sub_le_one_of_unit (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
          (cdf_nonneg π (q : ℝ)) (cdf_le_one π (q : ℝ))
    _ = (n : ℝ) := by simp

/-- Measurability of `ratCdfSumDiscrepancy n · π` on path space `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_ratCdfSumDiscrepancy (n : ℕ) (π : Measure ℝ) :
    Measurable (fun Y : ℕ → ℝ ↦ ratCdfSumDiscrepancy n Y π) := by
  simp_rw [ratCdfSumDiscrepancy_def]
  refine Measurable.iSup fun q ↦
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
  have hind : (fun Y : ℕ → ℝ ↦ if Y i ≤ (q : ℝ) then (1 : ℝ) else 0) =
      fun Y ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (Y i) := by
    ext Y
    by_cases h : Y i ≤ (q : ℝ) <;> simp [h]
  rw [show (fun Y : ℕ → ℝ ↦ (if Y i ≤ (q : ℝ) then (1 : ℝ) else 0) - cdf π (q : ℝ)) =
      fun Y ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (Y i) - cdf π (q : ℝ) from
      funext fun Y ↦ congrArg (· - cdf π (q : ℝ)) (congrFun hind Y)]
  exact ((measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)).sub
    measurable_const

/-- Exact Kolmogorov–Smirnov rational sum identity: for `1 ≤ n` (`[NeZero n]`),
`(n : ℝ) * kolmogorovSmirnovDist (empiricalMeasureOfFintype (fun i : Fin n ↦ Y i.1)) π` equals
`ratCdfSumDiscrepancy n Y π`. -/
theorem mul_kolmogorovSmirnovDist_eq_ratCdfSumDiscrepancy (n : ℕ) [NeZero n] (Y : ℕ → ℝ)
    (π : Measure ℝ) :
    (n : ℝ) * kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i : Fin n ↦ Y i.1) : Measure ℝ) π =
      ratCdfSumDiscrepancy n Y π := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
  have habs_mul (x : ℝ) : (n : ℝ) * |x| = |(n : ℝ) * x| := by
    rw [abs_mul, abs_of_pos hnpos]
  rw [kolmogorovSmirnovDist_eq_sSup_rat, sSup_range, Real.mul_iSup_of_nonneg hnpos.le,
    ratCdfSumDiscrepancy_def]
  refine iSup_congr fun q ↦ ?_
  rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin, habs_mul]
  congr 1
  have hsum : ∑ i : Fin n, (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (Y i.1) =
      ∑ i ∈ Finset.range n, if Y i ≤ (q : ℝ) then (1 : ℝ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (Y i)) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : Y i ≤ (q : ℝ) <;> simp [h]
  rw [hsum, mul_sub, mul_inv_cancel_left₀ hnne, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

end RationalDiscrepancyBridges

/-! ### 3. VC-Type Covering Classes and Rational Half-Interval VC Properties -/

section VCTypeHalfInterval

/-- Image in `Lp ℝ 2 Q` of a real-valued function class `ℱ : Set (E → ℝ)`. -/
def toLpClass {E : Type*} [MeasurableSpace E] (Q : Measure E) (ℱ : Set (E → ℝ)) :
    Set (Lp ℝ 2 Q) :=
  {u : Lp ℝ 2 Q | ∃ f ∈ ℱ, ∃ hf : MemLp f 2 Q, hf.toLp f = u}

lemma toLpClass_def {E : Type*} [MeasurableSpace E] (Q : Measure E) (ℱ : Set (E → ℝ)) :
    toLpClass Q ℱ = {u : Lp ℝ 2 Q | ∃ f ∈ ℱ, ∃ hf : MemLp f 2 Q, hf.toLp f = u} :=
  rfl

@[simp, grind =]
theorem mem_toLpClass_iff {E : Type*} [MeasurableSpace E] {Q : Measure E} {ℱ : Set (E → ℝ)}
    {u : Lp ℝ 2 Q} :
    u ∈ toLpClass Q ℱ ↔ ∃ f ∈ ℱ, ∃ hf : MemLp f 2 Q, hf.toLp f = u :=
  Iff.rfl

/-- A countable class `ℱ` of measurable functions `E → ℝ` is of *Vapnik–Chervonenkis type*
(`VC-type`) with measurable envelope `H : E → ℝ` and admissible characteristic `(κ, v)` if
`|f x| ≤ H x` pointwise for all `f ∈ ℱ`, `1 ≤ v`, `(3 * √(Real.exp 1)) ^ v ≤ κ`, and for every
probability measure `Q` on `E` with `hH : MemLp H 2 Q` and `0 < ‖hH.toLp H‖` and every
`ε ∈ Set.Ioo (0 : ℝ) 1`, the internal `L²(Q)` covering number of `toLpClass Q ℱ` at radius
`ε * ‖hH.toLp H‖` is bounded by some natural number `N ≤ κ * ε ^ (-v)`. -/
def IsVCTypeClass {E : Type*} [MeasurableSpace E] (ℱ : Set (E → ℝ)) (H : E → ℝ)
    (κ v : ℝ) : Prop :=
  ℱ.Countable ∧
  (∀ f ∈ ℱ, Measurable f) ∧
  Measurable H ∧
  (∀ f ∈ ℱ, ∀ x, |f x| ≤ H x) ∧
  1 ≤ v ∧
  (3 * √(Real.exp 1)) ^ v ≤ κ ∧
  ∀ (Q : Measure E), IsProbabilityMeasure Q → ∀ (hH : MemLp H 2 Q),
    0 < ‖hH.toLp H‖ → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∃ N : ℕ,
        Metric.coveringNumber (Real.toNNReal (ε * ‖hH.toLp H‖)) (toLpClass Q ℱ) ≤ (N : ℕ∞) ∧
        (N : ℝ) ≤ κ * ε ^ (-v)

lemma isVCTypeClass_def {E : Type*} [MeasurableSpace E] (ℱ : Set (E → ℝ)) (H : E → ℝ)
    (κ v : ℝ) :
    IsVCTypeClass ℱ H κ v =
      (ℱ.Countable ∧
        (∀ f ∈ ℱ, Measurable f) ∧
        Measurable H ∧
        (∀ f ∈ ℱ, ∀ x, |f x| ≤ H x) ∧
        1 ≤ v ∧
        (3 * √(Real.exp 1)) ^ v ≤ κ ∧
        ∀ (Q : Measure E), IsProbabilityMeasure Q → ∀ (hH : MemLp H 2 Q),
          0 < ‖hH.toLp H‖ → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
            ∃ N : ℕ,
              Metric.coveringNumber (Real.toNNReal (ε * ‖hH.toLp H‖)) (toLpClass Q ℱ) ≤ (N : ℕ∞) ∧
              (N : ℝ) ≤ κ * ε ^ (-v)) :=
  rfl

@[simp, grind =]
theorem isVCTypeClass_iff {E : Type*} [MeasurableSpace E] {ℱ : Set (E → ℝ)} {H : E → ℝ}
    {κ v : ℝ} :
    IsVCTypeClass ℱ H κ v ↔
      ℱ.Countable ∧
        (∀ f ∈ ℱ, Measurable f) ∧
        Measurable H ∧
        (∀ f ∈ ℱ, ∀ x, |f x| ≤ H x) ∧
        1 ≤ v ∧
        (3 * √(Real.exp 1)) ^ v ≤ κ ∧
        ∀ (Q : Measure E), IsProbabilityMeasure Q → ∀ (hH : MemLp H 2 Q),
          0 < ‖hH.toLp H‖ → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
            ∃ N : ℕ,
              Metric.coveringNumber (Real.toNNReal (ε * ‖hH.toLp H‖)) (toLpClass Q ℱ) ≤ (N : ℕ∞) ∧
              (N : ℝ) ≤ κ * ε ^ (-v) :=
  Iff.rfl

/-- Rational open left half-rays on `[0, 1] ∩ ℚ` shatter `{(0 : ℝ)}` using thresholds `q = 0` and
`q = 1`. -/
theorem shattersSet_openLeftHalfRaysOn_unitRat_zero :
    ShattersSet (openLeftHalfRaysOn (Set.Icc (0 : ℝ) 1 ∩ Set.range Rat.cast)) {(0 : ℝ)} := by
  intro T hT
  rcases subset_singleton_iff_eq.mp hT with rfl | rfl
  · refine ⟨Set.Iio 0, ?_, by ext x; simp⟩
    rw [openLeftHalfRaysOn_def]
    exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨0, Rat.cast_zero⟩⟩, rfl⟩
  · refine ⟨Set.Iio 1, ?_, ?_⟩
    · rw [openLeftHalfRaysOn_def]
      exact ⟨1, ⟨⟨zero_le_one, le_rfl⟩, ⟨1, Rat.cast_one⟩⟩, rfl⟩
    · ext x
      simp only [mem_inter_iff, mem_singleton_iff, Set.mem_Iio, and_iff_left_iff_imp]
      rintro rfl
      exact zero_lt_one

/-- `openLeftHalfRaysOn ([0, 1] ∩ ℚ)` does not have VC dimension at most `0`. -/
theorem not_hasVCDimLe_openLeftHalfRaysOn_unitRat_zero :
    ¬ HasVCDimLe (openLeftHalfRaysOn (Set.Icc (0 : ℝ) 1 ∩ Set.range Rat.cast)) 0 :=
  fun h ↦ h {0} (Finset.card_singleton 0)
    (by simpa using shattersSet_openLeftHalfRaysOn_unitRat_zero)

private lemma not_shattersSet_openLeftHalfRaysOn_pair (S : Set ℝ) {a b : ℝ} (hlt : a < b) :
    ¬ ShattersSet (openLeftHalfRaysOn S) ({a, b} : Set ℝ) := by
  intro hshat
  obtain ⟨C, hC, ht⟩ := hshat (show ({b} : Set ℝ) ⊆ {a, b} by simp)
  rw [openLeftHalfRaysOn_def] at hC
  obtain ⟨t, _, rfl⟩ := hC
  have hb_in : b ∈ ({a, b} : Set ℝ) ∩ Set.Iio t := ht.symm ▸ mem_singleton b
  have ha_in : a ∈ ({a, b} : Set ℝ) ∩ Set.Iio t := ⟨by simp, hlt.trans hb_in.2⟩
  rw [ht, mem_singleton_iff] at ha_in
  exact hlt.ne ha_in

/-- For any threshold set `S ⊆ ℝ`, `openLeftHalfRaysOn S` has VC dimension at most `1`. -/
theorem hasVCDimLe_openLeftHalfRaysOn_one (S : Set ℝ) :
    HasVCDimLe (openLeftHalfRaysOn S) 1 := by
  intro F hF hshat
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hF
  have hpair : ShattersSet (openLeftHalfRaysOn S) ({a, b} : Set ℝ) := by simpa using hshat
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_shattersSet_openLeftHalfRaysOn_pair S hlt hpair
  · rw [pair_comm] at hpair
    exact not_shattersSet_openLeftHalfRaysOn_pair S hgt hpair

/-- `openLeftHalfRaysOn ([0, 1] ∩ ℚ)` has VC dimension at most `1` (hence exact VC dimension `1`
together with `not_hasVCDimLe_openLeftHalfRaysOn_unitRat_zero`). -/
theorem hasVCDimLe_openLeftHalfRaysOn_unitRat_one :
    HasVCDimLe (openLeftHalfRaysOn (Set.Icc (0 : ℝ) 1 ∩ Set.range Rat.cast)) 1 :=
  hasVCDimLe_openLeftHalfRaysOn_one _

/-- Exact growth function `Δ_n(ℱ_{[0, 1] ∩ ℚ}) = n + 1` for rational open left half-rays on
`[0, 1]` and every sample size `n : ℕ`. -/
@[simp]
theorem growthFunction_openLeftHalfRaysOn_unitRat (n : ℕ) :
    growthFunction (openLeftHalfRaysOn (Set.Icc (0 : ℝ) 1 ∩ Set.range Rat.cast)) n = n + 1 := by
  set S := Set.Icc (0 : ℝ) 1 ∩ Set.range Rat.cast
  have hup : growthFunction (openLeftHalfRaysOn S) n ≤ n + 1 := by
    simpa using hasVCDimLe_openLeftHalfRaysOn_unitRat_one.growthFunction_le_add_one_pow n
  refine le_antisymm hup ?_
  let x : Fin n → ℝ := fun i ↦ (i.1 : ℝ) / ((n : ℝ) + 1)
  let seg : Fin (n + 1) → Finset (Fin n) := fun m ↦ Finset.univ.filter fun i : Fin n ↦ i.1 < m.1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem (m : Fin (n + 1)) : seg m ∈ tupleTrace (openLeftHalfRaysOn S) x := by
    let q : ℚ := (m.1 : ℚ) / ((n : ℚ) + 1)
    have hq_real : (q : ℝ) = (m.1 : ℝ) / ((n : ℝ) + 1) := by simp [q]
    have hqS : (q : ℝ) ∈ S := by
      refine ⟨⟨?_, ?_⟩, ⟨q, rfl⟩⟩
      · rw [hq_real]
        positivity
      · rw [hq_real, div_le_one hpos]
        have hm : m.1 ≤ n := Nat.lt_succ_iff.mp m.2
        exact (Nat.cast_le.mpr hm).trans (by linarith)
    refine mem_tupleTrace_iff.mpr ⟨Set.Iio (q : ℝ), ⟨(q : ℝ), hqS, rfl⟩, fun i ↦ ?_⟩
    simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iio, x, hq_real,
      div_lt_div_iff_of_pos_right hpos, Nat.cast_lt]
  have hinj : Function.Injective seg := fun m₁ m₂ heq ↦ by
    have hcard (m : Fin (n + 1)) : (seg m).card = m.1 := by
      have heq_map : seg m = (Finset.range m.1).attach.map
          ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (Nat.lt_succ_iff.mp m.2)⟩,
           fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun hi ↦ ⟨⟨i.1, Finset.mem_range.mpr hi⟩, rfl⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ Finset.mem_range.mp j.2⟩
      rw [heq_map, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact Fin.ext (by rw [← hcard m₁, ← hcard m₂, heq])
  have hsub : Finset.univ.map ⟨seg, hinj⟩ ⊆ tupleTrace (openLeftHalfRaysOn S) x := fun s hs ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hs
    exact hmem m
  have hcard_le : n + 1 ≤ (tupleTrace (openLeftHalfRaysOn S) x).card := by
    simpa using Finset.card_le_card hsub
  exact hcard_le.trans (card_tupleTrace_le_growthFunction (openLeftHalfRaysOn S) x)

private lemma memLp_halfIntervalInd (Q : Measure ℝ) [IsFiniteMeasure Q] (t : ℝ) :
    MemLp (halfIntervalInd t) 2 Q :=
  MemLp.of_bound (measurable_halfIntervalInd t).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_halfIntervalInd_le_one t x)

private lemma dist_sq_toLp_halfIntervalInd (Q : Measure ℝ) [IsProbabilityMeasure Q] (t s : ℝ) :
    dist ((memLp_halfIntervalInd Q t).toLp (halfIntervalInd t))
        ((memLp_halfIntervalInd Q s).toLp (halfIntervalInd s)) ^ 2 =
      |Q.real (Set.Iio t) - Q.real (Set.Iio s)| := by
  have hle_case : ∀ {a b : ℝ}, a ≤ b →
      dist ((memLp_halfIntervalInd Q b).toLp (halfIntervalInd b))
        ((memLp_halfIntervalInd Q a).toLp (halfIntervalInd a)) ^ 2 =
        Q.real (Set.Iio b) - Q.real (Set.Iio a) := by
    intro a b hab
    rw [dist_eq_norm, ← MemLp.toLp_sub, MemLp.norm_toLp_sq]
    have hpt (x : ℝ) :
        ‖(halfIntervalInd b - halfIntervalInd a) x‖ ^ 2 =
          halfIntervalInd b x - halfIntervalInd a x := by
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, halfIntervalInd_apply]
      by_cases hxa : x < a
      · have hxb : x < b := lt_of_lt_of_le hxa hab
        simp [hxa, hxb]
      · by_cases hxb : x < b <;> simp [hxa, hxb]
    simp_rw [hpt]
    have hint_b : Integrable (halfIntervalInd b) Q :=
      (memLp_halfIntervalInd Q b).integrable one_le_two
    have hint_a : Integrable (halfIntervalInd a) Q :=
      (memLp_halfIntervalInd Q a).integrable one_le_two
    rw [integral_sub hint_b hint_a, integral_halfIntervalInd, integral_halfIntervalInd]
  rcases le_total s t with hst | hts
  · rw [hle_case hst, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (Set.Iio_subset_Iio hst)))]
  · rw [dist_comm, hle_case hts, ← abs_neg, neg_sub,
      abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (Set.Iio_subset_Iio hts)))]

private lemma quantize_bin_bounds {M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let b : ℕ := min (M - 1) ⌊(M : ℝ) * p⌋₊
    (b : ℝ) ≤ (M : ℝ) * p ∧ (M : ℝ) * p ≤ (b : ℝ) + 1 := by
  dsimp only
  have hMp0 : 0 ≤ (M : ℝ) * p := mul_nonneg (Nat.cast_nonneg M) hp0
  have hMp1 : (M : ℝ) * p ≤ (M : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg M) hp1
  rcases le_or_gt ⌊(M : ℝ) * p⌋₊ (M - 1) with hle | hgt
  · rw [min_eq_right hle]
    exact ⟨Nat.floor_le hMp0, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_left hgt.le]
    have hM_le_k : M ≤ ⌊(M : ℝ) * p⌋₊ := by omega
    have hM_le_Mp : (M : ℝ) ≤ (M : ℝ) * p :=
      (Nat.cast_le.mpr hM_le_k).trans (Nat.floor_le hMp0)
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM, Nat.cast_one]
    rw [hcast]
    exact ⟨by linarith, by linarith⟩

/-- Rational half-intervals `ℱ_{[0, 1] ∩ ℚ}` form a `VC`-type class with constant envelope `1`,
exponent `v = 2`, and universal admissible constant `κ > 4 * Real.exp 1`. -/
theorem lemma_vc_halfInterval :
    ∃ κ : ℝ, 4 * Real.exp 1 < κ ∧
      IsVCTypeClass (halfIntervalClass (Set.Icc (0 : ℝ) 1 ∩ Set.range Rat.cast))
        (fun _ ↦ 1) κ 2 := by
  set S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ Set.range Rat.cast
  refine ⟨28, by linarith [Real.exp_one_lt_d9], ?_⟩
  rw [isVCTypeClass_iff]
  refine ⟨?_, ?_, measurable_const, ?_, by norm_num, ?_, ?_⟩
  · exact ((Set.countable_range (Rat.cast : ℚ → ℝ)).mono Set.inter_subset_right).image _
  · rintro f ⟨t, _, rfl⟩
    exact measurable_halfIntervalInd t
  · rintro f ⟨t, _, rfl⟩ x
    exact abs_halfIntervalInd_le_one t x
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
      Real.sq_sqrt (Real.exp_pos 1).le]
    linarith [Real.exp_one_lt_d9]
  · intro Q hQ hH hHpos ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hnorm1 : ‖hH.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ = 1 := by
      have hsq : ‖hH.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 = 1 := by
        rw [MemLp.norm_toLp_sq]
        simp
      nlinarith [norm_nonneg (hH.toLp (fun _ : ℝ ↦ (1 : ℝ)))]
    rw [hnorm1, mul_one]
    let M : ℕ := ⌈2 / ε ^ 2⌉₊
    have h2pos : 0 < 2 / ε ^ 2 := by positivity
    have hM_pos : 0 < M := Nat.ceil_pos.mpr h2pos
    have hM_ge : 2 / ε ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
    have hM_upper : (M : ℝ) ≤ 28 * ε ^ (-(2 : ℝ)) := by
      have hceil : (M : ℝ) < 2 / ε ^ 2 + 1 := Nat.ceil_lt_add_one h2pos.le
      have hε2_lt : ε ^ 2 < 1 := by nlinarith
      have h1_lt : 1 < 1 / ε ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hε0)).mpr (by linarith)
      have hrpow : ε ^ (-(2 : ℝ)) = 1 / ε ^ 2 := by
        rw [Real.rpow_neg hε0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          one_div]
      have h2div : 2 / ε ^ 2 = 2 * (1 / ε ^ 2) := by ring
      rw [hrpow]
      linarith
    let u : ℝ → Lp ℝ 2 Q := fun t ↦ (memLp_halfIntervalInd Q t).toLp (halfIntervalInd t)
    have htoLp_eq : toLpClass Q (halfIntervalClass S) = u '' S := by
      ext v
      simp only [mem_toLpClass_iff, mem_halfIntervalClass_iff, Set.mem_image]
      constructor
      · rintro ⟨f, ⟨t, htS, rfl⟩, hf, rfl⟩
        exact ⟨t, htS, rfl⟩
      · rintro ⟨t, htS, rfl⟩
        exact ⟨halfIntervalInd t, ⟨t, htS, rfl⟩, memLp_halfIntervalInd Q t, rfl⟩
    let bin : ℝ → Fin M := fun t ↦
      ⟨min (M - 1) ⌊(M : ℝ) * Q.real (Set.Iio t)⌋₊, by omega⟩
    let B : Set (Fin M) := {b : Fin M | ∃ t ∈ S, bin t = b}
    classical
    let rep : Fin M → ℝ := fun b ↦ if hb : ∃ t ∈ S, bin t = b then hb.choose else 0
    have hrep_S {b : Fin M} (hb : b ∈ B) : rep b ∈ S := by
      have hb' : ∃ t ∈ S, bin t = b := hb
      dsimp only [rep]
      rw [dite_eq_left hb']
      exact hb'.choose_spec.1
    have hrep_bin {b : Fin M} (hb : b ∈ B) : bin (rep b) = b := by
      have hb' : ∃ t ∈ S, bin t = b := hb
      dsimp only [rep]
      rw [dite_eq_left hb']
      exact hb'.choose_spec.2
    let C : Set (Lp ℝ 2 Q) := (fun b : Fin M ↦ u (rep b)) '' B
    have hC_sub : C ⊆ toLpClass Q (halfIntervalClass S) := by
      rw [htoLp_eq]
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨rep b, hrep_S hb, rfl⟩
    have hC_cover : Metric.IsCover (Real.toNNReal ε) (toLpClass Q (halfIntervalClass S)) C := by
      rw [htoLp_eq]
      rintro _ ⟨t, htS, rfl⟩
      have hb : bin t ∈ B := ⟨t, htS, rfl⟩
      refine ⟨u (rep (bin t)), ⟨bin t, hb, rfl⟩, ?_⟩
      change edist (u t) (u (rep (bin t))) ≤ (Real.toNNReal ε : ℝ≥0∞)
      rw [edist_dist]
      change ENNReal.ofReal (dist (u t) (u (rep (bin t)))) ≤ ENNReal.ofReal ε
      refine ENNReal.ofReal_le_ofReal ?_
      have hb_eq : (bin t).1 = (bin (rep (bin t))).1 := congrArg Fin.val (hrep_bin hb).symm
      have ht_bnd := quantize_bin_bounds hM_pos (measureReal_nonneg (μ := Q) (s := Set.Iio t))
        measureReal_le_one
      have hr_bnd := quantize_bin_bounds hM_pos
        (measureReal_nonneg (μ := Q) (s := Set.Iio (rep (bin t)))) measureReal_le_one
      change ((bin t).1 : ℝ) ≤ _ ∧ _ ≤ ((bin t).1 : ℝ) + 1 at ht_bnd
      change ((bin (rep (bin t))).1 : ℝ) ≤ _ ∧ _ ≤ ((bin (rep (bin t))).1 : ℝ) + 1 at hr_bnd
      rw [← hb_eq] at hr_bnd
      have hdiff_Mp :
          |(M : ℝ) * Q.real (Set.Iio t) - (M : ℝ) * Q.real (Set.Iio (rep (bin t)))| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      have hdiff_p : |Q.real (Set.Iio t) - Q.real (Set.Iio (rep (bin t)))| ≤ ε ^ 2 := by
        have h1 : |Q.real (Set.Iio t) - Q.real (Set.Iio (rep (bin t)))| ≤ 1 / (M : ℝ) := by
          rw [le_div_iff₀ hM_pos_r]
          calc |Q.real (Set.Iio t) - Q.real (Set.Iio (rep (bin t)))| * (M : ℝ)
              = |(Q.real (Set.Iio t) - Q.real (Set.Iio (rep (bin t)))) * (M : ℝ)| := by
                rw [abs_mul, abs_of_pos hM_pos_r]
            _ = |(M : ℝ) * Q.real (Set.Iio t) - (M : ℝ) * Q.real (Set.Iio (rep (bin t)))| := by
                congr 1; ring
            _ ≤ 1 := hdiff_Mp
        have h2 : 1 / (M : ℝ) ≤ ε ^ 2 := by
          have h2M : 2 ≤ (M : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hM_ge
          rw [div_le_iff₀ hM_pos_r, mul_comm]
          linarith
        exact h1.trans h2
      have hdist_sq : dist (u t) (u (rep (bin t))) ^ 2 ≤ ε ^ 2 := by
        rw [dist_sq_toLp_halfIntervalInd]
        exact hdiff_p
      nlinarith [dist_nonneg (x := u t) (y := u (rep (bin t)))]
    have hC_card : C.encard ≤ (M : ℕ∞) := by
      calc C.encard
          ≤ B.encard := Set.encard_image_le _ B
        _ ≤ (Set.univ : Set (Fin M)).encard := Set.encard_le_encard (Set.subset_univ B)
        _ = (M : ℕ∞) := by simp
    exact ⟨M, (hC_cover.coveringNumber_le_encard hC_sub).trans hC_card, hM_upper⟩

end VCTypeHalfInterval

end Papers.arxiv_2607_12369
