module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import PaperLib.NumberTheory.NormalNumber.Basic
public import Papers.arxiv_2610_21899.CantorEighth
public import Papers.arxiv_2610_21899.DavenportErdosLeVeque
public import Papers.arxiv_2610_21899.Setting
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Second Proof of the Refutation of Isaac's Condition (TU): Fourier Decay

This module completes the second proof of the refutation of Isaac's Condition (TU) from
Ralf Stephan, *"Isaac's Condition (TU) is false"* (`arXiv:2610.21899v1`), unconditionally under
standard Lean axioms:

1. **Almost-everywhere normality of the convex pushforward**: combining polynomial Fourier decay
   of `mu8.map gB` (Mosquera–Shmerkin) with the Davenport–Erdős–LeVeque normality criterion yields
   that `gB ω` is simply normal (and in fact normal) to base `2` for `mu8`-almost every `ω`.
2. **Almost-everywhere irrationality of `ω ^ 2 / 4`**: since `mu8` has no atoms and the exceptional
   set `{ω : ℝ | ¬ Irrational (ω ^ 2 / 4)}` is countable (contained in `{±2 √q : q ∈ ℚ}`),
   `ω ^ 2 / 4` is irrational for `mu8`-almost every `ω`.
3. **Almost-everywhere counterexamples to Condition (TU)**: for `mu8`-almost every `ω`, the pair
   `(ν, ν') = (ω ^ 2 / 4, ω ^ 2 / 4 + 1 / 4)` lies in `(0, 1) × (0, 1)` with `ν` irrational,
   `SameTail ν ν'`, `Filter.limsup (freq √ν) Filter.atTop ≤ 2 / 5` (in fact `≤ 1 / 3`), and
   `Filter.Tendsto (freq √ν') Filter.atTop (nhds (1 / 2))`, hence strictly unequal upper
   frequencies.
4. **Refutation of Condition (TU) (second proof)**: exhibiting counterexamples and refuting
   `ConditionTUFull`, `ConditionTU`, and `ConditionTU_pos`.

## Main declarations

* `Papers.arxiv_2610_21899.ae_gB_tendsto_freq_mu8`,
  `Papers.arxiv_2610_21899.ae_gB_simplyNormal_mu8`,
  `Papers.arxiv_2610_21899.ae_gB_isNormalInBase_two_mu8`
* `Papers.arxiv_2610_21899.ae_irrational_sq_div_four_mu8`,
  `Papers.arxiv_2610_21899.ae_pos_le_one_seventh_mu8`
* `Papers.arxiv_2610_21899.ae_mu8_counterexample`
* `Papers.arxiv_2610_21899.exists_counterexample_fourier`,
  `Papers.arxiv_2610_21899.not_conditionTUFull_fourier`,
  `Papers.arxiv_2610_21899.not_conditionTU_fourier`,
  `Papers.arxiv_2610_21899.not_conditionTU_pos_fourier`

## Source correspondence

* `paper-Isaac-TU.tex`:
  * Second proof of `\label{thm:main}` and Remark following it — `ae_gB_tendsto_freq_mu8`,
    `ae_gB_simplyNormal_mu8`, `ae_gB_isNormalInBase_two_mu8`, `ae_irrational_sq_div_four_mu8`,
    `ae_mu8_counterexample`, `exists_counterexample_fourier`, `not_conditionTUFull_fourier`,
    `not_conditionTU_fourier`, `not_conditionTU_pos_fourier`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21899

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Almost-everywhere normality of `gB ω` and irrationality of `ω ^ 2 / 4` under `mu8` -/

/-- For `mu8`-almost every `ω`, the dyadic relative frequency `freq (gB ω) N` converges to
`1 / 2`. -/
theorem ae_gB_tendsto_freq_mu8 :
    ∀ᵐ ω ∂mu8, Filter.Tendsto (freq (gB ω)) Filter.atTop (nhds (1 / 2)) := by
  obtain ⟨σ, hσ, C, _, hdecay⟩ := fourierDecay_gB_mu8
  have hae : ∀ᵐ z ∂(mu8.map gB), Filter.Tendsto (freq z) Filter.atTop (nhds (1 / 2)) :=
    ae_tendsto_freq_of_fourierDecay hσ hdecay
  exact ae_of_ae_map measurable_gB.aemeasurable hae

/-- For `mu8`-almost every `ω`, the image `gB ω = √(ω ^ 2 / 4 + 1 / 4)` is simply normal in
base `2`. -/
theorem ae_gB_simplyNormal_mu8 :
    ∀ᵐ ω ∂mu8, Real.IsSimplyNormal 2 (gB ω) := by
  filter_upwards [ae_gB_tendsto_freq_mu8] with ω hω
  exact (isSimplyNormal_two_iff_tendsto_freq (gB ω)).mpr hω

/-- For `mu8`-almost every `ω`, the image `gB ω = √(ω ^ 2 / 4 + 1 / 4)` is normal in base `2`. -/
theorem ae_gB_isNormalInBase_two_mu8 :
    ∀ᵐ ω ∂mu8, Real.IsNormalInBase 2 (gB ω) := by
  obtain ⟨σ, hσ, C, _, hdecay⟩ := fourierDecay_gB_mu8
  have hae : ∀ᵐ z ∂(mu8.map gB), Real.IsNormalInBase 2 z :=
    ae_isNormalInBase_two_of_fourierDecay hσ hdecay
  exact ae_of_ae_map measurable_gB.aemeasurable hae

/-- For `mu8`-almost every `ω`, the real number `ω ^ 2 / 4` is irrational. -/
theorem ae_irrational_sq_div_four_mu8 :
    ∀ᵐ ω ∂mu8, Irrational (ω ^ 2 / 4) := by
  let S : Set ℝ := ⋃ q : ℚ, ({2 * Real.sqrt (q : ℝ), -(2 * Real.sqrt (q : ℝ))} : Set ℝ)
  have hsub : {ω : ℝ | ¬ Irrational (ω ^ 2 / 4)} ⊆ S := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Irrational, Set.mem_range, not_exists, not_forall,
      not_not] at hω
    obtain ⟨q, hq⟩ := hω
    have hq_nonneg : 0 ≤ (q : ℝ) := by
      have : 0 ≤ ω ^ 2 / 4 := by positivity
      linarith
    have hsq : ω ^ 2 = (2 * Real.sqrt (q : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_nonneg]
      linarith
    have hcases : ω = 2 * Real.sqrt (q : ℝ) ∨ ω = -(2 * Real.sqrt (q : ℝ)) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    exact Set.mem_iUnion.mpr ⟨q, by simpa using hcases⟩
  have hcount : S.Countable := Set.countable_iUnion fun q ↦ (Set.toFinite _).countable
  have hzero : mu8 S = 0 := hcount.measure_zero mu8
  have hmeas0 : mu8 {ω : ℝ | ¬ Irrational (ω ^ 2 / 4)} = 0 :=
    measure_mono_null hsub hzero
  rw [ae_iff]
  exact hmeas0

/-- For `mu8`-almost every `ω`, `ω` lies in the range of `cantor8` and satisfies
`0 < ω ≤ 1 / 7`. -/
theorem ae_pos_le_one_seventh_mu8 :
    ∀ᵐ ω ∂mu8, ω ∈ Set.range cantor8 ∧ 0 < ω ∧ ω ≤ 1 / 7 := by
  have hne0 : ∀ᵐ ω ∂mu8, ω ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_mem_range_cantor8_mu8, hne0] with ω hmem hne
  obtain ⟨ι, rfl⟩ := hmem
  exact ⟨⟨ι, rfl⟩, lt_of_le_of_ne (cantor8_nonneg ι) hne.symm, cantor8_le_one_seventh ι⟩

/-! ### Almost-everywhere counterexamples and second proof of Theorem 1.1 -/

/-- For `mu8`-almost every `ω`, the same-tail pair `(ω ^ 2 / 4, ω ^ 2 / 4 + 1 / 4)` lies in
`(0, 1) × (0, 1)` with `ω ^ 2 / 4` irrational, satisfies
`Filter.limsup (freq √(ω ^ 2 / 4)) Filter.atTop ≤ 2 / 5` and
`Filter.Tendsto (freq √(ω ^ 2 / 4 + 1 / 4)) Filter.atTop (nhds (1 / 2))`, and therefore violates
the full-sequence Condition (TU). -/
theorem ae_mu8_counterexample :
    ∀ᵐ ω ∂mu8,
      ω ^ 2 / 4 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ω ^ 2 / 4 + 1 / 4 ∈ Set.Ioo (0 : ℝ) 1 ∧
      Irrational (ω ^ 2 / 4) ∧
      SameTail (ω ^ 2 / 4) (ω ^ 2 / 4 + 1 / 4) ∧
      Filter.limsup (freq √(ω ^ 2 / 4)) Filter.atTop ≤ 2 / 5 ∧
      Filter.Tendsto (freq √(ω ^ 2 / 4 + 1 / 4)) Filter.atTop (nhds (1 / 2)) ∧
      Filter.limsup (freq √(ω ^ 2 / 4)) Filter.atTop ≠
        Filter.limsup (freq √(ω ^ 2 / 4 + 1 / 4)) Filter.atTop := by
  filter_upwards [ae_pos_le_one_seventh_mu8, ae_irrational_sq_div_four_mu8,
    ae_gB_tendsto_freq_mu8] with ω hpos hirr hnorm
  obtain ⟨⟨ι, rfl⟩, hω_pos, hω_le⟩ := hpos
  have hν_mem : cantor8 ι ^ 2 / 4 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by nlinarith⟩
  have hν'_mem : cantor8 ι ^ 2 / 4 + 1 / 4 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by nlinarith⟩
  have htail : SameTail (cantor8 ι ^ 2 / 4) (cantor8 ι ^ 2 / 4 + 1 / 4) := by
    rw [sameTail_iff]
    have hdiff : cantor8 ι ^ 2 / 4 + 1 / 4 - cantor8 ι ^ 2 / 4 =
        ((1 : ℤ) : ℝ) / (2 : ℝ) ^ 2 := by
      norm_num
    rw [hdiff]
    exact div_two_pow_mem_dyadicSubring 1 2
  have hsqrt1 : √(cantor8 ι ^ 2 / 4) = cantor8 ι / 2 := by
    have hsq : cantor8 ι ^ 2 / 4 = (cantor8 ι / 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hsqrt2 : √(cantor8 ι ^ 2 / 4 + 1 / 4) = gB (cantor8 ι) := (gB_def (cantor8 ι)).symm
  have hls1 : Filter.limsup (freq √(cantor8 ι ^ 2 / 4)) Filter.atTop ≤ 2 / 5 := by
    rw [hsqrt1]
    exact limsup_freq_half_cantor8_le ι
  have htend2 :
      Filter.Tendsto (freq √(cantor8 ι ^ 2 / 4 + 1 / 4)) Filter.atTop (nhds (1 / 2)) := by
    rw [hsqrt2]
    exact hnorm
  have hls2 : Filter.limsup (freq √(cantor8 ι ^ 2 / 4 + 1 / 4)) Filter.atTop = 1 / 2 :=
    limsup_freq_eq_of_tendsto htend2
  have hne : Filter.limsup (freq √(cantor8 ι ^ 2 / 4)) Filter.atTop ≠
      Filter.limsup (freq √(cantor8 ι ^ 2 / 4 + 1 / 4)) Filter.atTop := by
    linarith
  exact ⟨hν_mem, hν'_mem, hirr, htail, hls1, htend2, hne⟩

/-- Explicit existence of a same-tail counterexample pair `(ν, ν')` to Condition (TU) via the
Fourier-decay proof. -/
theorem exists_counterexample_fourier :
    ∃ ν ν' : ℝ,
      ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      ν' ∈ Set.Ioo (0 : ℝ) 1 ∧
      Irrational ν ∧
      SameTail ν ν' ∧
      Filter.limsup (freq √ν) Filter.atTop ≠ Filter.limsup (freq √ν') Filter.atTop := by
  have : Filter.NeBot (ae mu8) := IsProbabilityMeasure.ae_neBot
  obtain ⟨ω, hν, hν', hirr, htail, -, -, hne⟩ := ae_mu8_counterexample.exists
  exact ⟨ω ^ 2 / 4, ω ^ 2 / 4 + 1 / 4, hν, hν', hirr, htail, hne⟩

/-- The full-sequence form `ConditionTUFull` of Isaac's Condition (TU) is false (Fourier-decay
proof). -/
theorem not_conditionTUFull_fourier : ¬ ConditionTUFull := by
  intro hTU
  obtain ⟨ν, ν', hν, hν', hirr, htail, hne⟩ := exists_counterexample_fourier
  exact hne (conditionTUFull_iff.mp hTU hν hν' hirr htail)

/-- Isaac's Condition (TU) is false (Fourier-decay proof). -/
theorem not_conditionTU_fourier : ¬ ConditionTU :=
  fun hTU ↦ not_conditionTUFull_fourier hTU.conditionTUFull

/-- The positive-index variant `ConditionTU_pos` of Isaac's Condition (TU) is false
(Fourier-decay proof). -/
theorem not_conditionTU_pos_fourier : ¬ ConditionTU_pos :=
  fun hTU ↦ not_conditionTUFull_fourier hTU.conditionTUFull

end Papers.arxiv_2610_21899
