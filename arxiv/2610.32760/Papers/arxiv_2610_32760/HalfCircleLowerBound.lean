module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.PolarTransform
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Probability.Kernel.WithDensity

/-!
# Section V Worst-Case Slow Polarization Lower Bound (`Ω(1 / log N)`)

This module formalizes the worst-case slow-polarization example from Section V
of Sriramu, Gavalakis, Kontoyiannis, and Wagner (`arXiv:2610.32760v1`):

For a deterministic source `X = 0` (`X = PUnit`) and output `Y` uniformly distributed over a
half-circle of measure `1 / 2` on `AddCircle (1 : ℝ)` (`Metric.closedBall 0 (1 / 4)`):
1. The channel conditional differential entropy is `h(Y | X) = -log 2` (`-h(Y | X) = log 2`).
2. Across all `N = 2^n` synthetic polar subchannels `U_i | U_1^{i-1}, X^N`, the average
   conditional differential entropy satisfies `(1 / N) ∑_{i=1}^N h(U_i | U_1^{i-1}, X^N) = -log 2`.
3. Whenever every subchannel satisfies `-h(U_i | U_1^{i-1}, X^N) ≤ C log N` (`C log N > 0`), for
   every `0 < ε < log 2`, at least a `(log 2 - ε) / (C log N)` (`Ω(1 / log N)`) fraction of
   subchannels satisfy `-h(U_i | U_1^{i-1}, X^N) ≥ ε`.

## Main declarations

- `Papers.arxiv_2610_32760.halfCircleSet`, `Papers.arxiv_2610_32760.halfCircleMeasure`,
  `Papers.arxiv_2610_32760.halfCircleJoint`: uniform distribution on a half-circle of length
  `1 / 2` paired with deterministic `X = 0`.
- `Papers.arxiv_2610_32760.halfCircleJoint_entropy`,
  `Papers.arxiv_2610_32760.halfCircleJoint_negEntropy`: exact initial entropy `h(Y | X) = -log 2`.
- `Papers.arxiv_2610_32760.halfCircleJoint_avg_subchannel_entropy`: exact average subchannel
  conditional differential entropy `(1 / 2^n) ∑_i h(U_i | U_1^{i-1}, X^N) = -log 2`.
- `Papers.arxiv_2610_32760.halfCircleJoint_unpolarized_fraction_lower_bound`: `Ω(1 / log N)`
  lower bound on the fraction of unpolarized subchannels.

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Section V
(, Equations `(26)`–`(28)`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760 Papers.arxiv_2610_32760.Channel

section HalfCircleSlowPolarization

private instance isProbabilityMeasure_volume_addCircle_one'' :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨by simp [AddCircle.measure_univ]⟩

/-- Half-circle interval `[-1/4, 1/4] mod 1` of length `1 / 2` on `AddCircle (1 : ℝ)`. -/
noncomputable def halfCircleSet : Set (AddCircle (1 : ℝ)) :=
  Metric.closedBall 0 (1 / 4)

theorem measurableSet_halfCircleSet : MeasurableSet halfCircleSet :=
  Metric.isClosed_closedBall.measurableSet

theorem volume_halfCircleSet : (volume : Measure (AddCircle (1 : ℝ))) halfCircleSet = 1 / 2 := by
  rw [halfCircleSet, AddCircle.volume_closedBall]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem volume_real_halfCircleSet :
    (volume : Measure (AddCircle (1 : ℝ))).real halfCircleSet = 1 / 2 := by
  simp [Measure.real, volume_halfCircleSet]

/-- Uniform probability measure on `halfCircleSet` with density `2 · 1_{halfCircleSet}` relative to
normalized Haar measure on `AddCircle (1 : ℝ)`. -/
noncomputable def halfCircleMeasure : Measure (AddCircle (1 : ℝ)) :=
  volume.withDensity (halfCircleSet.indicator fun _ ↦ 2)

scoped instance isProbabilityMeasure_halfCircleMeasure :
    IsProbabilityMeasure halfCircleMeasure := by
  refine ⟨?_⟩
  rw [halfCircleMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_halfCircleSet, lintegral_const, Measure.restrict_apply_univ,
    volume_halfCircleSet, one_div]
  exact ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)

/-- Joint distribution `(X, Y)` with deterministic `X = 0` (`X = PUnit`) and `Y` uniformly
distributed on `halfCircleSet`. -/
noncomputable def halfCircleJoint : Measure (PUnit × AddCircle (1 : ℝ)) :=
  (Measure.dirac ()).prod halfCircleMeasure

scoped instance isProbabilityMeasure_halfCircleJoint : IsProbabilityMeasure halfCircleJoint := by
  unfold halfCircleJoint
  infer_instance

/-- Differential entropy of `halfCircleMeasure` equals `-Real.log 2`. -/
theorem haarDiffEntropy_halfCircleMeasure :
    haarDiffEntropy (AddCircle (1 : ℝ)) halfCircleMeasure = ((-Real.log 2 : ℝ) : EReal) := by
  let f : AddCircle (1 : ℝ) → ℝ≥0 := halfCircleSet.indicator (fun _ ↦ 2)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_halfCircleSet
  have hfun_enn : (fun x : AddCircle (1 : ℝ) ↦ (f x : ℝ≥0∞)) =
      halfCircleSet.indicator (fun _ ↦ 2) := by
    ext x
    by_cases hx : x ∈ halfCircleSet
    · simp only [f, Set.indicator_of_mem hx, ENNReal.coe_ofNat]
    · simp only [f, Set.indicator_of_notMem hx, ENNReal.coe_zero]
  have hmeas_eq : halfCircleMeasure =
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity (fun x ↦ f x) := by
    rw [halfCircleMeasure, Measure.addHaarProbMeasure_addCircle_one_eq_volume, hfun_enn]
  have hfun_log : (fun x : AddCircle (1 : ℝ) ↦ (f x : ℝ) * Real.log (f x)) =
      halfCircleSet.indicator (fun _ ↦ 2 * Real.log 2) := by
    ext x
    by_cases hx : x ∈ halfCircleSet
    · simp only [f, Set.indicator_of_mem hx, NNReal.coe_ofNat]
    · simp only [f, Set.indicator_of_notMem hx, NNReal.coe_zero, zero_mul]
  have hint_log : Integrable (fun x : AddCircle (1 : ℝ) ↦ (f x : ℝ) * Real.log (f x))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) := by
    rw [hfun_log]
    exact (integrableOn_const (hs := measure_ne_top _ halfCircleSet)).integrable_indicator
      measurableSet_halfCircleSet
  have hint_eq : ∫ x : AddCircle (1 : ℝ), (f x : ℝ) * Real.log (f x)
      ∂Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) = Real.log 2 := by
    rw [hfun_log, integral_indicator measurableSet_halfCircleSet,
      Measure.addHaarProbMeasure_addCircle_one_eq_volume, setIntegral_const, smul_eq_mul,
      volume_real_halfCircleSet]
    ring
  rw [hmeas_eq, haarDiffEntropy_withDensity (AddCircle (1 : ℝ)) hf_meas.aemeasurable hint_log,
    hint_eq, EReal.coe_neg]

/-- Conditional Kullback–Leibler divergence of `halfCircleJoint` equals `ENNReal.ofReal (log 2)`. -/
theorem halfCircleJoint_condKlDiv :
    (Channel.ofJoint halfCircleJoint).condKlDiv = ENNReal.ofReal (Real.log 2) := by
  have : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  rw [Channel.ofJoint_condKlDiv, halfCircleJoint, Measure.fst_prod,
    Measure.klDiv_prod_right, measure_univ, one_mul]
  have hkl : klDiv halfCircleMeasure (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤ := by
    rw [← haarDiffEntropy_ne_bot_iff, haarDiffEntropy_halfCircleMeasure]
    exact EReal.coe_ne_bot _
  have htoReal : (klDiv halfCircleMeasure (Measure.addHaarProbMeasure (AddCircle (1 : ℝ)))).toReal =
      Real.log 2 := by
    have h := toReal_haarDiffEntropy halfCircleMeasure
    rw [haarDiffEntropy_halfCircleMeasure, EReal.toReal_coe] at h
    linarith only [h]
  rw [← ENNReal.ofReal_toReal hkl, htoReal]

/-- Conditional differential entropy `h(Y | X) = -log 2` for the half-circle source. -/
theorem halfCircleJoint_entropy :
    (Channel.ofJoint halfCircleJoint).entropy = ((-Real.log 2 : ℝ) : EReal) := by
  rw [Channel.entropy_eq_neg_condKlDiv, halfCircleJoint_condKlDiv,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num)), EReal.coe_neg]

/-- Conditional negentropy `-h(Y | X) = log 2` for the half-circle source. -/
theorem halfCircleJoint_negEntropy :
    (Channel.ofJoint halfCircleJoint).negEntropy = Real.log 2 := by
  rw [Channel.negEntropy_def, halfCircleJoint_condKlDiv,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

/-- **Average subchannel conditional differential entropy (`\eqref{eq:HalfAvg}`)**:
`(1 / 2^n) ∑_{i=1}^{2^n} h(U_i | U_1^{i-1}, X^N) = -log 2`. -/
theorem halfCircleJoint_avg_subchannel_entropy (n : ℕ) :
    (∑ i : Fin (2 ^ n), (jointSubchannel halfCircleJoint n i).entropy.toReal) / (2 : ℝ) ^ n =
      -Real.log 2 := by
  have : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  have hkl : (Channel.ofJoint halfCircleJoint).condKlDiv ≠ ⊤ := by
    rw [halfCircleJoint_condKlDiv]
    exact ENNReal.ofReal_ne_top
  have hsum := sum_jointSubchannel_negEntropy halfCircleJoint hkl n
  have hsum_ent : ∑ i : Fin (2 ^ n), (jointSubchannel halfCircleJoint n i).entropy.toReal =
      -((2 : ℝ) ^ n * Real.log 2) := by
    have heq : ∀ i : Fin (2 ^ n),
        (jointSubchannel halfCircleJoint n i).entropy.toReal =
          -(jointSubchannel halfCircleJoint n i).negEntropy := fun i ↦
      Channel.toReal_entropy_eq_neg_negEntropy _
    simp_rw [heq, Finset.sum_neg_distrib, hsum, halfCircleJoint_negEntropy]
  rw [hsum_ent, neg_div, mul_div_cancel_left₀ _ (by positivity)]

/-- **Worst-case slow-polarization lower bound (`Ω(1 / log N)`)**:
if every subchannel of `halfCircleJoint` at block length `N = 2^n` satisfies
`-h(U_i | U_1^{i-1}, X^N) ≤ C log N` with `0 < C log N`, then for any `0 < ε`, the fraction of
subchannels with `-h(U_i | U_1^{i-1}, X^N) ≥ ε` is at least `(log 2 - ε) / (C log N)`. -/
theorem halfCircleJoint_unpolarized_fraction_lower_bound (n : ℕ) {C ε : ℝ}
    (hClog_pos : 0 < C * Real.log ((2 : ℝ) ^ n))
    (hε0 : 0 < ε)
    (hub : ∀ i : Fin (2 ^ n),
      -(jointSubchannel halfCircleJoint n i).entropy.toReal ≤ C * Real.log ((2 : ℝ) ^ n)) :
    (Real.log 2 - ε) / (C * Real.log ((2 : ℝ) ^ n)) ≤
      ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
        ε ≤ -(jointSubchannel halfCircleJoint n i).entropy.toReal).card : ℝ) / (2 : ℝ) ^ n := by
  let S : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun i : Fin (2 ^ n) ↦
      ε ≤ -(jointSubchannel halfCircleJoint n i).entropy.toReal
  let f : Fin (2 ^ n) → ℝ := fun i ↦ -(jointSubchannel halfCircleJoint n i).entropy.toReal
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_f : ∑ i : Fin (2 ^ n), f i = (2 : ℝ) ^ n * Real.log 2 := by
    have havg := halfCircleJoint_avg_subchannel_entropy n
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h1 : ∑ i : Fin (2 ^ n), (jointSubchannel halfCircleJoint n i).entropy.toReal =
        -((2 : ℝ) ^ n * Real.log 2) := by
      have h2 := (div_eq_iff hpow_ne).mp havg
      linarith only [h2]
    dsimp only [f]
    rw [Finset.sum_neg_distrib, h1, neg_neg]
  have hsplit : ∑ i : Fin (2 ^ n), f i =
      (∑ i ∈ S, f i) + ∑ i ∈ Finset.univ \ S, f i :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hsum_S : ∑ i ∈ S, f i ≤ (S.card : ℝ) * (C * Real.log ((2 : ℝ) ^ n)) := by
    calc ∑ i ∈ S, f i ≤ ∑ _i ∈ S, (C * Real.log ((2 : ℝ) ^ n)) :=
          Finset.sum_le_sum fun i _ ↦ hub i
      _ = (S.card : ℝ) * (C * Real.log ((2 : ℝ) ^ n)) := by simp
  have hsum_Sc : ∑ i ∈ Finset.univ \ S, f i ≤ (2 : ℝ) ^ n * ε := by
    have hle_eps : ∀ i ∈ Finset.univ \ S, f i ≤ ε := by
      intro i hi
      have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotS
      exact hnotS.le
    have hcard_le : ((Finset.univ \ S).card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (Finset.univ \ S).card ≤ (Finset.univ : Finset (Fin (2 ^ n))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa using (Nat.cast_le.mpr h1 : ((Finset.univ \ S).card : ℝ) ≤ _)
    calc ∑ i ∈ Finset.univ \ S, f i ≤ ∑ _i ∈ Finset.univ \ S, ε := Finset.sum_le_sum hle_eps
      _ = ((Finset.univ \ S).card : ℝ) * ε := by simp
      _ ≤ (2 : ℝ) ^ n * ε := mul_le_mul_of_nonneg_right hcard_le hε0.le
  have hbound : (2 : ℝ) ^ n * (Real.log 2 - ε) ≤
      (S.card : ℝ) * (C * Real.log ((2 : ℝ) ^ n)) := by
    linarith only [hsum_f, hsplit, hsum_S, hsum_Sc]
  rw [div_le_div_iff₀ hClog_pos hpow_pos]
  linarith only [hbound]

end HalfCircleSlowPolarization

end Papers.arxiv_2610_32760
