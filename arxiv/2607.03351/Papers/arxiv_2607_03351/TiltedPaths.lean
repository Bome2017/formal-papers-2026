module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import Papers.arxiv_2607_03351.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Linearly Tilted Paths and Bounded Radon–Nikodym Neighborhoods

This module formalizes Lemma 1 of Appendix B of
*Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), together with the
bounded Radon–Nikodym neighborhood model `boundedTiltModel` and its conditional expectation
identities.

## Main declarations

- `Papers.arxiv_2607_03351.scoreRadius`, `Papers.arxiv_2607_03351.tiltedPath`,
  `Papers.arxiv_2607_03351.isProbabilityMeasure_tiltedPath`,
  `Papers.arxiv_2607_03351.tiltedPath_measure_bounds`: linearly tilted probability paths
  $P_\varepsilon$ with density $1 + \varepsilon s$ and two-sided measure bounds.
- `Papers.arxiv_2607_03351.boundedTiltModel`,
  `Papers.arxiv_2607_03351.self_mem_boundedTiltModel`,
  `Papers.arxiv_2607_03351.boundedTiltModel_subset_l2OutcomeModel`: bounded Radon–Nikodym
  neighborhood $(2^{-1}) P \le Q \le 2 P$ containing every small tilted path.
- `Papers.arxiv_2607_03351.tiltedPath_hasDQMScoreAt`,
  `Papers.arxiv_2607_03351.tiltedPath_hasModelDQMScoreAt_boundedTiltModel`,
  `Papers.arxiv_2607_03351.tiltedPath_hasModelDQMScoreAt`: DQM differentiability of `tiltedPath`.
- `Papers.arxiv_2607_03351.condExp_snd_boundedTilt_ae_eq`,
  `Papers.arxiv_2607_03351.condExp_snd_tiltedPath_ae_eq`,
  `Papers.arxiv_2607_03351.regressionFn_tiltedPath_ae_eq`,
  `Papers.arxiv_2607_03351.lem_def_of_paths`: tilted conditional expectation ratio formulas.

## Source correspondence

- `\label{lem: def of paths}`: `scoreRadius`, `tiltedPath`, `isProbabilityMeasure_tiltedPath`,
  `tiltedPath_mem_l2OutcomeModel`, `tiltedPath_hasDQMScoreAt`, `condExp_snd_tiltedPath_ae_eq`,
  `regressionFn_tiltedPath_ae_eq`, `lem_def_of_paths`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_03351

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section TiltedPaths

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Half-reciprocal tilt radius $\frac{1}{2} B^{-1}$ for `B > 0`, defaulting to `1` when
`B ≤ 0` (so `|ε| < scoreRadius B` always implies `|ε| * B ≤ 1 / 2`). -/
@[expose] def scoreRadius (B : ℝ) : ℝ :=
  if B ≤ 0 then 1 else (2 * B)⁻¹

theorem scoreRadius_def (B : ℝ) :
    scoreRadius B = if B ≤ 0 then 1 else (2 * B)⁻¹ := rfl

theorem scoreRadius_pos (B : ℝ) : 0 < scoreRadius B := by
  rw [scoreRadius_def]
  split_ifs with h
  · norm_num
  · push Not at h
    positivity

theorem scoreRadius_eq_of_pos {B : ℝ} (hB : 0 < B) : scoreRadius B = (2 * B)⁻¹ := by
  rw [scoreRadius_def]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hB (not_lt.mpr hle)

theorem abs_mul_le_half_of_lt_scoreRadius {B ε : ℝ} (hB0 : 0 ≤ B) (hε : |ε| < scoreRadius B) :
    |ε| * B ≤ 1 / 2 := by
  by_cases hB : B ≤ 0
  · have hB_eq : B = 0 := le_antisymm hB hB0
    simp [hB_eq]
  · push Not at hB
    rw [scoreRadius_eq_of_pos hB] at hε
    have hmul := mul_le_mul_of_nonneg_right hε.le hB0
    have hBne : B ≠ 0 := hB.ne'
    have heq : (2 * B)⁻¹ * B = 1 / 2 := by field_simp [hBne]
    exact hmul.trans_eq heq

/-- Linearly tilted path of measures `P.withDensity (fun p ↦ ENNReal.ofReal (1 + ε * s p))`
from Lemma 1 of Appendix B. -/
@[expose] def tiltedPath {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Ω → ℝ)
    (ε : ℝ) : Measure Ω :=
  P.withDensity fun p ↦ ENNReal.ofReal (1 + ε * s p)

theorem tiltedPath_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Ω → ℝ) (ε : ℝ) :
    tiltedPath P s ε = P.withDensity fun p ↦ ENNReal.ofReal (1 + ε * s p) := rfl

@[simp]
theorem tiltedPath_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Ω → ℝ) :
    tiltedPath P s 0 = P := by
  rw [tiltedPath_def]
  have h1 : (fun p : Ω ↦ ENNReal.ofReal (1 + (0 : ℝ) * s p)) = 1 := by ext p; simp
  rw [h1, withDensity_one]

/-- Pointwise bounds `1 / 2 ≤ 1 + ε * s p ≤ 2` (`\eqref{eq:p_eps}`) when `|ε| * B ≤ 1 / 2`. -/
theorem tiltedPath_density_bounds {Ω : Type*} {s : Ω → ℝ} {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hεB : |ε| * B ≤ 1 / 2) (p : Ω) :
    1 / 2 ≤ 1 + ε * s p ∧ 1 + ε * s p ≤ 2 := by
  have hmul : |ε * s p| ≤ 1 / 2 := by
    calc |ε * s p| = |ε| * |s p| := abs_mul ε (s p)
      _ ≤ |ε| * B := mul_le_mul_of_nonneg_left (hs_bdd p) (abs_nonneg ε)
      _ ≤ 1 / 2 := hεB
  obtain ⟨hl, hu⟩ := abs_le.mp hmul
  constructor <;> linarith

private lemma tiltedPath_integrable_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Ω → ℝ} (hsm : Measurable s) {B : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (ε : ℝ) :
    Integrable (fun p : Ω ↦ 1 + ε * s p) P := by
  have hs_int : Integrable s P :=
    Integrable.of_bound hsm.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
  exact (integrable_const (1 : ℝ)).add (hs_int.const_mul ε)

/-- For `|ε| * B ≤ 1 / 2`, `tiltedPath P s ε` is a probability measure. -/
theorem isProbabilityMeasure_tiltedPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Ω → ℝ} (hsm : Measurable s) {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    IsProbabilityMeasure (tiltedPath P s ε) := by
  refine ⟨?_⟩
  rw [tiltedPath_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tiltedPath_integrable_density hsm hs_bdd ε)
      (ae_of_all _ fun p ↦ show 0 ≤ 1 + ε * s p from
        by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1])]
  have hs_int : Integrable s P :=
    Integrable.of_bound hsm.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hs_bdd p)
  rw [integral_add (integrable_const (1 : ℝ)) (hs_int.const_mul ε), integral_const,
    probReal_univ, smul_eq_mul, mul_one, integral_const_mul, hs_mean, mul_zero, add_zero,
    ENNReal.ofReal_one]

/-- Extract `IsFiniteMeasure` from `IsProbabilityMeasure`. -/
theorem isFiniteMeasure_of_isProbability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (h : IsProbabilityMeasure P) : IsFiniteMeasure P :=
  ⟨by rw [h.measure_univ]; exact ENNReal.one_lt_top⟩

/-- For `|ε| * B ≤ 1 / 2`, `tiltedPath P s ε` is a finite measure. -/
theorem isFiniteMeasure_tiltedPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Ω → ℝ} (hsm : Measurable s) {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    IsFiniteMeasure (tiltedPath P s ε) :=
  isFiniteMeasure_of_isProbability (isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB)

/-- Measure sandwich `(2⁻¹ : ℝ≥0∞) • P ≤ tiltedPath P s ε ≤ (2 : ℝ≥0∞) • P`. -/
theorem tiltedPath_measure_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} {B ε : ℝ} (hs_bdd : ∀ p, |s p| ≤ B) (hεB : |ε| * B ≤ 1 / 2) :
    (2⁻¹ : ℝ≥0∞) • P ≤ tiltedPath P s ε ∧ tiltedPath P s ε ≤ (2 : ℝ≥0∞) • P := by
  constructor
  · refine Measure.le_intro fun A hA _ ↦ ?_
    rw [tiltedPath_def, withDensity_apply _ hA, smul_apply, smul_eq_mul, ← setLIntegral_const]
    refine setLIntegral_mono' hA fun p _ ↦ ?_
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal (tiltedPath_density_bounds hs_bdd hεB p).1
  · refine Measure.le_intro fun A hA _ ↦ ?_
    rw [tiltedPath_def, withDensity_apply _ hA, smul_apply, smul_eq_mul, ← setLIntegral_const]
    refine setLIntegral_mono' hA fun p _ ↦ ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal (tiltedPath_density_bounds hs_bdd hεB p).2

/-- Inversion of `(2⁻¹ : ℝ≥0∞) • P ≤ Q` to `P ≤ (2 : ℝ≥0∞) • Q`. -/
theorem le_two_smul_of_half_smul_le {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    (hPQ : (2⁻¹ : ℝ≥0∞) • P ≤ Q) : P ≤ (2 : ℝ≥0∞) • Q := by
  intro A
  have hmul : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) • P) A ≤ (2 : ℝ≥0∞) * Q A := by gcongr
  rw [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul] at hmul
  simpa [smul_apply, smul_eq_mul] using hmul

/-- Measure domination `P ≤ (2 : ℝ≥0∞) • tiltedPath P s ε` for `|ε| * B ≤ 1 / 2`. -/
theorem le_two_smul_tiltedPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} {B ε : ℝ} (hs_bdd : ∀ p, |s p| ≤ B) (hεB : |ε| * B ≤ 1 / 2) :
    P ≤ (2 : ℝ≥0∞) • tiltedPath P s ε :=
  le_two_smul_of_half_smul_le (tiltedPath_measure_bounds hs_bdd hεB).1

/-- Bounded Radon–Nikodym neighborhood around `P`: probability measures `Q` satisfying
`(2⁻¹ : ℝ≥0∞) • P ≤ Q ≤ (2 : ℝ≥0∞) • P`. -/
@[expose] def boundedTiltModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ (2⁻¹ : ℝ≥0∞) • P ≤ Q ∧ Q ≤ (2 : ℝ≥0∞) • P}

theorem boundedTiltModel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    boundedTiltModel P =
      {Q | IsProbabilityMeasure Q ∧ (2⁻¹ : ℝ≥0∞) • P ≤ Q ∧ Q ≤ (2 : ℝ≥0∞) • P} := rfl

@[simp, grind =]
theorem mem_boundedTiltModel_iff {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} :
    Q ∈ boundedTiltModel P ↔
      IsProbabilityMeasure Q ∧ (2⁻¹ : ℝ≥0∞) • P ≤ Q ∧ Q ≤ (2 : ℝ≥0∞) • P := Iff.rfl

theorem self_mem_boundedTiltModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : P ∈ boundedTiltModel P := by
  rw [mem_boundedTiltModel_iff]
  refine ⟨inferInstance, fun A ↦ ?_, fun A ↦ ?_⟩
  · rw [smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left zero_le (by norm_num)
  · rw [smul_apply, smul_eq_mul]; exact le_mul_of_one_le_left zero_le (by norm_num)

theorem boundedTiltModel_subset_l2OutcomeModel {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ l2OutcomeModel 𝒳) : boundedTiltModel P ⊆ l2OutcomeModel 𝒳 := by
  intro Q hQ
  rw [mem_boundedTiltModel_iff] at hQ
  rw [mem_l2OutcomeModel_iff]
  exact ⟨hQ.1, (hP.2.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure hQ.2.2⟩

theorem tiltedPath_mem_boundedTiltModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Ω → ℝ} (hsm : Measurable s) {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    tiltedPath P s ε ∈ boundedTiltModel P :=
  ⟨isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB,
    tiltedPath_measure_bounds hs_bdd hεB⟩

/-- When `P ∈ l2OutcomeModel 𝒳` and `|ε| * B ≤ 1 / 2`, `tiltedPath P s ε ∈ l2OutcomeModel 𝒳`. -/
theorem tiltedPath_mem_l2OutcomeModel {P : Measure (𝒳 × ℝ)} (hP : P ∈ l2OutcomeModel 𝒳)
    {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B ε : ℝ} (hs_bdd : ∀ p, |s p| ≤ B)
    (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    tiltedPath P s ε ∈ l2OutcomeModel 𝒳 := by
  have hprobP : IsProbabilityMeasure P := hP.1
  exact boundedTiltModel_subset_l2OutcomeModel hP
    (tiltedPath_mem_boundedTiltModel hsm hs_bdd hs_mean hεB)

/-- The linearly tilted path `tiltedPath P s` is differentiable in quadratic mean at `P` with
score `s`. -/
theorem tiltedPath_hasDQMScoreAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Ω → ℝ} (hsm : Measurable s) {B : ℝ} (hB0 : 0 ≤ B)
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hs_mem : MemLp s 2 P) :
    HasDQMScoreAt (tiltedPath P s) P (hs_mem.toLp s) := by
  have hrad_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * B ≤ 1 / 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (scoreRadius_pos B)] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact abs_mul_le_half_of_lt_scoreRadius hB0 hε
  have hprob : ∀ᶠ ε in 𝓝 (0 : ℝ), IsProbabilityMeasure (tiltedPath P s ε) :=
    hrad_nhds.mono fun ε hε ↦ isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hε
  rw [hasDQMScoreAt_iff]
  refine ⟨tiltedPath_zero P s, hprob, ?_⟩
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ ε ^ 2 * B ^ 4 / 4) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hrad_nhds, nhdsWithin_le_nhds hprob,
      self_mem_nhdsWithin] with ε hεB hε_prob hε_ne
    have hrem : ε⁻¹ ^ 2 * dqmRemainderSq P (tiltedPath P s ε) ε (hs_mem.toLp s) =
        ∫ p, (ε⁻¹ * (√(1 + ε * s p) - 1 - (ε / 2) * s p)) ^ 2 ∂P := by
      rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
        (by rw [tiltedPath_def]; exact withDensity_absolutelyContinuous _ _) ε (hs_mem.toLp s),
        ← integral_const_mul]
      refine integral_congr_ae ?_
      have hrn : (tiltedPath P s ε).rnDeriv P =ᵐ[P] fun p ↦ ENNReal.ofReal (1 + ε * s p) := by
        rw [tiltedPath_def]
        exact Measure.rnDeriv_withDensity P ((measurable_const.add (measurable_const.mul hsm))
          |>.ennreal_ofReal)
      filter_upwards [Measure.rnDeriv_self P, hrn, hs_mem.coeFn_toLp] with p hpP hpQ hsp
      change P.rnDeriv P p = 1 at hpP
      rw [hpP, hpQ, hsp, ENNReal.toReal_one, Real.sqrt_one, mul_one,
        ENNReal.toReal_ofReal (by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1])]
      have hε0 : ε ≠ 0 := hε_ne
      field_simp [hε0]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (dqmRemainderSq_nonneg _ _ _ _)), hrem]
    have hpt : ∀ p : Ω,
        (ε⁻¹ * (√(1 + ε * s p) - 1 - (ε / 2) * s p)) ^ 2 ≤ ε ^ 2 * B ^ 4 / 4 := by
      intro p
      set r := √(1 + ε * s p)
      have hnonneg : 0 ≤ 1 + ε * s p := by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1]
      have hr2 : r ^ 2 = 1 + ε * s p := Real.sq_sqrt hnonneg
      have halg : r - 1 - (ε / 2) * s p = -(r - 1) ^ 2 / 2 := by
        have hεs : ε * s p = r ^ 2 - 1 := by linarith [hr2]
        calc r - 1 - (ε / 2) * s p = r - 1 - (ε * s p) / 2 := by ring
          _ = r - 1 - (r ^ 2 - 1) / 2 := by rw [hεs]
          _ = -(r - 1) ^ 2 / 2 := by ring
      have hr_diff : |r - 1| ≤ |ε| * B := by
        have hpos_den : 1 ≤ r + 1 := by linarith [Real.sqrt_nonneg (1 + ε * s p)]
        have hmul_eq : (r - 1) * (r + 1) = ε * s p := by linarith [hr2]
        have habs_mul : |r - 1| * (r + 1) = |ε| * |s p| := by
          rw [← abs_of_pos (by linarith : 0 < r + 1), ← abs_mul, hmul_eq, abs_mul]
        calc |r - 1| ≤ |r - 1| * (r + 1) := le_mul_of_one_le_right (abs_nonneg _) hpos_den
          _ = |ε| * |s p| := habs_mul
          _ ≤ |ε| * B := mul_le_mul_of_nonneg_left (hs_bdd p) (abs_nonneg ε)
      have hterm : |ε⁻¹ * (r - 1 - (ε / 2) * s p)| ≤ |ε| * B ^ 2 / 2 := by
        rw [halg, abs_mul, abs_inv, abs_div, abs_neg, abs_pow,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have hsq : |r - 1| ^ 2 ≤ (|ε| * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr_diff 2
        have h1 : |ε|⁻¹ * (|r - 1| ^ 2 / 2) ≤ |ε|⁻¹ * ((|ε| * B) ^ 2 / 2) := by gcongr
        have h2 : |ε|⁻¹ * ((|ε| * B) ^ 2 / 2) = |ε| * B ^ 2 / 2 := by
          have habs_ne : |ε| ≠ 0 := abs_ne_zero.mpr hε_ne
          field_simp [habs_ne]
        exact h1.trans_eq h2
      calc (ε⁻¹ * (r - 1 - (ε / 2) * s p)) ^ 2
          = |ε⁻¹ * (r - 1 - (ε / 2) * s p)| ^ 2 := (sq_abs _).symm
        _ ≤ (|ε| * B ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hterm 2
        _ = ε ^ 2 * B ^ 4 / 4 := by rw [div_pow, mul_pow, sq_abs]; ring
    have hint_f : Integrable (fun p : Ω ↦ (ε⁻¹ * (√(1 + ε * s p) - 1 - (ε / 2) * s p)) ^ 2) P :=
      Integrable.of_bound
        ((((Real.continuous_sqrt.measurable.comp (measurable_const.add
          (measurable_const.mul hsm))).sub measurable_const).sub
          (measurable_const.mul hsm)).const_mul ε⁻¹ |>.pow_const 2).aestronglyMeasurable
        (ε ^ 2 * B ^ 4 / 4) (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt p)
    calc ∫ p, (ε⁻¹ * (√(1 + ε * s p) - 1 - (ε / 2) * s p)) ^ 2 ∂P
        ≤ ∫ _ : Ω, (ε ^ 2 * B ^ 4 / 4) ∂P :=
          integral_mono hint_f (integrable_const _) hpt
      _ = ε ^ 2 * B ^ 4 / 4 := by simp [probReal_univ]
  · have ht : Tendsto (fun ε : ℝ ↦ ε ^ 2 * B ^ 4 / 4) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Continuous (fun ε : ℝ ↦ ε ^ 2 * B ^ 4 / 4) := by fun_prop
      simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht

/-- For any probability measure `P`, `tiltedPath P s` stays in `boundedTiltModel P` near `0` and
has model DQM score `s`. -/
theorem tiltedPath_hasModelDQMScoreAt_boundedTiltModel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Ω → ℝ} (hsm : Measurable s) {B : ℝ}
    (hB0 : 0 ≤ B) (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0)
    (hs_mem : MemLp s 2 P) :
    HasModelDQMScoreAt (boundedTiltModel P) (tiltedPath P s) P (hs_mem.toLp s) := by
  rw [hasModelDQMScoreAt_iff]
  refine ⟨?_, tiltedPath_hasDQMScoreAt hsm hB0 hs_bdd hs_mean hs_mem⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (scoreRadius_pos B)] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  exact tiltedPath_mem_boundedTiltModel hsm hs_bdd hs_mean
    (abs_mul_le_half_of_lt_scoreRadius hB0 hε)

/-- For `P ∈ l2OutcomeModel 𝒳`, `tiltedPath P s` stays in `l2OutcomeModel 𝒳` near `0` and has
DQM score `s`. -/
theorem tiltedPath_hasModelDQMScoreAt {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B : ℝ} (hB0 : 0 ≤ B)
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hs_mem : MemLp s 2 P) :
    HasModelDQMScoreAt (l2OutcomeModel 𝒳) (tiltedPath P s) P (hs_mem.toLp s) :=
  (tiltedPath_hasModelDQMScoreAt_boundedTiltModel hsm hB0 hs_bdd hs_mean hs_mem).mono
    (boundedTiltModel_subset_l2OutcomeModel hP)

/-- Transfer `MemLp f 2` from a dominating measure `P` to `Q ≤ 2 • P`. -/
theorem memLp_two_of_le_two_smul {P Q : Measure (𝒳 × ℝ)} (hQP : Q ≤ (2 : ℝ≥0∞) • P)
    {f : 𝒳 × ℝ → ℝ} (hf : MemLp f 2 P) : MemLp f 2 Q :=
  (hf.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono_measure hQP

/-- Whenever `P ≤ 2 • Q` and `Q ∈ l2OutcomeModel 𝒳`, `regressionFn Q ∈ L^2(marginalX P)`. -/
theorem memLp_regressionFn_of_le_two_smul {P Q : Measure (𝒳 × ℝ)}
    (hPQ : P ≤ (2 : ℝ≥0∞) • Q) [IsProbabilityMeasure Q] (hY_Q : MemLp Prod.snd 2 Q) :
    MemLp (regressionFn Q) 2 (marginalX P) := by
  have hasm_P : AEStronglyMeasurable (regressionFn Q) (P.map Prod.fst) :=
    (measurable_regressionFn Q).aestronglyMeasurable
  have hasm_Q : AEStronglyMeasurable (regressionFn Q) (Q.map Prod.fst) :=
    (measurable_regressionFn Q).aestronglyMeasurable
  rw [marginalX_def]
  refine (memLp_map_measure_iff hasm_P measurable_fst.aemeasurable).mpr ?_
  refine memLp_two_of_le_two_smul hPQ ?_
  exact (memLp_map_measure_iff hasm_Q measurable_fst.aemeasurable).mp
    (by rw [← marginalX_def]; exact memLp_regressionFn hY_Q)

/-- `regressionFn (tiltedPath P s ε) ∈ L^2(marginalX P)` whenever `|ε| * B ≤ 1 / 2`. -/
theorem memLp_regressionFn_tiltedPath {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    MemLp (@regressionFn _ _ (tiltedPath P s ε)
      (isFiniteMeasure_tiltedPath hsm hs_bdd hs_mean hεB)) 2 (marginalX P) := by
  have hprob_ε := isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB
  have hP_ε := tiltedPath_mem_l2OutcomeModel hP hsm hs_bdd hs_mean hεB
  exact memLp_regressionFn_of_le_two_smul (le_two_smul_tiltedPath hs_bdd hεB) hP_ε.2

theorem integrable_regressionFn_comp_fst {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) :
    Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) P := by
  have hasm : AEStronglyMeasurable (regressionFn P) (P.map Prod.fst) :=
    (measurable_regressionFn P).aestronglyMeasurable
  have hmem : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) 2 P :=
    (memLp_map_measure_iff hasm measurable_fst.aemeasurable).mp
      (by rw [← marginalX_def]; exact memLp_regressionFn hP.2)
  exact hmem.integrable one_le_two

theorem condExp_snd_sub_regressionFn_ae_zero {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) :
    P[fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1 | ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
      0 := by
  have hmX : ‹MeasurableSpace 𝒳›.comap (Prod.fst : 𝒳 × ℝ → 𝒳) ≤
      (inferInstance : MeasurableSpace (𝒳 × ℝ)) := measurable_fst.comap_le
  have hγ_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) P :=
    integrable_regressionFn_comp_fst hP
  have hγ_sm :
      StronglyMeasurable[‹MeasurableSpace 𝒳›.comap Prod.fst]
        (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) :=
    (measurable_regressionFn P).stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  filter_upwards [condExp_sub (hP.2.integrable one_le_two) hγ_int
      (‹MeasurableSpace 𝒳›.comap Prod.fst),
    condExp_snd_ae_eq_regressionFn P (hP.2.integrable one_le_two)] with p hsub hce
  change P[Prod.snd - fun q : 𝒳 × ℝ ↦ regressionFn P q.1 |
    ‹MeasurableSpace 𝒳›.comap Prod.fst] p = 0
  rw [hsub, Pi.sub_apply, hce, condExp_of_stronglyMeasurable hmX hγ_sm hγ_int, sub_self]

theorem condExp_tiltedDensity_ge_half {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B ε : ℝ} (hs_bdd : ∀ p, |s p| ≤ B)
    (hεB : |ε| * B ≤ 1 / 2) :
    (fun _ : 𝒳 × ℝ ↦ (1 / 2 : ℝ)) ≤ᵐ[P]
      P[fun p : 𝒳 × ℝ ↦ 1 + ε * s p | ‹MeasurableSpace 𝒳›.comap Prod.fst] := by
  have hmX : ‹MeasurableSpace 𝒳›.comap (Prod.fst : 𝒳 × ℝ → 𝒳) ≤
      (inferInstance : MeasurableSpace (𝒳 × ℝ)) := measurable_fst.comap_le
  have h12 :
      P[fun _ : 𝒳 × ℝ ↦ (1 / 2 : ℝ) | ‹MeasurableSpace 𝒳›.comap Prod.fst] = fun _ ↦ 1 / 2 :=
    condExp_const hmX (1 / 2)
  rw [← h12]
  exact condExp_mono (integrable_const _) (tiltedPath_integrable_density hsm hs_bdd ε)
    (ae_of_all _ fun p ↦ (tiltedPath_density_bounds hs_bdd hεB p).1)

/-- Absolute continuity and two-sided Radon–Nikodym density bounds for `Q ∈ boundedTiltModel P`. -/
theorem rnDeriv_bounds_of_mem_boundedTiltModel {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] (hQ : Q ∈ boundedTiltModel P) :
    Q ≪ P ∧ (∀ᵐ x ∂P, 1 / 2 ≤ (Q.rnDeriv P x).toReal ∧ (Q.rnDeriv P x).toReal ≤ 2) := by
  have hprobQ : IsProbabilityMeasure Q := hQ.1
  have hQP : Q ≪ P := fun A hA ↦ nonpos_iff_eq_zero.mp ((hQ.2.2 A).trans (by simp [hA]))
  refine ⟨hQP, ?_⟩
  have hle2 : Q.rnDeriv P ≤ᵐ[P] fun _ ↦ (2 : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Q.measurable_rnDeriv P) fun A _ _ ↦ ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (by
      simpa [smul_apply, smul_eq_mul] using hQ.2.2 A)
  have hge_half : (fun _ : Ω ↦ (2⁻¹ : ℝ≥0∞)) ≤ᵐ[P] Q.rnDeriv P := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun A hA _ ↦ ?_
    rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hQP A]
    simpa [smul_apply, smul_eq_mul] using hQ.2.1 A
  filter_upwards [hle2, hge_half] with x h2 hhalf
  exact ⟨by simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) h2) hhalf,
    by simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h2⟩

/-- Conditional density bounds and regression difference formula for `Q ∈ boundedTiltModel P`. -/
theorem condExp_snd_boundedTilt_ae_eq {P Q : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) (hQ : Q ∈ boundedTiltModel P) :
    let q : 𝒳 × ℝ → ℝ := fun x ↦ (Q.rnDeriv P x).toReal
    (fun _ : 𝒳 × ℝ ↦ (1 / 2 : ℝ)) ≤ᵐ[P] P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] ∧
      P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] ≤ᵐ[P] (fun _ : 𝒳 × ℝ ↦ (2 : ℝ)) ∧
      (fun p : 𝒳 × ℝ ↦
          @regressionFn _ _ Q (isFiniteMeasure_of_isProbability hQ.1) p.1 -
            regressionFn P p.1) =ᵐ[P]
        fun p ↦ P[fun x ↦ (x.2 - regressionFn P x.1) * (q x - 1) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] p /
          P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
  intro q
  have hmX : ‹MeasurableSpace 𝒳›.comap (Prod.fst : 𝒳 × ℝ → 𝒳) ≤
      (inferInstance : MeasurableSpace (𝒳 × ℝ)) := measurable_fst.comap_le
  have hprobQ : IsProbabilityMeasure Q := hQ.1
  have hQl2 : Q ∈ l2OutcomeModel 𝒳 := boundedTiltModel_subset_l2OutcomeModel hP hQ
  obtain ⟨hQP, hq_bd⟩ := rnDeriv_bounds_of_mem_boundedTiltModel hQ
  have hq_meas : Measurable q := (Q.measurable_rnDeriv P).ennreal_toReal
  have hq_norm_bd : ∀ᵐ x ∂P, ‖q x‖ ≤ (2 : ℝ) := by
    filter_upwards [hq_bd] with x hx
    rw [Real.norm_of_nonneg (by linarith [hx.1])]
    exact hx.2
  have hq_int : Integrable q P :=
    Integrable.of_bound hq_meas.aestronglyMeasurable 2 hq_norm_bd
  have hge_half :
      (fun _ : 𝒳 × ℝ ↦ (1 / 2 : ℝ)) ≤ᵐ[P] P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] := by
    have h12 :
        P[fun _ : 𝒳 × ℝ ↦ (1 / 2 : ℝ) | ‹MeasurableSpace 𝒳›.comap Prod.fst] = fun _ ↦ 1 / 2 :=
      condExp_const hmX (1 / 2)
    rw [← h12]
    exact condExp_mono (integrable_const _) hq_int (hq_bd.mono fun _ hx ↦ hx.1)
  have hle_two :
      P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] ≤ᵐ[P] (fun _ : 𝒳 × ℝ ↦ (2 : ℝ)) := by
    have h2 :
        P[fun _ : 𝒳 × ℝ ↦ (2 : ℝ) | ‹MeasurableSpace 𝒳›.comap Prod.fst] = fun _ ↦ 2 :=
      condExp_const hmX (2 : ℝ)
    rw [← h2]
    exact condExp_mono hq_int (integrable_const _) (hq_bd.mono fun _ hx ↦ hx.2)
  refine ⟨hge_half, hle_two, ?_⟩
  have hP_le_Q : P ≤ (2 : ℝ≥0∞) • Q := le_two_smul_of_half_smul_le hQ.2.1
  have hasm_Q : AEStronglyMeasurable (regressionFn Q) (Q.map Prod.fst) :=
    (measurable_regressionFn Q).aestronglyMeasurable
  have hγQ_mem_Q : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn Q p.1) 2 Q :=
    (memLp_map_measure_iff hasm_Q measurable_fst.aemeasurable).mp
      (by rw [← marginalX_def]; exact memLp_regressionFn hQl2.2)
  have hγQ_mem_P : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn Q p.1) 2 P :=
    memLp_two_of_le_two_smul hP_le_Q hγQ_mem_Q
  have hγQ_sm :
      StronglyMeasurable[‹MeasurableSpace 𝒳›.comap Prod.fst]
        (fun p : 𝒳 × ℝ ↦ regressionFn Q p.1) :=
    (measurable_regressionFn Q).stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  have hγQq_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn Q p.1 * q p) P :=
    ((hγQ_mem_P.integrable one_le_two).bdd_mul hq_meas.aestronglyMeasurable hq_norm_bd).congr
      (ae_of_all _ fun p ↦ mul_comm _ _)
  have hYq_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 * q p) P :=
    ((hP.2.integrable one_le_two).bdd_mul hq_meas.aestronglyMeasurable hq_norm_bd).congr
      (ae_of_all _ fun p ↦ mul_comm _ _)
  have hpull_Q :
      P[fun p : 𝒳 × ℝ ↦ regressionFn Q p.1 * q p | ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        fun p ↦ regressionFn Q p.1 * P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p :=
    condExp_mul_of_stronglyMeasurable_left hγQ_sm hγQq_int hq_int
  have hcond_eq :
      P[fun p : 𝒳 × ℝ ↦ regressionFn Q p.1 * q p | ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        P[fun p : 𝒳 × ℝ ↦ p.2 * q p | ‹MeasurableSpace 𝒳›.comap Prod.fst] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmX hYq_int
      (fun A _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro A hA _
    rw [setIntegral_condExp hmX hγQq_int hA]
    have h_lhs : ∫ p in A, regressionFn Q p.1 * q p ∂P = ∫ p in A, regressionFn Q p.1 ∂Q := by
      have hrn : ∫ p in A, q p * regressionFn Q p.1 ∂P = ∫ p in A, regressionFn Q p.1 ∂Q :=
        setIntegral_toReal_rnDeriv_mul hQP (hmX A hA)
      rw [← hrn]
      refine setIntegral_congr_ae (hmX A hA) (ae_of_all _ fun p _ ↦ mul_comm _ _)
    have h_mid : ∫ p in A, regressionFn Q p.1 ∂Q = ∫ p in A, p.2 ∂Q := by
      rw [← setIntegral_condExp hmX (hQl2.2.integrable one_le_two) hA]
      refine setIntegral_congr_ae (hmX A hA) ?_
      filter_upwards [condExp_snd_ae_eq_regressionFn Q (hQl2.2.integrable one_le_two)]
        with p hp _
      exact hp.symm
    have h_rhs : ∫ p in A, p.2 ∂Q = ∫ p in A, p.2 * q p ∂P := by
      have hrn : ∫ p in A, q p * p.2 ∂P = ∫ p in A, p.2 ∂Q :=
        setIntegral_toReal_rnDeriv_mul hQP (hmX A hA)
      rw [← hrn]
      refine setIntegral_congr_ae (hmX A hA) (ae_of_all _ fun p _ ↦ mul_comm _ _)
    exact h_lhs.trans (h_mid.trans h_rhs)
  have hγP_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) P :=
    integrable_regressionFn_comp_fst hP
  have hγP_sm :
      StronglyMeasurable[‹MeasurableSpace 𝒳›.comap Prod.fst]
        (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) :=
    (measurable_regressionFn P).stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  have hγPq_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1 * q p) P :=
    (hγP_int.bdd_mul hq_meas.aestronglyMeasurable hq_norm_bd).congr
      (ae_of_all _ fun p ↦ mul_comm _ _)
  have hpull_P :
      P[fun p : 𝒳 × ℝ ↦ regressionFn P p.1 * q p | ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        fun p ↦ regressionFn P p.1 * P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p :=
    condExp_mul_of_stronglyMeasurable_left hγP_sm hγPq_int hq_int
  have hsub_id : (fun p : 𝒳 × ℝ ↦ p.2 * q p - regressionFn P p.1 * q p) =
      (fun p ↦ p.2 - regressionFn P p.1) + fun p ↦ (p.2 - regressionFn P p.1) * (q p - 1) := by
    ext p; dsimp only [Pi.add_apply]; ring
  have hres_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1) P :=
    (hP.2.integrable one_le_two).sub hγP_int
  have hq1_bd : ∀ᵐ x ∂P, ‖q x - 1‖ ≤ (1 : ℝ) := by
    filter_upwards [hq_bd] with x hx
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hresq_int : Integrable (fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * (q p - 1)) P :=
    (hres_int.bdd_mul
      ((hq_meas.sub measurable_const : Measurable (fun x ↦ q x - 1)).aestronglyMeasurable)
      hq1_bd).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have hce_diff :
      P[fun p : 𝒳 × ℝ ↦ p.2 * q p - regressionFn P p.1 * q p |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        P[fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * (q p - 1) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] := by
    rw [hsub_id]
    filter_upwards [condExp_add hres_int hresq_int (‹MeasurableSpace 𝒳›.comap Prod.fst),
      condExp_snd_sub_regressionFn_ae_zero hP] with p ha hz
    simp only [Pi.add_apply, Pi.zero_apply] at ha hz
    rw [ha, hz, zero_add]
  filter_upwards [hpull_Q, hcond_eq, hpull_P,
    condExp_sub hYq_int hγPq_int (‹MeasurableSpace 𝒳›.comap Prod.fst), hce_diff,
    hge_half] with p h1 h2 h3 h4 h5 hge
  have hpos : 0 < P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by linarith
  have heq_mul : (regressionFn Q p.1 - regressionFn P p.1) *
        P[q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p =
      P[fun x ↦ (x.2 - regressionFn P x.1) * (q x - 1) |
        ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
    have h4p : P[fun x ↦ x.2 * q x - regressionFn P x.1 * q x |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] p =
        P[fun x ↦ x.2 * q x | ‹MeasurableSpace 𝒳›.comap Prod.fst] p -
          P[fun x ↦ regressionFn P x.1 * q x | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := h4
    linarith [h1, h2, h3, h4p, h5]
  exact (eq_div_iff hpos.ne').mpr heq_mul

/-- Conditional expectation identity (`\label{lem: def of paths}`, `P[· | σ(Prod.fst)]` form):
$\mathbb{E}_P[p_\varepsilon \mid X] \gamma_{P_\varepsilon}(X) =
\mathbb{E}_P[Y p_\varepsilon \mid X]$ and $\gamma_{P_\varepsilon}(X) =
\mathbb{E}_P[Y p_\varepsilon \mid X] / \mathbb{E}_P[p_\varepsilon \mid X]$ $P$-a.e. -/
theorem condExp_snd_tiltedPath_ae_eq {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    P[fun p : 𝒳 × ℝ ↦ 1 + ε * s p | ‹MeasurableSpace 𝒳›.comap Prod.fst] *
        (fun p : 𝒳 × ℝ ↦
          @regressionFn _ _ (tiltedPath P s ε)
            (isFiniteMeasure_tiltedPath hsm hs_bdd hs_mean hεB) p.1) =ᵐ[P]
      P[fun p : 𝒳 × ℝ ↦ p.2 * (1 + ε * s p) | ‹MeasurableSpace 𝒳›.comap Prod.fst] ∧
    (fun p : 𝒳 × ℝ ↦
        @regressionFn _ _ (tiltedPath P s ε)
          (isFiniteMeasure_tiltedPath hsm hs_bdd hs_mean hεB) p.1) =ᵐ[P]
      fun p ↦
        P[fun q : 𝒳 × ℝ ↦ q.2 * (1 + ε * s q) | ‹MeasurableSpace 𝒳›.comap Prod.fst] p /
          P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
  let P_ε := tiltedPath P s ε
  have hprob_ε : IsProbabilityMeasure P_ε :=
    isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB
  have hP_ε_btm : P_ε ∈ boundedTiltModel P :=
    tiltedPath_mem_boundedTiltModel hsm hs_bdd hs_mean hεB
  have hw_meas : Measurable (fun p : 𝒳 × ℝ ↦ 1 + ε * s p) :=
    measurable_const.add (measurable_const.mul hsm)
  have hw_bd : ∀ᵐ p ∂P, ‖1 + ε * s p‖ ≤ (2 : ℝ) := ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1])]
    exact (tiltedPath_density_bounds hs_bdd hεB p).2
  have hq_eq : (fun p : 𝒳 × ℝ ↦ (P_ε.rnDeriv P p).toReal) =ᵐ[P] fun p ↦ 1 + ε * s p := by
    have hrn : P_ε.rnDeriv P =ᵐ[P] fun p ↦ ENNReal.ofReal (1 + ε * s p) := by
      dsimp only [P_ε]; rw [tiltedPath_def]
      exact Measure.rnDeriv_withDensity P hw_meas.ennreal_ofReal
    filter_upwards [hrn] with p hp
    rw [hp, ENNReal.toReal_ofReal (by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1])]
  obtain ⟨_, _, hdiff⟩ := condExp_snd_boundedTilt_ae_eq hP hP_ε_btm
  have hce_q : P[fun p : 𝒳 × ℝ ↦ (P_ε.rnDeriv P p).toReal |
      ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
      P[fun p : 𝒳 × ℝ ↦ 1 + ε * s p | ‹MeasurableSpace 𝒳›.comap Prod.fst] :=
    condExp_congr_ae hq_eq
  have hce_num :
      P[fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * ((P_ε.rnDeriv P p).toReal - 1) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        P[fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * (1 + ε * s p - 1) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] :=
    condExp_congr_ae (hq_eq.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
  have hγP_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) P :=
    integrable_regressionFn_comp_fst hP
  have hγP_sm : StronglyMeasurable[‹MeasurableSpace 𝒳›.comap Prod.fst]
      (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) :=
    (measurable_regressionFn P).stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  have hγw_int : Integrable (fun p : 𝒳 × ℝ ↦ regressionFn P p.1 * (1 + ε * s p)) P :=
    (hγP_int.bdd_mul hw_meas.aestronglyMeasurable hw_bd).congr
      (ae_of_all _ fun p ↦ mul_comm _ _)
  have hYw_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 * (1 + ε * s p)) P :=
    ((hP.2.integrable one_le_two).bdd_mul hw_meas.aestronglyMeasurable hw_bd).congr
      (ae_of_all _ fun p ↦ mul_comm _ _)
  have hpull_P : P[fun p : 𝒳 × ℝ ↦ regressionFn P p.1 * (1 + ε * s p) |
      ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
      fun p ↦ regressionFn P p.1 *
        P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p :=
    condExp_mul_of_stronglyMeasurable_left hγP_sm hγw_int
      (tiltedPath_integrable_density hsm hs_bdd ε)
  have hsub_id : (fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * (1 + ε * s p - 1)) =
      ((fun p ↦ p.2 * (1 + ε * s p)) - (fun p ↦ regressionFn P p.1 * (1 + ε * s p))) -
        fun p ↦ p.2 - regressionFn P p.1 := by
    ext p; dsimp only [Pi.sub_apply]; ring
  have hres_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1) P :=
    (hP.2.integrable one_le_two).sub hγP_int
  have hce_rew :
      P[fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) * (1 + ε * s p - 1) |
          ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
        fun p ↦ P[fun q : 𝒳 × ℝ ↦ q.2 * (1 + ε * s q) |
            ‹MeasurableSpace 𝒳›.comap Prod.fst] p -
          regressionFn P p.1 *
            P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
    rw [hsub_id]
    filter_upwards [condExp_sub (hYw_int.sub hγw_int) hres_int
        (‹MeasurableSpace 𝒳›.comap Prod.fst),
      condExp_sub hYw_int hγw_int (‹MeasurableSpace 𝒳›.comap Prod.fst), hpull_P,
      condExp_snd_sub_regressionFn_ae_zero hP] with p h1 h2 h3 h4
    dsimp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 h4
    rw [h1, h2, h3, h4, sub_zero]
  have hratio : (fun p : 𝒳 × ℝ ↦ regressionFn P_ε p.1) =ᵐ[P] fun p ↦
      P[fun q : 𝒳 × ℝ ↦ q.2 * (1 + ε * s q) | ‹MeasurableSpace 𝒳›.comap Prod.fst] p /
        P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q | ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by
    filter_upwards [hdiff, hce_q, hce_num, hce_rew,
      condExp_tiltedDensity_ge_half hsm hs_bdd hεB] with p hd hq hn hr hge
    have hpos : 0 < P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q |
        ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by linarith
    rw [hq, hn, hr] at hd
    field_simp [hpos.ne'] at hd ⊢
    linarith
  refine ⟨?_, hratio⟩
  filter_upwards [hratio, condExp_tiltedDensity_ge_half hsm hs_bdd hεB] with p hp hge
  simp only [Pi.mul_apply]
  have hpos : 0 < P[fun q : 𝒳 × ℝ ↦ 1 + ε * s q |
      ‹MeasurableSpace 𝒳›.comap Prod.fst] p := by linarith
  rw [hp, mul_div_cancel₀ _ hpos.ne']

/-- `condDistrib` form of the tilted-path regression identity:
$\gamma_{P_\varepsilon}(x) = \mathbb{E}_P[Y p_\varepsilon \mid X = x] /
\mathbb{E}_P[p_\varepsilon \mid X = x]$ for $P_X$-a.e. $x$. -/
theorem regressionFn_tiltedPath_ae_eq {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B ε : ℝ}
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hεB : |ε| * B ≤ 1 / 2) :
    @regressionFn _ _ (tiltedPath P s ε)
        (isFiniteMeasure_tiltedPath hsm hs_bdd hs_mean hεB) =ᵐ[marginalX P]
      fun x ↦ (∫ y : ℝ, y * (1 + ε * s (x, y)) ∂(condDistrib Prod.snd Prod.fst P x)) /
        (∫ y : ℝ, (1 + ε * s (x, y)) ∂(condDistrib Prod.snd Prod.fst P x)) := by
  have hw_meas : Measurable (fun p : 𝒳 × ℝ ↦ 1 + ε * s p) :=
    measurable_const.add (measurable_const.mul hsm)
  have hw_bd : ∀ᵐ p ∂P, ‖1 + ε * s p‖ ≤ (2 : ℝ) := ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (by linarith [(tiltedPath_density_bounds hs_bdd hεB p).1])]
    exact (tiltedPath_density_bounds hs_bdd hεB p).2
  have hYw_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 * (1 + ε * s p)) P :=
    ((hP.2.integrable one_le_two).bdd_mul hw_meas.aestronglyMeasurable hw_bd).congr
      (ae_of_all _ fun p ↦ mul_comm _ _)
  have hw_int : Integrable (fun p : 𝒳 × ℝ ↦ 1 + ε * s p) P :=
    tiltedPath_integrable_density hsm hs_bdd ε
  have hcd_num : P[fun p : 𝒳 × ℝ ↦ p.2 * (1 + ε * s p) | ‹MeasurableSpace 𝒳›.comap Prod.fst]
      =ᵐ[P] fun p ↦ ∫ y : ℝ, y * (1 + ε * s (p.1, y)) ∂(condDistrib Prod.snd Prod.fst P p.1) :=
    condExp_prod_ae_eq_integral_condDistrib measurable_fst measurable_snd.aemeasurable
      (measurable_snd.mul hw_meas).stronglyMeasurable hYw_int
  have hcd_den : P[fun p : 𝒳 × ℝ ↦ 1 + ε * s p | ‹MeasurableSpace 𝒳›.comap Prod.fst]
      =ᵐ[P] fun p ↦ ∫ y : ℝ, (1 + ε * s (p.1, y)) ∂(condDistrib Prod.snd Prod.fst P p.1) :=
    condExp_prod_ae_eq_integral_condDistrib measurable_fst measurable_snd.aemeasurable
      hw_meas.stronglyMeasurable hw_int
  have hreg_p :
      (fun p : 𝒳 × ℝ ↦
        @regressionFn _ _ (tiltedPath P s ε)
          (isFiniteMeasure_tiltedPath hsm hs_bdd hs_mean hεB) p.1) =ᵐ[P]
        fun p ↦ (∫ y : ℝ, y * (1 + ε * s (p.1, y)) ∂(condDistrib Prod.snd Prod.fst P p.1)) /
          (∫ y : ℝ, (1 + ε * s (p.1, y)) ∂(condDistrib Prod.snd Prod.fst P p.1)) := by
    filter_upwards [(condExp_snd_tiltedPath_ae_eq hP hsm hs_bdd hs_mean hεB).2,
      hcd_num, hcd_den] with p hp h1 h2
    rw [hp, h1, h2]
  rw [marginalX_def, EventuallyEq, ae_map_iff measurable_fst.aemeasurable]
  · exact hreg_p
  · have hm_num : Measurable (fun x : 𝒳 ↦
        ∫ y : ℝ, y * (1 + ε * s (x, y)) ∂(condDistrib Prod.snd Prod.fst P x)) :=
      (measurable_snd.mul hw_meas).stronglyMeasurable.integral_condDistrib.measurable
    have hm_den : Measurable (fun x : 𝒳 ↦
        ∫ y : ℝ, (1 + ε * s (x, y)) ∂(condDistrib Prod.snd Prod.fst P x)) :=
      hw_meas.stronglyMeasurable.integral_condDistrib.measurable
    have hprob_ε := isProbabilityMeasure_tiltedPath hsm hs_bdd hs_mean hεB
    exact measurableSet_eq_fun (measurable_regressionFn _) (hm_num.div hm_den)

/-- Combined Lemma 1: for `P ∈ l2OutcomeModel 𝒳` and bounded
mean-zero measurable `s : 𝒳 × ℝ → ℝ`, `tiltedPath P s ε` stays in `l2OutcomeModel 𝒳` for
`|ε| < scoreRadius B`, defines a DQM path in `l2OutcomeModel 𝒳` with score `s`, and satisfies the
tilted conditional expectation formula. -/
theorem lem_def_of_paths {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP : P ∈ l2OutcomeModel 𝒳) {s : 𝒳 × ℝ → ℝ} (hsm : Measurable s) {B : ℝ} (hB0 : 0 ≤ B)
    (hs_bdd : ∀ p, |s p| ≤ B) (hs_mean : ∫ p, s p ∂P = 0) (hs_mem : MemLp s 2 P) :
    (∀ ε : ℝ, |ε| < scoreRadius B → tiltedPath P s ε ∈ l2OutcomeModel 𝒳) ∧
      HasModelDQMScoreAt (l2OutcomeModel 𝒳) (tiltedPath P s) P (hs_mem.toLp s) ∧
      (∀ (ε : ℝ) (hε : |ε| < scoreRadius B),
        @regressionFn _ _ (tiltedPath P s ε)
            (isFiniteMeasure_tiltedPath hsm hs_bdd hs_mean
              (abs_mul_le_half_of_lt_scoreRadius hB0 hε)) =ᵐ[marginalX P]
          fun x ↦ (∫ y : ℝ, y * (1 + ε * s (x, y)) ∂(condDistrib Prod.snd Prod.fst P x)) /
            (∫ y : ℝ, (1 + ε * s (x, y)) ∂(condDistrib Prod.snd Prod.fst P x))) :=
  ⟨fun _ hε ↦ tiltedPath_mem_l2OutcomeModel hP hsm hs_bdd hs_mean
      (abs_mul_le_half_of_lt_scoreRadius hB0 hε),
    tiltedPath_hasModelDQMScoreAt hP hsm hB0 hs_bdd hs_mean hs_mem,
    fun _ hε ↦ regressionFn_tiltedPath_ae_eq hP hsm hs_bdd hs_mean
      (abs_mul_le_half_of_lt_scoreRadius hB0 hε)⟩

end TiltedPaths

end Papers.arxiv_2607_03351
