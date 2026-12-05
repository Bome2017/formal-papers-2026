module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.Probability.Distributions.UniformSphere
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.InferentialModel.Calibration

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Quantile

/-!
# Confidence Curves from Likelihood Ratios and Unbounded Reference Regions

This module formalizes Section 2 (`sec:cc`) and the unbounded reference formulas of Section 5.2
(`sec:characteristics`) of Reiersrud, Bertinelli Salucci, De Bin, and Brazzale,
*Likelihood-Based Confidence Curves for Bounded Parameters*, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Confidence curves from confidence distributions** (`ccFromCD`,
   Eq. `eq:CDtoCC-transformation`): exact preservation of `U(0, 1)` uniformity under
   `|1 - 2 * C|` and exact two-sided coverage.
2. **Likelihood-ratio confidence curves and calibration** (`lrConfidenceCurve`,
   `lrConfidenceRegion`, Eq. `eq:cc_LR`): exact uniformity and `IsConfidenceRegion` calibration.
3. **Unconstrained 1D normal model** (`normalLogLik1D`, `normalLRStat1D`, `signedRoot1D`): bridge
   to `wilksLRStat`, `|1 - 2 * Φ(r)| = F_{χ²₁}(r²)`, and exact `χ²₁` / `U(0, 1)` laws.
4. **Unbounded reference widths and ellipse areas** (Section 5.2): 1D interval length `2 * z * σ`
   and 2D Mahalanobis confidence ellipse area `π * √(S.det) * r`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2610_28235

/-! ### 1. Confidence Curves from Confidence Distributions (`sec:cc`) -/

section ConfidenceDistributionToCurve

/-- Two-sided confidence curve `cc(θ; ω) = |1 - 2 * C(θ; ω)|` from a confidence distribution
`C`. -/
def ccFromCD {Θ Ω : Type*} (C : Θ → Ω → ℝ) (θ : Θ) (ω : Ω) : ℝ := |1 - 2 * C θ ω|

/-- Unfolding lemma for `ccFromCD`. -/
theorem ccFromCD_def {Θ Ω : Type*} (C : Θ → Ω → ℝ) (θ : Θ) :
    ccFromCD C θ = fun ω ↦ |1 - 2 * C θ ω| := by unfold ccFromCD; rfl

/-- Pointwise evaluation of `ccFromCD`. -/
@[simp, grind =]
theorem ccFromCD_apply {Θ Ω : Type*} (C : Θ → Ω → ℝ) (θ : Θ) (ω : Ω) :
    ccFromCD C θ ω = |1 - 2 * C θ ω| := by unfold ccFromCD; rfl

/-- A confidence curve induced by a confidence distribution is nonnegative. -/
theorem ccFromCD_nonneg {Θ Ω : Type*} (C : Θ → Ω → ℝ) (θ : Θ) (ω : Ω) :
    0 ≤ ccFromCD C θ ω := abs_nonneg _

/-- Sublevel characterization `ccFromCD C θ ω ≤ r` in terms of `C θ ω`. -/
theorem ccFromCD_le_iff {Θ Ω : Type*} {C : Θ → Ω → ℝ} {θ : Θ} {ω : Ω} {r : ℝ} :
    ccFromCD C θ ω ≤ r ↔ (1 - r) / 2 ≤ C θ ω ∧ C θ ω ≤ (1 + r) / 2 := by
  rw [ccFromCD_apply, abs_le]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- If `C θ ω ∈ Set.Icc 0 1`, then `ccFromCD C θ ω ∈ Set.Icc 0 1`. -/
theorem ccFromCD_mem_Icc_of_mem_Icc {Θ Ω : Type*} {C : Θ → Ω → ℝ} {θ : Θ} {ω : Ω}
    (hC : C θ ω ∈ Set.Icc (0 : ℝ) 1) : ccFromCD C θ ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ccFromCD_nonneg C θ ω, ccFromCD_le_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith [hC.1, hC.2]

private lemma measureReal_le_of_hasLaw_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : P.real {ω | U ω ≤ t} = t := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmeas : P (U ⁻¹' Set.Iic t) = (P.map U) (Set.Iic t) :=
    (Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Iic).symm
  change P.real (U ⁻¹' Set.Iic t) = t
  rw [Measure.real_def, hmeas, hU.map_eq, ← Measure.real_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 1) t]
  rcases ht with ⟨ht0, ht1⟩
  split_ifs <;> linarith

/-- The transformation `u ↦ |1 - 2 * u|` preserves `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_abs_one_sub_two_mul_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ |1 - 2 * u|) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h01
  have hmeas : Measurable (fun u : ℝ ↦ |1 - 2 * u|) := by fun_prop
  have hprob_map :
      IsProbabilityMeasure
        ((TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ |1 - 2 * u|)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_map _ _ hmeas.aemeasurable x, TauCeti.Probability.cdf_uniformMeasure h01 x]
  split_ifs with hx0 hx1
  · have hsub : (fun u : ℝ ↦ |1 - 2 * u|) ⁻¹' Set.Iic x ⊆ {(1 / 2 : ℝ)} := fun u hu ↦ by
      have h0 : 1 - 2 * u = 0 := abs_nonpos_iff.mp (le_trans hu hx0)
      exact Set.mem_singleton_iff.mpr (by linarith)
    have hzero :
        TauCeti.Probability.uniformMeasure 0 1 ((fun u : ℝ ↦ |1 - 2 * u|) ⁻¹' Set.Iic x) = 0 :=
      measure_mono_null hsub <| by
        rw [TauCeti.Probability.uniformMeasure_apply,
          measure_mono_null Set.inter_subset_left (measure_singleton _), mul_zero]
    rw [Measure.real_def, hzero, ENNReal.toReal_zero]
  · have hsub : Set.Ioc (0 : ℝ) 1 ⊆ (fun u : ℝ ↦ |1 - 2 * u|) ⁻¹' Set.Iic x := fun u hu ↦
      le_trans (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) hx1
    have hfull : (TauCeti.Probability.uniformMeasure 0 1).real (Set.Ioc 0 1) = 1 := by
      rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, Set.inter_self,
        Real.volume_Ioc]
      norm_num
    have hge :
        (TauCeti.Probability.uniformMeasure 0 1).real (Set.Ioc 0 1) ≤
          (TauCeti.Probability.uniformMeasure 0 1).real
            ((fun u : ℝ ↦ |1 - 2 * u|) ⁻¹' Set.Iic x) :=
      measureReal_mono hsub
    have hle :
        (TauCeti.Probability.uniformMeasure 0 1).real
            ((fun u : ℝ ↦ |1 - 2 * u|) ⁻¹' Set.Iic x) ≤ 1 :=
      measureReal_le_one
    linarith
  · push Not at hx0 hx1
    have hpre :
        (fun u : ℝ ↦ |1 - 2 * u|) ⁻¹' Set.Iic x = Set.Icc ((1 - x) / 2) ((1 + x) / 2) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, abs_le]
      constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hinter :
        Set.Icc ((1 - x) / 2) ((1 + x) / 2) ∩ Set.Ioc (0 : ℝ) 1 =
          Set.Icc ((1 - x) / 2) ((1 + x) / 2) :=
      Set.inter_eq_left.mpr fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hpre, Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Icc,
      show (1 + x) / 2 - (1 - x) / 2 = x by ring]
    norm_num [hx0.le]

/-- If `C θ₀` has law `U(0, 1)` under `P`, then `ccFromCD C θ₀` also has law `U(0, 1)` under
`P` (`template.tex` Section 2, line 101). -/
theorem hasLaw_ccFromCD_uniformMeasure {Θ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : Θ → Ω → ℝ} {θ₀ : Θ} (hC : HasLaw (C θ₀) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (ccFromCD C θ₀) (TauCeti.Probability.uniformMeasure 0 1) P := by
  have hcomp : ccFromCD C θ₀ = (fun u : ℝ ↦ |1 - 2 * u|) ∘ C θ₀ := by ext ω; simp
  have hfun : HasLaw (fun u : ℝ ↦ |1 - 2 * u|)
      (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure 0 1) :=
    ⟨by fun_prop, map_abs_one_sub_two_mul_uniformMeasure⟩
  rw [hcomp]
  exact hfun.fun_comp hC

/-- Exact two-sided coverage for a confidence curve induced by a `U(0, 1)` confidence
distribution (`template.tex` Section 2, line 102):
`P.real {ω | ccFromCD C θ₀ ω ≤ 1 - α} = 1 - α` for every `α ∈ Set.Icc 0 1`. -/
theorem measureReal_ccFromCD_le {Θ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : Θ → Ω → ℝ} {θ₀ : Θ} (hC : HasLaw (C θ₀) (TauCeti.Probability.uniformMeasure 0 1) P)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | ccFromCD C θ₀ ω ≤ 1 - α} = 1 - α :=
  measureReal_le_of_hasLaw_uniformMeasure_zero_one (hasLaw_ccFromCD_uniformMeasure hC)
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

end ConfidenceDistributionToCurve

/-! ### 2. Likelihood-Ratio Confidence Curves and Exact Calibration (`eq:cc_LR`) -/

section LikelihoodRatioConfidenceCurves

/-- The likelihood-ratio confidence curve `cc(θ; ω) = F (q θ ω)` (`eq:cc_LR`). -/
def lrConfidenceCurve {Θ Ω : Type*} (F : ℝ → ℝ) (q : Θ → Ω → ℝ) (θ : Θ) (ω : Ω) : ℝ := F (q θ ω)

/-- Unfolding lemma for `lrConfidenceCurve`. -/
theorem lrConfidenceCurve_def {Θ Ω : Type*} (F : ℝ → ℝ) (q : Θ → Ω → ℝ) (θ : Θ) :
    lrConfidenceCurve F q θ = fun ω ↦ F (q θ ω) := by unfold lrConfidenceCurve; rfl

/-- Pointwise evaluation of `lrConfidenceCurve`. -/
@[simp, grind =]
theorem lrConfidenceCurve_apply {Θ Ω : Type*} (F : ℝ → ℝ) (q : Θ → Ω → ℝ) (θ : Θ) (ω : Ω) :
    lrConfidenceCurve F q θ ω = F (q θ ω) := by unfold lrConfidenceCurve; rfl

/-- The `(1 - α)`-level confidence region `{θ | lrConfidenceCurve F q θ ω ≤ 1 - α}`. -/
def lrConfidenceRegion {Θ Ω : Type*} (F : ℝ → ℝ) (q : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) : Set Θ :=
  {θ | lrConfidenceCurve F q θ ω ≤ 1 - α}

/-- Unfolding lemma for `lrConfidenceRegion`. -/
theorem lrConfidenceRegion_def {Θ Ω : Type*} (F : ℝ → ℝ) (q : Θ → Ω → ℝ) (α : ℝ) :
    lrConfidenceRegion F q α = fun ω ↦ {θ | lrConfidenceCurve F q θ ω ≤ 1 - α} := by
  unfold lrConfidenceRegion; rfl

/-- Pointwise evaluation of `lrConfidenceRegion`. -/
@[simp, grind =]
theorem lrConfidenceRegion_apply {Θ Ω : Type*} (F : ℝ → ℝ) (q : Θ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    lrConfidenceRegion F q α ω = {θ | lrConfidenceCurve F q θ ω ≤ 1 - α} := by
  unfold lrConfidenceRegion; rfl

/-- Membership characterization for `lrConfidenceRegion`. -/
theorem mem_lrConfidenceRegion_iff {Θ Ω : Type*} {F : ℝ → ℝ} {q : Θ → Ω → ℝ} {α : ℝ} {ω : Ω}
    {θ : Θ} : θ ∈ lrConfidenceRegion F q α ω ↔ lrConfidenceCurve F q θ ω ≤ 1 - α := by
  rw [lrConfidenceRegion_apply]; rfl

/-- Confidence regions extracted from a confidence curve are nested in `α`. -/
theorem lrConfidenceRegion_anti {Θ Ω : Type*} (F : ℝ → ℝ) (q : Θ → Ω → ℝ) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (ω : Ω) : lrConfidenceRegion F q α₂ ω ⊆ lrConfidenceRegion F q α₁ ω :=
  fun _ hθ ↦ le_trans (mem_lrConfidenceRegion_iff.mp hθ) (by linarith)

/-- Exact uniformity of `lrConfidenceCurve (F θ) q θ` when `q θ` has a continuous CDF under
`P θ` and `F θ = cdf ((P θ).map (q θ))`. -/
theorem hasLaw_lrConfidenceCurve {Θ Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
    (F : Θ → ℝ → ℝ) {q : Θ → Ω → ℝ} (θ : Θ) [IsProbabilityMeasure (P θ)]
    (hq : HasContinuousCDF (q θ) (P θ)) (hF : F θ = cdf ((P θ).map (q θ))) :
    HasLaw (lrConfidenceCurve (F θ) q θ) (TauCeti.Probability.uniformMeasure 0 1) (P θ) := by
  have hunif : pdf.IsUniform (lrConfidenceCurve (F θ) q θ) (Set.Icc (0 : ℝ) 1) (P θ) := by
    have hcomp : lrConfidenceCurve (F θ) q θ = fun ω ↦ cdf ((P θ).map (q θ)) (q θ ω) := by
      ext ω; simp [hF]
    rw [hcomp]
    exact hq.isUniform_cdf_comp
  exact (isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mp hunif

/-- Exact coverage `1 - α` at parameter `θ` for `lrConfidenceCurve (F θ) q θ`. -/
theorem measureReal_lrConfidenceCurve_le {Θ Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
    (F : Θ → ℝ → ℝ) {q : Θ → Ω → ℝ} (θ : Θ) [IsProbabilityMeasure (P θ)]
    (hq : HasContinuousCDF (q θ) (P θ)) (hF : F θ = cdf ((P θ).map (q θ)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (P θ).real {ω | lrConfidenceCurve (F θ) q θ ω ≤ 1 - α} = 1 - α :=
  measureReal_le_of_hasLaw_uniformMeasure_zero_one (hasLaw_lrConfidenceCurve F θ hq hF)
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Inverted sublevel sets form an exact `ProbabilityTheory.IsConfidenceRegion` at every level
`α ∈ Set.Icc 0 1`. -/
theorem isConfidenceRegion_parameterizedLRConfidenceRegion {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} (F : Θ → ℝ → ℝ) {q : Θ → Ω → ℝ}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (hq : ∀ θ, HasContinuousCDF (q θ) (P θ))
    (hF : ∀ θ, F θ = cdf ((P θ).map (q θ))) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsConfidenceRegion P Set.univ (fun ω ↦ {θ | lrConfidenceCurve (F θ) q θ ω ≤ 1 - α}) α := by
  rw [isConfidenceRegion_iff]
  refine ⟨fun _ ↦ Set.subset_univ _, fun θ _ ↦ ?_⟩
  have := hP θ
  exact (measureReal_lrConfidenceCurve_le F θ (hq θ) (hF θ) hα).ge

/-- Pivotal specialization: when `F = cdf ((P θ).map (q θ))` is independent of `θ`,
`lrConfidenceRegion F q α` is a `ProbabilityTheory.IsConfidenceRegion` for `α ∈ Set.Icc 0 1`. -/
theorem isConfidenceRegion_lrConfidenceRegion {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} (F : ℝ → ℝ) {q : Θ → Ω → ℝ}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (hq : ∀ θ, HasContinuousCDF (q θ) (P θ))
    (hF : ∀ θ, F = cdf ((P θ).map (q θ))) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsConfidenceRegion P Set.univ (lrConfidenceRegion F q α) α :=
  isConfidenceRegion_parameterizedLRConfidenceRegion (fun _ ↦ F) hP hq hF hα

end LikelihoodRatioConfidenceCurves

/-! ### 3. Unconstrained Scalar Normal Example (`sec:cc`, lines 115–117) -/

section ScalarNormalExample

/-- Centered unit-variance Gaussian log-likelihood `-(x - μ)² / 2`. -/
def normalLogLik1D (μ x : ℝ) : ℝ := -(x - μ) ^ 2 / 2

/-- Unfolding lemma for `normalLogLik1D`. -/
theorem normalLogLik1D_def (μ : ℝ) : normalLogLik1D μ = fun x ↦ -(x - μ) ^ 2 / 2 := by
  unfold normalLogLik1D; rfl

/-- Pointwise evaluation of `normalLogLik1D`. -/
@[simp, grind =]
theorem normalLogLik1D_apply (μ x : ℝ) : normalLogLik1D μ x = -(x - μ) ^ 2 / 2 := by
  unfold normalLogLik1D; rfl

/-- Unit-variance 1D normal likelihood-ratio statistic `q(μ; x) = (x - μ)²`. -/
def normalLRStat1D (μ x : ℝ) : ℝ := (x - μ) ^ 2

/-- Unfolding lemma for `normalLRStat1D`. -/
theorem normalLRStat1D_def (μ : ℝ) : normalLRStat1D μ = fun x ↦ (x - μ) ^ 2 := by
  unfold normalLRStat1D; rfl

/-- Pointwise evaluation of `normalLRStat1D`. -/
@[simp, grind =]
theorem normalLRStat1D_apply (μ x : ℝ) : normalLRStat1D μ x = (x - μ) ^ 2 := by
  unfold normalLRStat1D; rfl

/-- Signed likelihood root `r(μ; x) = x - μ` for the unconstrained unit-variance 1D normal
model. -/
def signedRoot1D (μ x : ℝ) : ℝ := x - μ

/-- Unfolding lemma for `signedRoot1D`. -/
theorem signedRoot1D_def (μ : ℝ) : signedRoot1D μ = fun x ↦ x - μ := by
  unfold signedRoot1D; rfl

/-- Pointwise evaluation of `signedRoot1D`. -/
@[simp, grind =]
theorem signedRoot1D_apply (μ x : ℝ) : signedRoot1D μ x = x - μ := by
  unfold signedRoot1D; rfl

/-- The unconstrained maximizer of `normalLogLik1D · x` is `μ = x`. -/
theorem normalLogLik1D_le_self (μ x : ℝ) : normalLogLik1D μ x ≤ normalLogLik1D x x := by
  simp only [normalLogLik1D_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div]
  linarith [sq_nonneg (x - μ)]

/-- Bridge from `normalLRStat1D` to `ProbabilityTheory.wilksLRStat` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem normalLRStat1D_eq_wilksLRStat (μ x : ℝ) :
    normalLRStat1D μ x =
      wilksLRStat (fun y (θ : EuclideanSpace ℝ (Fin 1)) ↦ normalLogLik1D (θ 0) y)
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ μ))
        (fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ y)) x := by
  simp [wilksLRStat_apply, normalLRStat1D_apply, normalLogLik1D_apply]
  ring

/-- The square of `signedRoot1D μ x` is `normalLRStat1D μ x`. -/
theorem signedRoot1D_sq (μ x : ℝ) : signedRoot1D μ x ^ 2 = normalLRStat1D μ x := by simp

/-- Signed-root factorization `signedRoot1D μ x = sgn(x - μ) √(normalLRStat1D μ x)`. -/
theorem signedRoot1D_eq_sign_mul_sqrt (μ x : ℝ) :
    signedRoot1D μ x = Real.sign (x - μ) * √(normalLRStat1D μ x) := by
  rw [signedRoot1D_apply, normalLRStat1D_apply, Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy (x - μ) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · rw [heq, Real.sign_zero, zero_mul]
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]

/-- Exact identity `|1 - 2 * Φ(r)| = F_{χ²₁}(r²)` connecting the Fraser-Reid-Wong normal
confidence curve to the `χ²₁` likelihood-ratio confidence curve. -/
theorem abs_one_sub_two_mul_cdf_gaussianReal (r : ℝ) :
    |1 - 2 * cdf (gaussianReal 0 1) r| =
      cdf (TauCeti.Probability.chiSquaredMeasure 1) (r ^ 2) := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq (by norm_num : (0 : ℝ) < 1),
    show 1 - 2 * ((1 + TauCeti.Real.erf (r / √2)) / 2) = -TauCeti.Real.erf (r / √2) by ring,
    abs_neg]
  have herf : |TauCeti.Real.erf (r / √2)| = TauCeti.Real.erf (|r| / √2) := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr,
        abs_of_nonneg (TauCeti.Real.erf_nonneg (div_nonneg hr (Real.sqrt_nonneg 2)))]
    · rw [show r / √2 = -((-r) / √2) by ring, TauCeti.Real.erf_neg, abs_neg,
        abs_of_nonneg (TauCeti.Real.erf_nonneg (div_nonneg (neg_nonneg.mpr hr)
          (Real.sqrt_nonneg 2))), abs_of_nonpos hr]
  rw [herf, TauCeti.Real.erf_eq_regularizedGamma_half_sq
    (div_nonneg (abs_nonneg r) (Real.sqrt_nonneg 2))]
  congr 1; rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]

/-- Equivalence between the signed-root CD confidence curve and the `χ²₁` likelihood-ratio
confidence curve. -/
theorem ccFromCD_signedRoot1D_eq (μ x : ℝ) :
    ccFromCD (fun θ y ↦ cdf (gaussianReal 0 1) (signedRoot1D θ y)) μ x =
      lrConfidenceCurve (cdf (TauCeti.Probability.chiSquaredMeasure 1)) normalLRStat1D μ x := by
  rw [ccFromCD_apply, lrConfidenceCurve_apply, abs_one_sub_two_mul_cdf_gaussianReal,
    signedRoot1D_sq]

/-- Under `gaussianReal μ₀ 1`, `signedRoot1D μ₀` has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_signedRoot1D (μ₀ : ℝ) :
    HasLaw (signedRoot1D μ₀) (gaussianReal 0 1) (gaussianReal μ₀ 1) := by
  refine ⟨by rw [signedRoot1D_def]; fun_prop, ?_⟩
  have hsub : signedRoot1D μ₀ = fun x ↦ x + (-μ₀) := by ext x; simp [sub_eq_add_neg]
  rw [hsub, gaussianReal_map_add_const (-μ₀), add_neg_cancel]

/-- Under `gaussianReal μ₀ 1`, `normalLRStat1D μ₀` has law `chiSquaredMeasure 1`. -/
theorem hasLaw_normalLRStat1D (μ₀ : ℝ) :
    HasLaw (normalLRStat1D μ₀) (TauCeti.Probability.chiSquaredMeasure 1) (gaussianReal μ₀ 1) := by
  have hcomp : normalLRStat1D μ₀ = (fun y : ℝ ↦ y ^ 2) ∘ signedRoot1D μ₀ := by ext x; simp
  have hsq : HasLaw (fun y : ℝ ↦ y ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
      (gaussianReal 0 1) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_sq⟩
  rw [hcomp]
  exact hsq.fun_comp (hasLaw_signedRoot1D μ₀)

/-- Under `gaussianReal μ₀ 1`, `normalLRStat1D μ₀` has a continuous CDF. -/
theorem hasContinuousCDF_normalLRStat1D (μ₀ : ℝ) :
    HasContinuousCDF (normalLRStat1D μ₀) (gaussianReal μ₀ 1) := by
  have hlaw := hasLaw_normalLRStat1D μ₀
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hns : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (by norm_num)
  refine ⟨hlaw.aemeasurable, ?_⟩
  rw [hlaw.map_eq]
  exact Measure.continuous_cdf_of_noAtoms (TauCeti.Probability.chiSquaredMeasure 1)

/-- Under `gaussianReal μ₀ 1`, the confidence curve `x ↦ F_{χ²₁}((x - μ₀)²)` has law `U(0, 1)`
(`template.tex` Section 2, line 117). -/
theorem hasLaw_normalCC1D (μ₀ : ℝ) :
    HasLaw (fun x ↦ cdf (TauCeti.Probability.chiSquaredMeasure 1) (normalLRStat1D μ₀ x))
      (TauCeti.Probability.uniformMeasure 0 1) (gaussianReal μ₀ 1) := by
  have hlaw := hasLaw_normalLRStat1D μ₀
  have hcont := hasContinuousCDF_normalLRStat1D μ₀
  rw [show (fun x ↦ cdf (TauCeti.Probability.chiSquaredMeasure 1) (normalLRStat1D μ₀ x)) =
      lrConfidenceCurve (cdf (TauCeti.Probability.chiSquaredMeasure 1)) normalLRStat1D μ₀ by
    ext x; simp]
  exact hasLaw_lrConfidenceCurve (P := fun μ ↦ gaussianReal μ 1) (q := normalLRStat1D)
    (fun _ ↦ cdf (TauCeti.Probability.chiSquaredMeasure 1)) μ₀ hcont (by rw [hlaw.map_eq])

/-- The 1D unconstrained normal confidence region is an exact `IsConfidenceRegion` for every
`α ∈ Set.Icc 0 1`. -/
theorem isConfidenceRegion_normalCC1D {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsConfidenceRegion (fun μ ↦ gaussianReal μ 1) Set.univ
      (lrConfidenceRegion (cdf (TauCeti.Probability.chiSquaredMeasure 1)) normalLRStat1D α) α :=
  isConfidenceRegion_lrConfidenceRegion (cdf (TauCeti.Probability.chiSquaredMeasure 1))
    (fun _ ↦ inferInstance) hasContinuousCDF_normalLRStat1D
    (fun μ ↦ by rw [(hasLaw_normalLRStat1D μ).map_eq]) hα

end ScalarNormalExample

/-! ### 4. Unbounded 1D Interval Length and 2D Ellipse Area (`sec:characteristics`) -/

section UnboundedReferenceGeometry

private lemma quantile_gaussianReal_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (gaussianReal 0 1).quantile (1 - α / 2) ∧
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - α / 2)) = 1 - α / 2 := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt
  have hcdf : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - α / 2)) = 1 - α / 2 :=
    Measure.cdf_quantile (gaussianReal 0 1) hcont (by linarith [hα.2]) (by linarith [hα.1])
  have hlt : cdf (gaussianReal 0 1) 0 <
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - α / 2)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, hcdf]; linarith [hα.2]
  exact ⟨(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hlt, hcdf⟩

private lemma quantile_chiSquaredTwo_nonneg {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α) ∧
      cdf (TauCeti.Probability.chiSquaredMeasure 2)
        ((TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α)) = 1 - α := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 2) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hns : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure 2) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (by norm_num)
  have hcont : Continuous (cdf (TauCeti.Probability.chiSquaredMeasure 2)) :=
    Measure.continuous_cdf_of_noAtoms (TauCeti.Probability.chiSquaredMeasure 2)
  have hcdf : cdf (TauCeti.Probability.chiSquaredMeasure 2)
      ((TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α)) = 1 - α :=
    Measure.cdf_quantile (TauCeti.Probability.chiSquaredMeasure 2) hcont
      (by linarith [hα.2]) (by linarith [hα.1])
  have hpos : 0 < cdf (TauCeti.Probability.chiSquaredMeasure 2)
      ((TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α)) := by
    rw [hcdf]; linarith [hα.2]
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq (by norm_num : (0 : ℝ) < 2),
    TauCeti.regularizedGamma_pos_iff (by norm_num : (0 : ℝ) < 2 / 2)] at hpos
  exact ⟨by linarith, hcdf⟩

/-- The 1D likelihood-ratio confidence region `{μ | (x - μ)² / σ² ≤ z²}` equals
`Set.Icc (x - z * σ) (x + z * σ)` for `σ > 0` and `z ≥ 0`. -/
theorem setOf_sq_div_sq_le_eq_Icc {x σ z : ℝ} (hσ : 0 < σ) (hz : 0 ≤ z) :
    {μ : ℝ | (x - μ) ^ 2 / σ ^ 2 ≤ z ^ 2} = Set.Icc (x - z * σ) (x + z * σ) := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  have hsq : (x - μ) ^ 2 / σ ^ 2 ≤ z ^ 2 ↔ |x - μ| ≤ z * σ := by
    rw [div_le_iff₀ (sq_pos_of_pos hσ), ← mul_pow, sq_le_sq, abs_of_nonneg (mul_nonneg hz hσ.le)]
  rw [hsq, abs_le]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The unbounded 1D confidence interval `{μ | (x - μ)² / σ² ≤ z²}` has Lebesgue length
`2 * z * σ` (`template.tex` Section 5.2, line 565). -/
theorem volumeReal_setOf_sq_div_sq_le {x σ z : ℝ} (hσ : 0 < σ) (hz : 0 ≤ z) :
    volume.real {μ : ℝ | (x - μ) ^ 2 / σ ^ 2 ≤ z ^ 2} = 2 * z * σ := by
  rw [setOf_sq_div_sq_le_eq_Icc hσ hz, Measure.real_def, Real.volume_Icc,
    show x + z * σ - (x - z * σ) = 2 * z * σ by ring, ENNReal.toReal_ofReal (by positivity)]

/-- For `σ > 0` and `α ∈ Set.Ioo 0 1`, the `(1 - α)` likelihood-ratio confidence region for
`X ~ N(μ, σ²)` equals `[x - z_{1-α/2} σ, x + z_{1-α/2} σ]`. -/
theorem lrConfidenceRegion_normal1D_eq_Icc {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (x : ℝ) :
    lrConfidenceRegion (cdf (TauCeti.Probability.chiSquaredMeasure 1))
        (fun μ y ↦ (y - μ) ^ 2 / σ ^ 2) α x =
      Set.Icc (x - (gaussianReal 0 1).quantile (1 - α / 2) * σ)
        (x + (gaussianReal 0 1).quantile (1 - α / 2) * σ) := by
  set z : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  obtain ⟨hz_pos, hcdf_z⟩ := quantile_gaussianReal_pos hα
  rw [← setOf_sq_div_sq_le_eq_Icc hσ hz_pos.le]
  ext μ
  simp only [mem_lrConfidenceRegion_iff, lrConfidenceCurve_apply, Set.mem_ofPred_eq]
  rw [show (x - μ) ^ 2 / σ ^ 2 = (|x - μ| / σ) ^ 2 by rw [div_pow, sq_abs],
    ← abs_one_sub_two_mul_cdf_gaussianReal]
  have hcdf_ge : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) (|x - μ| / σ) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (div_nonneg (abs_nonneg _) hσ.le)
  rw [show |1 - 2 * cdf (gaussianReal 0 1) (|x - μ| / σ)| =
      2 * cdf (gaussianReal 0 1) (|x - μ| / σ) - 1 by rw [abs_of_nonpos (by linarith)]; ring]
  have h1 : 2 * cdf (gaussianReal 0 1) (|x - μ| / σ) - 1 ≤ 1 - α ↔
      cdf (gaussianReal 0 1) (|x - μ| / σ) ≤ cdf (gaussianReal 0 1) z := by
    rw [hcdf_z]; constructor <;> intro h <;> linarith
  exact h1.trans <|
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.trans
      (sq_le_sq₀ (div_nonneg (abs_nonneg _) hσ.le) hz_pos.le).symm

/-- The unbounded 1D `(1 - α)` likelihood-ratio confidence interval has width
`2 * (gaussianReal 0 1).quantile (1 - α / 2) * σ` (`template.tex` Section 5.2, line 565). -/
theorem volumeReal_lrConfidenceRegion_normal1D {σ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    volume.real
        (lrConfidenceRegion (cdf (TauCeti.Probability.chiSquaredMeasure 1))
          (fun μ y ↦ (y - μ) ^ 2 / σ ^ 2) α x) =
      2 * (gaussianReal 0 1).quantile (1 - α / 2) * σ := by
  obtain ⟨hz_pos, _⟩ := quantile_gaussianReal_pos hα
  rw [lrConfidenceRegion_normal1D_eq_Icc hσ hα x, Measure.real_def, Real.volume_Icc,
    show x + (gaussianReal 0 1).quantile (1 - α / 2) * σ -
      (x - (gaussianReal 0 1).quantile (1 - α / 2) * σ) =
      2 * (gaussianReal 0 1).quantile (1 - α / 2) * σ by ring,
    ENNReal.toReal_ofReal (by positivity)]

/-- Area of the 2D Mahalanobis confidence ellipse `{μ | mahalanobisForm S (x - μ) ≤ r}` for
positive-definite `S : Matrix (Fin 2) (Fin 2) ℝ` and `r ≥ 0` (`template.tex` Section 5.2,
line 567): `volume.real = π * √(S.det) * r`. -/
theorem volumeReal_mahalanobisForm_le_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real {μ : EuclideanSpace ℝ (Fin 2) | mahalanobisForm S (x - μ) ≤ r} =
      Real.pi * √(S.det) * r := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet_sq : (CFC.sqrt S).det ^ 2 = S.det := by rw [sq, ← Matrix.det_mul, hsq]
  have hA_det_ne : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
    have hpos := hS.det_pos
    rw [← hdet_sq, h0, sq, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hA_det_pos : 0 < (CFC.sqrt S).det :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).posDef_iff_det_ne_zero.mpr
      hA_det_ne).det_pos
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (CFC.sqrt S).toEuclideanCLE hA_det_ne
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  have htrans :
      {μ : EuclideanSpace ℝ (Fin 2) | mahalanobisForm S (x - μ) ≤ r} =
        (fun μ : EuclideanSpace ℝ (Fin 2) ↦ (-x) + μ) ⁻¹'
          {y : EuclideanSpace ℝ (Fin 2) | mahalanobisForm S y ≤ r} := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show x - μ = -((-x) + μ) by abel, mahalanobisForm_neg]
  have himage :
      {y : EuclideanSpace ℝ (Fin 2) | mahalanobisForm S y ≤ r} =
        L '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√r) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [Matrix.toEuclideanCLE_symm_apply (CFC.sqrt S) hA_det_ne y,
        ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by simpa [mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS y] using hy)
    · rintro ⟨u, hu, rfl⟩
      have hinv : (CFC.sqrt S)⁻¹.toEuclideanLin (L u) = u := by
        calc (CFC.sqrt S)⁻¹.toEuclideanLin (L u)
            = e.symm (e u) := (Matrix.toEuclideanCLE_symm_apply _ hA_det_ne (e u)).symm
          _ = u := e.symm_apply_apply u
      rw [mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS, hinv]
      simpa [Real.sq_sqrt hr] using sq_le_sq' (by linarith [norm_nonneg u, Real.sqrt_nonneg r]) hu
  rw [Measure.real_def, htrans, measure_preimage_add, himage,
    Measure.addHaar_image_linearMap volume L _, Matrix.det_toEuclideanCLE (CFC.sqrt S) hA_det_ne,
    abs_of_pos hA_det_pos, show (CFC.sqrt S).det = √(S.det) by rw [← hdet_sq,
      Real.sqrt_sq hA_det_pos.le], EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg r), ENNReal.toReal_ofReal Real.pi_pos.le,
    Real.sq_sqrt hr]
  ring

/-- For positive-definite `S` and `α ∈ Set.Ioo 0 1`, the `(1 - α)` likelihood-ratio confidence
region for `X ~ N₂(μ, S)` is `{μ | mahalanobisForm S (x - μ) ≤ q}` with
`q = (chiSquaredMeasure 2).quantile (1 - α)`. -/
theorem lrConfidenceRegion_mahalanobis_eq {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lrConfidenceRegion (cdf (TauCeti.Probability.chiSquaredMeasure 2))
        (fun μ y ↦ mahalanobisForm S (y - μ)) α x =
      {μ | mahalanobisForm S (x - μ) ≤
        (TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α)} := by
  obtain ⟨hq_nonneg, hcdf_q⟩ := quantile_chiSquaredTwo_nonneg hα
  ext μ
  simp only [mem_lrConfidenceRegion_iff, lrConfidenceCurve_apply, Set.mem_ofPred_eq]
  conv_lhs => rw [← hcdf_q]
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq (by norm_num : (0 : ℝ) < 2),
    TauCeti.Probability.cdf_chiSquaredMeasure_eq (by norm_num : (0 : ℝ) < 2),
    (TauCeti.strictMonoOn_regularizedGamma (by norm_num : (0 : ℝ) < 2 / 2)).le_iff_le
      (div_nonneg (mahalanobisForm_nonneg hS _) (by norm_num))
      (div_nonneg hq_nonneg (by norm_num))]
  constructor <;> intro h <;> linarith

/-- Area of the `(1 - α)` likelihood-ratio confidence ellipse for `X ~ N₂(μ, S)`
(`template.tex` Section 5.2, line 567):
`π * √(S.det) * (chiSquaredMeasure 2).quantile (1 - α)`. -/
theorem volumeReal_lrConfidenceRegion_mahalanobis_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    volume.real
        (lrConfidenceRegion (cdf (TauCeti.Probability.chiSquaredMeasure 2))
          (fun μ y ↦ mahalanobisForm S (y - μ)) α x) =
      Real.pi * √(S.det) * (TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α) := by
  obtain ⟨hq_nonneg, _⟩ := quantile_chiSquaredTwo_nonneg hα
  rw [lrConfidenceRegion_mahalanobis_eq hS hα x,
    volumeReal_mahalanobisForm_le_fin_two hS x hq_nonneg]

end UnboundedReferenceGeometry

end Papers.arxiv_2610_28235
