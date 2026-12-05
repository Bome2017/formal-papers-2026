module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.DecisionReduction
public import Papers.arxiv_2605_31465.Approximations
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian

import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The Nonparametric Kiefer–Weiss Problem: Concrete Bernoulli and Gaussian Example Models

This module formalizes the two concrete hypothesis-testing models of Section 7 of Michael Fauss,
H. Vincent Poor, and Abdelhak M. Zoubir, *The Nonparametric Kiefer–Weiss Problem*
(`arXiv:2605.31465v1`), standing-assumption non-vacuity, and exactness of `\eqref{eq:rho0_approx}`
in the Gaussian model, verified under standard Lean axioms:

1. **Bernoulli(`1/3` vs `2/3`) (`\label{eq:bernoulli_example}`)**: `bernoulliThirdMeasure` and
   `bernoulliTwoThirdsMeasure` on `Bool`, mutual absolute continuity, likelihood ratios `1/2` and
   `2`, log-likelihood means `∓(1/3) log 2`, KL divergence `ENNReal.ofReal ((1/3) * Real.log 2)`,
   and standing-assumption non-vacuity.
2. **Gaussian `N(0, 1)` vs `N(1, 1)` (`\label{eq:normal_example}`)**: `stdGaussianMeasure` and
   `unitMeanGaussianMeasure`, mutual absolute continuity, KL divergence `ENNReal.ofReal (1/2)`,
   standing-assumption non-vacuity, a.e. likelihood ratio `Real.exp (x - 1/2)`, log-likelihood
   means `∓1/2` and unit variances, finite-sum Gaussian law `gaussianReal (n * m) n`, and
   exactness of `normalFSSTCostApprox (-1 / 2) 1 (1 / 2) 1 z n` (`n ≥ 1`, `0 < z`).

## Source correspondence

`manuscript.tex`:
* Section 2 (line 112): `standingAssumptions_bernoulli`, `exists_standingAssumptions_bernoulli`,
  `standingAssumptions_gaussian`, `exists_standingAssumptions_gaussian`.
* Section 7 (`\label{eq:bernoulli_example}`, `\label{eq:normal_example}`):
  `bernoulliThirdMeasure`, `bernoulliTwoThirdsMeasure`, `stepLR_bernoulliThird_apply`,
  `klDiv_bernoulliThird_bernoulliTwoThirds`, `stdGaussianMeasure`, `unitMeanGaussianMeasure`,
  `stepLR_stdGaussian_ae`, `klDiv_stdGaussian_unitMeanGaussian`,
  `integral_log_stepLR_stdGaussian`, `variance_log_stepLR_stdGaussian`,
  `integral_log_stepLR_unitMeanGaussian`, `variance_log_stepLR_unitMeanGaussian`.
* Section 6 (`\label{eq:rho0_approx}`, line 457) & Section 7 (line 570):
  `map_sum_pi_gaussianReal`, `hasLaw_sum_pi_gaussianReal`, `hasLaw_sum_llr_pi_gaussianReal`,
  `stoppingCost_stdGaussian_fixedSampleStoppingPolicy`,
  `approxUpperBoundObjective_stdGaussian_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Bernoulli(`1/3` vs `2/3`) Example Model (`\label{eq:bernoulli_example}`) -/

section BernoulliExample

/-- Success probability `1 / 3` under `\mathcal{H}_0` in the Bernoulli example. -/
noncomputable def bernoulliThirdProb : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

/-- Definitional unfolding of `bernoulliThirdProb`. -/
theorem bernoulliThirdProb_def :
    bernoulliThirdProb = ⟨1 / 3, by norm_num, by norm_num⟩ := by rfl

/-- Real coercion of `bernoulliThirdProb`. -/
@[simp, grind =] theorem coe_bernoulliThirdProb : (bernoulliThirdProb : ℝ) = 1 / 3 := by rfl

/-- Success probability `2 / 3` under `\mathcal{H}_1` in the Bernoulli example. -/
noncomputable def bernoulliTwoThirdsProb : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

/-- Definitional unfolding of `bernoulliTwoThirdsProb`. -/
theorem bernoulliTwoThirdsProb_def :
    bernoulliTwoThirdsProb = ⟨2 / 3, by norm_num, by norm_num⟩ := by rfl

/-- Real coercion of `bernoulliTwoThirdsProb`. -/
@[simp, grind =] theorem coe_bernoulliTwoThirdsProb :
    (bernoulliTwoThirdsProb : ℝ) = 2 / 3 := by rfl

/-- Complement symmetry `unitInterval.symm bernoulliThirdProb = bernoulliTwoThirdsProb`. -/
theorem symm_bernoulliThirdProb :
    unitInterval.symm bernoulliThirdProb = bernoulliTwoThirdsProb := by
  ext; simp [unitInterval.coe_symm_eq]; norm_num

/-- Complement symmetry `unitInterval.symm bernoulliTwoThirdsProb = bernoulliThirdProb`. -/
theorem symm_bernoulliTwoThirdsProb :
    unitInterval.symm bernoulliTwoThirdsProb = bernoulliThirdProb := by
  ext; simp [unitInterval.coe_symm_eq]; norm_num

/-- Null-hypothesis distribution `Bernoulli(1/3)` on `Bool`. -/
noncomputable def bernoulliThirdMeasure : Measure Bool :=
  bernoulliMeasure true false bernoulliThirdProb

/-- Definitional unfolding of `bernoulliThirdMeasure`. -/
theorem bernoulliThirdMeasure_def :
    bernoulliThirdMeasure = bernoulliMeasure true false bernoulliThirdProb := by rfl

/-- Alternative-hypothesis distribution `Bernoulli(2/3)` on `Bool`. -/
noncomputable def bernoulliTwoThirdsMeasure : Measure Bool :=
  bernoulliMeasure true false bernoulliTwoThirdsProb

/-- Definitional unfolding of `bernoulliTwoThirdsMeasure`. -/
theorem bernoulliTwoThirdsMeasure_def :
    bernoulliTwoThirdsMeasure = bernoulliMeasure true false bernoulliTwoThirdsProb := by rfl

/-- `bernoulliThirdMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliThirdMeasure :
    IsProbabilityMeasure bernoulliThirdMeasure := by
  rw [bernoulliThirdMeasure_def]; infer_instance

/-- `bernoulliTwoThirdsMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliTwoThirdsMeasure :
    IsProbabilityMeasure bernoulliTwoThirdsMeasure := by
  rw [bernoulliTwoThirdsMeasure_def]; infer_instance

/-- Real singleton mass of `true` under `bernoulliThirdMeasure`. -/
@[simp, grind =] theorem bernoulliThirdMeasure_real_singleton_true :
    bernoulliThirdMeasure.real {true} = 1 / 3 := by
  rw [bernoulliThirdMeasure_def, bernoulliMeasure_real_apply_of_mem_of_notMem bernoulliThirdProb
    (measurableSet_singleton true) rfl (by simp), coe_bernoulliThirdProb]

/-- Real singleton mass of `false` under `bernoulliThirdMeasure`. -/
@[simp, grind =] theorem bernoulliThirdMeasure_real_singleton_false :
    bernoulliThirdMeasure.real {false} = 2 / 3 := by
  rw [bernoulliThirdMeasure_def, bernoulliMeasure_real_apply_of_notMem_of_mem bernoulliThirdProb
    (measurableSet_singleton false) (by simp) rfl, coe_bernoulliThirdProb]; norm_num

/-- Real singleton mass of `true` under `bernoulliTwoThirdsMeasure`. -/
@[simp, grind =] theorem bernoulliTwoThirdsMeasure_real_singleton_true :
    bernoulliTwoThirdsMeasure.real {true} = 2 / 3 := by
  rw [bernoulliTwoThirdsMeasure_def, bernoulliMeasure_real_apply_of_mem_of_notMem
    bernoulliTwoThirdsProb (measurableSet_singleton true) rfl (by simp),
    coe_bernoulliTwoThirdsProb]

/-- Real singleton mass of `false` under `bernoulliTwoThirdsMeasure`. -/
@[simp, grind =] theorem bernoulliTwoThirdsMeasure_real_singleton_false :
    bernoulliTwoThirdsMeasure.real {false} = 1 / 3 := by
  rw [bernoulliTwoThirdsMeasure_def, bernoulliMeasure_real_apply_of_notMem_of_mem
    bernoulliTwoThirdsProb (measurableSet_singleton false) (by simp) rfl,
    coe_bernoulliTwoThirdsProb]; norm_num

/-- Extended-nonnegative singleton mass of `true` under `bernoulliThirdMeasure`. -/
@[simp, grind =] theorem bernoulliThirdMeasure_singleton_true :
    bernoulliThirdMeasure {true} = ENNReal.ofReal (1 / 3) := by
  rw [← ofReal_measureReal, bernoulliThirdMeasure_real_singleton_true]

/-- Extended-nonnegative singleton mass of `false` under `bernoulliThirdMeasure`. -/
@[simp, grind =] theorem bernoulliThirdMeasure_singleton_false :
    bernoulliThirdMeasure {false} = ENNReal.ofReal (2 / 3) := by
  rw [← ofReal_measureReal, bernoulliThirdMeasure_real_singleton_false]

/-- Extended-nonnegative singleton mass of `true` under `bernoulliTwoThirdsMeasure`. -/
@[simp, grind =] theorem bernoulliTwoThirdsMeasure_singleton_true :
    bernoulliTwoThirdsMeasure {true} = ENNReal.ofReal (2 / 3) := by
  rw [← ofReal_measureReal, bernoulliTwoThirdsMeasure_real_singleton_true]

/-- Extended-nonnegative singleton mass of `false` under `bernoulliTwoThirdsMeasure`. -/
@[simp, grind =] theorem bernoulliTwoThirdsMeasure_singleton_false :
    bernoulliTwoThirdsMeasure {false} = ENNReal.ofReal (1 / 3) := by
  rw [← ofReal_measureReal, bernoulliTwoThirdsMeasure_real_singleton_false]

/-- Every singleton has strictly positive mass under `bernoulliThirdMeasure`. -/
theorem bernoulliThirdMeasure_singleton_ne_zero (b : Bool) :
    bernoulliThirdMeasure {b} ≠ 0 := by cases b <;> simp

/-- Every singleton has strictly positive mass under `bernoulliTwoThirdsMeasure`. -/
theorem bernoulliTwoThirdsMeasure_singleton_ne_zero (b : Bool) :
    bernoulliTwoThirdsMeasure {b} ≠ 0 := by cases b <;> simp

/-- Absolute continuity `Bernoulli(2/3) ≪ Bernoulli(1/3)`. -/
theorem bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure :
    bernoulliTwoThirdsMeasure ≪ bernoulliThirdMeasure :=
  TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero bernoulliThirdMeasure_singleton_ne_zero

/-- Absolute continuity `Bernoulli(1/3) ≪ Bernoulli(2/3)`. -/
theorem bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure :
    bernoulliThirdMeasure ≪ bernoulliTwoThirdsMeasure :=
  TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
    bernoulliTwoThirdsMeasure_singleton_ne_zero

/-- Expectation formula against `bernoulliThirdMeasure`. -/
theorem integral_bernoulliThirdMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂bernoulliThirdMeasure = (1 / 3 : ℝ) • f true + (2 / 3 : ℝ) • f false := by
  rw [bernoulliThirdMeasure_def, integral_bernoulliMeasure, coe_bernoulliThirdProb]; norm_num

/-- Expectation formula against `bernoulliTwoThirdsMeasure`. -/
theorem integral_bernoulliTwoThirdsMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂bernoulliTwoThirdsMeasure = (2 / 3 : ℝ) • f true + (1 / 3 : ℝ) • f false := by
  rw [bernoulliTwoThirdsMeasure_def, integral_bernoulliMeasure, coe_bernoulliTwoThirdsProb]
  norm_num

/-- Pointwise closed form for `stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure`. -/
theorem stepLR_bernoulliThird_apply (b : Bool) :
    stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure b = if b then 2 else 1 / 2 := by
  rw [stepLR_apply, Measure.rnDeriv_eq_measure_singleton_div
    (bernoulliThirdMeasure_singleton_ne_zero b) (measure_ne_top _ _)]
  cases b <;> simp [ENNReal.toReal_div] <;> norm_num

/-- Single-step likelihood ratio at `false` (`1/2`) in the Bernoulli example. -/
theorem stepLR_bernoulliThird_false :
    stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure false = 1 / 2 := by
  simpa using stepLR_bernoulliThird_apply false

/-- Exact single-step likelihood ratio at `true` in the Bernoulli example: `(2/3) / (1/3) = 2`. -/
theorem stepLR_bernoulliThird_true :
    stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure true = 2 := by
  simpa using stepLR_bernoulliThird_apply true

/-- Pointwise log-likelihood ratio in the Bernoulli example. -/
theorem log_stepLR_bernoulliThird_apply (b : Bool) :
    Real.log (stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure b) =
      if b then Real.log 2 else -Real.log 2 := by
  rw [stepLR_bernoulliThird_apply]; cases b <;> simp

/-- Expected log-likelihood ratio under `\mathcal{H}_0` (`Bernoulli(1/3)`). -/
theorem integral_log_stepLR_bernoulliThird :
    ∫ b, Real.log (stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure b)
      ∂bernoulliThirdMeasure = -((1 / 3 : ℝ) * Real.log 2) := by
  rw [integral_bernoulliThirdMeasure, log_stepLR_bernoulliThird_apply true,
    log_stepLR_bernoulliThird_apply false]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring

/-- Expected log-likelihood ratio under `\mathcal{H}_1` (`Bernoulli(2/3)`). -/
theorem integral_log_stepLR_bernoulliTwoThirds :
    ∫ b, Real.log (stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure b)
      ∂bernoulliTwoThirdsMeasure = (1 / 3 : ℝ) * Real.log 2 := by
  rw [integral_bernoulliTwoThirdsMeasure, log_stepLR_bernoulliThird_apply true,
    log_stepLR_bernoulliThird_apply false]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring

/-- Exact Kullback–Leibler divergence `D_{KL}(Bernoulli(1/3) || Bernoulli(2/3)) = (1/3) log 2`. -/
theorem klDiv_bernoulliThird_bernoulliTwoThirds :
    klDiv bernoulliThirdMeasure bernoulliTwoThirdsMeasure =
      ENNReal.ofReal ((1 / 3 : ℝ) * Real.log 2) := by
  rw [bernoulliThirdMeasure_def, bernoulliTwoThirdsMeasure_def, ← binaryKL_def,
    binaryKL_of_pos_of_lt_one bernoulliThirdProb (by norm_num) (by norm_num)]
  simp only [coe_bernoulliThirdProb, coe_bernoulliTwoThirdsProb]
  have h1 : (1 / 3 : ℝ) / (2 / 3) = 2⁻¹ := by norm_num
  have h2 : (1 - (1 / 3 : ℝ)) / (1 - 2 / 3) = 2 := by norm_num
  rw [h1, h2, Real.log_inv]; congr 1; ring

/-- Exact reverse Kullback–Leibler divergence `D_{KL}(Bernoulli(2/3) || Bernoulli(1/3))`. -/
theorem klDiv_bernoulliTwoThirds_bernoulliThird :
    klDiv bernoulliTwoThirdsMeasure bernoulliThirdMeasure =
      ENNReal.ofReal ((1 / 3 : ℝ) * Real.log 2) := by
  rw [bernoulliTwoThirdsMeasure_def, bernoulliThirdMeasure_def, ← binaryKL_def,
    ← binaryKL_symm, symm_bernoulliTwoThirdsProb, symm_bernoulliThirdProb, binaryKL_def,
    ← bernoulliThirdMeasure_def, ← bernoulliTwoThirdsMeasure_def,
    klDiv_bernoulliThird_bernoulliTwoThirds]

/-- In the Bernoulli example, `0 < klDiv P₀ P₁ < ∞`. -/
theorem klDiv_bernoulliThird_pos_and_ne_top :
    0 < klDiv bernoulliThirdMeasure bernoulliTwoThirdsMeasure ∧
      klDiv bernoulliThirdMeasure bernoulliTwoThirdsMeasure ≠ ⊤ := by
  rw [klDiv_bernoulliThird_bernoulliTwoThirds]
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num))),
    ENNReal.ofReal_ne_top⟩

/-- The Bernoulli(`1/3` vs `2/3`) model satisfies all standing assumptions of Section 2. -/
theorem standingAssumptions_bernoulli :
    IsProbabilityMeasure bernoulliThirdMeasure ∧
      IsProbabilityMeasure bernoulliTwoThirdsMeasure ∧
      bernoulliTwoThirdsMeasure ≪ bernoulliThirdMeasure ∧
      0 < klDiv bernoulliThirdMeasure bernoulliTwoThirdsMeasure ∧
      klDiv bernoulliThirdMeasure bernoulliTwoThirdsMeasure ≠ ⊤ :=
  ⟨inferInstance, inferInstance, bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure,
    klDiv_bernoulliThird_pos_and_ne_top.1, klDiv_bernoulliThird_pos_and_ne_top.2⟩

/-- Existence witness inhabiting all standing Section 2 assumptions on `Bool`. -/
theorem exists_standingAssumptions_bernoulli :
    ∃ (P₀ P₁ : Measure Bool), IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      P₁ ≪ P₀ ∧ 0 < klDiv P₀ P₁ ∧ klDiv P₀ P₁ ≠ ⊤ :=
  ⟨bernoulliThirdMeasure, bernoulliTwoThirdsMeasure, standingAssumptions_bernoulli⟩

end BernoulliExample

/-! ### 2. Gaussian `N(0, 1)` vs `N(1, 1)` Example Model (`\label{eq:normal_example}`) -/

section GaussianExample

/-- Null-hypothesis distribution `N(0, 1)` on `ℝ`. -/
noncomputable def stdGaussianMeasure : Measure ℝ := gaussianReal 0 1

/-- Definitional unfolding of `stdGaussianMeasure`. -/
theorem stdGaussianMeasure_def : stdGaussianMeasure = gaussianReal 0 1 := by rfl

/-- Alternative-hypothesis distribution `N(1, 1)` on `ℝ`. -/
noncomputable def unitMeanGaussianMeasure : Measure ℝ := gaussianReal 1 1

/-- Definitional unfolding of `unitMeanGaussianMeasure`. -/
theorem unitMeanGaussianMeasure_def : unitMeanGaussianMeasure = gaussianReal 1 1 := by rfl

/-- `stdGaussianMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureStdGaussianMeasure :
    IsProbabilityMeasure stdGaussianMeasure := by rw [stdGaussianMeasure_def]; infer_instance

/-- `unitMeanGaussianMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitMeanGaussianMeasure :
    IsProbabilityMeasure unitMeanGaussianMeasure := by
  rw [unitMeanGaussianMeasure_def]; infer_instance

/-- Absolute continuity `N(1, 1) ≪ N(0, 1)`. -/
theorem unitMeanGaussianMeasure_ac_stdGaussianMeasure :
    unitMeanGaussianMeasure ≪ stdGaussianMeasure := by
  rw [unitMeanGaussianMeasure_def, stdGaussianMeasure_def]
  exact gaussianReal_absolutelyContinuous_gaussianReal 1 0 one_ne_zero one_ne_zero

/-- Absolute continuity `N(0, 1) ≪ N(1, 1)`. -/
theorem stdGaussianMeasure_ac_unitMeanGaussianMeasure :
    stdGaussianMeasure ≪ unitMeanGaussianMeasure := by
  rw [stdGaussianMeasure_def, unitMeanGaussianMeasure_def]
  exact gaussianReal_absolutelyContinuous_gaussianReal 0 1 one_ne_zero one_ne_zero

/-- Exact Kullback–Leibler divergence `D_{KL}(N(0, 1) || N(1, 1)) = 1 / 2`. -/
theorem klDiv_stdGaussian_unitMeanGaussian :
    klDiv stdGaussianMeasure unitMeanGaussianMeasure = ENNReal.ofReal (1 / 2) := by
  rw [stdGaussianMeasure_def, unitMeanGaussianMeasure_def,
    klDiv_gaussianReal_same_var 0 1 one_ne_zero]; norm_num

/-- Exact reverse Kullback–Leibler divergence `D_{KL}(N(1, 1) || N(0, 1)) = 1 / 2`. -/
theorem klDiv_unitMeanGaussian_stdGaussian :
    klDiv unitMeanGaussianMeasure stdGaussianMeasure = ENNReal.ofReal (1 / 2) := by
  rw [unitMeanGaussianMeasure_def, stdGaussianMeasure_def,
    klDiv_gaussianReal_same_var 1 0 one_ne_zero]; norm_num

/-- In the Gaussian example, `0 < klDiv P₀ P₁ < ∞`. -/
theorem klDiv_stdGaussian_pos_and_ne_top :
    0 < klDiv stdGaussianMeasure unitMeanGaussianMeasure ∧
      klDiv stdGaussianMeasure unitMeanGaussianMeasure ≠ ⊤ := by
  rw [klDiv_stdGaussian_unitMeanGaussian]
  exact ⟨ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_ne_top⟩

/-- The Gaussian `N(0, 1)` vs `N(1, 1)` model satisfies all standing assumptions of Section 2. -/
theorem standingAssumptions_gaussian :
    IsProbabilityMeasure stdGaussianMeasure ∧
      IsProbabilityMeasure unitMeanGaussianMeasure ∧
      unitMeanGaussianMeasure ≪ stdGaussianMeasure ∧
      0 < klDiv stdGaussianMeasure unitMeanGaussianMeasure ∧
      klDiv stdGaussianMeasure unitMeanGaussianMeasure ≠ ⊤ :=
  ⟨inferInstance, inferInstance, unitMeanGaussianMeasure_ac_stdGaussianMeasure,
    klDiv_stdGaussian_pos_and_ne_top.1, klDiv_stdGaussian_pos_and_ne_top.2⟩

/-- Existence witness inhabiting all standing Section 2 assumptions on `ℝ`. -/
theorem exists_standingAssumptions_gaussian :
    ∃ (P₀ P₁ : Measure ℝ), IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      P₁ ≪ P₀ ∧ 0 < klDiv P₀ P₁ ∧ klDiv P₀ P₁ ≠ ⊤ :=
  ⟨stdGaussianMeasure, unitMeanGaussianMeasure, standingAssumptions_gaussian⟩

/-- Lebesgue almost-everywhere likelihood ratio `dN(1, 1)/dN(0, 1)(x) = exp(x - 1/2)`. -/
theorem stepLR_stdGaussian_ae_volume :
    stepLR stdGaussianMeasure unitMeanGaussianMeasure =ᵐ[volume]
      fun x ↦ Real.exp (x - 1 / 2) := by
  rw [stdGaussianMeasure_def, unitMeanGaussianMeasure_def]
  have hdiv : (gaussianReal 1 1).rnDeriv (gaussianReal 0 1) =ᵐ[volume]
      fun x ↦ (gaussianReal 1 1).rnDeriv volume x / (gaussianReal 0 1).rnDeriv volume x :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
      (Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous 1 one_ne_zero)
        (gaussianReal_absolutelyContinuous 0 one_ne_zero))
  filter_upwards [hdiv, rnDeriv_gaussianReal 1 1, rnDeriv_gaussianReal 0 1] with x hx h1 h0
  rw [stepLR_apply, hx, h1, h0, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : (√(2 * Real.pi))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_div_mul_left _ _ hsqrt, ← Real.exp_sub]; congr 1; ring

/-- `N(0, 1)` almost-everywhere likelihood ratio formula `exp(x - 1/2)`. -/
theorem stepLR_stdGaussian_ae :
    stepLR stdGaussianMeasure unitMeanGaussianMeasure =ᵐ[stdGaussianMeasure]
      fun x ↦ Real.exp (x - 1 / 2) := by
  rw [stdGaussianMeasure_def]
  exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le stepLR_stdGaussian_ae_volume

/-- `N(1, 1)` almost-everywhere likelihood ratio formula `exp(x - 1/2)`. -/
theorem stepLR_unitMeanGaussian_ae :
    stepLR stdGaussianMeasure unitMeanGaussianMeasure =ᵐ[unitMeanGaussianMeasure]
      fun x ↦ Real.exp (x - 1 / 2) := by
  rw [unitMeanGaussianMeasure_def]
  exact (gaussianReal_absolutelyContinuous 1 one_ne_zero).ae_le stepLR_stdGaussian_ae_volume

/-- `N(0, 1)` almost-everywhere log-likelihood ratio `x - 1/2`. -/
theorem log_stepLR_stdGaussian_ae :
    (fun x ↦ Real.log (stepLR stdGaussianMeasure unitMeanGaussianMeasure x))
      =ᵐ[stdGaussianMeasure] fun x ↦ x - 1 / 2 := by
  filter_upwards [stepLR_stdGaussian_ae] with x hx; rw [hx, Real.log_exp]

/-- `N(1, 1)` almost-everywhere log-likelihood ratio `x - 1/2`. -/
theorem log_stepLR_unitMeanGaussian_ae :
    (fun x ↦ Real.log (stepLR stdGaussianMeasure unitMeanGaussianMeasure x))
      =ᵐ[unitMeanGaussianMeasure] fun x ↦ x - 1 / 2 := by
  filter_upwards [stepLR_unitMeanGaussian_ae] with x hx; rw [hx, Real.log_exp]

/-- Mean of the log-likelihood ratio under `N(0, 1)` equals `-1 / 2`. -/
theorem integral_log_stepLR_stdGaussian :
    ∫ x, Real.log (stepLR stdGaussianMeasure unitMeanGaussianMeasure x) ∂stdGaussianMeasure =
      -1 / 2 := by
  rw [integral_congr_ae log_stepLR_stdGaussian_ae, stdGaussianMeasure_def,
    integral_sub (f := fun x : ℝ ↦ x) ((memLp_id_gaussianReal 2).integrable one_le_two)
      (integrable_const (1 / 2 : ℝ)), integral_id_gaussianReal, integral_const, probReal_univ,
    smul_eq_mul, one_mul]; norm_num

/-- Variance of the log-likelihood ratio under `N(0, 1)` equals `1`. -/
theorem variance_log_stepLR_stdGaussian :
    Var[fun x ↦ Real.log (stepLR stdGaussianMeasure unitMeanGaussianMeasure x);
      stdGaussianMeasure] = 1 := by
  rw [variance_congr log_stepLR_stdGaussian_ae, stdGaussianMeasure_def,
    variance_sub_const (X := fun x : ℝ ↦ x) aestronglyMeasurable_id (1 / 2 : ℝ),
    variance_fun_id_gaussianReal]; norm_num

/-- Mean of the log-likelihood ratio under `N(1, 1)` equals `1 / 2`. -/
theorem integral_log_stepLR_unitMeanGaussian :
    ∫ x, Real.log (stepLR stdGaussianMeasure unitMeanGaussianMeasure x) ∂unitMeanGaussianMeasure =
      1 / 2 := by
  rw [integral_congr_ae log_stepLR_unitMeanGaussian_ae, unitMeanGaussianMeasure_def,
    integral_sub (f := fun x : ℝ ↦ x) ((memLp_id_gaussianReal 2).integrable one_le_two)
      (integrable_const (1 / 2 : ℝ)), integral_id_gaussianReal, integral_const, probReal_univ,
    smul_eq_mul, one_mul]; norm_num

/-- Variance of the log-likelihood ratio under `N(1, 1)` equals `1`. -/
theorem variance_log_stepLR_unitMeanGaussian :
    Var[fun x ↦ Real.log (stepLR stdGaussianMeasure unitMeanGaussianMeasure x);
      unitMeanGaussianMeasure] = 1 := by
  rw [variance_congr log_stepLR_unitMeanGaussian_ae, unitMeanGaussianMeasure_def,
    variance_sub_const (X := fun x : ℝ ↦ x) aestronglyMeasurable_id (1 / 2 : ℝ),
    variance_fun_id_gaussianReal]; norm_num

/-! ### 3. Gaussian Sum Law and Exactness of `\eqref{eq:rho0_approx}` -/

/-- Under the i.i.d. product measure `Measure.pi (fun _ : Fin n ↦ gaussianReal m v)`, the sum
`∑ i, u i` has distribution `gaussianReal (n * m) (n * v)`. -/
theorem map_sum_pi_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal m v).map (fun u : Fin n → ℝ ↦ ∑ i : Fin n, u i) =
      gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) := by
  induction n with
  | zero =>
    have hc : (fun u : Fin 0 → ℝ ↦ ∑ i : Fin 0, u i) = fun _ ↦ (0 : ℝ) := by ext; simp
    rw [hc]; simp [Measure.map_const, gaussianReal_zero_var]
  | succ n ih =>
    let μ₀ := gaussianReal m v
    let μn := Measure.pi fun _ : Fin n ↦ μ₀
    let S : (Fin n → ℝ) → ℝ := fun u ↦ ∑ i : Fin n, u i
    let S₁ : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ ∑ i : Fin (n + 1), w i
    have hS : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hS1 : Measurable S₁ := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have he : S₁ ∘ e = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map id S := by
      ext ⟨x₀, u⟩
      simp [Function.comp_apply, Prod.map_apply, S₁, S, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.sum_univ_succ]
    calc
      (Measure.pi fun _ : Fin (n + 1) ↦ μ₀).map S₁
        = ((μ₀.prod μn).map e).map S₁ := by
            rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) 0).symm.map_eq]
      _ = (μ₀.prod μn).map ((fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map id S) := by
            rw [Measure.map_map hS1 e.measurable, he]
      _ = μ₀ ∗ gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) := by
            rw [← Measure.map_map measurable_add (measurable_id.prodMap hS),
              ← Measure.map_prod_map μ₀ μn measurable_id hS, Measure.map_id, ih]; rfl
      _ = gaussianReal (((n + 1 : ℕ) : ℝ) * m) (((n + 1 : ℕ) : ℝ≥0) * v) := by
            rw [gaussianReal_conv_gaussianReal]; congr 1 <;> push_cast <;> ring

/-- `HasLaw` formulation for the sum of `n` i.i.d. `gaussianReal m 1` coordinates. -/
theorem hasLaw_sum_pi_gaussianReal (m : ℝ) (n : ℕ) :
    HasLaw (fun u : Fin n → ℝ ↦ ∑ i : Fin n, u i)
      (gaussianReal ((n : ℝ) * m) n) (Measure.pi fun _ : Fin n ↦ gaussianReal m 1) := by
  refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).aemeasurable, ?_⟩
  simpa using map_sum_pi_gaussianReal m 1 n

/-- `HasLaw` for the `n`-step Gaussian log-likelihood ratio sum `(∑ i, u i) - n / 2` under
`Measure.pi (fun _ : Fin n ↦ gaussianReal m 1)`. -/
theorem hasLaw_sum_llr_pi_gaussianReal (m : ℝ) (n : ℕ) :
    HasLaw (fun u : Fin n → ℝ ↦ (∑ i : Fin n, u i) - (n : ℝ) / 2)
      (gaussianReal ((n : ℝ) * (m - 1 / 2)) n)
      (Measure.pi fun _ : Fin n ↦ gaussianReal m 1) := by
  rw [show (n : ℝ) * (m - 1 / 2) = (n : ℝ) * m - (n : ℝ) / 2 by ring]
  exact gaussianReal_sub_const (hasLaw_sum_pi_gaussianReal m n) ((n : ℝ) / 2)

private lemma prefixLR_gaussian_ae (P : Measure ℝ) [IsProbabilityMeasure P]
    (hstep : stepLR stdGaussianMeasure unitMeanGaussianMeasure =ᵐ[P]
      fun x ↦ Real.exp (x - 1 / 2)) (n : ℕ) :
    prefixLR stdGaussianMeasure unitMeanGaussianMeasure n =ᵐ[Measure.pi fun _ : Fin n ↦ P]
      fun u ↦ Real.exp ((∑ i : Fin n, u i) - (n : ℝ) / 2) := by
  have hall : ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n,
      stepLR stdGaussianMeasure unitMeanGaussianMeasure (u i) = Real.exp (u i - 1 / 2) := by
    rw [eventually_all]
    exact fun i ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ P) (i := i)).eventually hstep
  filter_upwards [hall] with u hu
  rw [prefixLR_apply, Finset.prod_congr rfl fun i _ ↦ hu i, ← Real.exp_sum]
  congr 1; simp [Finset.sum_sub_distrib]; ring

/-- Product-prefix likelihood ratio almost everywhere under `N(0, 1)^n`. -/
theorem prefixLR_stdGaussian_ae (n : ℕ) :
    prefixLR stdGaussianMeasure unitMeanGaussianMeasure n =ᵐ[
        Measure.pi fun _ : Fin n ↦ stdGaussianMeasure]
      fun u ↦ Real.exp ((∑ i : Fin n, u i) - (n : ℝ) / 2) :=
  prefixLR_gaussian_ae stdGaussianMeasure stepLR_stdGaussian_ae n

/-- Product-prefix likelihood ratio almost everywhere under `N(1, 1)^n`. -/
theorem prefixLR_unitMeanGaussian_ae (n : ℕ) :
    prefixLR stdGaussianMeasure unitMeanGaussianMeasure n =ᵐ[
        Measure.pi fun _ : Fin n ↦ unitMeanGaussianMeasure]
      fun u ↦ Real.exp ((∑ i : Fin n, u i) - (n : ℝ) / 2) :=
  prefixLR_gaussian_ae unitMeanGaussianMeasure stepLR_unitMeanGaussian_ae n

private lemma stoppingCost_fixedSampleStoppingPolicy_eq_prob_add_local
    {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP : P₁ ≪ P₀) (z : ℝ) (n : ℕ) :
    stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy ℝ n) =
      (iidSeqMeasure P₀).real {x | 1 < z * seqLR P₀ P₁ n x} +
        z * (iidSeqMeasure P₁).real {x | z * seqLR P₀ P₁ n x ≤ 1} := by
  have hcost : stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy ℝ n) =
      ∫ x, kwCap (z * seqLR P₀ P₁ n x) ∂(iidSeqMeasure P₀) := by
    rw [stoppingCost_def]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [tsum_eq_single n (fun t ht ↦ by simp [stopMass_fixedSampleStoppingPolicy, ht])]
    simp [stopMass_fixedSampleStoppingPolicy]
  rw [hcost]
  let A : Set (ℕ → ℝ) := {x | 1 < z * seqLR P₀ P₁ n x}
  let B : Set (ℕ → ℝ) := {x | z * seqLR P₀ P₁ n x ≤ 1}
  let gB : (Fin n → ℝ) → ℝ :=
    ({u : Fin n → ℝ | z * prefixLR P₀ P₁ n u ≤ 1}).indicator (fun _ ↦ (1 : ℝ))
  have hmA : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_const.mul (measurable_seqLR P₀ P₁ n))
  have hmB : MeasurableSet B :=
    measurableSet_le (measurable_const.mul (measurable_seqLR P₀ P₁ n)) measurable_const
  have hgB : Measurable gB := measurable_const.indicator
    (measurableSet_le (measurable_const.mul (measurable_prefixLR P₀ P₁ n)) measurable_const)
  have hgB_fun : (fun x ↦ gB (seqPrefix n x)) = B.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp only [gB, B, Set.indicator_apply, Set.mem_ofPred_eq, seqLR_apply]
  have hsplit : (fun x ↦ kwCap (z * seqLR P₀ P₁ n x)) =
      fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x + z * (gB (seqPrefix n x) * seqLR P₀ P₁ n x) := by
    ext x; rw [congrFun hgB_fun x]; dsimp only [A, B]
    by_cases hx : 1 < z * seqLR P₀ P₁ n x
    · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_le.mpr hx), kwCap_of_one_le hx.le]
      ring
    · have hle := le_of_not_gt hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hle, kwCap_of_le_one hle]; ring
  have hintB : Integrable (fun x ↦ z * (gB (seqPrefix n x) * seqLR P₀ P₁ n x))
      (iidSeqMeasure P₀) := by
    refine ((integrable_seqLR P₀ P₁ n).bdd_mul (c := 1)
      (hgB.comp (measurable_seqPrefix n)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)).const_mul z
    dsimp only [Function.comp_apply]; rw [congrFun hgB_fun x]; by_cases hx : x ∈ B <;> simp [hx]
  rw [hsplit, integral_add ((integrable_const (1 : ℝ)).indicator hmA) hintB,
    integral_indicator hmA, setIntegral_const, smul_eq_mul, mul_one, integral_const_mul,
    ← integral_seqPrefix_eq_integral_mul_seqLR hP n hgB, hgB_fun, integral_indicator hmB,
    setIntegral_const, smul_eq_mul, mul_one]

private lemma iidSeqMeasure_real_llr_mem (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ)
    (m : ℝ) (hP : P = gaussianReal m 1) {S : Set (Fin n → ℝ)} {U : Set ℝ}
    (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hST : S =ᵐ[Measure.pi fun _ : Fin n ↦ P]
      (fun u : Fin n → ℝ ↦ (∑ i : Fin n, u i) - (n : ℝ) / 2) ⁻¹' U) :
    (iidSeqMeasure P).real {x | seqPrefix n x ∈ S} =
      (gaussianReal ((n : ℝ) * (m - 1 / 2)) n).real U := by
  have h1 : (iidSeqMeasure P).real {x | seqPrefix n x ∈ S} =
      (Measure.pi fun _ : Fin n ↦ P).real S := by
    simp only [measureReal_def]
    rw [show {x : ℕ → ℝ | seqPrefix n x ∈ S} = (seqPrefix n) ⁻¹' S from rfl,
      ← Measure.map_apply (measurable_seqPrefix n) hS, iidSeqMeasure_map_seqPrefix]
  have hsum : Measurable (fun u : Fin n → ℝ ↦ (∑ i : Fin n, u i) - (n : ℝ) / 2) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).sub measurable_const
  have hlaw := hP ▸ hasLaw_sum_llr_pi_gaussianReal m n
  rw [h1, measureReal_congr hST]; simp only [measureReal_def]
  rw [← Measure.map_apply hsum hU, hlaw.map_eq]

/-- Exact Type I error probability for the Gaussian FSST (`n ≥ 1`, `0 < z`). -/
theorem stdGaussian_measureReal_prefixLR_gt {z : ℝ} (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) :
    (iidSeqMeasure stdGaussianMeasure).real
        {x | 1 < z * seqLR stdGaussianMeasure unitMeanGaussianMeasure n x} =
      cdf (gaussianReal 0 1) ((Real.log z + (-1 / 2 : ℝ) * n) / (1 * Real.sqrt n)) := by
  let S : Set (Fin n → ℝ) :=
    {u | 1 < z * prefixLR stdGaussianMeasure unitMeanGaussianMeasure n u}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_const.mul (measurable_prefixLR stdGaussianMeasure unitMeanGaussianMeasure n))
  have hST : S =ᵐ[Measure.pi fun _ : Fin n ↦ stdGaussianMeasure]
      (fun u : Fin n → ℝ ↦ (∑ i : Fin n, u i) - (n : ℝ) / 2) ⁻¹' Ioi (-Real.log z) := by
    filter_upwards [prefixLR_stdGaussian_ae n] with u hu
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    rw [hu]; nth_rw 1 [← Real.exp_log hz]; rw [← Real.exp_add, Real.one_lt_exp_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hpre : {x | 1 < z * seqLR stdGaussianMeasure unitMeanGaussianMeasure n x} =
      {x | seqPrefix n x ∈ S} := by ext x; simp [S, seqLR_apply]
  rw [hpre, iidSeqMeasure_real_llr_mem stdGaussianMeasure n 0 stdGaussianMeasure_def hS
      measurableSet_Ioi hST, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _
      (Nat.cast_ne_zero.mpr (by omega))]
  simp only [NNReal.coe_natCast, one_mul]; congr 2; ring

/-- Exact Type II error probability for the Gaussian FSST (`n ≥ 1`, `0 < z`). -/
theorem unitMeanGaussian_measureReal_prefixLR_le {z : ℝ} (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) :
    (iidSeqMeasure unitMeanGaussianMeasure).real
        {x | z * seqLR stdGaussianMeasure unitMeanGaussianMeasure n x ≤ 1} =
      cdf (gaussianReal 0 1) (-(Real.log z + (1 / 2 : ℝ) * n) / (1 * Real.sqrt n)) := by
  let S : Set (Fin n → ℝ) :=
    {u | z * prefixLR stdGaussianMeasure unitMeanGaussianMeasure n u ≤ 1}
  have hS : MeasurableSet S := measurableSet_le
    (measurable_const.mul (measurable_prefixLR stdGaussianMeasure unitMeanGaussianMeasure n))
    measurable_const
  have hST : S =ᵐ[Measure.pi fun _ : Fin n ↦ unitMeanGaussianMeasure]
      (fun u : Fin n → ℝ ↦ (∑ i : Fin n, u i) - (n : ℝ) / 2) ⁻¹' Iic (-Real.log z) := by
    filter_upwards [prefixLR_unitMeanGaussian_ae n] with u hu
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    rw [hu]; nth_rw 1 [← Real.exp_log hz]; rw [← Real.exp_add, Real.exp_le_one_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hpre : {x | z * seqLR stdGaussianMeasure unitMeanGaussianMeasure n x ≤ 1} =
      {x | seqPrefix n x ∈ S} := by ext x; simp [S, seqLR_apply]
  rw [hpre, iidSeqMeasure_real_llr_mem unitMeanGaussianMeasure n 1 unitMeanGaussianMeasure_def hS
      measurableSet_Iic hST, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ (Nat.cast_ne_zero.mpr (by omega))]
  simp only [NNReal.coe_natCast, one_mul]; congr 2; ring

/-- **Exactness of `\eqref{eq:rho0_approx}` for the Gaussian FSST**: for `n ≥ 1` and `0 < z`,
the fixed-sample-size stopping cost in the `N(0, 1)` vs `N(1, 1)` model equals
`normalFSSTCostApprox (-1 / 2) 1 (1 / 2) 1 z n`. -/
theorem stoppingCost_stdGaussian_fixedSampleStoppingPolicy {z : ℝ} (hz : 0 < z)
    {n : ℕ} (hn : 1 ≤ n) :
    stoppingCost stdGaussianMeasure unitMeanGaussianMeasure z (fixedSampleStoppingPolicy ℝ n) =
      normalFSSTCostApprox (-1 / 2) 1 (1 / 2) 1 z n := by
  rw [stoppingCost_fixedSampleStoppingPolicy_eq_prob_add_local
      unitMeanGaussianMeasure_ac_stdGaussianMeasure z n,
    stdGaussian_measureReal_prefixLR_gt hz hn,
    unitMeanGaussian_measureReal_prefixLR_le hz hn,
    normalFSSTCostApprox_apply]

/-- At integer sample budgets `n ≥ 1`, `approxUpperBoundObjective (-1 / 2) 1 (1 / 2) 1 z n`
agrees with `(kwCap z - stoppingCost stdGaussianMeasure unitMeanGaussianMeasure z
(fixedSampleStoppingPolicy ℝ n)) / n` for all `0 < z`. -/
theorem approxUpperBoundObjective_stdGaussian_eq {z : ℝ} (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) :
    approxUpperBoundObjective (-1 / 2) 1 (1 / 2) 1 z n =
      (kwCap z - stoppingCost stdGaussianMeasure unitMeanGaussianMeasure z
        (fixedSampleStoppingPolicy ℝ n)) / n := by
  rw [approxUpperBoundObjective_apply, kwCap_def,
    stoppingCost_stdGaussian_fixedSampleStoppingPolicy hz hn]

end GaussianExample

end Papers.arxiv_2605_31465
