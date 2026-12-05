module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raktim Bhattacharya, "Sensor Design for
   Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis", arXiv:2605.11120 (v1),
   https://arxiv.org/abs/2605.11120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2605_11120.Framework
public import Papers.arxiv_2605_11120.Metrics
public import Papers.arxiv_2605_11120.SensorDesign
public import Papers.arxiv_2605_11120.SymmetricTilt

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Numerical Experiments, Multimodal Benchmarks, and Scenario Verification

This module formalizes Section 6 (`\label{sec:experiments}`) of Bhattacharya (2026), instantiating
finite real Gaussian mixtures, Scenario A (unimodal Gaussian prior to Gaussian target), Scenario B
(three-mode IMM Gaussian-mixture prior to two-mode JPDA Gaussian-mixture target), discrete
particle synthesis benchmarks across Wasserstein, MMD, moment, and $\chi^2$-divergence metrics,
and the two-layer sensor realizability step under standard Lean axioms.

## Main declarations

- **Finite Gaussian mixtures on `ℝ`**: `gaussianMixtureMeasure`, `gaussianMixtureMeasure_def`,
  `gaussianMixtureMeasure_apply`, `isProbabilityMeasure_gaussianMixtureMeasure`,
  `memLp_id_gaussianMixtureMeasure`, `integrable_id_gaussianMixtureMeasure`,
  `integrable_sq_gaussianMixtureMeasure`, `integral_id_gaussianMixtureMeasure`,
  `integral_sq_gaussianMixtureMeasure`, `variance_id_gaussianMixtureMeasure`.
- **Scenario A (Gaussian to Gaussian)**: `scenarioAPrior`, `scenarioATarget`,
  `isProbabilityMeasure_scenarioAPrior`, `isProbabilityMeasure_scenarioATarget`,
  `integral_id_scenarioAPrior`, `integral_id_scenarioATarget`, `variance_id_scenarioAPrior`,
  `variance_id_scenarioATarget`, `klDiv_scenarioATarget_scenarioAPrior`,
  `scenarioAPrior_ne_scenarioATarget`, `quadTiltPosterior_centered_scenarioA`,
  `scenarioATarget_mem_wasserstein_constraint`, `scenarioATarget_mem_mmd_constraint`,
  `scenarioATarget_mem_chiSq_constraint`, `scenarioATarget_mem_moment_constraint`,
  `scenarioA_synthesisConstraintSets_nonempty_and_kl_finite`,
  `unique_scenarioA_wasserstein_isMaxEntPosterior`,
  `unique_scenarioA_mmd_isMaxEntPosterior`, `unique_scenarioA_chiSq_isMaxEntPosterior`.
- **Scenario B (Multimodal IMM prior to JPDA target)**: `scenarioBPriorWeights`,
  `scenarioBPriorMeans`, `scenarioBPriorVars`, `scenarioBPrior`, `scenarioBTargetWeights`,
  `scenarioBTargetMeans`, `scenarioBTargetVars`, `scenarioBTarget`,
  `isWeightVec_scenarioBPriorWeights`, `isWeightVec_scenarioBTargetWeights`,
  `isProbabilityMeasure_scenarioBPrior`, `isProbabilityMeasure_scenarioBTarget`,
  `integral_id_scenarioBPrior`, `integral_id_scenarioBTarget`, `integral_sq_scenarioBPrior`,
  `integral_sq_scenarioBTarget`, `variance_id_scenarioBPrior`, `variance_id_scenarioBTarget`,
  `scenarioBPrior_ne_scenarioBTarget`.
- **Particle benchmarks and two-layer sensor realizability**: `scenarioBParticleX`,
  `scenarioBParticleZ`, `scenarioBCoupling`, `isDiscreteCoupling_scenarioBCoupling`,
  `scenarioBCoupling_transport_cost`, `isWassersteinProgramFeasible_scenarioBCoupling`,
  `existsUnique_scenarioB_discreteWasserstein_maxEnt`, `existsUnique_scenarioB_discreteMMD_maxEnt`,
  `existsUnique_scenarioB_discreteMoment_maxEnt`, `scenarioBSharedTargetWeights`,
  `existsUnique_scenarioB_discreteFDiv_maxEnt`, `scenarioBSensorSuite`,
  `isValidSensorParams_scenarioBSensorSuite`, `scenarioBTwoLayerStep`,
  `isWeightVec_w_plus_scenarioB_twoLayer`, `one_lt_effectiveSampleSize_w_plus_scenarioB_twoLayer`.
- **Section 2.1 $f$-divergence convexity verification**:
  `convex_fDiv_constraint_scenarioBTarget`, `convex_chiSqDiv_constraint_scenarioBTarget`,
  `convex_jensenShannonDiv_constraint_scenarioBTarget`,
  `unique_fDiv_isMaxEntPosterior_scenarioB`, `convexOn_discreteFDiv_scenarioB`.

## Source correspondence

- `main_v2.tex` (`arXiv:2605.11120v1`, Section 6
  `\label{sec:experiments}`, lines 455–518, Figs. 1–3, and Section 2.1 line 110):
  - Scenario A (lines 461–472, Fig. 1 & Fig. 3a,c): `scenarioAPrior`, `scenarioATarget`,
    `klDiv_scenarioATarget_scenarioAPrior`,
    `scenarioA_synthesisConstraintSets_nonempty_and_kl_finite`.
  - Scenario B (lines 474–495, Fig. 2 & Fig. 3b,d): `scenarioBPrior`, `scenarioBTarget`,
    `integral_id_scenarioBPrior`, `integral_id_scenarioBTarget`, `variance_id_scenarioBPrior`,
    `variance_id_scenarioBTarget`.
  - Particle synthesis and sensor realizability (Section 5 & lines 497–518, Fig. 3b,d):
    `scenarioBParticleX`, `scenarioBParticleZ`, `scenarioBCoupling`,
    `existsUnique_scenarioB_discreteWasserstein_maxEnt`,
    `existsUnique_scenarioB_discreteMMD_maxEnt`, `existsUnique_scenarioB_discreteMoment_maxEnt`,
    `existsUnique_scenarioB_discreteFDiv_maxEnt`, `scenarioBSensorSuite`,
    `isValidSensorParams_scenarioBSensorSuite`, `scenarioBTwoLayerStep`,
    `isWeightVec_w_plus_scenarioB_twoLayer`, `one_lt_effectiveSampleSize_w_plus_scenarioB_twoLayer`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2605_11120

/-! ### 1. Finite Gaussian Mixture Measures on `ℝ` -/

section GaussianMixture

/-- Finite univariate Gaussian mixture measure
`∑ k, ENNReal.ofReal (w k) • gaussianReal (m k) (v k)` on `ℝ`. -/
def gaussianMixtureMeasure {K : ℕ} (w : Fin K → ℝ) (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    Measure ℝ :=
  ∑ k, ENNReal.ofReal (w k) • ProbabilityTheory.gaussianReal (m k) (v k)

/-- Definitional equation for `gaussianMixtureMeasure`. -/
theorem gaussianMixtureMeasure_def {K : ℕ} (w : Fin K → ℝ) (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    gaussianMixtureMeasure w m v =
      ∑ k, ENNReal.ofReal (w k) • ProbabilityTheory.gaussianReal (m k) (v k) :=
  rfl

/-- Evaluation of `gaussianMixtureMeasure` on a set `s : Set ℝ`. -/
@[simp, grind =]
theorem gaussianMixtureMeasure_apply {K : ℕ} (w : Fin K → ℝ) (m : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (s : Set ℝ) :
    gaussianMixtureMeasure w m v s =
      ∑ k, ENNReal.ofReal (w k) * ProbabilityTheory.gaussianReal (m k) (v k) s := by
  rw [gaussianMixtureMeasure_def]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]

/-- Every `gaussianMixtureMeasure` is a finite measure. -/
instance instIsFiniteMeasureGaussianMixtureMeasure {K : ℕ} (w : Fin K → ℝ) (m : Fin K → ℝ)
    (v : Fin K → ℝ≥0) :
    IsFiniteMeasure (gaussianMixtureMeasure w m v) := by
  refine ⟨?_⟩
  rw [gaussianMixtureMeasure_apply]
  simp [ENNReal.sum_lt_top]

/-- A finite Gaussian mixture with probability weight vector `w` is a probability measure. -/
theorem isProbabilityMeasure_gaussianMixtureMeasure {K : ℕ} {w : Fin K → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    IsProbabilityMeasure (gaussianMixtureMeasure w m v) := by
  refine ⟨?_⟩
  rw [gaussianMixtureMeasure_apply]
  simp only [measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw.nonneg k), hw.sum_eq_one, ENNReal.ofReal_one]

/-- The identity function belongs to `L^p` for every finite `p : ℝ≥0` under any finite Gaussian
mixture measure. -/
theorem memLp_id_gaussianMixtureMeasure {K : ℕ} (w : Fin K → ℝ) (m : Fin K → ℝ)
    (v : Fin K → ℝ≥0) (p : ℝ≥0) :
    MemLp id p (gaussianMixtureMeasure w m v) := by
  rw [gaussianMixtureMeasure_def]
  exact Finset.sum_induction _ (fun μ : Measure ℝ ↦ MemLp id p μ)
    (fun _ _ ↦ MemLp.add_measure) memLp_measure_zero fun k _ ↦
      (ProbabilityTheory.memLp_id_gaussianReal p).smul_measure ENNReal.ofReal_ne_top

/-- The identity function is integrable under any finite Gaussian mixture measure. -/
theorem integrable_id_gaussianMixtureMeasure {K : ℕ} (w : Fin K → ℝ) (m : Fin K → ℝ)
    (v : Fin K → ℝ≥0) :
    Integrable id (gaussianMixtureMeasure w m v) :=
  (memLp_id_gaussianMixtureMeasure w m v 1).integrable le_rfl

/-- The square function `x ↦ x ^ 2` is integrable under any finite Gaussian mixture measure. -/
theorem integrable_sq_gaussianMixtureMeasure {K : ℕ} (w : Fin K → ℝ) (m : Fin K → ℝ)
    (v : Fin K → ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianMixtureMeasure w m v) :=
  (memLp_id_gaussianMixtureMeasure w m v 2).integrable_sq

/-- First moment (mean) of a finite Gaussian mixture with nonnegative weights. -/
theorem integral_id_gaussianMixtureMeasure {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    ∫ x, x ∂gaussianMixtureMeasure w m v = ∑ k, w k * m k := by
  rw [gaussianMixtureMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw k), smul_eq_mul,
      ProbabilityTheory.integral_id_gaussianReal]
  · intro k _
    exact ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).smul_measure
      ENNReal.ofReal_ne_top

/-- Second raw moment of a finite Gaussian mixture with nonnegative weights. -/
theorem integral_sq_gaussianMixtureMeasure {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianMixtureMeasure w m v = ∑ k, w k * ((v k : ℝ) + m k ^ 2) := by
  rw [gaussianMixtureMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw k), smul_eq_mul,
      TauCeti.Probability.integral_sq_gaussianReal]
  · intro k _
    exact (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq.smul_measure
      ENNReal.ofReal_ne_top

/-- Variance of a finite Gaussian mixture with probability weight vector `w`. -/
theorem variance_id_gaussianMixtureMeasure {K : ℕ} {w : Fin K → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    ProbabilityTheory.variance id (gaussianMixtureMeasure w m v) =
      (∑ k, w k * ((v k : ℝ) + m k ^ 2)) - (∑ k, w k * m k) ^ 2 := by
  have : IsProbabilityMeasure (gaussianMixtureMeasure w m v) :=
    isProbabilityMeasure_gaussianMixtureMeasure hw m v
  rw [ProbabilityTheory.variance_eq_sub (memLp_id_gaussianMixtureMeasure w m v 2)]
  change (∫ x, x ^ 2 ∂gaussianMixtureMeasure w m v) -
    (∫ x, x ∂gaussianMixtureMeasure w m v) ^ 2 = _
  rw [integral_sq_gaussianMixtureMeasure hw.nonneg m v,
    integral_id_gaussianMixtureMeasure hw.nonneg m v]

end GaussianMixture

/-! ### 2. Scenario A: Unimodal Gaussian Prior to Gaussian Target -/

section ScenarioA

/-- Scenario A prior distribution `𝒩(-5, 9)` on `ℝ`. -/
def scenarioAPrior : Measure ℝ :=
  ProbabilityTheory.gaussianReal (-5) 9

/-- Definitional equation for `scenarioAPrior`. -/
theorem scenarioAPrior_def :
    scenarioAPrior = ProbabilityTheory.gaussianReal (-5) 9 :=
  rfl

/-- Evaluation of `scenarioAPrior` on a set `s : Set ℝ`. -/
theorem scenarioAPrior_apply (s : Set ℝ) :
    scenarioAPrior s = ProbabilityTheory.gaussianReal (-5) 9 s :=
  rfl

/-- Scenario A target distribution `𝒩(0, 1 / 4)` on `ℝ`. -/
def scenarioATarget : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (1 / 4)

/-- Definitional equation for `scenarioATarget`. -/
theorem scenarioATarget_def :
    scenarioATarget = ProbabilityTheory.gaussianReal 0 (1 / 4) :=
  rfl

/-- Evaluation of `scenarioATarget` on a set `s : Set ℝ`. -/
theorem scenarioATarget_apply (s : Set ℝ) :
    scenarioATarget s = ProbabilityTheory.gaussianReal 0 (1 / 4) s :=
  rfl

/-- `scenarioAPrior` is a probability measure. -/
theorem isProbabilityMeasure_scenarioAPrior : IsProbabilityMeasure scenarioAPrior := by
  rw [scenarioAPrior_def]
  infer_instance

instance instIsProbabilityMeasureScenarioAPrior : IsProbabilityMeasure scenarioAPrior :=
  isProbabilityMeasure_scenarioAPrior

/-- `scenarioATarget` is a probability measure. -/
theorem isProbabilityMeasure_scenarioATarget : IsProbabilityMeasure scenarioATarget := by
  rw [scenarioATarget_def]
  infer_instance

instance instIsProbabilityMeasureScenarioATarget : IsProbabilityMeasure scenarioATarget :=
  isProbabilityMeasure_scenarioATarget

/-- Mean of `scenarioAPrior` equals `-5`. -/
theorem integral_id_scenarioAPrior : ∫ x, x ∂scenarioAPrior = -5 := by
  rw [scenarioAPrior_def, ProbabilityTheory.integral_id_gaussianReal]

/-- Mean of `scenarioATarget` equals `0`. -/
theorem integral_id_scenarioATarget : ∫ x, x ∂scenarioATarget = 0 := by
  rw [scenarioATarget_def, ProbabilityTheory.integral_id_gaussianReal]

/-- Variance of `scenarioAPrior` equals `9`. -/
theorem variance_id_scenarioAPrior : ProbabilityTheory.variance id scenarioAPrior = 9 := by
  rw [scenarioAPrior_def, ProbabilityTheory.variance_id_gaussianReal]
  norm_num

/-- Variance of `scenarioATarget` equals `1 / 4`. -/
theorem variance_id_scenarioATarget : ProbabilityTheory.variance id scenarioATarget = 1 / 4 := by
  rw [scenarioATarget_def, ProbabilityTheory.variance_id_gaussianReal]
  norm_num

/-- `scenarioATarget` is absolutely continuous with respect to `scenarioAPrior`. -/
theorem scenarioATarget_absolutelyContinuous_scenarioAPrior :
    scenarioATarget ≪ scenarioAPrior := by
  rw [scenarioATarget_def, scenarioAPrior_def]
  exact InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal 0 (-5)
    (by norm_num) (by norm_num)

/-- Exact Kullback–Leibler divergence `D_KL(scenarioATarget ‖ scenarioAPrior)`:
`ENNReal.ofReal (2⁻¹ * (Real.log 36 + 65 / 36))`. -/
theorem klDiv_scenarioATarget_scenarioAPrior :
    InformationTheory.klDiv scenarioATarget scenarioAPrior =
      ENNReal.ofReal (2⁻¹ * (Real.log 36 + 65 / 36)) := by
  rw [scenarioATarget_def, scenarioAPrior_def,
    InformationTheory.klDiv_gaussianReal 0 (-5) (by norm_num) (by norm_num)]
  congr 2
  norm_num
  ring

/-- Relative entropy from `scenarioATarget` to `scenarioAPrior` is finite. -/
theorem klDiv_scenarioATarget_scenarioAPrior_ne_top :
    InformationTheory.klDiv scenarioATarget scenarioAPrior ≠ ⊤ := by
  rw [klDiv_scenarioATarget_scenarioAPrior]
  exact ENNReal.ofReal_ne_top

/-- `scenarioAPrior` and `scenarioATarget` are distinct probability measures. -/
theorem scenarioAPrior_ne_scenarioATarget : scenarioAPrior ≠ scenarioATarget := by
  intro h
  have hm := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) h
  rw [integral_id_scenarioAPrior, integral_id_scenarioATarget] at hm
  norm_num at hm

/-- Tilting the centered prior `gaussianReal 0 9` with multiplier `35 / 18` yields the Scenario A
target `scenarioATarget = gaussianReal 0 (1 / 4)`. -/
theorem quadTiltPosterior_centered_scenarioA :
    quadTiltPosterior (ProbabilityTheory.gaussianReal 0 9) (35 / 18) = scenarioATarget := by
  rw [quadTiltPosterior_gaussianReal 9 (by norm_num), scenarioATarget_def]
  congr 1
  ext
  change (9 : ℝ) / (1 + 2 * (35 / 18) * 9) = ((1 / 4 : ℝ≥0) : ℝ)
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  norm_num

/-- `scenarioATarget` belongs to the Scenario A `W_2` synthesis constraint set with budget `1 / 2`.
-/
theorem scenarioATarget_mem_wasserstein_constraint :
    scenarioATarget ∈
      synthesisConstraintSet (TauCeti.wassersteinEDist 2)
        scenarioATarget (ENNReal.ofReal (1 / 2)) := by
  rw [mem_synthesisConstraintSet_iff]
  exact ⟨isProbabilityMeasure_scenarioATarget, by simp [TauCeti.wassersteinEDist_self]⟩

/-- `scenarioATarget` belongs to the Scenario A Gaussian-RBF MMD (`σ = 3`) synthesis constraint
set with budget `142 / 1000`. -/
theorem scenarioATarget_mem_mmd_constraint :
    scenarioATarget ∈
      synthesisConstraintSet (mmdEDist (posSemidef_gaussianRBFKernel 3))
        scenarioATarget (ENNReal.ofReal (142 / 1000)) := by
  rw [mem_synthesisConstraintSet_iff]
  refine ⟨isProbabilityMeasure_scenarioATarget, ?_⟩
  rw [mmdEDist_def, mmdDist_def, sub_self, norm_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- `scenarioATarget` belongs to the Scenario A Pearson `χ^2`-divergence synthesis constraint set
with budget `1 / 2`. -/
theorem scenarioATarget_mem_chiSq_constraint :
    scenarioATarget ∈
      synthesisConstraintSet (InformationTheory.fDiv chiSqGenerator)
        scenarioATarget (ENNReal.ofReal (1 / 2)) := by
  rw [mem_synthesisConstraintSet_iff]
  refine ⟨isProbabilityMeasure_scenarioATarget, ?_⟩
  rw [InformationTheory.fDiv_self chiSqGenerator_one scenarioATarget]
  exact zero_le

/-- `scenarioATarget` belongs to the Scenario A first-moment synthesis constraint set with budget
`3 / 10`. -/
theorem scenarioATarget_mem_moment_constraint :
    scenarioATarget ∈
      synthesisConstraintSet (momentEDist (fun x : ℝ ↦ x))
        scenarioATarget (ENNReal.ofReal (3 / 10)) := by
  rw [mem_synthesisConstraintSet_iff]
  refine ⟨isProbabilityMeasure_scenarioATarget, ?_⟩
  rw [momentEDist_def, momentDiscrepancy_def, sub_self, norm_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- Joint non-vacuity and finite-KL feasibility of the Scenario A measure-level maximum-entropy
synthesis problem across Wasserstein, MMD, `χ^2`-divergence, and moment constraints. -/
theorem scenarioA_synthesisConstraintSets_nonempty_and_kl_finite :
    scenarioATarget ∈
        synthesisConstraintSet (TauCeti.wassersteinEDist 2)
          scenarioATarget (ENNReal.ofReal (1 / 2)) ∧
      scenarioATarget ∈
        synthesisConstraintSet (mmdEDist (posSemidef_gaussianRBFKernel 3))
          scenarioATarget (ENNReal.ofReal (142 / 1000)) ∧
      scenarioATarget ∈
        synthesisConstraintSet (InformationTheory.fDiv chiSqGenerator)
          scenarioATarget (ENNReal.ofReal (1 / 2)) ∧
      scenarioATarget ∈
        synthesisConstraintSet (momentEDist (fun x : ℝ ↦ x))
          scenarioATarget (ENNReal.ofReal (3 / 10)) ∧
      scenarioATarget ≪ scenarioAPrior ∧
      InformationTheory.klDiv scenarioATarget scenarioAPrior ≠ ⊤ :=
  ⟨scenarioATarget_mem_wasserstein_constraint,
    scenarioATarget_mem_mmd_constraint,
    scenarioATarget_mem_chiSq_constraint,
    scenarioATarget_mem_moment_constraint,
    scenarioATarget_absolutelyContinuous_scenarioAPrior,
    klDiv_scenarioATarget_scenarioAPrior_ne_top⟩

private lemma klDiv_le_scenarioATarget_of_isMaxEntPosterior
    {D : Measure ℝ → Measure ℝ → ℝ≥0∞} {ε : ℝ≥0∞} {π : Measure ℝ}
    (h_feas : scenarioATarget ∈ synthesisConstraintSet D scenarioATarget ε)
    (h_opt : IsMaxEntPosterior D scenarioAPrior scenarioATarget ε π) :
    InformationTheory.klDiv π scenarioAPrior ≠ ⊤ :=
  ne_top_of_le_ne_top klDiv_scenarioATarget_scenarioAPrior_ne_top
    (h_opt.2.2 scenarioATarget h_feas scenarioATarget_absolutelyContinuous_scenarioAPrior)

/-- Uniqueness of the Scenario A Wasserstein maximum-entropy posterior without external KL
finiteness assumptions. -/
theorem unique_scenarioA_wasserstein_isMaxEntPosterior {π₁ π₂ : Measure ℝ}
    (h₁ : IsMaxEntPosterior (TauCeti.wassersteinEDist 2) scenarioAPrior
      scenarioATarget (ENNReal.ofReal (1 / 2)) π₁)
    (h₂ : IsMaxEntPosterior (TauCeti.wassersteinEDist 2) scenarioAPrior
      scenarioATarget (ENNReal.ofReal (1 / 2)) π₂) :
    π₁ = π₂ :=
  unique_wasserstein_isMaxEntPosterior measurable_edist (by norm_num) h₁ h₂
    (klDiv_le_scenarioATarget_of_isMaxEntPosterior scenarioATarget_mem_wasserstein_constraint h₁)

/-- Uniqueness of the Scenario A Gaussian-RBF MMD maximum-entropy posterior without external KL
finiteness assumptions. -/
theorem unique_scenarioA_mmd_isMaxEntPosterior {π₁ π₂ : Measure ℝ}
    (h₁ : IsMaxEntPosterior (mmdEDist (posSemidef_gaussianRBFKernel 3)) scenarioAPrior
      scenarioATarget (ENNReal.ofReal (142 / 1000)) π₁)
    (h₂ : IsMaxEntPosterior (mmdEDist (posSemidef_gaussianRBFKernel 3)) scenarioAPrior
      scenarioATarget (ENNReal.ofReal (142 / 1000)) π₂) :
    π₁ = π₂ :=
  unique_isMaxEntPosterior
    (convex_mmd_synthesisConstraintSet_of_bounded (posSemidef_gaussianRBFKernel 3)
      (continuous_gaussianRBFKernel 3) (C := 1) (fun x ↦ by simp [gaussianRBFKernel_apply])
      scenarioATarget (ENNReal.ofReal (142 / 1000)))
    h₁ h₂
    (klDiv_le_scenarioATarget_of_isMaxEntPosterior scenarioATarget_mem_mmd_constraint h₁)

/-- Uniqueness of the Scenario A Pearson `χ^2`-divergence maximum-entropy posterior without
external KL finiteness assumptions. -/
theorem unique_scenarioA_chiSq_isMaxEntPosterior {π₁ π₂ : Measure ℝ}
    (h₁ : IsMaxEntPosterior (InformationTheory.fDiv chiSqGenerator) scenarioAPrior
      scenarioATarget (ENNReal.ofReal (1 / 2)) π₁)
    (h₂ : IsMaxEntPosterior (InformationTheory.fDiv chiSqGenerator) scenarioAPrior
      scenarioATarget (ENNReal.ofReal (1 / 2)) π₂) :
    π₁ = π₂ :=
  unique_fDiv_isMaxEntPosterior convexOn_chiSqGenerator chiSqGenerator_one h₁ h₂
    (klDiv_le_scenarioATarget_of_isMaxEntPosterior scenarioATarget_mem_chiSq_constraint h₁)

end ScenarioA

/-! ### 3. Scenario B: Multimodal IMM Prior to Multimodal JPDA Target -/

section ScenarioB

/-- Scenario B three-mode IMM prior mixture weights `(0.5, 0.3, 0.2)`. -/
def scenarioBPriorWeights : Fin 3 → ℝ :=
  ![1 / 2, 3 / 10, 1 / 5]

/-- Definitional equation for `scenarioBPriorWeights`. -/
theorem scenarioBPriorWeights_def :
    scenarioBPriorWeights = ![1 / 2, 3 / 10, 1 / 5] :=
  rfl

/-- Pointwise evaluation of `scenarioBPriorWeights`. -/
@[simp, grind =]
theorem scenarioBPriorWeights_apply (i : Fin 3) :
    scenarioBPriorWeights i = ![1 / 2, 3 / 10, 1 / 5] i :=
  rfl

/-- Scenario B three-mode IMM prior component means `(0, -4, 5)`. -/
def scenarioBPriorMeans : Fin 3 → ℝ :=
  ![0, -4, 5]

/-- Definitional equation for `scenarioBPriorMeans`. -/
theorem scenarioBPriorMeans_def :
    scenarioBPriorMeans = ![0, -4, 5] :=
  rfl

/-- Pointwise evaluation of `scenarioBPriorMeans`. -/
@[simp, grind =]
theorem scenarioBPriorMeans_apply (i : Fin 3) :
    scenarioBPriorMeans i = ![0, -4, 5] i :=
  rfl

/-- Scenario B three-mode IMM prior component variances `(0.8^2, 0.6^2, 0.7^2)`. -/
def scenarioBPriorVars : Fin 3 → ℝ≥0 :=
  ![16 / 25, 9 / 25, 49 / 100]

/-- Definitional equation for `scenarioBPriorVars`. -/
theorem scenarioBPriorVars_def :
    scenarioBPriorVars = ![16 / 25, 9 / 25, 49 / 100] :=
  rfl

/-- Pointwise evaluation of `scenarioBPriorVars`. -/
@[simp, grind =]
theorem scenarioBPriorVars_apply (i : Fin 3) :
    scenarioBPriorVars i = ![16 / 25, 9 / 25, 49 / 100] i :=
  rfl

/-- Scenario B three-component Gaussian-mixture IMM prior on `ℝ`. -/
def scenarioBPrior : Measure ℝ :=
  gaussianMixtureMeasure scenarioBPriorWeights scenarioBPriorMeans scenarioBPriorVars

/-- Definitional equation for `scenarioBPrior`. -/
theorem scenarioBPrior_def :
    scenarioBPrior =
      gaussianMixtureMeasure scenarioBPriorWeights scenarioBPriorMeans scenarioBPriorVars :=
  rfl

/-- Evaluation of `scenarioBPrior` on a set `s : Set ℝ`. -/
theorem scenarioBPrior_apply (s : Set ℝ) :
    scenarioBPrior s =
      ∑ k, ENNReal.ofReal (scenarioBPriorWeights k) *
        ProbabilityTheory.gaussianReal (scenarioBPriorMeans k) (scenarioBPriorVars k) s := by
  rw [scenarioBPrior_def, gaussianMixtureMeasure_apply]

/-- Scenario B two-mode JPDA target mixture weights `(0.6, 0.4)`. -/
def scenarioBTargetWeights : Fin 2 → ℝ :=
  ![3 / 5, 2 / 5]

/-- Definitional equation for `scenarioBTargetWeights`. -/
theorem scenarioBTargetWeights_def :
    scenarioBTargetWeights = ![3 / 5, 2 / 5] :=
  rfl

/-- Pointwise evaluation of `scenarioBTargetWeights`. -/
@[simp, grind =]
theorem scenarioBTargetWeights_apply (j : Fin 2) :
    scenarioBTargetWeights j = ![3 / 5, 2 / 5] j :=
  rfl

/-- Scenario B two-mode JPDA target component means `(-1, 3)`. -/
def scenarioBTargetMeans : Fin 2 → ℝ :=
  ![-1, 3]

/-- Definitional equation for `scenarioBTargetMeans`. -/
theorem scenarioBTargetMeans_def :
    scenarioBTargetMeans = ![-1, 3] :=
  rfl

/-- Pointwise evaluation of `scenarioBTargetMeans`. -/
@[simp, grind =]
theorem scenarioBTargetMeans_apply (j : Fin 2) :
    scenarioBTargetMeans j = ![-1, 3] j :=
  rfl

/-- Scenario B two-mode JPDA target component variances `(0.5^2, 0.6^2)`. -/
def scenarioBTargetVars : Fin 2 → ℝ≥0 :=
  ![1 / 4, 9 / 25]

/-- Definitional equation for `scenarioBTargetVars`. -/
theorem scenarioBTargetVars_def :
    scenarioBTargetVars = ![1 / 4, 9 / 25] :=
  rfl

/-- Pointwise evaluation of `scenarioBTargetVars`. -/
@[simp, grind =]
theorem scenarioBTargetVars_apply (j : Fin 2) :
    scenarioBTargetVars j = ![1 / 4, 9 / 25] j :=
  rfl

/-- Scenario B two-component Gaussian-mixture JPDA target on `ℝ`. -/
def scenarioBTarget : Measure ℝ :=
  gaussianMixtureMeasure scenarioBTargetWeights scenarioBTargetMeans scenarioBTargetVars

/-- Definitional equation for `scenarioBTarget`. -/
theorem scenarioBTarget_def :
    scenarioBTarget =
      gaussianMixtureMeasure scenarioBTargetWeights scenarioBTargetMeans scenarioBTargetVars :=
  rfl

/-- Evaluation of `scenarioBTarget` on a set `s : Set ℝ`. -/
theorem scenarioBTarget_apply (s : Set ℝ) :
    scenarioBTarget s =
      ∑ k, ENNReal.ofReal (scenarioBTargetWeights k) *
        ProbabilityTheory.gaussianReal (scenarioBTargetMeans k) (scenarioBTargetVars k) s := by
  rw [scenarioBTarget_def, gaussianMixtureMeasure_apply]

/-- `scenarioBPriorWeights` is a valid probability weight vector. -/
theorem isWeightVec_scenarioBPriorWeights : MeasureTheory.IsWeightVec scenarioBPriorWeights := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp
    norm_num
  · simp [Fin.sum_univ_three]
    norm_num

/-- `scenarioBTargetWeights` is a valid probability weight vector. -/
theorem isWeightVec_scenarioBTargetWeights : MeasureTheory.IsWeightVec scenarioBTargetWeights := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp <;> norm_num
  · simp [Fin.sum_univ_two]
    norm_num

/-- `scenarioBPrior` is a probability measure. -/
theorem isProbabilityMeasure_scenarioBPrior : IsProbabilityMeasure scenarioBPrior :=
  isProbabilityMeasure_gaussianMixtureMeasure isWeightVec_scenarioBPriorWeights
    scenarioBPriorMeans scenarioBPriorVars

instance instIsProbabilityMeasureScenarioBPrior : IsProbabilityMeasure scenarioBPrior :=
  isProbabilityMeasure_scenarioBPrior

/-- `scenarioBTarget` is a probability measure. -/
theorem isProbabilityMeasure_scenarioBTarget : IsProbabilityMeasure scenarioBTarget :=
  isProbabilityMeasure_gaussianMixtureMeasure isWeightVec_scenarioBTargetWeights
    scenarioBTargetMeans scenarioBTargetVars

instance instIsProbabilityMeasureScenarioBTarget : IsProbabilityMeasure scenarioBTarget :=
  isProbabilityMeasure_scenarioBTarget

/-- Exact mean of `scenarioBPrior`: `-1 / 5`. -/
theorem integral_id_scenarioBPrior : ∫ x, x ∂scenarioBPrior = -1 / 5 := by
  rw [scenarioBPrior_def,
    integral_id_gaussianMixtureMeasure isWeightVec_scenarioBPriorWeights.nonneg]
  simp [Fin.sum_univ_three]
  norm_num

/-- Exact mean of `scenarioBTarget`: `3 / 5`. -/
theorem integral_id_scenarioBTarget : ∫ x, x ∂scenarioBTarget = 3 / 5 := by
  rw [scenarioBTarget_def,
    integral_id_gaussianMixtureMeasure isWeightVec_scenarioBTargetWeights.nonneg]
  simp [Fin.sum_univ_two]
  norm_num

/-- Exact second raw moment of `scenarioBPrior`: `5163 / 500`. -/
theorem integral_sq_scenarioBPrior : ∫ x, x ^ 2 ∂scenarioBPrior = 5163 / 500 := by
  rw [scenarioBPrior_def,
    integral_sq_gaussianMixtureMeasure isWeightVec_scenarioBPriorWeights.nonneg]
  simp [Fin.sum_univ_three]
  norm_num

/-- Exact second raw moment of `scenarioBTarget`: `2247 / 500`. -/
theorem integral_sq_scenarioBTarget : ∫ x, x ^ 2 ∂scenarioBTarget = 2247 / 500 := by
  rw [scenarioBTarget_def,
    integral_sq_gaussianMixtureMeasure isWeightVec_scenarioBTargetWeights.nonneg]
  simp [Fin.sum_univ_two]
  norm_num

/-- Exact variance of `scenarioBPrior`: `25715 / 2500` (`5143 / 500`). -/
theorem variance_id_scenarioBPrior :
    ProbabilityTheory.variance id scenarioBPrior = 25715 / 2500 := by
  rw [scenarioBPrior_def, variance_id_gaussianMixtureMeasure isWeightVec_scenarioBPriorWeights]
  simp [Fin.sum_univ_three]
  norm_num

/-- Exact variance of `scenarioBTarget`: `2067 / 500`. -/
theorem variance_id_scenarioBTarget :
    ProbabilityTheory.variance id scenarioBTarget = 2067 / 500 := by
  rw [scenarioBTarget_def, variance_id_gaussianMixtureMeasure isWeightVec_scenarioBTargetWeights]
  simp [Fin.sum_univ_two]
  norm_num

/-- `scenarioBPrior` and `scenarioBTarget` are distinct probability measures. -/
theorem scenarioBPrior_ne_scenarioBTarget : scenarioBPrior ≠ scenarioBTarget := by
  intro h
  have hm := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) h
  rw [integral_id_scenarioBPrior, integral_id_scenarioBTarget] at hm
  norm_num at hm

end ScenarioB

/-! ### 4. Multimodal Particle Benchmarks and Two-Layer Sensor Realizability -/

section ParticleAndSensorBenchmarks

/-- Scenario B three-mode prior particle locations `![0, -4, 5]`. -/
def scenarioBParticleX : Fin 3 → ℝ :=
  ![0, -4, 5]

/-- Definitional equation for `scenarioBParticleX`. -/
theorem scenarioBParticleX_def :
    scenarioBParticleX = ![0, -4, 5] :=
  rfl

/-- Pointwise evaluation of `scenarioBParticleX`. -/
@[simp, grind =]
theorem scenarioBParticleX_apply (i : Fin 3) :
    scenarioBParticleX i = ![0, -4, 5] i :=
  rfl

/-- Scenario B two-mode target particle locations `![-1, 3]`. -/
def scenarioBParticleZ : Fin 2 → ℝ :=
  ![-1, 3]

/-- Definitional equation for `scenarioBParticleZ`. -/
theorem scenarioBParticleZ_def :
    scenarioBParticleZ = ![-1, 3] :=
  rfl

/-- Pointwise evaluation of `scenarioBParticleZ`. -/
@[simp, grind =]
theorem scenarioBParticleZ_apply (j : Fin 2) :
    scenarioBParticleZ j = ![-1, 3] j :=
  rfl

/-- Explicit optimal discrete transport plan coupling `scenarioBPriorWeights` (`![1/2, 3/10, 1/5]`)
to `scenarioBTargetWeights` (`![3/5, 2/5]`). -/
def scenarioBCoupling : Matrix (Fin 3) (Fin 2) ℝ :=
  !![3 / 10, 1 / 5; 3 / 10, 0; 0, 1 / 5]

/-- Definitional equation for `scenarioBCoupling`. -/
theorem scenarioBCoupling_def :
    scenarioBCoupling = !![3 / 10, 1 / 5; 3 / 10, 0; 0, 1 / 5] :=
  rfl

/-- Entrywise evaluation of `scenarioBCoupling`. -/
@[simp, grind =]
theorem scenarioBCoupling_apply (i : Fin 3) (j : Fin 2) :
    scenarioBCoupling i j = ![![3 / 10, 1 / 5], ![3 / 10, 0], ![0, 1 / 5]] i j :=
  rfl

/-- `scenarioBCoupling` is a valid discrete coupling between `scenarioBPriorWeights` and
`scenarioBTargetWeights`. -/
theorem isDiscreteCoupling_scenarioBCoupling :
    MeasureTheory.IsDiscreteCoupling
      scenarioBPriorWeights scenarioBTargetWeights scenarioBCoupling := by
  refine (MeasureTheory.isDiscreteCoupling_iff
    scenarioBPriorWeights scenarioBTargetWeights scenarioBCoupling).mpr
    ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two]
    norm_num
  · fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Exact quadratic transport cost of `scenarioBCoupling` between `scenarioBParticleX` and
`scenarioBParticleZ`: `28 / 5` (`5.6`). -/
theorem scenarioBCoupling_transport_cost :
    ∑ i, ∑ j, wassersteinCostMatrix 2 scenarioBParticleX scenarioBParticleZ i j *
      scenarioBCoupling i j = 28 / 5 := by
  simp only [wassersteinCostMatrix_apply, Real.dist_eq, Real.rpow_two, sq_abs,
    Fin.sum_univ_three, Fin.sum_univ_two, scenarioBParticleX_apply, scenarioBParticleZ_apply,
    scenarioBCoupling_apply]
  norm_num

/-- `(scenarioBPriorWeights, scenarioBCoupling)` is feasible for the Scenario B discrete
`W_2` synthesis program with accuracy budget `ε = 5 / 2` (`28 / 5 ≤ (5 / 2) ^ 2 = 25 / 4`). -/
theorem isWassersteinProgramFeasible_scenarioBCoupling :
    IsWassersteinProgramFeasible 2 scenarioBParticleX scenarioBParticleZ
      scenarioBTargetWeights (5 / 2) scenarioBPriorWeights scenarioBCoupling := by
  rw [isWassersteinProgramFeasible_iff]
  refine ⟨isWeightVec_scenarioBPriorWeights, isDiscreteCoupling_scenarioBCoupling, ?_⟩
  rw [scenarioBCoupling_transport_cost, Real.rpow_two]
  norm_num

/-- Existence and uniqueness of the discrete `W_2` maximum-entropy weights for the Scenario B
multimodal particle benchmark at budget `ε = 5 / 2`. -/
theorem existsUnique_scenarioB_discreteWasserstein_maxEnt :
    ∃! w_opt : Fin 3 → ℝ,
      IsParticleMaxEntWeights
        (discreteWassersteinDist 2 scenarioBParticleX scenarioBParticleZ)
        scenarioBPriorWeights scenarioBTargetWeights (5 / 2) w_opt :=
  existsUnique_discreteWasserstein_isParticleMaxEntWeights (by norm_num)
    scenarioBParticleX scenarioBParticleZ isWeightVec_scenarioBPriorWeights.nonneg
    isWeightVec_scenarioBTargetWeights (by norm_num)
    ⟨scenarioBPriorWeights, scenarioBCoupling,
      isWassersteinProgramFeasible_scenarioBCoupling, fun _ h ↦ h⟩

private lemma gaussianRBFKernel_le_one (σ : ℝ) (a b : ℝ) :
    gaussianRBFKernel σ a b ≤ 1 := by
  rw [gaussianRBFKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma one_sub_le_gaussianRBFKernel (σ : ℝ) (hσ : 0 < σ) (a b : ℝ) :
    1 - (a - b) ^ 2 / (2 * σ ^ 2) ≤ gaussianRBFKernel σ a b := by
  rw [gaussianRBFKernel_apply, Real.norm_eq_abs, sq_abs]
  have h := Real.add_one_le_exp (-(a - b) ^ 2 / (2 * σ ^ 2))
  have hden : 0 < 2 * σ ^ 2 := by positivity
  linarith [show -(a - b) ^ 2 / (2 * σ ^ 2) + 1 = 1 - (a - b) ^ 2 / (2 * σ ^ 2) by ring]

/-- Upper bound `discreteMMD ≤ 1` for the Scenario B prior and target particle clouds under the
Gaussian RBF kernel with bandwidth `σ = 3`. -/
theorem discreteMMD_scenarioBPrior_scenarioBTarget_le_one :
    discreteMMD (gaussianRBFKernel 3) scenarioBParticleX scenarioBParticleZ
      scenarioBPriorWeights scenarioBTargetWeights ≤ 1 := by
  rw [discreteMMD_def, Real.sqrt_le_iff]
  refine ⟨zero_le_one, ?_⟩
  rw [one_pow, discreteMMDSq_def]
  have hxx : ∑ i, ∑ j, scenarioBPriorWeights i *
      gaussianRBFKernel 3 (scenarioBParticleX i) (scenarioBParticleX j) *
      scenarioBPriorWeights j ≤ 1 := by
    calc
      ∑ i, ∑ j, scenarioBPriorWeights i *
          gaussianRBFKernel 3 (scenarioBParticleX i) (scenarioBParticleX j) *
          scenarioBPriorWeights j
          ≤ ∑ i, ∑ j, scenarioBPriorWeights i * 1 * scenarioBPriorWeights j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hwi := isWeightVec_scenarioBPriorWeights.nonneg i
            have hwj := isWeightVec_scenarioBPriorWeights.nonneg j
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (gaussianRBFKernel_le_one 3 _ _) hwi) hwj
      _ = (∑ i, scenarioBPriorWeights i) * (∑ j, scenarioBPriorWeights j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_one, Finset.mul_sum]
      _ = 1 := by
            rw [isWeightVec_scenarioBPriorWeights.sum_eq_one, mul_one]
  have hzz : ∑ i, ∑ j, scenarioBTargetWeights i *
      gaussianRBFKernel 3 (scenarioBParticleZ i) (scenarioBParticleZ j) *
      scenarioBTargetWeights j ≤ 1 := by
    calc
      ∑ i, ∑ j, scenarioBTargetWeights i *
          gaussianRBFKernel 3 (scenarioBParticleZ i) (scenarioBParticleZ j) *
          scenarioBTargetWeights j
          ≤ ∑ i, ∑ j, scenarioBTargetWeights i * 1 * scenarioBTargetWeights j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hvi := isWeightVec_scenarioBTargetWeights.nonneg i
            have hvj := isWeightVec_scenarioBTargetWeights.nonneg j
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (gaussianRBFKernel_le_one 3 _ _) hvi) hvj
      _ = (∑ i, scenarioBTargetWeights i) * (∑ j, scenarioBTargetWeights j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_one, Finset.mul_sum]
      _ = 1 := by
            rw [isWeightVec_scenarioBTargetWeights.sum_eq_one, mul_one]
  have h00 : (17 : ℝ) / 18 ≤ gaussianRBFKernel 3 (0 : ℝ) (-1 : ℝ) :=
    (by norm_num : (17 : ℝ) / 18 ≤ 1 - (0 - (-1 : ℝ)) ^ 2 / (2 * 3 ^ 2)).trans
      (one_sub_le_gaussianRBFKernel 3 (by norm_num) (0 : ℝ) (-1 : ℝ))
  have h01 : (1 : ℝ) / 2 ≤ gaussianRBFKernel 3 (0 : ℝ) (3 : ℝ) :=
    (by norm_num : (1 : ℝ) / 2 ≤ 1 - (0 - (3 : ℝ)) ^ 2 / (2 * 3 ^ 2)).trans
      (one_sub_le_gaussianRBFKernel 3 (by norm_num) (0 : ℝ) (3 : ℝ))
  have h10 : (1 : ℝ) / 2 ≤ gaussianRBFKernel 3 (-4 : ℝ) (-1 : ℝ) :=
    (by norm_num : (1 : ℝ) / 2 ≤ 1 - (-4 - (-1 : ℝ)) ^ 2 / (2 * 3 ^ 2)).trans
      (one_sub_le_gaussianRBFKernel 3 (by norm_num) (-4 : ℝ) (-1 : ℝ))
  have h11 : 0 ≤ gaussianRBFKernel 3 (-4 : ℝ) (3 : ℝ) := (Real.exp_pos _).le
  have h20 : 0 ≤ gaussianRBFKernel 3 (5 : ℝ) (-1 : ℝ) := (Real.exp_pos _).le
  have h21 : (7 : ℝ) / 9 ≤ gaussianRBFKernel 3 (5 : ℝ) (3 : ℝ) :=
    (by norm_num : (7 : ℝ) / 9 ≤ 1 - (5 - (3 : ℝ)) ^ 2 / (2 * 3 ^ 2)).trans
      (one_sub_le_gaussianRBFKernel 3 (by norm_num) (5 : ℝ) (3 : ℝ))
  have hxz : 241 / 450 ≤ ∑ i, ∑ j, scenarioBPriorWeights i *
      gaussianRBFKernel 3 (scenarioBParticleX i) (scenarioBParticleZ j) *
      scenarioBTargetWeights j := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, scenarioBPriorWeights_apply,
      scenarioBTargetWeights_apply, scenarioBParticleX_apply, scenarioBParticleZ_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith
  linarith

/-- Existence and uniqueness of the discrete MMD (`σ = 3`) maximum-entropy weights for the
Scenario B multimodal particle benchmark at budget `ε = 1`. -/
theorem existsUnique_scenarioB_discreteMMD_maxEnt :
    ∃! w_opt : Fin 3 → ℝ,
      IsParticleMaxEntWeights
        (discreteMMD (gaussianRBFKernel 3) scenarioBParticleX scenarioBParticleZ)
        scenarioBPriorWeights scenarioBTargetWeights 1 w_opt :=
  existsUnique_discreteMMD_isParticleMaxEntWeights (posSemidef_gaussianRBFKernel 3)
    scenarioBParticleX scenarioBParticleZ isWeightVec_scenarioBPriorWeights.nonneg
    scenarioBTargetWeights 1
    ⟨scenarioBPriorWeights, isWeightVec_scenarioBPriorWeights, fun _ h ↦ h,
      discreteMMD_scenarioBPrior_scenarioBTarget_le_one⟩

/-- Moment-matching weight vector `![22 / 25, 0, 3 / 25]` on `scenarioBParticleX` reproducing the
exact Scenario B target mean `3 / 5`. -/
def scenarioBMomentFeasibleWeights : Fin 3 → ℝ :=
  ![22 / 25, 0, 3 / 25]

/-- Definitional equation for `scenarioBMomentFeasibleWeights`. -/
theorem scenarioBMomentFeasibleWeights_def :
    scenarioBMomentFeasibleWeights = ![22 / 25, 0, 3 / 25] :=
  rfl

/-- Pointwise evaluation of `scenarioBMomentFeasibleWeights`. -/
@[simp, grind =]
theorem scenarioBMomentFeasibleWeights_apply (i : Fin 3) :
    scenarioBMomentFeasibleWeights i = ![22 / 25, 0, 3 / 25] i :=
  rfl

/-- `scenarioBMomentFeasibleWeights` is a valid probability weight vector. -/
theorem isWeightVec_scenarioBMomentFeasibleWeights :
    MeasureTheory.IsWeightVec scenarioBMomentFeasibleWeights := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num

/-- `scenarioBMomentFeasibleWeights` achieves zero first-moment discrepancy against
`scenarioBTargetWeights`. -/
theorem discreteMomentDiscrepancy_scenarioBMomentFeasibleWeights :
    discreteMomentDiscrepancy id scenarioBParticleX scenarioBParticleZ
      scenarioBMomentFeasibleWeights scenarioBTargetWeights = 0 := by
  rw [discreteMomentDiscrepancy_def]
  have hdiff : (∑ i, scenarioBMomentFeasibleWeights i • id (scenarioBParticleX i)) -
      (∑ j, scenarioBTargetWeights j • id (scenarioBParticleZ j)) = 0 := by
    simp [Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  rw [hdiff, norm_zero]

/-- Existence and uniqueness of the discrete first-moment (`φ = id`) maximum-entropy weights for
the Scenario B multimodal particle benchmark at budget `ε = 3 / 10`. -/
theorem existsUnique_scenarioB_discreteMoment_maxEnt :
    ∃! w_opt : Fin 3 → ℝ,
      IsParticleMaxEntWeights
        (discreteMomentDiscrepancy id scenarioBParticleX scenarioBParticleZ)
        scenarioBPriorWeights scenarioBTargetWeights (3 / 10) w_opt :=
  existsUnique_discreteMoment_isParticleMaxEntWeights id
    scenarioBParticleX scenarioBParticleZ isWeightVec_scenarioBPriorWeights.nonneg
    scenarioBTargetWeights (3 / 10)
    ⟨scenarioBMomentFeasibleWeights, isWeightVec_scenarioBMomentFeasibleWeights,
      fun i hi ↦ by fin_cases i <;> simp at hi,
      by rw [discreteMomentDiscrepancy_scenarioBMomentFeasibleWeights]; norm_num⟩

/-- Positive interpolated target weights `![1 / 2, 1 / 4, 1 / 4]` on the shared three-point support
`scenarioBParticleX` for the discrete `χ^2`-divergence benchmark. -/
def scenarioBSharedTargetWeights : Fin 3 → ℝ :=
  ![1 / 2, 1 / 4, 1 / 4]

/-- Definitional equation for `scenarioBSharedTargetWeights`. -/
theorem scenarioBSharedTargetWeights_def :
    scenarioBSharedTargetWeights = ![1 / 2, 1 / 4, 1 / 4] :=
  rfl

/-- Pointwise evaluation of `scenarioBSharedTargetWeights`. -/
@[simp, grind =]
theorem scenarioBSharedTargetWeights_apply (i : Fin 3) :
    scenarioBSharedTargetWeights i = ![1 / 2, 1 / 4, 1 / 4] i :=
  rfl

/-- `scenarioBSharedTargetWeights` is a valid probability weight vector. -/
theorem isWeightVec_scenarioBSharedTargetWeights :
    MeasureTheory.IsWeightVec scenarioBSharedTargetWeights := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
    norm_num

/-- Existence and uniqueness of the discrete Pearson `χ^2`-divergence maximum-entropy weights on
the shared three-point support `scenarioBParticleX` at budget `ε = 1 / 2`. -/
theorem existsUnique_scenarioB_discreteFDiv_maxEnt :
    ∃! w_opt : Fin 3 → ℝ,
      IsParticleMaxEntWeights (discreteFDiv chiSqGenerator)
        scenarioBPriorWeights scenarioBSharedTargetWeights (1 / 2) w_opt := by
  have hcont : Continuous chiSqGenerator := by
    have heq : chiSqGenerator = fun t : ℝ ↦ (t - 1) ^ 2 := funext chiSqGenerator_apply
    rw [heq]
    fun_prop
  have hv_pos : ∀ j : Fin 3, 0 < scenarioBSharedTargetWeights j := by
    intro j
    fin_cases j <;> simp
  have h_self : discreteFDiv chiSqGenerator
      scenarioBSharedTargetWeights scenarioBSharedTargetWeights = 0 := by
    rw [discreteFDiv_def]
    simp [Fin.sum_univ_three, chiSqGenerator_apply]
  exact existsUnique_discreteFDiv_isParticleMaxEntWeights convexOn_Ici_chiSqGenerator
    (hcont.lowerSemicontinuous.lowerSemicontinuousOn _) isWeightVec_scenarioBPriorWeights.nonneg
    hv_pos (1 / 2)
    ⟨scenarioBSharedTargetWeights, isWeightVec_scenarioBSharedTargetWeights,
      fun i hi ↦ by fin_cases i <;> simp at hi,
      by rw [h_self]; norm_num⟩

/-- Two-sensor Gaussian kernel suite centered at `![-1, 3]` with weights `![3 / 5, 2 / 5]` and
bandwidths `![1 / 2, 3 / 5]` matching the two modes of `scenarioBTarget`. -/
def scenarioBSensorSuite : SensorSuiteParams ℝ 2 where
  positions := ![-1, 3]
  weights := ![3 / 5, 2 / 5]
  bandwidths := ![1 / 2, 3 / 5]

/-- Definitional equation for `scenarioBSensorSuite`. -/
theorem scenarioBSensorSuite_def :
    scenarioBSensorSuite = ⟨![-1, 3], ![3 / 5, 2 / 5], ![1 / 2, 3 / 5]⟩ :=
  rfl

/-- Sensor positions of `scenarioBSensorSuite`. -/
@[simp, grind =]
theorem positions_scenarioBSensorSuite :
    scenarioBSensorSuite.positions = ![-1, 3] :=
  rfl

/-- Mixing weights of `scenarioBSensorSuite`. -/
@[simp, grind =]
theorem weights_scenarioBSensorSuite :
    scenarioBSensorSuite.weights = ![3 / 5, 2 / 5] :=
  rfl

/-- Bandwidths of `scenarioBSensorSuite`. -/
@[simp, grind =]
theorem bandwidths_scenarioBSensorSuite :
    scenarioBSensorSuite.bandwidths = ![1 / 2, 3 / 5] :=
  rfl

/-- `scenarioBSensorSuite` satisfies `IsValidSensorParams`. -/
theorem isValidSensorParams_scenarioBSensorSuite :
    IsValidSensorParams scenarioBSensorSuite := by
  rw [isValidSensorParams_iff]
  refine ⟨?_, fun r ↦ ?_⟩
  · change MeasureTheory.IsWeightVec scenarioBTargetWeights
    exact isWeightVec_scenarioBTargetWeights
  · fin_cases r <;> simp

/-- Any probability weight vector on `Fin N` (`1 < N`) with all strictly positive entries has
effective sample size strictly greater than `1`. -/
theorem one_lt_effectiveSampleSize_of_pos {N : ℕ} (hN : 1 < N) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hpos : ∀ i, 0 < w i) :
    1 < effectiveSampleSize w := by
  by_contra hle
  push Not at hle
  have heq : effectiveSampleSize w = 1 := le_antisymm hle (one_le_effectiveSampleSize hw)
  obtain ⟨i₀, hi₀⟩ := (effectiveSampleSize_eq_one_iff hw).mp heq
  let i₁ : Fin N := ⟨0, by omega⟩
  let i₂ : Fin N := ⟨1, hN⟩
  by_cases h0 : i₁ = i₀
  · have hne : i₂ ≠ i₀ := by
      rw [← h0]
      intro h12
      have hval := congrArg Fin.val h12
      simp [i₁, i₂] at hval
    have hw2 := hi₀ i₂
    rw [ite_eq_right hne] at hw2
    exact (hpos i₂).ne' hw2
  · have hw1 := hi₀ i₁
    rw [ite_eq_right h0] at hw1
    exact (hpos i₁).ne' hw1

/-- When all prior weights are strictly positive and the sensor suite is valid, every realized
weight `realizedWeights x w_prior θ i` is strictly positive. -/
theorem realizedWeights_pos {E : Type*} [Norm E] [Sub E] {N R : ℕ}
    (x : Fin N → E) {w_prior : Fin N → ℝ} (hw_pos : ∀ i, 0 < w_prior i)
    {θ : SensorSuiteParams E R} (hθ : IsValidSensorParams θ) (i : Fin N) :
    0 < realizedWeights x w_prior θ i := by
  rw [realizedWeights_apply, particleBayesUpdate_apply]
  refine div_pos (mul_pos (hw_pos i) (sensorMixtureLikelihood_pos hθ (x i))) ?_
  exact Finset.sum_pos
    (fun j _ ↦ mul_pos (hw_pos j) (sensorMixtureLikelihood_pos hθ (x j)))
    ⟨i, Finset.mem_univ i⟩

/-- Two-layer estimation and sensor-design step for Scenario B evaluated with the two-sensor
suite `scenarioBSensorSuite` and zero reconfiguration cost. -/
def scenarioBTwoLayerStep (w_opt : Fin 3 → ℝ) : TwoLayerStepResult ℝ 3 2 :=
  twoLayerSensorStep (by norm_num : 0 < 1) scenarioBParticleX scenarioBPriorWeights w_opt
    scenarioBTarget (5 / 2)
    (fun μ ν ↦ (TauCeti.wassersteinEDist 2 μ ν).toReal)
    (fun _ ↦ 0)
    (fun _ ↦ scenarioBSensorSuite)
    2

/-- Definitional equation for `scenarioBTwoLayerStep`. -/
theorem scenarioBTwoLayerStep_def (w_opt : Fin 3 → ℝ) :
    scenarioBTwoLayerStep w_opt =
      twoLayerSensorStep (by norm_num : 0 < 1) scenarioBParticleX scenarioBPriorWeights w_opt
        scenarioBTarget (5 / 2)
        (fun μ ν ↦ (TauCeti.wassersteinEDist 2 μ ν).toReal)
        (fun _ ↦ 0)
        (fun _ ↦ scenarioBSensorSuite)
        2 :=
  rfl

/-- The selected sensor configuration of `scenarioBTwoLayerStep w_opt` is `scenarioBSensorSuite`.
-/
@[simp, grind =]
theorem θ_star_scenarioBTwoLayerStep (w_opt : Fin 3 → ℝ) :
    (scenarioBTwoLayerStep w_opt).θ_star = scenarioBSensorSuite := by
  rw [scenarioBTwoLayerStep_def, θ_star_twoLayerSensorStep, θ_star_layer2SensorFit]
  obtain ⟨_, ht⟩ := selectBestCandidate_mem (by norm_num : 0 < 1)
    (sensorDesignObjective scenarioBParticleX (normalizedWeights w_opt)
      (particleLikelihood scenarioBPriorWeights w_opt) (fun _ ↦ 0))
    (fun _ : Fin 1 ↦ scenarioBSensorSuite)
  exact ht

/-- The realized weight vector of `scenarioBTwoLayerStep w_opt` equals
`realizedWeights scenarioBParticleX scenarioBPriorWeights scenarioBSensorSuite`. -/
@[simp, grind =]
theorem w_plus_scenarioBTwoLayerStep (w_opt : Fin 3 → ℝ) :
    (scenarioBTwoLayerStep w_opt).w_plus =
      realizedWeights scenarioBParticleX scenarioBPriorWeights scenarioBSensorSuite := by
  rw [scenarioBTwoLayerStep_def, w_plus_twoLayerSensorStep, w_plus_layer2SensorFit]
  congr 1
  rw [← θ_star_twoLayerSensorStep, ← scenarioBTwoLayerStep_def]
  exact θ_star_scenarioBTwoLayerStep w_opt

/-- The realized particle weights `(scenarioBTwoLayerStep w_opt).w_plus` form a valid probability
weight vector. -/
theorem isWeightVec_w_plus_scenarioB_twoLayer (w_opt : Fin 3 → ℝ) :
    MeasureTheory.IsWeightVec (scenarioBTwoLayerStep w_opt).w_plus := by
  rw [scenarioBTwoLayerStep_def]
  exact isWeightVec_w_plus_twoLayerSensorStep (by norm_num : 0 < 1) scenarioBParticleX
    scenarioBPriorWeights w_opt scenarioBTarget (5 / 2)
    (fun μ ν ↦ (TauCeti.wassersteinEDist 2 μ ν).toReal)
    (fun _ ↦ 0)
    (fun _ ↦ scenarioBSensorSuite)
    2
    isWeightVec_scenarioBPriorWeights
    (fun _ ↦ isValidSensorParams_scenarioBSensorSuite)

/-- The realized particle weights `(scenarioBTwoLayerStep w_opt).w_plus` avoid particle collapse:
`1 < effectiveSampleSize (scenarioBTwoLayerStep w_opt).w_plus`. -/
theorem one_lt_effectiveSampleSize_w_plus_scenarioB_twoLayer (w_opt : Fin 3 → ℝ) :
    1 < effectiveSampleSize (scenarioBTwoLayerStep w_opt).w_plus := by
  have hw_prior_pos : ∀ i : Fin 3, 0 < scenarioBPriorWeights i := by
    intro i
    fin_cases i <;> simp
  rw [w_plus_scenarioBTwoLayerStep]
  exact one_lt_effectiveSampleSize_of_pos (by norm_num)
    (w_plus_scenarioBTwoLayerStep w_opt ▸ isWeightVec_w_plus_scenarioB_twoLayer w_opt)
    (realizedWeights_pos scenarioBParticleX hw_prior_pos isValidSensorParams_scenarioBSensorSuite)

/-- Effective sample size upper bound `effectiveSampleSize (scenarioBTwoLayerStep w_opt).w_plus ≤ 3`
for the three-particle Scenario B ensemble. -/
theorem effectiveSampleSize_w_plus_scenarioB_twoLayer_le_three (w_opt : Fin 3 → ℝ) :
    effectiveSampleSize (scenarioBTwoLayerStep w_opt).w_plus ≤ 3 :=
  effectiveSampleSize_le_card (isWeightVec_w_plus_scenarioB_twoLayer w_opt)

end ParticleAndSensorBenchmarks

/-! ### 5. Section 2.1 $f$-Divergence Convexity Verification on Scenario B -/

section FDivergenceErratumVerification

/-- Verification of `ℝ≥0`-convexity of `synthesisConstraintSet (InformationTheory.fDiv f)
scenarioBTarget ε` on the multimodal JPDA target mixture `scenarioBTarget` for every convex
generator `f : (0, ∞) → ℝ` with `f 1 = 0` and every accuracy budget `ε : ℝ≥0∞`. -/
theorem convex_fDiv_constraint_scenarioBTarget {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (ε : ℝ≥0∞) :
    Convex ℝ≥0 (synthesisConstraintSet (InformationTheory.fDiv f) scenarioBTarget ε) :=
  convex_fDiv_synthesisConstraintSet hf hf1 scenarioBTarget ε

/-- Specialization of `convex_fDiv_constraint_scenarioBTarget` to Pearson `χ^2`-divergence on
`scenarioBTarget`. -/
theorem convex_chiSqDiv_constraint_scenarioBTarget (ε : ℝ≥0∞) :
    Convex ℝ≥0 (synthesisConstraintSet (InformationTheory.fDiv chiSqGenerator) scenarioBTarget ε) :=
  convex_fDiv_constraint_scenarioBTarget convexOn_chiSqGenerator chiSqGenerator_one ε

/-- Specialization of `convex_fDiv_constraint_scenarioBTarget` to Jensen–Shannon divergence on
`scenarioBTarget`. -/
theorem convex_jensenShannonDiv_constraint_scenarioBTarget (ε : ℝ≥0∞) :
    Convex ℝ≥0 (synthesisConstraintSet InformationTheory.jensenShannonDiv scenarioBTarget ε) :=
  convex_jensenShannonDiv_synthesisConstraintSet scenarioBTarget ε

/-- Uniqueness of the measure-level $f$-divergence maximum-entropy posterior on Scenario B for
every convex generator `f : (0, ∞) → ℝ` with `f 1 = 0`. -/
theorem unique_fDiv_isMaxEntPosterior_scenarioB {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {π₁ π₂ : Measure ℝ} {ε : ℝ≥0∞}
    (h₁ : IsMaxEntPosterior (InformationTheory.fDiv f) scenarioBPrior scenarioBTarget ε π₁)
    (h₂ : IsMaxEntPosterior (InformationTheory.fDiv f) scenarioBPrior scenarioBTarget ε π₂)
    (h_fin : InformationTheory.klDiv π₁ scenarioBPrior ≠ ⊤) :
    π₁ = π₂ :=
  unique_fDiv_isMaxEntPosterior hf hf1 h₁ h₂ h_fin

/-- Convexity of the discrete shared-support $f$-divergence `w ↦ discreteFDiv f w
scenarioBSharedTargetWeights` on `{w : Fin 3 → ℝ | ∀ j, 0 ≤ w j}` for every convex generator
`f : [0, ∞) → ℝ`. -/
theorem convexOn_discreteFDiv_scenarioB {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :
    ConvexOn ℝ {w : Fin 3 → ℝ | ∀ j, 0 ≤ w j}
      (fun w ↦ discreteFDiv f w scenarioBSharedTargetWeights) := by
  refine convexOn_discreteFDiv hf fun j ↦ ?_
  fin_cases j <;> simp

end FDivergenceErratumVerification

end Papers.arxiv_2605_11120
