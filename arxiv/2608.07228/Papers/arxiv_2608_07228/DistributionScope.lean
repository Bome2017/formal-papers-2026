module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.Model
public import Papers.arxiv_2608_07228.DeployedCost
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Distribution Scope, Five Iso-Autocovariance Processes, and Conjecture 1

This module formalizes Section 6 (`\label{sec:scope}`) and Conjecture 1
(`\label{conj:nongaussian}`) of Idil Gözel, *"Learning Suffers More Than the Policy Class Under
Partial Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`), under standard Lean
axioms.

## Main declarations

* **Gaussian fourth-moment coupling (Section 6 intro)**:
  `stationaryPairCov`, `posSemidef_stationaryPairCov`, `gaussian_disturbance_cov_sq_eq`,
  `gaussian_disturbance_var_sq_eq`, `gaussian_disturbance_pair_exists`.
* **Five stationary disturbance processes with matched autocovariance (Section 6.1)**:
  - Process 1 (two-state Markov / telegraph): `telegraphDisturbance`, `telegraphPairMeasure`,
    `isProbabilityMeasure_telegraphPairMeasure`, `integral_telegraphPairMeasure`,
    `telegraphPairMeasure_sign_cov`, `telegraphDisturbance_mean`, `telegraphDisturbance_var`,
    `telegraphDisturbance_thirdMoment`, `telegraphDisturbance_skewness`,
    `telegraphDisturbance_fourthMoment`, `telegraphDisturbance_excessKurtosis`,
    `telegraphDisturbance_var_sq`, `telegraphDisturbance_autocov`.
  - Process 2 (Ornstein–Uhlenbeck Gaussian reference): `ouDisturbance`, `ouPairMeasure`,
    `ouDisturbance_mean`, `ouDisturbance_var`, `ouDisturbance_thirdMoment`,
    `ouDisturbance_skewness`, `ouDisturbance_fourthMoment`, `ouDisturbance_excessKurtosis`,
    `ouDisturbance_var_sq`, `ouDisturbance_autocov`.
  - Process 3 (difference of squares of independent OU processes): `diffSqDisturbance`,
    `diffSqCov`, `posSemidef_diffSqCov`, `diffSqPairMeasure`, `diffSqDisturbance_mean`,
    `diffSqDisturbance_var`, `diffSqDisturbance_thirdMoment`, `diffSqDisturbance_skewness`,
    `diffSqDisturbance_fourthMoment`, `diffSqDisturbance_excessKurtosis`,
    `diffSqDisturbance_var_sq`, `diffSqDisturbance_autocov`.
  - Process 4 (centred squared OU): `sqOUDisturbance`, `sqOUDisturbance_mean`,
    `sqOUDisturbance_var`, `sqOUDisturbance_thirdMoment`, `sqOUDisturbance_skewness`,
    `sqOUDisturbance_fourthMoment`, `sqOUDisturbance_excessKurtosis`,
    `sqOUDisturbance_var_sq`, `sqOUDisturbance_autocov`.
  - Process 5 (symmetrised squared OU): `symSqOUDisturbance`, `symSqOUPairMeasure`,
    `symSqOUDisturbance_odd_moment_eq_zero`, `symSqOUDisturbance_even_moment_eq`,
    `symSqOUDisturbance_mean`, `symSqOUDisturbance_var`, `symSqOUDisturbance_thirdMoment`,
    `symSqOUDisturbance_skewness`, `symSqOUDisturbance_fourthMoment`,
    `symSqOUDisturbance_excessKurtosis`, `symSqOUDisturbance_var_sq`,
    `symSqOUDisturbance_autocov`, `symSqOUDisturbance_autocov_rel_err_le`.
  - Comparison summaries: `five_processes_iso_autocovariance`, `five_processes_var_sq_ordering`,
    `matched_pair_same_even_distinct_odd`.
* **Power-law Gaussian autocovariance (Section 6.2)**:
  `powerLawAutocov`, `isMSContinuousAutocov_powerLawAutocov`,
  `tendsto_deployedCost_powerLawAutocov`, `powerLawAutocov_ne_memoryKernel`.
* **Conjecture 1 (`\label{conj:nongaussian}`, Section 6.3)**:
  `NonGaussianFixedPointConjecture`, `NonGaussianFixedPointConjecture.eq_of_matched_pair`,
  `NonGaussianFixedPointConjecture.mono_of_le_sqAutocov`,
  `NonGaussianFixedPointConjecture.lt_two`, `fourProcessSqAutocov`,
  `nonGaussianFixedPointConjecture_four_process_ordering`,
  `nonGaussianFixedPointConjecture_nonvacuous`.

## Source correspondence

* `\label{sec:scope}` intro (`report.tex:658-670`): `stationaryPairCov`,
  `posSemidef_stationaryPairCov`, `gaussian_disturbance_cov_sq_eq`,
  `gaussian_disturbance_var_sq_eq`, `gaussian_disturbance_pair_exists`.
* `\label{sec:scope}` §6.1 (`report.tex:672-704`): `telegraphDisturbance`, `ouDisturbance`,
  `diffSqDisturbance`, `sqOUDisturbance`, `symSqOUDisturbance`, their moment and two-time
  autocovariance theorems, `five_processes_iso_autocovariance`,
  `five_processes_var_sq_ordering`, `matched_pair_same_even_distinct_odd`.
* `\label{sec:scope}` §6.2 (`report.tex:733-734`): `powerLawAutocov`,
  `isMSContinuousAutocov_powerLawAutocov`, `tendsto_deployedCost_powerLawAutocov`,
  `powerLawAutocov_ne_memoryKernel`.
* `\label{conj:nongaussian}` (`report.tex:749-754`): `NonGaussianFixedPointConjecture` and
  conditional consequences.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open WithLp (toLp)
open scoped Matrix NNReal ENNReal Topology Nat

/-! ### 1. Gaussian Fourth-Moment Coupling -/

/-- Stationary `2 × 2` covariance matrix `!![C₀, Cτ; Cτ, C₀]` for a two-time disturbance pair
`(ζ₀, ζ_τ)` with variance `C₀` and lag-`τ` covariance `Cτ`. -/
def stationaryPairCov (C₀ Cτ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![C₀, Cτ; Cτ, C₀]

theorem stationaryPairCov_def (C₀ Cτ : ℝ) :
    stationaryPairCov C₀ Cτ = !![C₀, Cτ; Cτ, C₀] := by rfl

@[simp]
theorem stationaryPairCov_zero_zero (C₀ Cτ : ℝ) : stationaryPairCov C₀ Cτ 0 0 = C₀ := by
  simp [stationaryPairCov_def]

@[simp]
theorem stationaryPairCov_zero_one (C₀ Cτ : ℝ) : stationaryPairCov C₀ Cτ 0 1 = Cτ := by
  simp [stationaryPairCov_def]

@[simp]
theorem stationaryPairCov_one_zero (C₀ Cτ : ℝ) : stationaryPairCov C₀ Cτ 1 0 = Cτ := by
  simp [stationaryPairCov_def]

@[simp]
theorem stationaryPairCov_one_one (C₀ Cτ : ℝ) : stationaryPairCov C₀ Cτ 1 1 = C₀ := by
  simp [stationaryPairCov_def]

/-- For `|Cτ| ≤ C₀` (which in particular implies `0 ≤ C₀`), the stationary `2 × 2` covariance
matrix `!![C₀, Cτ; Cτ, C₀]` is positive semidefinite. -/
theorem posSemidef_stationaryPairCov {C₀ Cτ : ℝ} (hCτ : |Cτ| ≤ C₀) :
    (stationaryPairCov C₀ Cτ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [stationaryPairCov_def]
  · intro x
    have hle : -C₀ ≤ Cτ ∧ Cτ ≤ C₀ := abs_le.mp hCτ
    have hsum : 0 ≤ C₀ + Cτ := by linarith
    have hdiff : 0 ≤ C₀ - Cτ := by linarith
    have hquad : star x ⬝ᵥ stationaryPairCov C₀ Cτ *ᵥ x =
        ((C₀ + Cτ) / 2) * (x 0 + x 1) ^ 2 + ((C₀ - Cτ) / 2) * (x 0 - x 1) ^ 2 := by
      simp [stationaryPairCov_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    positivity

/-- For any centered stationary jointly Gaussian disturbance pair `(ζ₀, ζ_τ)` with covariance
matrix `!![C₀, Cτ; Cτ, C₀]`, the squared-disturbance covariance satisfies
`Cov(ζ₀², ζ_τ²) = 2 C(τ)²`. -/
theorem gaussian_disturbance_cov_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 2 → Ω → ℝ} {C₀ Cτ : ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω))
      (multivariateGaussian 0 (stationaryPairCov C₀ Cτ)) P)
    (hCτ : |Cτ| ≤ C₀) :
    (∫ ω, ((X 0 ω) ^ 2 - C₀) * ((X 1 ω) ^ 2 - C₀) ∂P) = 2 * Cτ ^ 2 := by
  simpa using gaussian_cov_sq_eq_two_mul_sq hX (posSemidef_stationaryPairCov hCτ) 0 1

/-- For any centered stationary jointly Gaussian disturbance pair `(ζ₀, ζ_τ)` with covariance
matrix `!![C₀, Cτ; Cτ, C₀]`, the variance of the squared disturbance satisfies
`Var(ζ₀²) = 2 C₀²`. -/
theorem gaussian_disturbance_var_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 2 → Ω → ℝ} {C₀ Cτ : ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω))
      (multivariateGaussian 0 (stationaryPairCov C₀ Cτ)) P)
    (hCτ : |Cτ| ≤ C₀) :
    (∫ ω, ((X 0 ω) ^ 2 - C₀) ^ 2 ∂P) = 2 * C₀ ^ 2 := by
  simpa [sq] using gaussian_cov_sq_eq_two_mul_sq hX (posSemidef_stationaryPairCov hCτ) 0 0

private lemma hasLaw_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    HasLaw (fun ω : EuclideanSpace ℝ ι ↦ toLp 2 (fun i ↦ ω i))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := by
  have hid : (fun ω : EuclideanSpace ℝ ι ↦ toLp 2 (fun i ↦ ω i)) = id := by ext ω i; rfl
  rw [hid]
  exact ⟨aemeasurable_id, Measure.map_id⟩

/-- Non-vacuity witness: for any `|Cτ| ≤ C₀`, `multivariateGaussian 0 (!![C₀, Cτ; Cτ, C₀])`
realizes a stationary centered Gaussian disturbance pair satisfying both
`Cov(ζ₀², ζ_τ²) = 2 Cτ²` and `Var(ζ₀²) = 2 C₀²`. -/
theorem gaussian_disturbance_pair_exists {C₀ Cτ : ℝ} (hCτ : |Cτ| ≤ C₀) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (stationaryPairCov C₀ Cτ)
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ω ↦ ω i
    HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) P P ∧
      (∫ ω, ((X 0 ω) ^ 2 - C₀) * ((X 1 ω) ^ 2 - C₀) ∂P) = 2 * Cτ ^ 2 ∧
      (∫ ω, ((X 0 ω) ^ 2 - C₀) ^ 2 ∂P) = 2 * C₀ ^ 2 := by
  intro P X
  have hX := hasLaw_eval_multivariateGaussian (stationaryPairCov C₀ Cτ)
  exact ⟨hX, gaussian_disturbance_cov_sq_eq hX hCτ, gaussian_disturbance_var_sq_eq hX hCτ⟩

/-! ### 2. Private Standard Normal and Integration Helpers -/

private lemma integral_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    (∫ ω, (f ω - g ω + h ω) ∂P) = (∫ ω, f ω ∂P) - (∫ ω, g ω ∂P) + (∫ ω, h ω ∂P) := by
  have hfg : Integrable (fun ω ↦ f ω - g ω) P := hf.sub hg
  rw [integral_add hfg hh, integral_sub hf hg]

private lemma integral_sub_add_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P)
    (hd : Integrable d P) :
    (∫ ω, (a ω - b ω + c ω - d ω) ∂P) =
      (∫ ω, a ω ∂P) - (∫ ω, b ω ∂P) + (∫ ω, c ω ∂P) - (∫ ω, d ω ∂P) := by
  have hab : Integrable (fun ω ↦ a ω - b ω) P := ha.sub hb
  have habc : Integrable (fun ω ↦ a ω - b ω + c ω) P := hab.add hc
  rw [integral_sub habc hd, integral_add hab hc, integral_sub ha hb]

private lemma integral_sub_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P)
    (hd : Integrable d P) :
    (∫ ω, (a ω - b ω - c ω + d ω) ∂P) =
      (∫ ω, a ω ∂P) - (∫ ω, b ω ∂P) - (∫ ω, c ω ∂P) + (∫ ω, d ω ∂P) := by
  have hab : Integrable (fun ω ↦ a ω - b ω) P := ha.sub hb
  have habc : Integrable (fun ω ↦ a ω - b ω - c ω) P := hab.sub hc
  rw [integral_add habc hd, integral_sub hab hc, integral_sub ha hb]

private lemma integral_sub_add_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c d e : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P)
    (hd : Integrable d P) (he : Integrable e P) :
    (∫ ω, (a ω - b ω + c ω - d ω + e ω) ∂P) =
      (∫ ω, a ω ∂P) - (∫ ω, b ω ∂P) + (∫ ω, c ω ∂P) - (∫ ω, d ω ∂P) + (∫ ω, e ω ∂P) := by
  have hab : Integrable (fun ω ↦ a ω - b ω) P := ha.sub hb
  have habc : Integrable (fun ω ↦ a ω - b ω + c ω) P := hab.add hc
  have habcd : Integrable (fun ω ↦ a ω - b ω + c ω - d ω) P := habc.sub hd
  rw [integral_add habcd he, integral_sub habc hd, integral_add hab hc, integral_sub ha hb]

private lemma integrable_pow_stdNormal (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
  rcases n with _ | n
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) ((n + 1 : ℕ) : ℝ≥0) (gaussianReal 0 1) :=
      memLp_id_gaussianReal (n + 1 : ℕ)
    have hne : (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
    have htop : (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hpow : Integrable (fun x : ℝ ↦ ‖x‖ ^ (n + 1)) (gaussianReal 0 1) := by
      have h := hmem.integrable_norm_rpow hne htop
      rw [ENNReal.coe_toReal, NNReal.coe_natCast] at h
      simp_rw [Real.rpow_natCast] at h
      exact h
    refine hpow.mono' (measurable_id.pow_const (n + 1)).aestronglyMeasurable ?_
    filter_upwards with x
    simp [norm_pow]

private lemma integral_pow_even_stdNormal (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 1) = ((2 * n - 1 : ℕ)‼ : ℝ) := by
  simpa using integral_sub_pow_two_mul_gaussianReal (0 : ℝ) (1 : ℝ≥0) n

private lemma integral_pow_odd_stdNormal (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n + 1) ∂gaussianReal 0 1) = 0 := by
  simpa [centralMoment, integral_id_gaussianReal] using
    centralMoment_id_two_mul_add_one_gaussianReal (0 : ℝ) (1 : ℝ≥0) n

private lemma integral_sq_stdNormal : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  simpa using integral_pow_even_stdNormal 1

private lemma integral_pow_four_stdNormal : (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  simpa [Nat.doubleFactorial] using integral_pow_even_stdNormal 2

private lemma integral_pow_six_stdNormal : (∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1) = 15 := by
  have h := integral_pow_even_stdNormal 3
  norm_num [Nat.doubleFactorial] at h
  exact h

private lemma integral_pow_eight_stdNormal : (∫ x : ℝ, x ^ 8 ∂gaussianReal 0 1) = 105 := by
  have h := integral_pow_even_stdNormal 4
  norm_num [Nat.doubleFactorial] at h
  exact h

private lemma rpow_three_halves_eq_sqrt_cube {a : ℝ} (ha : 0 ≤ a) :
    a ^ (3 / 2 : ℝ) = Real.sqrt a ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

/-! ### 3. Process 1: Two-State Markov (Telegraph) Disturbance -/

/-- Stationary two-state Markov (telegraph) disturbance `ζ₁(s) = √(3/10) * s` on the Rademacher
probability space `(ℝ, rademacherMeasure)`. -/
noncomputable def telegraphDisturbance (s : ℝ) : ℝ :=
  Real.sqrt (3 / 10) * s

theorem telegraphDisturbance_def (s : ℝ) :
    telegraphDisturbance s = Real.sqrt (3 / 10) * s := by rfl

/-- Stationary two-time joint law on `ℝ × ℝ` for a symmetric two-state Markov sign process on
`{-1, +1}` with switching rate `rate` at lag `τ`: `P(s_τ = s₀) = (1 + e^{-2 rate |τ|}) / 2` and
`P(s_τ = -s₀) = (1 - e^{-2 rate |τ|}) / 2`. -/
noncomputable def telegraphPairMeasure (rate τ : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal ((1 + Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((1 : ℝ), (1 : ℝ)) +
  ENNReal.ofReal ((1 + Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((-1 : ℝ), (-1 : ℝ)) +
  ENNReal.ofReal ((1 - Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((1 : ℝ), (-1 : ℝ)) +
  ENNReal.ofReal ((1 - Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((-1 : ℝ), (1 : ℝ))

theorem telegraphPairMeasure_def (rate τ : ℝ) :
    telegraphPairMeasure rate τ =
      ENNReal.ofReal ((1 + Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((1 : ℝ), (1 : ℝ)) +
      ENNReal.ofReal ((1 + Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((-1 : ℝ), (-1 : ℝ)) +
      ENNReal.ofReal ((1 - Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((1 : ℝ), (-1 : ℝ)) +
      ENNReal.ofReal ((1 - Real.exp (-2 * rate * |τ|)) / 4) • Measure.dirac ((-1 : ℝ), (1 : ℝ)) :=
  by rfl

private lemma exp_neg_two_mul_le_one {rate : ℝ} (hr : 0 ≤ rate) (τ : ℝ) :
    Real.exp (-2 * rate * |τ|) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith [abs_nonneg τ]

/-- For any nonnegative switching rate `rate ≥ 0` and lag `τ`, `telegraphPairMeasure rate τ` is a
probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_telegraphPairMeasure {rate : ℝ} (hr : 0 ≤ rate) (τ : ℝ) :
    IsProbabilityMeasure (telegraphPairMeasure rate τ) := by
  constructor
  have hexp_pos : 0 ≤ Real.exp (-2 * rate * |τ|) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-2 * rate * |τ|) ≤ 1 := exp_neg_two_mul_le_one hr τ
  have hp1 : 0 ≤ (1 + Real.exp (-2 * rate * |τ|)) / 4 := by linarith
  have hp2 : 0 ≤ (1 - Real.exp (-2 * rate * |τ|)) / 4 := by linarith
  simp only [telegraphPairMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp1 hp1, ← ENNReal.ofReal_add (by linarith) hp2,
    ← ENNReal.ofReal_add (by linarith) hp2]
  have h1 : (1 + Real.exp (-2 * rate * |τ|)) / 4 + (1 + Real.exp (-2 * rate * |τ|)) / 4 +
      (1 - Real.exp (-2 * rate * |τ|)) / 4 + (1 - Real.exp (-2 * rate * |τ|)) / 4 = 1 := by ring
  rw [h1, ENNReal.ofReal_one]

/-- Exact integration formula for `telegraphPairMeasure rate τ` (`0 ≤ rate`). -/
theorem integral_telegraphPairMeasure {rate : ℝ} (hr : 0 ≤ rate) (τ : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ p, f p ∂telegraphPairMeasure rate τ) =
      ((1 + Real.exp (-2 * rate * |τ|)) / 4) * (f (1, 1) + f (-1, -1)) +
      ((1 - Real.exp (-2 * rate * |τ|)) / 4) * (f (1, -1) + f (-1, 1)) := by
  have hexp_pos : 0 ≤ Real.exp (-2 * rate * |τ|) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-2 * rate * |τ|) ≤ 1 := exp_neg_two_mul_le_one hr τ
  have hp1 : 0 ≤ (1 + Real.exp (-2 * rate * |τ|)) / 4 := by linarith
  have hp2 : 0 ≤ (1 - Real.exp (-2 * rate * |τ|)) / 4 := by linarith
  have hi : ∀ (c : ℝ) (x : ℝ × ℝ), Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [telegraphPairMeasure_def,
    integral_add_measure (((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)) (hi _ _),
    integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp1,
    ENNReal.toReal_ofReal hp2, smul_eq_mul]
  ring

/-- The two-time correlation of the symmetric telegraph sign process of switching rate `rate ≥ 0`
is `E[s₀ s_τ] = e^{-2 rate |τ|}`. -/
theorem telegraphPairMeasure_sign_cov {rate : ℝ} (hr : 0 ≤ rate) (τ : ℝ) :
    (∫ p : ℝ × ℝ, p.1 * p.2 ∂telegraphPairMeasure rate τ) = Real.exp (-2 * rate * |τ|) := by
  rw [integral_telegraphPairMeasure hr τ]
  ring

theorem telegraphDisturbance_mean :
    (∫ s, telegraphDisturbance s ∂rademacherMeasure) = 0 := by
  simp [telegraphDisturbance_def, integral_rademacherMeasure]

theorem telegraphDisturbance_var :
    (∫ s, (telegraphDisturbance s) ^ 2 ∂rademacherMeasure) = 3 / 10 := by
  rw [integral_rademacherMeasure]
  simp only [telegraphDisturbance_def, smul_eq_mul]
  have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem telegraphDisturbance_thirdMoment :
    (∫ s, (telegraphDisturbance s) ^ 3 ∂rademacherMeasure) = 0 := by
  rw [integral_rademacherMeasure]
  simp only [telegraphDisturbance_def, smul_eq_mul]
  ring

theorem telegraphDisturbance_skewness :
    (∫ s, (telegraphDisturbance s) ^ 3 ∂rademacherMeasure) /
      (∫ s, (telegraphDisturbance s) ^ 2 ∂rademacherMeasure) ^ (3 / 2 : ℝ) = 0 := by
  rw [telegraphDisturbance_thirdMoment, zero_div]

theorem telegraphDisturbance_fourthMoment :
    (∫ s, (telegraphDisturbance s) ^ 4 ∂rademacherMeasure) = 9 / 100 := by
  rw [integral_rademacherMeasure]
  simp only [telegraphDisturbance_def, smul_eq_mul]
  have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (3 / 10) ^ 4 = 9 / 100 := by
    calc Real.sqrt (3 / 10) ^ 4 = (Real.sqrt (3 / 10) ^ 2) ^ 2 := by ring
      _ = 9 / 100 := by rw [hsq]; norm_num
  nlinarith

theorem telegraphDisturbance_excessKurtosis :
    (∫ s, (telegraphDisturbance s) ^ 4 ∂rademacherMeasure) /
      (∫ s, (telegraphDisturbance s) ^ 2 ∂rademacherMeasure) ^ 2 - 3 = -2 := by
  rw [telegraphDisturbance_fourthMoment, telegraphDisturbance_var]
  norm_num

theorem telegraphDisturbance_var_sq :
    (∫ s, ((telegraphDisturbance s) ^ 2 - 3 / 10) ^ 2 ∂rademacherMeasure) = 0 := by
  rw [integral_rademacherMeasure]
  simp only [telegraphDisturbance_def, smul_eq_mul]
  have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
  have hneg : (Real.sqrt (3 / 10) * -1) ^ 2 = 3 / 10 := by
    calc (Real.sqrt (3 / 10) * -1) ^ 2 = Real.sqrt (3 / 10) ^ 2 := by ring
      _ = 3 / 10 := hsq
  have hpos : (Real.sqrt (3 / 10) * 1) ^ 2 = 3 / 10 := by
    calc (Real.sqrt (3 / 10) * 1) ^ 2 = Real.sqrt (3 / 10) ^ 2 := by ring
      _ = 3 / 10 := hsq
  rw [hneg, hpos]
  norm_num

/-- Two-time autocovariance of the telegraph disturbance with switching rate `1/2`:
`Cov(ζ₁(0), ζ₁(τ)) = (3/10) e^{-|τ|}`. -/
theorem telegraphDisturbance_autocov (τ : ℝ) :
    (∫ p : ℝ × ℝ, telegraphDisturbance p.1 * telegraphDisturbance p.2
      ∂telegraphPairMeasure (1 / 2) τ) = expAutocov (3 / 10) 1 τ := by
  have hfun : (fun p : ℝ × ℝ ↦ telegraphDisturbance p.1 * telegraphDisturbance p.2) =
      fun p ↦ (3 / 10 : ℝ) * (p.1 * p.2) := by
    ext p
    have hsq : Real.sqrt (3 / 10) * Real.sqrt (3 / 10) = 3 / 10 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [telegraphDisturbance_def]
    calc Real.sqrt (3 / 10) * p.1 * (Real.sqrt (3 / 10) * p.2) =
            (Real.sqrt (3 / 10) * Real.sqrt (3 / 10)) * (p.1 * p.2) := by ring
      _ = (3 / 10) * (p.1 * p.2) := by rw [hsq]
  rw [hfun, integral_const_mul, telegraphPairMeasure_sign_cov (by norm_num) τ, expAutocov_def]
  congr 2; ring

/-! ### 4. Process 2: Ornstein–Uhlenbeck (Gaussian Reference) Disturbance -/

/-- Stationary Ornstein–Uhlenbeck (Gaussian reference) disturbance `ζ₂(w) = √(3/10) * w` on
`(ℝ, gaussianReal 0 1)`. -/
noncomputable def ouDisturbance (w : ℝ) : ℝ :=
  Real.sqrt (3 / 10) * w

theorem ouDisturbance_def (w : ℝ) :
    ouDisturbance w = Real.sqrt (3 / 10) * w := by rfl

/-- Stationary two-time joint law `N(0, !![1, e^{-rate |τ|}; e^{-rate |τ|}, 1])` for a
unit-variance Ornstein–Uhlenbeck process of decay rate `rate` at lag `τ`. -/
noncomputable def ouPairMeasure (rate τ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (stationaryPairCov 1 (Real.exp (-rate * |τ|)))

theorem ouPairMeasure_def (rate τ : ℝ) :
    ouPairMeasure rate τ =
      multivariateGaussian 0 (stationaryPairCov 1 (Real.exp (-rate * |τ|))) := by rfl

private lemma posSemidef_ouCov {rate : ℝ} (hr : 0 ≤ rate) (τ : ℝ) :
    (stationaryPairCov 1 (Real.exp (-rate * |τ|))).PosSemidef := by
  refine posSemidef_stationaryPairCov ?_
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [abs_nonneg τ]

theorem ouDisturbance_mean :
    (∫ w, ouDisturbance w ∂gaussianReal 0 1) = 0 := by
  simp only [ouDisturbance_def]
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

theorem ouDisturbance_var :
    (∫ w, (ouDisturbance w) ^ 2 ∂gaussianReal 0 1) = 3 / 10 := by
  have hfun : (fun w : ℝ ↦ (ouDisturbance w) ^ 2) = fun w ↦ (3 / 10 : ℝ) * w ^ 2 := by
    ext w; rw [ouDisturbance_def, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hfun, integral_const_mul, integral_sq_stdNormal, mul_one]

theorem ouDisturbance_thirdMoment :
    (∫ w, (ouDisturbance w) ^ 3 ∂gaussianReal 0 1) = 0 := by
  have hfun : (fun w : ℝ ↦ (ouDisturbance w) ^ 3) =
      fun w ↦ Real.sqrt (3 / 10) ^ 3 * w ^ 3 := by
    ext w; rw [ouDisturbance_def, mul_pow]
  rw [hfun, integral_const_mul, integral_pow_odd_stdNormal 1, mul_zero]

theorem ouDisturbance_skewness :
    (∫ w, (ouDisturbance w) ^ 3 ∂gaussianReal 0 1) /
      (∫ w, (ouDisturbance w) ^ 2 ∂gaussianReal 0 1) ^ (3 / 2 : ℝ) = 0 := by
  rw [ouDisturbance_thirdMoment, zero_div]

theorem ouDisturbance_fourthMoment :
    (∫ w, (ouDisturbance w) ^ 4 ∂gaussianReal 0 1) = 27 / 100 := by
  have hfun : (fun w : ℝ ↦ (ouDisturbance w) ^ 4) = fun w ↦ (9 / 100 : ℝ) * w ^ 4 := by
    ext w
    have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
    rw [ouDisturbance_def, mul_pow]
    calc Real.sqrt (3 / 10) ^ 4 * w ^ 4 = (Real.sqrt (3 / 10) ^ 2) ^ 2 * w ^ 4 := by ring
      _ = (9 / 100 : ℝ) * w ^ 4 := by rw [hsq]; norm_num
  rw [hfun, integral_const_mul, integral_pow_four_stdNormal]
  norm_num

theorem ouDisturbance_excessKurtosis :
    (∫ w, (ouDisturbance w) ^ 4 ∂gaussianReal 0 1) /
      (∫ w, (ouDisturbance w) ^ 2 ∂gaussianReal 0 1) ^ 2 - 3 = 0 := by
  rw [ouDisturbance_fourthMoment, ouDisturbance_var]
  norm_num

theorem ouDisturbance_var_sq :
    (∫ w, ((ouDisturbance w) ^ 2 - 3 / 10) ^ 2 ∂gaussianReal 0 1) = 18 / 100 := by
  have hfun : (fun w : ℝ ↦ ((ouDisturbance w) ^ 2 - 3 / 10) ^ 2) =
      fun w ↦ (9 / 100 : ℝ) * w ^ 4 - (18 / 100 : ℝ) * w ^ 2 + (9 / 100 : ℝ) := by
    ext w
    have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
    simp only [ouDisturbance_def]
    calc ((Real.sqrt (3 / 10) * w) ^ 2 - 3 / 10) ^ 2 =
            (Real.sqrt (3 / 10) ^ 2 * w ^ 2 - 3 / 10) ^ 2 := by ring
      _ = (9 / 100 : ℝ) * w ^ 4 - (18 / 100 : ℝ) * w ^ 2 + (9 / 100 : ℝ) := by rw [hsq]; ring
  rw [hfun, integral_sub_add ((integrable_pow_stdNormal 4).const_mul _)
      ((integrable_pow_stdNormal 2).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
    integral_pow_four_stdNormal, integral_sq_stdNormal]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  norm_num

/-- Two-time autocovariance of the Ornstein–Uhlenbeck disturbance with decay rate `1`:
`Cov(ζ₂(0), ζ₂(τ)) = (3/10) e^{-|τ|}`. -/
theorem ouDisturbance_autocov (τ : ℝ) :
    (∫ ω : EuclideanSpace ℝ (Fin 2), ouDisturbance (ω 0) * ouDisturbance (ω 1)
      ∂ouPairMeasure 1 τ) = expAutocov (3 / 10) 1 τ := by
  have hfun : (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ouDisturbance (ω 0) * ouDisturbance (ω 1)) =
      fun ω ↦ (3 / 10 : ℝ) * (ω 0 * ω 1) := by
    ext ω
    have hsq : Real.sqrt (3 / 10) * Real.sqrt (3 / 10) = 3 / 10 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [ouDisturbance_def]
    calc Real.sqrt (3 / 10) * ω 0 * (Real.sqrt (3 / 10) * ω 1) =
            (Real.sqrt (3 / 10) * Real.sqrt (3 / 10)) * (ω 0 * ω 1) := by ring
      _ = (3 / 10) * (ω 0 * ω 1) := by rw [hsq]
  rw [hfun, integral_const_mul, ouPairMeasure_def,
    gaussian_integral_mul_eq (hasLaw_eval_multivariateGaussian _)
      (posSemidef_ouCov zero_le_one τ) 0 1,
    stationaryPairCov_zero_one, expAutocov_def]

/-! ### 5. Process 3: Difference of Squares of Independent OU Processes -/

/-- Stationary difference-of-squares disturbance `ζ₃(w₁, w₂) = √(3/40) * (w₁² - w₂²)` on the
product Gaussian space `(ℝ × ℝ, (gaussianReal 0 1).prod (gaussianReal 0 1))`. -/
noncomputable def diffSqDisturbance (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (3 / 40) * (p.1 ^ 2 - p.2 ^ 2)

theorem diffSqDisturbance_def (p : ℝ × ℝ) :
    diffSqDisturbance p = Real.sqrt (3 / 40) * (p.1 ^ 2 - p.2 ^ 2) := by rfl

/-- `4 × 4` block-diagonal covariance matrix for two independent unit-variance OU pairs
`(w₁(0), w₁(τ), w₂(0), w₂(τ))` each having lag correlation `r`. -/
def diffSqCov (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, r, 0, 0;
     r, 1, 0, 0;
     0, 0, 1, r;
     0, 0, r, 1]

theorem diffSqCov_def (r : ℝ) :
    diffSqCov r = !![1, r, 0, 0; r, 1, 0, 0; 0, 0, 1, r; 0, 0, r, 1] := by rfl

/-- For `|r| ≤ 1`, the `4 × 4` block-diagonal covariance matrix `diffSqCov r` is positive
semidefinite. -/
theorem posSemidef_diffSqCov {r : ℝ} (hr : |r| ≤ 1) : (diffSqCov r).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diffSqCov_def]
  · intro x
    have hle : -1 ≤ r ∧ r ≤ 1 := abs_le.mp hr
    have hsum : 0 ≤ 1 + r := by linarith
    have hdiff : 0 ≤ 1 - r := by linarith
    have hquad : star x ⬝ᵥ diffSqCov r *ᵥ x =
        ((1 + r) / 2) * (x 0 + x 1) ^ 2 + ((1 - r) / 2) * (x 0 - x 1) ^ 2 +
        ((1 + r) / 2) * (x 2 + x 3) ^ 2 + ((1 - r) / 2) * (x 2 - x 3) ^ 2 := by
      simp [diffSqCov_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [hquad]
    positivity

/-- Two-time joint law on `EuclideanSpace ℝ (Fin 4)` for `(w₁(0), w₁(τ), w₂(0), w₂(τ))` where
`w₁, w₂` are independent unit-variance OU processes of decay rate `1/2`. -/
noncomputable def diffSqPairMeasure (τ : ℝ) : Measure (EuclideanSpace ℝ (Fin 4)) :=
  multivariateGaussian 0 (diffSqCov (Real.exp (-|τ| / 2)))

theorem diffSqPairMeasure_def (τ : ℝ) :
    diffSqPairMeasure τ = multivariateGaussian 0 (diffSqCov (Real.exp (-|τ| / 2))) := by rfl

private lemma integrable_prod_pow_stdNormal (a b : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (integrable_pow_stdNormal a).mul_prod (integrable_pow_stdNormal b)

private lemma integrable_fst_pow_stdNormal (a : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ a) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  simpa using integrable_prod_pow_stdNormal a 0

private lemma integrable_snd_pow_stdNormal (b : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ b) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  simpa using integrable_prod_pow_stdNormal 0 b

private lemma integral_prod_pow_stdNormal (a b : ℕ) :
    (∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∫ x : ℝ, x ^ a ∂gaussianReal 0 1) * (∫ y : ℝ, y ^ b ∂gaussianReal 0 1) :=
  integral_prod_mul (fun x : ℝ ↦ x ^ a) (fun y : ℝ ↦ y ^ b)

private lemma integral_fst_pow_stdNormal (a : ℕ) :
    (∫ p : ℝ × ℝ, p.1 ^ a ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ x : ℝ, x ^ a ∂gaussianReal 0 1 := by
  simpa using integral_prod_pow_stdNormal a 0

private lemma integral_snd_pow_stdNormal (b : ℕ) :
    (∫ p : ℝ × ℝ, p.2 ^ b ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ y : ℝ, y ^ b ∂gaussianReal 0 1 := by
  simpa using integral_prod_pow_stdNormal 0 b

theorem diffSqDisturbance_mean :
    (∫ p : ℝ × ℝ, diffSqDisturbance p ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  simp only [diffSqDisturbance_def]
  rw [integral_const_mul,
    integral_sub (integrable_fst_pow_stdNormal 2) (integrable_snd_pow_stdNormal 2),
    integral_fst_pow_stdNormal, integral_snd_pow_stdNormal]
  ring

theorem diffSqDisturbance_var :
    (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      3 / 10 := by
  have hfun : (fun p : ℝ × ℝ ↦ (diffSqDisturbance p) ^ 2) =
      fun p ↦ (3 / 40 : ℝ) * (p.1 ^ 4 - 2 * (p.1 ^ 2 * p.2 ^ 2) + p.2 ^ 4) := by
    ext p; rw [diffSqDisturbance_def, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hfun, integral_const_mul, integral_sub_add (integrable_fst_pow_stdNormal 4)
      ((integrable_prod_pow_stdNormal 2 2).const_mul 2) (integrable_snd_pow_stdNormal 4),
    integral_const_mul, integral_fst_pow_stdNormal, integral_prod_pow_stdNormal,
    integral_snd_pow_stdNormal, integral_pow_four_stdNormal, integral_sq_stdNormal]
  norm_num

theorem diffSqDisturbance_thirdMoment :
    (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 3 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  have hfun : (fun p : ℝ × ℝ ↦ (diffSqDisturbance p) ^ 3) =
      fun p ↦ Real.sqrt (3 / 40) ^ 3 *
        (p.1 ^ 6 - 3 * (p.1 ^ 4 * p.2 ^ 2) + 3 * (p.1 ^ 2 * p.2 ^ 4) - p.2 ^ 6) := by
    ext p; rw [diffSqDisturbance_def, mul_pow]; ring
  rw [hfun, integral_const_mul, integral_sub_add_sub (integrable_fst_pow_stdNormal 6)
      ((integrable_prod_pow_stdNormal 4 2).const_mul 3)
      ((integrable_prod_pow_stdNormal 2 4).const_mul 3) (integrable_snd_pow_stdNormal 6),
    integral_const_mul, integral_const_mul, integral_fst_pow_stdNormal,
    integral_prod_pow_stdNormal, integral_prod_pow_stdNormal, integral_snd_pow_stdNormal,
    integral_pow_six_stdNormal, integral_pow_four_stdNormal, integral_sq_stdNormal]
  ring

theorem diffSqDisturbance_skewness :
    (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 3 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) /
      (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) ^ (3 / 2 : ℝ) = 0 := by
  rw [diffSqDisturbance_thirdMoment, zero_div]

theorem diffSqDisturbance_fourthMoment :
    (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 4 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      81 / 100 := by
  have hfun : (fun p : ℝ × ℝ ↦ (diffSqDisturbance p) ^ 4) =
      fun p ↦ (9 / 1600 : ℝ) *
        (p.1 ^ 8 - 4 * (p.1 ^ 6 * p.2 ^ 2) + 6 * (p.1 ^ 4 * p.2 ^ 4) -
          4 * (p.1 ^ 2 * p.2 ^ 6) + p.2 ^ 8) := by
    ext p
    have hsq : Real.sqrt (3 / 40) ^ 2 = 3 / 40 := Real.sq_sqrt (by norm_num)
    rw [diffSqDisturbance_def, mul_pow]
    calc Real.sqrt (3 / 40) ^ 4 * (p.1 ^ 2 - p.2 ^ 2) ^ 4 =
            (Real.sqrt (3 / 40) ^ 2) ^ 2 * (p.1 ^ 2 - p.2 ^ 2) ^ 4 := by ring
      _ = (9 / 1600 : ℝ) * (p.1 ^ 8 - 4 * (p.1 ^ 6 * p.2 ^ 2) +
            6 * (p.1 ^ 4 * p.2 ^ 4) - 4 * (p.1 ^ 2 * p.2 ^ 6) + p.2 ^ 8) := by rw [hsq]; ring
  rw [hfun, integral_const_mul, integral_sub_add_sub_add (integrable_fst_pow_stdNormal 8)
      ((integrable_prod_pow_stdNormal 6 2).const_mul 4)
      ((integrable_prod_pow_stdNormal 4 4).const_mul 6)
      ((integrable_prod_pow_stdNormal 2 6).const_mul 4) (integrable_snd_pow_stdNormal 8),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_fst_pow_stdNormal,
    integral_prod_pow_stdNormal, integral_prod_pow_stdNormal, integral_prod_pow_stdNormal,
    integral_snd_pow_stdNormal, integral_pow_eight_stdNormal, integral_pow_six_stdNormal,
    integral_pow_four_stdNormal, integral_sq_stdNormal]
  norm_num

theorem diffSqDisturbance_excessKurtosis :
    (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 4 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) /
      (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) ^ 2 - 3 = 6 := by
  rw [diffSqDisturbance_fourthMoment, diffSqDisturbance_var]
  norm_num

theorem diffSqDisturbance_var_sq :
    (∫ p : ℝ × ℝ, ((diffSqDisturbance p) ^ 2 - 3 / 10) ^ 2
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = 72 / 100 := by
  have hfun : (fun p : ℝ × ℝ ↦ ((diffSqDisturbance p) ^ 2 - 3 / 10) ^ 2) =
      fun p ↦ (diffSqDisturbance p) ^ 4 - (6 / 10 : ℝ) * (diffSqDisturbance p) ^ 2 +
        (9 / 100 : ℝ) := by
    ext p; ring
  have h4 : Integrable (fun p : ℝ × ℝ ↦ (diffSqDisturbance p) ^ 4)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have heq : (fun p : ℝ × ℝ ↦ (diffSqDisturbance p) ^ 4) =
        fun p ↦ (9 / 1600 : ℝ) *
          (p.1 ^ 8 - 4 * (p.1 ^ 6 * p.2 ^ 2) + 6 * (p.1 ^ 4 * p.2 ^ 4) -
            4 * (p.1 ^ 2 * p.2 ^ 6) + p.2 ^ 8) := by
      ext p
      have hsq : Real.sqrt (3 / 40) ^ 2 = 3 / 40 := Real.sq_sqrt (by norm_num)
      rw [diffSqDisturbance_def, mul_pow]
      calc Real.sqrt (3 / 40) ^ 4 * (p.1 ^ 2 - p.2 ^ 2) ^ 4 =
              (Real.sqrt (3 / 40) ^ 2) ^ 2 * (p.1 ^ 2 - p.2 ^ 2) ^ 4 := by ring
        _ = (9 / 1600 : ℝ) * (p.1 ^ 8 - 4 * (p.1 ^ 6 * p.2 ^ 2) +
              6 * (p.1 ^ 4 * p.2 ^ 4) - 4 * (p.1 ^ 2 * p.2 ^ 6) + p.2 ^ 8) := by rw [hsq]; ring
    rw [heq]
    exact (((((integrable_fst_pow_stdNormal 8).sub
      ((integrable_prod_pow_stdNormal 6 2).const_mul 4)).add
      ((integrable_prod_pow_stdNormal 4 4).const_mul 6)).sub
      ((integrable_prod_pow_stdNormal 2 6).const_mul 4)).add
      (integrable_snd_pow_stdNormal 8)).const_mul _
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (6 / 10 : ℝ) * (diffSqDisturbance p) ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have heq : (fun p : ℝ × ℝ ↦ (6 / 10 : ℝ) * (diffSqDisturbance p) ^ 2) =
        fun p ↦ (9 / 200 : ℝ) * (p.1 ^ 4 - 2 * (p.1 ^ 2 * p.2 ^ 2) + p.2 ^ 4) := by
      ext p; rw [diffSqDisturbance_def, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [heq]
    exact (((integrable_fst_pow_stdNormal 4).sub
      ((integrable_prod_pow_stdNormal 2 2).const_mul 2)).add
      (integrable_snd_pow_stdNormal 4)).const_mul _
  rw [hfun, integral_sub_add h4 h2 (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul, diffSqDisturbance_fourthMoment, diffSqDisturbance_var]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  norm_num

/-- Two-time autocovariance of the difference-of-squares disturbance driven by two independent
unit-variance OU processes of decay rate `1/2`: `Cov(ζ₃(0), ζ₃(τ)) = (3/10) e^{-|τ|}`. -/
theorem diffSqDisturbance_autocov (τ : ℝ) :
    (∫ ω : EuclideanSpace ℝ (Fin 4),
      diffSqDisturbance (ω 0, ω 2) * diffSqDisturbance (ω 1, ω 3)
      ∂diffSqPairMeasure τ) = expAutocov (3 / 10) 1 τ := by
  have hS : (diffSqCov (Real.exp (-|τ| / 2))).PosSemidef := by
    refine posSemidef_diffSqCov ?_
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [abs_nonneg τ]
  have hX := hasLaw_eval_multivariateGaussian (diffSqCov (Real.exp (-|τ| / 2)))
  have hfun : (fun ω : EuclideanSpace ℝ (Fin 4) ↦
      diffSqDisturbance (ω 0, ω 2) * diffSqDisturbance (ω 1, ω 3)) =
      fun ω ↦ (3 / 40 : ℝ) *
        ((ω 0) ^ 2 * (ω 1) ^ 2 - (ω 0) ^ 2 * (ω 3) ^ 2 -
          (ω 2) ^ 2 * (ω 1) ^ 2 + (ω 2) ^ 2 * (ω 3) ^ 2) := by
    ext ω
    have hsq : Real.sqrt (3 / 40) * Real.sqrt (3 / 40) = 3 / 40 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [diffSqDisturbance_def]
    calc Real.sqrt (3 / 40) * (ω 0 ^ 2 - ω 2 ^ 2) * (Real.sqrt (3 / 40) * (ω 1 ^ 2 - ω 3 ^ 2)) =
            (Real.sqrt (3 / 40) * Real.sqrt (3 / 40)) *
              ((ω 0 ^ 2 - ω 2 ^ 2) * (ω 1 ^ 2 - ω 3 ^ 2)) := by ring
      _ = (3 / 40) * ((ω 0) ^ 2 * (ω 1) ^ 2 - (ω 0) ^ 2 * (ω 3) ^ 2 -
            (ω 2) ^ 2 * (ω 1) ^ 2 + (ω 2) ^ 2 * (ω 3) ^ 2) := by rw [hsq]; ring
  have hint : ∀ i j : Fin 4,
      Integrable (fun ω : EuclideanSpace ℝ (Fin 4) ↦ (ω i) ^ 2 * (ω j) ^ 2)
        (multivariateGaussian 0 (diffSqCov (Real.exp (-|τ| / 2)))) := fun i j ↦ by
    have heq : (fun ω : EuclideanSpace ℝ (Fin 4) ↦ (ω i) ^ 2 * (ω j) ^ 2) =
        fun ω ↦ ω i * ω i * ω j * ω j := by ext ω; ring
    rw [heq]; exact gaussian_integrable_mul_four hX i i j j
  rw [diffSqPairMeasure_def, hfun, integral_const_mul,
    integral_sub_sub_add (hint 0 1) (hint 0 3) (hint 2 1) (hint 2 3),
    gaussian_integral_sq_mul_sq_eq hX hS 0 1, gaussian_integral_sq_mul_sq_eq hX hS 0 3,
    gaussian_integral_sq_mul_sq_eq hX hS 2 1, gaussian_integral_sq_mul_sq_eq hX hS 2 3]
  simp only [diffSqCov_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [expAutocov_def]
  have hexp : Real.exp (-|τ| / 2) ^ 2 = Real.exp (-1 * |τ|) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  linear_combination (3 / 10 : ℝ) * hexp

/-! ### 6. Process 4: Centred Squared OU Disturbance -/

/-- Stationary centred squared-OU disturbance `ζ₄(w) = √(3/20) * (w² - 1)` on
`(ℝ, gaussianReal 0 1)`. -/
noncomputable def sqOUDisturbance (w : ℝ) : ℝ :=
  Real.sqrt (3 / 20) * (w ^ 2 - 1)

theorem sqOUDisturbance_def (w : ℝ) :
    sqOUDisturbance w = Real.sqrt (3 / 20) * (w ^ 2 - 1) := by rfl

theorem sqOUDisturbance_mean :
    (∫ w, sqOUDisturbance w ∂gaussianReal 0 1) = 0 := by
  simp only [sqOUDisturbance_def]
  rw [integral_const_mul, integral_sub (integrable_pow_stdNormal 2) (integrable_const _),
    integral_sq_stdNormal, integral_const, smul_eq_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self, mul_zero]

theorem sqOUDisturbance_var :
    (∫ w, (sqOUDisturbance w) ^ 2 ∂gaussianReal 0 1) = 3 / 10 := by
  have hfun : (fun w : ℝ ↦ (sqOUDisturbance w) ^ 2) =
      fun w ↦ (3 / 20 : ℝ) * (w ^ 4 - 2 * w ^ 2 + 1) := by
    ext w; rw [sqOUDisturbance_def, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hfun, integral_const_mul, integral_sub_add (integrable_pow_stdNormal 4)
      ((integrable_pow_stdNormal 2).const_mul 2) (integrable_const 1),
    integral_const_mul, integral_const, smul_eq_mul,
    integral_pow_four_stdNormal, integral_sq_stdNormal]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  norm_num

theorem sqOUDisturbance_thirdMoment :
    (∫ w, (sqOUDisturbance w) ^ 3 ∂gaussianReal 0 1) = Real.sqrt (3 / 20) ^ 3 * 8 := by
  have hfun : (fun w : ℝ ↦ (sqOUDisturbance w) ^ 3) =
      fun w ↦ Real.sqrt (3 / 20) ^ 3 * (w ^ 6 - 3 * w ^ 4 + 3 * w ^ 2 - 1) := by
    ext w; rw [sqOUDisturbance_def, mul_pow]; ring
  rw [hfun, integral_const_mul, integral_sub_add_sub (integrable_pow_stdNormal 6)
      ((integrable_pow_stdNormal 4).const_mul 3) ((integrable_pow_stdNormal 2).const_mul 3)
      (integrable_const 1),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
    integral_pow_six_stdNormal, integral_pow_four_stdNormal, integral_sq_stdNormal]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  ring

theorem sqOUDisturbance_skewness :
    (∫ w, (sqOUDisturbance w) ^ 3 ∂gaussianReal 0 1) /
      (∫ w, (sqOUDisturbance w) ^ 2 ∂gaussianReal 0 1) ^ (3 / 2 : ℝ) = Real.sqrt 8 := by
  rw [sqOUDisturbance_thirdMoment, sqOUDisturbance_var,
    rpow_three_halves_eq_sqrt_cube (by norm_num)]
  have hratio : Real.sqrt (3 / 10) = Real.sqrt 2 * Real.sqrt (3 / 20) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs320 : Real.sqrt (3 / 20) ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hratio, mul_pow, hs8]
  field_simp [hs320, hs2]
  calc (8 : ℝ) = 2 * (Real.sqrt 2 ^ 2) ^ 2 := by rw [hs2_sq]; norm_num
    _ = Real.sqrt 2 ^ 4 * 2 := by ring

theorem sqOUDisturbance_fourthMoment :
    (∫ w, (sqOUDisturbance w) ^ 4 ∂gaussianReal 0 1) = 135 / 100 := by
  have hfun : (fun w : ℝ ↦ (sqOUDisturbance w) ^ 4) =
      fun w ↦ (9 / 400 : ℝ) * (w ^ 8 - 4 * w ^ 6 + 6 * w ^ 4 - 4 * w ^ 2 + 1) := by
    ext w
    have hsq : Real.sqrt (3 / 20) ^ 2 = 3 / 20 := Real.sq_sqrt (by norm_num)
    rw [sqOUDisturbance_def, mul_pow]
    calc Real.sqrt (3 / 20) ^ 4 * (w ^ 2 - 1) ^ 4 =
            (Real.sqrt (3 / 20) ^ 2) ^ 2 * (w ^ 2 - 1) ^ 4 := by ring
      _ = (9 / 400 : ℝ) * (w ^ 8 - 4 * w ^ 6 + 6 * w ^ 4 - 4 * w ^ 2 + 1) := by rw [hsq]; ring
  rw [hfun, integral_const_mul, integral_sub_add_sub_add (integrable_pow_stdNormal 8)
      ((integrable_pow_stdNormal 6).const_mul 4) ((integrable_pow_stdNormal 4).const_mul 6)
      ((integrable_pow_stdNormal 2).const_mul 4) (integrable_const 1),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
    integral_pow_eight_stdNormal, integral_pow_six_stdNormal, integral_pow_four_stdNormal,
    integral_sq_stdNormal]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  norm_num

theorem sqOUDisturbance_excessKurtosis :
    (∫ w, (sqOUDisturbance w) ^ 4 ∂gaussianReal 0 1) /
      (∫ w, (sqOUDisturbance w) ^ 2 ∂gaussianReal 0 1) ^ 2 - 3 = 12 := by
  rw [sqOUDisturbance_fourthMoment, sqOUDisturbance_var]
  norm_num

theorem sqOUDisturbance_var_sq :
    (∫ w, ((sqOUDisturbance w) ^ 2 - 3 / 10) ^ 2 ∂gaussianReal 0 1) = 126 / 100 := by
  have hfun : (fun w : ℝ ↦ ((sqOUDisturbance w) ^ 2 - 3 / 10) ^ 2) =
      fun w ↦ (sqOUDisturbance w) ^ 4 - (6 / 10 : ℝ) * (sqOUDisturbance w) ^ 2 +
        (9 / 100 : ℝ) := by
    ext w; ring
  have h4 : Integrable (fun w : ℝ ↦ (sqOUDisturbance w) ^ 4) (gaussianReal 0 1) := by
    have heq : (fun w : ℝ ↦ (sqOUDisturbance w) ^ 4) =
        fun w ↦ (9 / 400 : ℝ) * (w ^ 8 - 4 * w ^ 6 + 6 * w ^ 4 - 4 * w ^ 2 + 1) := by
      ext w
      have hsq : Real.sqrt (3 / 20) ^ 2 = 3 / 20 := Real.sq_sqrt (by norm_num)
      rw [sqOUDisturbance_def, mul_pow]
      calc Real.sqrt (3 / 20) ^ 4 * (w ^ 2 - 1) ^ 4 =
              (Real.sqrt (3 / 20) ^ 2) ^ 2 * (w ^ 2 - 1) ^ 4 := by ring
        _ = (9 / 400 : ℝ) * (w ^ 8 - 4 * w ^ 6 + 6 * w ^ 4 - 4 * w ^ 2 + 1) := by rw [hsq]; ring
    rw [heq]
    exact (((((integrable_pow_stdNormal 8).sub ((integrable_pow_stdNormal 6).const_mul 4)).add
      ((integrable_pow_stdNormal 4).const_mul 6)).sub
      ((integrable_pow_stdNormal 2).const_mul 4)).add (integrable_const 1)).const_mul _
  have h2 : Integrable (fun w : ℝ ↦ (6 / 10 : ℝ) * (sqOUDisturbance w) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun w : ℝ ↦ (6 / 10 : ℝ) * (sqOUDisturbance w) ^ 2) =
        fun w ↦ (9 / 100 : ℝ) * (w ^ 4 - 2 * w ^ 2 + 1) := by
      ext w; rw [sqOUDisturbance_def, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [heq]
    exact (((integrable_pow_stdNormal 4).sub ((integrable_pow_stdNormal 2).const_mul 2)).add
      (integrable_const 1)).const_mul _
  rw [hfun, integral_sub_add h4 h2 (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul, sqOUDisturbance_fourthMoment, sqOUDisturbance_var]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  norm_num

/-- Two-time autocovariance of the centred squared-OU disturbance driven by a unit-variance OU
process of decay rate `1/2`: `Cov(ζ₄(0), ζ₄(τ)) = (3/10) e^{-|τ|}`. -/
theorem sqOUDisturbance_autocov (τ : ℝ) :
    (∫ ω : EuclideanSpace ℝ (Fin 2), sqOUDisturbance (ω 0) * sqOUDisturbance (ω 1)
      ∂ouPairMeasure (1 / 2) τ) = expAutocov (3 / 10) 1 τ := by
  have hfun : (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      sqOUDisturbance (ω 0) * sqOUDisturbance (ω 1)) =
      fun ω ↦ (3 / 20 : ℝ) * (((ω 0) ^ 2 - 1) * ((ω 1) ^ 2 - 1)) := by
    ext ω
    have hsq : Real.sqrt (3 / 20) * Real.sqrt (3 / 20) = 3 / 20 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [sqOUDisturbance_def]
    calc Real.sqrt (3 / 20) * (ω 0 ^ 2 - 1) * (Real.sqrt (3 / 20) * (ω 1 ^ 2 - 1)) =
            (Real.sqrt (3 / 20) * Real.sqrt (3 / 20)) * ((ω 0 ^ 2 - 1) * (ω 1 ^ 2 - 1)) := by ring
      _ = (3 / 20) * ((ω 0 ^ 2 - 1) * (ω 1 ^ 2 - 1)) := by rw [hsq]
  have hcov := gaussian_cov_sq_eq_two_mul_sq
    (hasLaw_eval_multivariateGaussian (stationaryPairCov 1 (Real.exp (-(1 / 2) * |τ|))))
    (posSemidef_ouCov (by norm_num) τ) 0 1
  simp only [stationaryPairCov_zero_zero, stationaryPairCov_one_one,
    stationaryPairCov_zero_one] at hcov
  rw [hfun, integral_const_mul, ouPairMeasure_def, hcov, expAutocov_def]
  have hexp : Real.exp (-(1 / 2) * |τ|) ^ 2 = Real.exp (-1 * |τ|) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  linear_combination (3 / 10 : ℝ) * hexp

/-! ### 7. Process 5: Symmetrised Squared OU Disturbance -/

/-- Stationary symmetrised squared-OU disturbance `ζ₅(s, w) = s * √(3/20) * (w² - 1)` on the
product space `(ℝ × ℝ, rademacherMeasure.prod (gaussianReal 0 1))`. -/
noncomputable def symSqOUDisturbance (p : ℝ × ℝ) : ℝ :=
  p.1 * sqOUDisturbance p.2

theorem symSqOUDisturbance_def (p : ℝ × ℝ) :
    symSqOUDisturbance p = p.1 * sqOUDisturbance p.2 := by rfl

/-- Two-time joint law on `(ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)` for the symmetrised squared-OU
process with independent telegraph sign process of switching rate `1/100` and unit-variance OU
driver of decay rate `1/2`. -/
noncomputable def symSqOUPairMeasure (τ : ℝ) :
    Measure ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  (telegraphPairMeasure (1 / 100) τ).prod (ouPairMeasure (1 / 2) τ)

theorem symSqOUPairMeasure_def (τ : ℝ) :
    symSqOUPairMeasure τ =
      (telegraphPairMeasure (1 / 100) τ).prod (ouPairMeasure (1 / 2) τ) := by rfl

/-- Every odd moment of the symmetrised squared-OU disturbance vanishes identically. -/
theorem symSqOUDisturbance_odd_moment_eq_zero (k : ℕ) :
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ (2 * k + 1)
      ∂rademacherMeasure.prod (gaussianReal 0 1)) = 0 := by
  have hfun : (fun p : ℝ × ℝ ↦ (symSqOUDisturbance p) ^ (2 * k + 1)) =
      fun p ↦ p.1 ^ (2 * k + 1) * (sqOUDisturbance p.2) ^ (2 * k + 1) := by
    ext p; rw [symSqOUDisturbance_def, mul_pow]
  rw [hfun,
    integral_prod_mul (fun s : ℝ ↦ s ^ (2 * k + 1)) (fun w : ℝ ↦ (sqOUDisturbance w) ^ (2 * k + 1)),
    integral_pow_rademacherMeasure]
  have hnot : ¬ Even (2 * k + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), zero_mul]

/-- Every even moment of the symmetrised squared-OU disturbance equals the corresponding even
moment of the centred squared-OU disturbance. -/
theorem symSqOUDisturbance_even_moment_eq (k : ℕ) :
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ (2 * k)
      ∂rademacherMeasure.prod (gaussianReal 0 1)) =
      (∫ w : ℝ, (sqOUDisturbance w) ^ (2 * k) ∂gaussianReal 0 1) := by
  have hfun : (fun p : ℝ × ℝ ↦ (symSqOUDisturbance p) ^ (2 * k)) =
      fun p ↦ p.1 ^ (2 * k) * (sqOUDisturbance p.2) ^ (2 * k) := by
    ext p; rw [symSqOUDisturbance_def, mul_pow]
  rw [hfun,
    integral_prod_mul (fun s : ℝ ↦ s ^ (2 * k)) (fun w : ℝ ↦ (sqOUDisturbance w) ^ (2 * k)),
    integral_pow_rademacherMeasure,
    ite_eq_left_iff.mpr (fun h ↦ (h (even_two_mul k)).elim), one_mul]

theorem symSqOUDisturbance_mean :
    (∫ p : ℝ × ℝ, symSqOUDisturbance p ∂rademacherMeasure.prod (gaussianReal 0 1)) = 0 := by
  simpa using symSqOUDisturbance_odd_moment_eq_zero 0

theorem symSqOUDisturbance_var :
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 2 ∂rademacherMeasure.prod (gaussianReal 0 1)) =
      3 / 10 := by
  simpa using (symSqOUDisturbance_even_moment_eq 1).trans sqOUDisturbance_var

theorem symSqOUDisturbance_thirdMoment :
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 3 ∂rademacherMeasure.prod (gaussianReal 0 1)) = 0 := by
  simpa using symSqOUDisturbance_odd_moment_eq_zero 1

theorem symSqOUDisturbance_skewness :
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 3 ∂rademacherMeasure.prod (gaussianReal 0 1)) /
      (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 2
        ∂rademacherMeasure.prod (gaussianReal 0 1)) ^ (3 / 2 : ℝ) = 0 := by
  rw [symSqOUDisturbance_thirdMoment, zero_div]

theorem symSqOUDisturbance_fourthMoment :
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 4 ∂rademacherMeasure.prod (gaussianReal 0 1)) =
      135 / 100 := by
  simpa using (symSqOUDisturbance_even_moment_eq 2).trans sqOUDisturbance_fourthMoment

theorem symSqOUDisturbance_excessKurtosis :
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 4 ∂rademacherMeasure.prod (gaussianReal 0 1)) /
      (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 2
        ∂rademacherMeasure.prod (gaussianReal 0 1)) ^ 2 - 3 = 12 := by
  rw [symSqOUDisturbance_fourthMoment, symSqOUDisturbance_var]
  norm_num

theorem symSqOUDisturbance_var_sq :
    (∫ p : ℝ × ℝ, ((symSqOUDisturbance p) ^ 2 - 3 / 10) ^ 2
      ∂rademacherMeasure.prod (gaussianReal 0 1)) = 126 / 100 := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂rademacherMeasure.prod (gaussianReal 0 1),
      ((symSqOUDisturbance p) ^ 2 - 3 / 10) ^ 2 =
        (1 : ℝ) * ((sqOUDisturbance p.2) ^ 2 - 3 / 10) ^ 2 := by
    have hrad : ∀ᵐ s : ℝ ∂rademacherMeasure, s = 1 ∨ s = -1 :=
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (Measure.map_id (μ := rademacherMeasure))
    have hprod : ∀ᵐ p : ℝ × ℝ ∂rademacherMeasure.prod (gaussianReal 0 1),
        p.1 = 1 ∨ p.1 = -1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hrad
    filter_upwards [hprod] with p hp
    rcases hp with h | h <;> simp [symSqOUDisturbance_def, h]
  rw [integral_congr_ae hae,
    integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun w : ℝ ↦ ((sqOUDisturbance w) ^ 2 - 3 / 10) ^ 2),
    integral_const, smul_eq_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  exact sqOUDisturbance_var_sq

/-- Two-time autocovariance of the symmetrised squared-OU disturbance with independent sign
switching rate `1/100`: `Cov(ζ₅(0), ζ₅(τ)) = (3/10) e^{-(51/50) |τ|}`. -/
theorem symSqOUDisturbance_autocov (τ : ℝ) :
    (∫ p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2),
      symSqOUDisturbance (p.1.1, p.2 0) * symSqOUDisturbance (p.1.2, p.2 1)
      ∂symSqOUPairMeasure τ) = expAutocov (3 / 10) (51 / 50) τ := by
  have hprob : IsProbabilityMeasure (telegraphPairMeasure (1 / 100) τ) :=
    isProbabilityMeasure_telegraphPairMeasure (by norm_num) τ
  have hou : IsProbabilityMeasure (ouPairMeasure (1 / 2) τ) := by
    rw [ouPairMeasure_def]; infer_instance
  have hfun : (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      symSqOUDisturbance (p.1.1, p.2 0) * symSqOUDisturbance (p.1.2, p.2 1)) =
      fun p ↦ (p.1.1 * p.1.2) * (sqOUDisturbance (p.2 0) * sqOUDisturbance (p.2 1)) := by
    ext p; simp only [symSqOUDisturbance_def]; ring
  rw [symSqOUPairMeasure_def, hfun,
    integral_prod_mul (fun q : ℝ × ℝ ↦ q.1 * q.2)
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ sqOUDisturbance (ω 0) * sqOUDisturbance (ω 1)),
    telegraphPairMeasure_sign_cov (by norm_num) τ, sqOUDisturbance_autocov τ,
    expAutocov_def, expAutocov_def]
  have hexp : Real.exp (-2 * (1 / 100) * |τ|) * Real.exp (-1 * |τ|) =
      Real.exp (-(51 / 50) * |τ|) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (3 / 10 : ℝ) * hexp

/-- For all lags `τ ∈ [0, 1]` (up to the disturbance correlation time `1`), the relative
autocovariance deviation of Process 5 from Process 4 is `1 - e^{-τ/50} ≤ 1/50` (`2%`). -/
theorem symSqOUDisturbance_autocov_rel_err_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    |expAutocov (3 / 10) (51 / 50) τ - expAutocov (3 / 10) 1 τ| /
        expAutocov (3 / 10) 1 τ = 1 - Real.exp (-τ / 50) ∧
      |expAutocov (3 / 10) (51 / 50) τ - expAutocov (3 / 10) 1 τ| /
        expAutocov (3 / 10) 1 τ ≤ 1 / 50 := by
  have hfactor : expAutocov (3 / 10) (51 / 50) τ =
      expAutocov (3 / 10) 1 τ * Real.exp (-τ / 50) := by
    rw [expAutocov_def, expAutocov_def, abs_of_nonneg hτ0, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hpos : 0 < expAutocov (3 / 10) 1 τ := by rw [expAutocov_def]; positivity
  have hle : Real.exp (-τ / 50) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have heq : |expAutocov (3 / 10) (51 / 50) τ - expAutocov (3 / 10) 1 τ| /
      expAutocov (3 / 10) 1 τ = 1 - Real.exp (-τ / 50) := by
    rw [hfactor, show expAutocov (3 / 10) 1 τ * Real.exp (-τ / 50) - expAutocov (3 / 10) 1 τ =
      -(expAutocov (3 / 10) 1 τ * (1 - Real.exp (-τ / 50))) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hpos.le (by linarith)), mul_div_cancel_left₀ _ hpos.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlb : -τ / 50 + 1 ≤ Real.exp (-τ / 50) := Real.add_one_le_exp (-τ / 50)
  linarith

/-! ### 8. Comparison Summaries Across the Five Disturbance Processes -/

/-- Processes 1–4 share the exact same two-time autocovariance `C(τ) = (3/10) e^{-|τ|}` for every
lag `τ : ℝ` (equal to `(3/10) e^{-τ}` for `τ ≥ 0`), and all five processes share the identical
zero-lag variance `C(0) = 3/10`. -/
theorem five_processes_iso_autocovariance (τ : ℝ) :
    (∫ p : ℝ × ℝ, telegraphDisturbance p.1 * telegraphDisturbance p.2
      ∂telegraphPairMeasure (1 / 2) τ) = expAutocov (3 / 10) 1 τ ∧
    (∫ ω : EuclideanSpace ℝ (Fin 2), ouDisturbance (ω 0) * ouDisturbance (ω 1)
      ∂ouPairMeasure 1 τ) = expAutocov (3 / 10) 1 τ ∧
    (∫ ω : EuclideanSpace ℝ (Fin 4),
      diffSqDisturbance (ω 0, ω 2) * diffSqDisturbance (ω 1, ω 3)
      ∂diffSqPairMeasure τ) = expAutocov (3 / 10) 1 τ ∧
    (∫ ω : EuclideanSpace ℝ (Fin 2), sqOUDisturbance (ω 0) * sqOUDisturbance (ω 1)
      ∂ouPairMeasure (1 / 2) τ) = expAutocov (3 / 10) 1 τ ∧
    (∫ s, (telegraphDisturbance s) ^ 2 ∂rademacherMeasure) = 3 / 10 ∧
    (∫ w, (ouDisturbance w) ^ 2 ∂gaussianReal 0 1) = 3 / 10 ∧
    (∫ p : ℝ × ℝ, (diffSqDisturbance p) ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      3 / 10 ∧
    (∫ w, (sqOUDisturbance w) ^ 2 ∂gaussianReal 0 1) = 3 / 10 ∧
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 2 ∂rademacherMeasure.prod (gaussianReal 0 1)) =
      3 / 10 :=
  ⟨telegraphDisturbance_autocov τ, ouDisturbance_autocov τ, diffSqDisturbance_autocov τ,
    sqOUDisturbance_autocov τ, telegraphDisturbance_var, ouDisturbance_var, diffSqDisturbance_var,
    sqOUDisturbance_var, symSqOUDisturbance_var⟩

/-- Strict ordering of the squared-disturbance variance `Var(ζ²)` across Processes 1–4
(`0 < 0.18 < 0.72 < 1.26`) and exact equality between Processes 4 and 5 (`1.26 = 1.26`). -/
theorem five_processes_var_sq_ordering :
    (∫ s, ((telegraphDisturbance s) ^ 2 - 3 / 10) ^ 2 ∂rademacherMeasure) <
      (∫ w, ((ouDisturbance w) ^ 2 - 3 / 10) ^ 2 ∂gaussianReal 0 1) ∧
    (∫ w, ((ouDisturbance w) ^ 2 - 3 / 10) ^ 2 ∂gaussianReal 0 1) <
      (∫ p : ℝ × ℝ, ((diffSqDisturbance p) ^ 2 - 3 / 10) ^ 2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    (∫ p : ℝ × ℝ, ((diffSqDisturbance p) ^ 2 - 3 / 10) ^ 2
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) <
      (∫ w, ((sqOUDisturbance w) ^ 2 - 3 / 10) ^ 2 ∂gaussianReal 0 1) ∧
    (∫ w, ((sqOUDisturbance w) ^ 2 - 3 / 10) ^ 2 ∂gaussianReal 0 1) =
      (∫ p : ℝ × ℝ, ((symSqOUDisturbance p) ^ 2 - 3 / 10) ^ 2
        ∂rademacherMeasure.prod (gaussianReal 0 1)) := by
  rw [telegraphDisturbance_var_sq, ouDisturbance_var_sq, diffSqDisturbance_var_sq,
    sqOUDisturbance_var_sq, symSqOUDisturbance_var_sq]
  norm_num

/-- Matched pair (Processes 4 and 5): identical variance `3/10` and identical `Var(ζ²) = 126/100`
(and identical even moments), while Process 4 has strictly positive skewness `√8` and Process 5
has skewness `0` with all odd moments zero. -/
theorem matched_pair_same_even_distinct_odd :
    (∫ w, (sqOUDisturbance w) ^ 2 ∂gaussianReal 0 1) =
      (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 2 ∂rademacherMeasure.prod (gaussianReal 0 1)) ∧
    (∫ w, ((sqOUDisturbance w) ^ 2 - 3 / 10) ^ 2 ∂gaussianReal 0 1) =
      (∫ p : ℝ × ℝ, ((symSqOUDisturbance p) ^ 2 - 3 / 10) ^ 2
        ∂rademacherMeasure.prod (gaussianReal 0 1)) ∧
    0 < (∫ w, (sqOUDisturbance w) ^ 3 ∂gaussianReal 0 1) /
      (∫ w, (sqOUDisturbance w) ^ 2 ∂gaussianReal 0 1) ^ (3 / 2 : ℝ) ∧
    (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 3 ∂rademacherMeasure.prod (gaussianReal 0 1)) /
      (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ 2
        ∂rademacherMeasure.prod (gaussianReal 0 1)) ^ (3 / 2 : ℝ) = 0 ∧
    ∀ k : ℕ, (∫ p : ℝ × ℝ, (symSqOUDisturbance p) ^ (2 * k + 1)
      ∂rademacherMeasure.prod (gaussianReal 0 1)) = 0 := by
  refine ⟨?_, ?_, ?_, symSqOUDisturbance_skewness, symSqOUDisturbance_odd_moment_eq_zero⟩
  · rw [sqOUDisturbance_var, symSqOUDisturbance_var]
  · rw [sqOUDisturbance_var_sq, symSqOUDisturbance_var_sq]
  · rw [sqOUDisturbance_skewness]; positivity

/-! ### 9. Power-Law Gaussian Autocovariance (Section 6.2) -/

/-- Power-law autocovariance `C(τ) = C₀ (1 + |τ|)^{-3/2}` tested in Section 6.2 as a Gaussian
kernel outside every finite-component exponential family. -/
noncomputable def powerLawAutocov (C₀ τ : ℝ) : ℝ :=
  C₀ * (1 + |τ|) ^ (-(3 / 2 : ℝ))

theorem powerLawAutocov_def (C₀ τ : ℝ) :
    powerLawAutocov C₀ τ = C₀ * (1 + |τ|) ^ (-(3 / 2 : ℝ)) := by rfl

@[simp]
theorem powerLawAutocov_zero (C₀ : ℝ) : powerLawAutocov C₀ 0 = C₀ := by
  simp [powerLawAutocov_def]

@[simp]
theorem powerLawAutocov_neg (C₀ τ : ℝ) : powerLawAutocov C₀ (-τ) = powerLawAutocov C₀ τ := by
  simp [powerLawAutocov_def]

/-- For `0 ≤ C₀`, the power-law autocovariance `powerLawAutocov C₀` satisfies
`IsMSContinuousAutocov`, so Theorem 3 and Corollary 2 (`DeployedCost`) apply directly to it. -/
theorem isMSContinuousAutocov_powerLawAutocov {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    IsMSContinuousAutocov (powerLawAutocov C₀) where
  nonneg_zero := by simpa using hC₀
  even := powerLawAutocov_neg C₀
  abs_le_zero τ := by
    rw [powerLawAutocov_zero, powerLawAutocov_def]
    have hbase : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
    have hpos : 0 < (1 + |τ|) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hle : (1 + |τ|) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hbase (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [abs_mul, abs_of_nonneg hC₀, abs_of_pos hpos]
    exact mul_le_of_le_one_right hC₀ hle
  continuous_autocov :=
    continuous_const.mul ((continuous_const.add continuous_abs).rpow_const fun τ ↦
      Or.inl (by simp only [Pi.add_apply]; linarith [abs_nonneg τ]))

/-- Direct application of Theorem 3 (`tendsto_deployedCost`) to the power-law autocovariance
`C(τ) = C₀ (1 + |τ|)^{-3/2}`: for any `C₀ ≥ 0`, `q, r : ℝ`, and `κ ∈ (0, 2)`, the deployed cost
converges to `r C₀` as `h → 0⁺`. -/
theorem tendsto_deployedCost_powerLawAutocov {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (q r : ℝ)
    {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ deployedCost (powerLawAutocov C₀) q r κ h) (𝓝[>] 0) (𝓝 (r * C₀)) := by
  simpa [powerLawAutocov_zero] using
    tendsto_deployedCost (isMSContinuousAutocov_powerLawAutocov hC₀) q r hκ

/-- For any `C₀ > 0`, the power-law autocovariance `C(τ) = C₀ (1 + |τ|)^{-3/2}` lies strictly
outside every finite-component exponential kernel family `∑_{i ∈ s} c_i e^{-γ_i τ}` with
strictly positive decay rates `γ_i > 0`. -/
theorem powerLawAutocov_ne_memoryKernel {ι : Type*} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (s : Finset ι) (c γ : ι → ℝ) (hγ : ∀ i ∈ s, 0 < γ i) :
    ∃ τ ≥ 0, powerLawAutocov C₀ τ ≠ memoryKernel s c γ τ := by
  by_contra! heq
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 := heq 0 (le_refl 0)
    rw [powerLawAutocov_zero, memoryKernel_def, Finset.sum_empty] at h0
    linarith
  · set γ_min := s.inf' hs γ
    have hγ_min : 0 < γ_min := (Finset.lt_inf'_iff hs).mpr hγ
    have hγ_le : ∀ i ∈ s, γ_min ≤ γ i := fun i hi ↦ Finset.inf'_le γ hi
    set B : ℝ := ∑ i ∈ s, |c i|
    have h_rhs : ∀ τ ≥ 0, Real.exp (γ_min * τ) * memoryKernel s c γ τ ≤ B := by
      intro τ hτ
      rw [memoryKernel_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      calc
        Real.exp (γ_min * τ) * (c i * Real.exp (-γ i * τ))
          = c i * (Real.exp (γ_min * τ) * Real.exp (-γ i * τ)) := by ring
        _ = c i * Real.exp ((γ_min - γ i) * τ) := by
            rw [← Real.exp_add, show γ_min * τ + -γ i * τ = (γ_min - γ i) * τ by ring]
        _ ≤ |c i| * 1 := by
            have hle1 : Real.exp ((γ_min - γ i) * τ) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hγ_le i hi)) hτ)
            exact mul_le_mul (le_abs_self _) hle1 (Real.exp_nonneg _) (abs_nonneg _)
        _ = |c i| := mul_one _
    set α : ℝ := C₀ * γ_min ^ 3 / 24
    have hα : 0 < α := by positivity
    set τ : ℝ := max 1 ((B + 1) / α)
    have hτ1 : 1 ≤ τ := le_max_left _ _
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
    have hsum_le : ∑ k ∈ Finset.range 4, (γ_min * τ) ^ k / k.factorial ≤ Real.exp (γ_min * τ) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg hγ_min.le hτ0) 4
    have hcube : (γ_min * τ) ^ 3 / 6 ≤ Real.exp (γ_min * τ) := by
      have h3 : (γ_min * τ) ^ 3 / (Nat.factorial 3 : ℝ) ≤
          ∑ k ∈ Finset.range 4, (γ_min * τ) ^ k / k.factorial :=
        Finset.single_le_sum (f := fun k : ℕ ↦ (γ_min * τ) ^ k / k.factorial)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 3 < 4))
      norm_num [Nat.factorial] at h3
      linarith
    have hsq_le : (1 + τ) ^ (2 : ℕ) ≤ 4 * τ ^ 2 := by nlinarith
    have hrpow_ge : 1 ≤ (1 + τ) ^ (2 : ℕ) * (1 + τ) ^ (-(3 / 2 : ℝ)) := by
      have hpos : 0 < 1 + τ := by linarith
      rw [← Real.rpow_natCast (1 + τ) 2, ← Real.rpow_add hpos]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    have hexp_ge : (γ_min ^ 3 / 24) * τ * (1 + τ) ^ (2 : ℕ) ≤ Real.exp (γ_min * τ) := by
      have h1 : (γ_min ^ 3 / 24) * τ * (1 + τ) ^ (2 : ℕ) ≤ (γ_min ^ 3 / 24) * τ * (4 * τ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h2 : (γ_min ^ 3 / 24) * τ * (4 * τ ^ 2) = (γ_min * τ) ^ 3 / 6 := by ring
      linarith
    have h_lhs : α * τ ≤ Real.exp (γ_min * τ) * powerLawAutocov C₀ τ := by
      rw [powerLawAutocov_def, abs_of_nonneg hτ0]
      have hrpos : 0 < (1 + τ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      calc
        α * τ = C₀ * ((γ_min ^ 3 / 24) * τ * 1) := by dsimp only [α]; ring
        _ ≤ C₀ * ((γ_min ^ 3 / 24) * τ * ((1 + τ) ^ (2 : ℕ) * (1 + τ) ^ (-(3 / 2 : ℝ)))) := by
            gcongr
        _ = C₀ * (((γ_min ^ 3 / 24) * τ * (1 + τ) ^ (2 : ℕ)) * (1 + τ) ^ (-(3 / 2 : ℝ))) := by
            ring
        _ ≤ C₀ * (Real.exp (γ_min * τ) * (1 + τ) ^ (-(3 / 2 : ℝ))) := by
            gcongr
        _ = Real.exp (γ_min * τ) * (C₀ * (1 + τ) ^ (-(3 / 2 : ℝ))) := by ring
    have hB1 : B + 1 ≤ α * τ := by
      have hdiv := (div_le_iff₀ hα).mp (le_max_right 1 ((B + 1) / α))
      linarith
    have h_eq := congr_arg (Real.exp (γ_min * τ) * ·) (heq τ hτ0)
    linarith [h_rhs τ hτ0]

/-! ### 10. Conjecture 1 (`\label{conj:nongaussian}`) -/

/-- **Conjecture 1** (`\label{conj:nongaussian}`, `report.tex:749-754`): over a family `ι` of
stationary disturbance laws with autocovariances `C : ι → ℝ → ℝ`, squared-disturbance
autocovariances `Csq : ι → ℝ → ℝ` (where `Csq i 0 = Var(ζ_i²)`), and dimensionless high-gain
fixed-point gains `χ_fp : ι → ℝ`:

1. At fixed autocovariance `C`, `χ_fp` is determined jointly by `C 0` and the second-order
   structure `Csq` of `ζ²` (in particular, independently of odd moments).
2. At fixed autocovariance `C`, `χ_fp` is monotone under pointwise ordering of `Csq` (in
   particular, monotone in `Var(ζ²) = Csq i 0` along comparable squared-disturbance correlation
   structures).
3. `χ_fp` saturates strictly below the stability boundary `2` uniformly across the family. -/
def NonGaussianFixedPointConjecture {ι : Type*}
    (C Csq : ι → ℝ → ℝ) (χ_fp : ι → ℝ) : Prop :=
  (∀ i j : ι, C i = C j → Csq i = Csq j → χ_fp i = χ_fp j) ∧
  (∀ i j : ι, C i = C j → (∀ τ : ℝ, Csq i τ ≤ Csq j τ) → χ_fp i ≤ χ_fp j) ∧
  (∃ χ_max : ℝ, χ_max < 2 ∧ ∀ i : ι, χ_fp i ≤ χ_max)

theorem nonGaussianFixedPointConjecture_def {ι : Type*}
    (C Csq : ι → ℝ → ℝ) (χ_fp : ι → ℝ) :
    NonGaussianFixedPointConjecture C Csq χ_fp ↔
      (∀ i j : ι, C i = C j → Csq i = Csq j → χ_fp i = χ_fp j) ∧
      (∀ i j : ι, C i = C j → (∀ τ : ℝ, Csq i τ ≤ Csq j τ) → χ_fp i ≤ χ_fp j) ∧
      (∃ χ_max : ℝ, χ_max < 2 ∧ ∀ i : ι, χ_fp i ≤ χ_max) :=
  Iff.rfl

/-- Conditional consequence of Conjecture 1 (matched pair / odd-moment invariance): any two
disturbance laws with identical autocovariance and identical squared-disturbance autocovariance
(such as Process 4 and its zero-odd-moment symmetrisation) have the exact same fixed-point gain. -/
theorem NonGaussianFixedPointConjecture.eq_of_matched_pair {ι : Type*}
    {C Csq : ι → ℝ → ℝ} {χ_fp : ι → ℝ}
    (hconj : NonGaussianFixedPointConjecture C Csq χ_fp) {i j : ι}
    (hC : C i = C j) (hCsq : Csq i = Csq j) :
    χ_fp i = χ_fp j :=
  hconj.1 i j hC hCsq

/-- Conditional consequence of Conjecture 1 (monotonicity): at fixed autocovariance, pointwise
ordering of the squared-disturbance autocovariance `Csq i ≤ Csq j` implies `χ_fp i ≤ χ_fp j`. -/
theorem NonGaussianFixedPointConjecture.mono_of_le_sqAutocov {ι : Type*}
    {C Csq : ι → ℝ → ℝ} {χ_fp : ι → ℝ}
    (hconj : NonGaussianFixedPointConjecture C Csq χ_fp) {i j : ι}
    (hC : C i = C j) (hCsq : ∀ τ : ℝ, Csq i τ ≤ Csq j τ) :
    χ_fp i ≤ χ_fp j :=
  hconj.2.1 i j hC hCsq

/-- Conditional consequence of Conjecture 1 (saturation below the stability boundary): every
disturbance in the family satisfies `χ_fp i < 2`. -/
theorem NonGaussianFixedPointConjecture.lt_two {ι : Type*}
    {C Csq : ι → ℝ → ℝ} {χ_fp : ι → ℝ}
    (hconj : NonGaussianFixedPointConjecture C Csq χ_fp) (i : ι) :
    χ_fp i < 2 := by
  obtain ⟨χ_max, hlt, hle⟩ := hconj.2.2
  exact (hle i).trans_lt hlt

/-- Explicit squared-disturbance autocovariances `Csq_i(τ) = Cov(ζ_i(0)², ζ_i(τ)²)` for the four
exact iso-autocovariance processes (`0`, `0.18 e^{-2|τ|}`, `0.36 e^{-|τ|} + 0.36 e^{-2|τ|}`,
`0.72 e^{-|τ|} + 0.54 e^{-2|τ|}`). -/
noncomputable def fourProcessSqAutocov : Fin 4 → ℝ → ℝ
  | 0, _ => 0
  | 1, τ => (18 / 100 : ℝ) * Real.exp (-2 * |τ|)
  | 2, τ => (36 / 100 : ℝ) * Real.exp (-|τ|) + (36 / 100 : ℝ) * Real.exp (-2 * |τ|)
  | 3, τ => (72 / 100 : ℝ) * Real.exp (-|τ|) + (54 / 100 : ℝ) * Real.exp (-2 * |τ|)

@[simp]
theorem fourProcessSqAutocov_zero_lag :
    fourProcessSqAutocov 0 0 = 0 ∧
    fourProcessSqAutocov 1 0 = 18 / 100 ∧
    fourProcessSqAutocov 2 0 = 72 / 100 ∧
    fourProcessSqAutocov 3 0 = 126 / 100 := by
  simp [fourProcessSqAutocov]
  norm_num

/-- Conditional consequence of Conjecture 1 on the four exact iso-autocovariance processes
(telegraph, OU, difference of squares, squared OU): their fixed-point gains satisfy
`χ_fp 0 ≤ χ_fp 1 ≤ χ_fp 2 ≤ χ_fp 3 < 2`. -/
theorem nonGaussianFixedPointConjecture_four_process_ordering {χ_fp : Fin 4 → ℝ}
    (hconj : NonGaussianFixedPointConjecture
      (fun _ ↦ expAutocov (3 / 10) 1) fourProcessSqAutocov χ_fp) :
    χ_fp 0 ≤ χ_fp 1 ∧ χ_fp 1 ≤ χ_fp 2 ∧ χ_fp 2 ≤ χ_fp 3 ∧ χ_fp 3 < 2 := by
  have h01 : ∀ τ : ℝ, fourProcessSqAutocov 0 τ ≤ fourProcessSqAutocov 1 τ := fun τ ↦ by
    simp only [fourProcessSqAutocov]; positivity
  have h12 : ∀ τ : ℝ, fourProcessSqAutocov 1 τ ≤ fourProcessSqAutocov 2 τ := fun τ ↦ by
    simp only [fourProcessSqAutocov]
    have he1 : 0 < Real.exp (-|τ|) := Real.exp_pos _
    have he2 : 0 < Real.exp (-2 * |τ|) := Real.exp_pos _
    linarith
  have h23 : ∀ τ : ℝ, fourProcessSqAutocov 2 τ ≤ fourProcessSqAutocov 3 τ := fun τ ↦ by
    simp only [fourProcessSqAutocov]
    have he1 : 0 < Real.exp (-|τ|) := Real.exp_pos _
    have he2 : 0 < Real.exp (-2 * |τ|) := Real.exp_pos _
    linarith
  exact ⟨hconj.mono_of_le_sqAutocov rfl h01, hconj.mono_of_le_sqAutocov rfl h12,
    hconj.mono_of_le_sqAutocov rfl h23, hconj.lt_two 3⟩

/-- Non-vacuity of `NonGaussianFixedPointConjecture`: a saturating monotone response
`v ↦ (3/2) v / (1 + v)` applied to the four processes' squared-disturbance variances satisfies
Conjecture 1 with saturation ceiling `3/2 < 2`. -/
theorem nonGaussianFixedPointConjecture_nonvacuous :
    NonGaussianFixedPointConjecture
      (fun _ : Fin 4 ↦ expAutocov (3 / 10) 1)
      fourProcessSqAutocov
      (fun i ↦ 3 / 2 * fourProcessSqAutocov i 0 / (1 + fourProcessSqAutocov i 0)) := by
  have hnn : ∀ i : Fin 4, 0 ≤ fourProcessSqAutocov i 0 := fun i ↦ by
    fin_cases i <;> simp [fourProcessSqAutocov] <;> norm_num
  refine ⟨fun i j _ hCsq ↦ by dsimp only; rw [hCsq], fun i j _ hle ↦ ?_,
    ⟨3 / 2, by norm_num, fun i ↦ ?_⟩⟩
  · have h0 : fourProcessSqAutocov i 0 ≤ fourProcessSqAutocov j 0 := hle 0
    have hi : 0 < 1 + fourProcessSqAutocov i 0 := by linarith [hnn i]
    have hj : 0 < 1 + fourProcessSqAutocov j 0 := by linarith [hnn j]
    rw [div_le_div_iff₀ hi hj]; nlinarith
  · have hi : 0 < 1 + fourProcessSqAutocov i 0 := by linarith [hnn i]
    rw [div_le_iff₀ hi]; linarith [hnn i]

end Papers.arxiv_2608_07228

end
