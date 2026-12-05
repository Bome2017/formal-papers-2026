module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_21863.Model

import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Cumulants, Excess Kurtosis, and the Hard-Membership Look-Alike

This module formalizes Section 4.1 (`lem:cumulants`, `prop:range`) and Section 4.2
(`prop:lookalike`) of Dharmawan and Chin, *When Is Membership Graded? Identifiability and
Resolution Limits of a Graded Gaussian Mixture Model* (`arXiv:2611.21863v1`).

## Main definitions

- `GradedGaussianMixture.cumulant`: the `k`-th cumulant `iteratedDeriv k (cgf id μ) 0`.
- `GradedGaussianMixture.excessKurtosis`: the excess kurtosis `κ₄ / κ₂²`.
- `GradedGaussianMixture.symVar`, `GradedGaussianMixture.symKappa4`,
  `GradedGaussianMixture.symKurtosis`: closed-form variance, fourth cumulant, and excess kurtosis
  of the symmetric model `symG2M2Measure s r t`.
- `GradedGaussianMixture.regimeBoundary`: the kurtosis sign-change boundary
  `c₀(d) = 4 d⁴ / (4 d² + 1)`.
- `GradedGaussianMixture.lookalikeMeasure`, `GradedGaussianMixture.lookalikeDensity`: the
  moment-matched two-component Gaussian mixture `G_θ` across all three kurtosis regimes
  (`γ₂ < 0`, `γ₂ = 0`, `γ₂ > 0`).

## Main results

- `GradedGaussianMixture.cumulant_odd_of_isNegInvariant`,
  `GradedGaussianMixture.cumulant_two_eq_variance`,
  `GradedGaussianMixture.cumulant_four_of_isNegInvariant`: general cumulant identities from
  negation invariance and the cumulant-generating function.
- `GradedGaussianMixture.cumulant_symG2M2Measure_odd`,
  `GradedGaussianMixture.cumulant_symG2M2Measure_two`,
  `GradedGaussianMixture.cumulant_symG2M2Measure_four`,
  `GradedGaussianMixture.excessKurtosis_symG2M2Measure`: exact cumulants and excess kurtosis
  of `symG2M2Measure s r t` (`lem:cumulants`).
- `GradedGaussianMixture.excessKurtosis_symG2M2Measure_range`,
  `GradedGaussianMixture.excessKurtosis_symG2M2Measure_lt_zero_iff`,
  `GradedGaussianMixture.excessKurtosis_symG2M2Measure_eq_zero_iff`,
  `GradedGaussianMixture.regimeBoundary_sub_isBigO_atTop`: `-2 < γ₂ < 3`, exact sign threshold
  `c < c₀(d)`, and large-`d` asymptotics `c₀(d) = d² - 1/4 + O(d⁻²)` (`prop:range`).
- `GradedGaussianMixture.isProbabilityMeasure_lookalikeMeasure`,
  `GradedGaussianMixture.lookalikeDensity_pos`, `GradedGaussianMixture.continuous_lookalikeDensity`,
  `GradedGaussianMixture.lookalikeMeasure_eq_withDensity`,
  `GradedGaussianMixture.isNegInvariant_lookalikeMeasure`,
  `GradedGaussianMixture.integrableExpSet_lookalikeMeasure`,
  `GradedGaussianMixture.lookalikeMeasure_scale`, `GradedGaussianMixture.lookalikeDensity_scale`,
  `GradedGaussianMixture.mgf_lookalikeMeasure`,
  `GradedGaussianMixture.cumulant_lookalikeMeasure_eq`,
  `GradedGaussianMixture.tendsto_symG2M2Measure_lookalike_nhdsGT_zero`: well-definedness, density,
  scale equivariance, MGF, 5-cumulant match, and hard-membership weak limit (`prop:lookalike`).

## Source correspondence

- `sections/graded_vs_hard.tex` (`\label{lem:cumulants}`,
  `\label{prop:range}`, `\label{prop:lookalike}`).
- `sections/appendix_proofs.tex` (`\label{app:hard}`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2611_21863

/-! ### Cumulants, excess kurtosis, and symmetric formulas -/

/-- The `k`-th cumulant `κ_k(μ)` of a real measure `μ`, `iteratedDeriv k (cgf id μ) 0`. -/
def cumulant (μ : Measure ℝ) (k : ℕ) : ℝ := iteratedDeriv k (cgf id μ) 0

/-- Unfolding lemma for `cumulant`. -/
theorem cumulant_def (μ : Measure ℝ) (k : ℕ) :
    cumulant μ k = iteratedDeriv k (cgf id μ) 0 := (rfl)

/-- The excess kurtosis `γ₂(μ) = κ₄(μ) / κ₂(μ)²` of a real measure `μ`. -/
def excessKurtosis (μ : Measure ℝ) : ℝ := cumulant μ 4 / (cumulant μ 2) ^ 2

/-- Unfolding lemma for `excessKurtosis`. -/
theorem excessKurtosis_def (μ : Measure ℝ) :
    excessKurtosis μ = cumulant μ 4 / (cumulant μ 2) ^ 2 := (rfl)

/-- Closed-form variance `v = (s² + (r + 1) t²) / (2 r + 1)` of the symmetric model. -/
def symVar (s r t : ℝ) : ℝ := (s ^ 2 + (r + 1) * t ^ 2) / (2 * r + 1)

/-- Unfolding lemma for `symVar`. -/
theorem symVar_def (s r t : ℝ) :
    symVar s r t = (s ^ 2 + (r + 1) * t ^ 2) / (2 * r + 1) := (rfl)

/-- Closed-form fourth cumulant
`κ₄ = (-6 s⁴ + 12 r s² t² + 3 r t⁴) / ((2r + 1)² (2r + 3))` of the symmetric model. -/
def symKappa4 (s r t : ℝ) : ℝ :=
  (-6 * s ^ 4 + 12 * r * s ^ 2 * t ^ 2 + 3 * r * t ^ 4) / ((2 * r + 1) ^ 2 * (2 * r + 3))

/-- Unfolding lemma for `symKappa4`. -/
theorem symKappa4_def (s r t : ℝ) :
    symKappa4 s r t =
      (-6 * s ^ 4 + 12 * r * s ^ 2 * t ^ 2 + 3 * r * t ^ 4) / ((2 * r + 1) ^ 2 * (2 * r + 3)) :=
  (rfl)

/-- Closed-form excess kurtosis `γ₂ = symKappa4 s r t / (symVar s r t)²`
of the symmetric model. -/
def symKurtosis (s r t : ℝ) : ℝ :=
  symKappa4 s r t / (symVar s r t) ^ 2

/-- Unfolding lemma for `symKurtosis`. -/
theorem symKurtosis_def (s r t : ℝ) :
    symKurtosis s r t = symKappa4 s r t / (symVar s r t) ^ 2 := (rfl)

/-! ### General cumulant identities -/

/-- Every odd cumulant of a negation-invariant measure vanishes. -/
theorem cumulant_odd_of_isNegInvariant (μ : Measure ℝ) [μ.IsNegInvariant] (k : ℕ) :
    cumulant μ (2 * k + 1) = 0 := by
  have hmgf : ∀ z : ℝ, mgf id μ (-z) = mgf id μ z := fun z ↦ by
    have heq : (fun x : ℝ ↦ Real.exp (-z * x)) = fun x : ℝ ↦ Real.exp (z * (-x)) := by
      ext x; ring_nf
    simp only [mgf, id_eq, heq]
    exact integral_neg_eq_self (fun x ↦ Real.exp (z * x)) μ
  have hcgf : (fun z : ℝ ↦ cgf id μ (-z)) = cgf id μ := by
    ext z; simp only [cgf, hmgf]
  have hderiv := iteratedDeriv_comp_neg (2 * k + 1) (cgf id μ) 0
  rw [hcgf, neg_zero, smul_eq_mul, (odd_two_mul_add_one k).neg_one_pow, neg_one_mul] at hderiv
  rw [cumulant_def]
  linarith

/-- For a probability measure with finite exponential moments near `0`, the second cumulant
equals the variance. -/
theorem cumulant_two_eq_variance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ)) :
    cumulant μ 2 = variance id μ := by
  rw [cumulant_def, iteratedDeriv_two_cgf h0, deriv_cgf_zero h0, mgf_zero, probReal_univ, div_one,
    div_one]
  simp only [id_eq, zero_mul, Real.exp_zero, mul_one]
  have hmem : MemLp id 2 μ := memLp_of_mem_interior_integrableExpSet h0 2
  rw [variance_eq_sub hmem]
  simp

/-- For a negation-invariant probability measure with finite exponential moments near `0`, the
fourth cumulant equals `∫ x, x⁴ dμ - 3 * (∫ x, x² dμ)²`. -/
theorem cumulant_four_of_isNegInvariant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ)) :
    cumulant μ 4 = (∫ x, x ^ 4 ∂μ) - 3 * (∫ x, x ^ 2 ∂μ) ^ 2 := by
  have hev : deriv (mgf id μ) =ᶠ[𝓝 0] (mgf id μ * deriv (cgf id μ)) := by
    filter_upwards [isOpen_interior.eventually_mem h0] with v hv
    have hv_int : Integrable (fun ω : ℝ ↦ Real.exp (v * ω)) μ := interior_subset hv
    have hpos : mgf id μ v ≠ 0 := (mgf_pos hv_int).ne'
    simp only [Pi.mul_apply, deriv_cgf hv, deriv_mgf hv]
    exact (mul_div_cancel₀ _ hpos).symm
  have hM : ContDiffAt ℝ (3 : ℕ) (mgf id μ) 0 := (analyticAt_mgf h0).contDiffAt.of_le le_top
  have hK : ContDiffAt ℝ (3 : ℕ) (deriv (cgf id μ)) 0 :=
    (analyticAt_cgf h0).deriv.contDiffAt.of_le le_top
  have hrec : iteratedDeriv 4 (mgf id μ) 0 =
      ∑ i ∈ Finset.range 4,
        ((3).choose i : ℝ) * iteratedDeriv i (mgf id μ) 0 *
          iteratedDeriv (3 - i) (deriv (cgf id μ)) 0 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ', hev.iteratedDeriv_eq 3]
    simpa [smul_eq_mul, mul_assoc] using iteratedDeriv_mul hM hK
  have hm1 : iteratedDeriv 1 (mgf id μ) 0 = 0 := by
    rw [iteratedDeriv_mgf_zero h0 1]
    exact integral_eq_zero_of_odd fun x ↦ by simp
  have hm3 : iteratedDeriv 3 (mgf id μ) 0 = 0 := by
    rw [iteratedDeriv_mgf_zero h0 3]
    exact integral_eq_zero_of_odd fun x ↦ by simp; ring
  have hk2 : iteratedDeriv 2 (cgf id μ) 0 = ∫ x, x ^ 2 ∂μ := by
    rw [← cumulant_def, cumulant_two_eq_variance h0]
    have hmem : MemLp id 2 μ := memLp_of_mem_interior_integrableExpSet h0 2
    rw [variance_eq_sub hmem]
    have hm0 : ∫ x, x ∂μ = 0 := integral_eq_zero_of_odd fun x ↦ by simp
    simp [hm0]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hrec
  simp only [Nat.reduceSub, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
    ← iteratedDeriv_succ'] at hrec
  rw [iteratedDeriv_zero, mgf_zero, hm1, hm3, hk2, iteratedDeriv_mgf_zero h0 4,
    iteratedDeriv_mgf_zero h0 2] at hrec
  simp only [Pi.pow_apply, id_eq, zero_mul, mul_zero, add_zero, zero_add] at hrec
  norm_num at hrec
  rw [cumulant_def]
  linarith

/-! ### Moments and cumulants of `symG2M2Measure` (`lem:cumulants`) -/

private lemma integral_pow_four_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal m v = m ^ 4 + 6 * m ^ 2 * (v : ℝ) + 3 * (v : ℝ) ^ 2 := by
  have hmap : gaussianReal m v = (gaussianReal 0 v).map (fun z ↦ m + 1 * z) := by
    simpa using (TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v m 1).symm
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  have h1 : Integrable (fun z : ℝ ↦ z ^ 1) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v 1
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v 2
  have h3 : Integrable (fun z : ℝ ↦ z ^ 3) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v 3
  have h4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v 4
  have heq : (fun z : ℝ ↦ (m + 1 * z) ^ 4) =
      fun z : ℝ ↦ (z ^ 4 + 4 * m * z ^ 3) +
        (6 * m ^ 2 * z ^ 2 + (4 * m ^ 3 * z ^ 1 + m ^ 4)) := by
    ext z; ring
  rw [heq]
  have hi12 : Integrable (fun z : ℝ ↦ z ^ 4 + 4 * m * z ^ 3) (gaussianReal 0 v) :=
    h4.add (h3.const_mul _)
  have hi3 : Integrable (fun z : ℝ ↦ 6 * m ^ 2 * z ^ 2) (gaussianReal 0 v) := h2.const_mul _
  have hi4 : Integrable (fun z : ℝ ↦ 4 * m ^ 3 * z ^ 1) (gaussianReal 0 v) := h1.const_mul _
  have hi45 : Integrable (fun z : ℝ ↦ 4 * m ^ 3 * z ^ 1 + m ^ 4) (gaussianReal 0 v) :=
    hi4.add (integrable_const _)
  have hi345 : Integrable (fun z : ℝ ↦ 6 * m ^ 2 * z ^ 2 + (4 * m ^ 3 * z ^ 1 + m ^ 4))
      (gaussianReal 0 v) := hi3.add hi45
  rw [integral_add hi12 hi345, integral_add h4 (h3.const_mul _),
    integral_add hi3 hi45, integral_add hi4 (integrable_const _)]
  rw [integral_const_mul (4 * m) (fun z : ℝ ↦ z ^ 3),
    integral_const_mul (6 * m ^ 2) (fun z : ℝ ↦ z ^ 2),
    integral_const_mul (4 * m ^ 3) (fun z : ℝ ↦ z ^ 1),
    integral_const, probReal_univ]
  have hm1 : ∫ z : ℝ, z ^ 1 ∂gaussianReal 0 v = 0 := by
    simp [integral_id_gaussianReal (μ := 0) (v := v)]
  have hm2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 v = v := by
    simp [TauCeti.Probability.integral_sq_gaussianReal 0 v]
  have hm3 : ∫ z : ℝ, z ^ 3 ∂gaussianReal 0 v = 0 := by
    have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
    simpa [centralMoment, integral_id_gaussianReal] using hcm
  have hm4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  rw [hm1, hm2, hm3, hm4]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

private lemma integral_sq_centered_betaMeasure {r : ℝ} (hr : 0 < r) :
    ∫ w, w ^ 2 ∂((betaMeasure r r).map (fun u ↦ -1 + 2 * u)) = 1 / (2 * r + 1) := by
  have hsq := TauCeti.Probability.betaMeasure_map_centered_sq r
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hm := integral_map (μ := betaMeasure r r) (φ := fun x : ℝ ↦ (-1 + 2 * x) ^ 2)
    (f := id) (by fun_prop) (by fun_prop)
  simp only [id_eq] at hm
  rw [← hm, hsq, TauCeti.Probability.integral_id_betaMeasure (by positivity) hr]
  have hr2 : 2 * r + 1 ≠ 0 := by positivity
  have hr12 : (1 / 2 : ℝ) + r ≠ 0 := by positivity
  field_simp; ring

private lemma integral_pow_four_centered_betaMeasure {r : ℝ} (hr : 0 < r) :
    ∫ w, w ^ 4 ∂((betaMeasure r r).map (fun u ↦ -1 + 2 * u)) =
      3 / ((2 * r + 1) * (2 * r + 3)) := by
  have hsq := TauCeti.Probability.betaMeasure_map_centered_sq r
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hm := integral_map (μ := betaMeasure r r) (φ := fun x : ℝ ↦ (-1 + 2 * x) ^ 2)
    (f := fun y : ℝ ↦ y ^ 2) (by fun_prop) (by fun_prop)
  have heq : (fun x : ℝ ↦ (-1 + 2 * x) ^ 4) = fun x : ℝ ↦ ((-1 + 2 * x) ^ 2) ^ 2 := by
    ext x; ring
  rw [heq, ← hm, hsq, TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by positivity) hr 2,
    Finset.prod_range_succ, Finset.prod_range_one]
  have hr1 : 2 * r + 1 ≠ 0 := by positivity
  have hr3 : 2 * r + 3 ≠ 0 := by positivity
  norm_num; field_simp; ring

/-- Every odd cumulant of `symG2M2Measure s r t` vanishes (`lem:cumulants`). -/
theorem cumulant_symG2M2Measure_odd {s r t : ℝ} (hr : 0 < r) (k : ℕ) :
    cumulant (symG2M2Measure s r t) (2 * k + 1) = 0 := by
  let _ := hr
  exact cumulant_odd_of_isNegInvariant (symG2M2Measure s r t) k

/-- The second cumulant of `symG2M2Measure s r t` is `symVar s r t` (`lem:cumulants`). -/
theorem cumulant_symG2M2Measure_two {s r t : ℝ} (hr : 0 < r) :
    cumulant (symG2M2Measure s r t) 2 = symVar s r t := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (symG2M2Measure s r t)) := by
    rw [integrableExpSet_symG2M2Measure hr]; simp
  rw [cumulant_two_eq_variance h0, variance_id_symG2M2Measure hr, symVar_def]

/-- The fourth raw moment of `symG2M2Measure s r t`. -/
theorem integral_pow_four_symG2M2Measure {s r t : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 4 ∂(symG2M2Measure s r t) =
      symKappa4 s r t + 3 * (symVar s r t) ^ 2 := by
  let _ := isProbabilityMeasureBeta hr hr
  rw [symG2M2Measure_def]
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) (g2m2Measure s (-s) t t r r) :=
    integrable_pow_g2m2Measure hr hr 4
  have hker_meas : Measurable (fun u : ℝ ↦
      gaussianReal (u * s + (1 - u) * (-s)) (condVar t t u)) :=
    measurable_gaussianReal.comp (Measurable.prodMk (by fun_prop) (measurable_condVar t t))
  rw [g2m2Measure_def] at hint4 ⊢
  rw [Measure.integral_bind hker_meas.aemeasurable hint4]
  have hinner :
      (fun u : ℝ ↦ ∫ x, x ^ 4 ∂gaussianReal (u * s + (1 - u) * (-s)) (condVar t t u)) =
      fun u : ℝ ↦
        (s ^ 4 + 3 * s ^ 2 * t ^ 2 + 3 / 4 * t ^ 4) * (-1 + 2 * u) ^ 4 +
          (3 * s ^ 2 * t ^ 2 + 3 / 2 * t ^ 4) * (-1 + 2 * u) ^ 2 + 3 / 4 * t ^ 4 := by
    funext u
    rw [integral_pow_four_gaussianReal, coe_condVar_sym]
    have hmean : u * s + (1 - u) * -s = s * (-1 + 2 * u) := by ring
    have hw : (2 * u - 1) ^ 2 = (-1 + 2 * u) ^ 2 := by ring
    rw [hmean, hw]
    ring
  rw [hinner]
  let W := (betaMeasure r r).map (fun u ↦ -1 + 2 * u)
  have hmap :
      ∫ u, ((s ^ 4 + 3 * s ^ 2 * t ^ 2 + 3 / 4 * t ^ 4) * (-1 + 2 * u) ^ 4 +
          (3 * s ^ 2 * t ^ 2 + 3 / 2 * t ^ 4) * (-1 + 2 * u) ^ 2 + 3 / 4 * t ^ 4)
          ∂betaMeasure r r =
      ∫ w, ((s ^ 4 + 3 * s ^ 2 * t ^ 2 + 3 / 4 * t ^ 4) * w ^ 4 +
          (3 * s ^ 2 * t ^ 2 + 3 / 2 * t ^ 4) * w ^ 2 + 3 / 4 * t ^ 4) ∂W := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap]
  have hae : ∀ᵐ w ∂W, w ∈ Icc (-1 : ℝ) 1 := by
    refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure r r] with u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hw2 : Integrable (fun w : ℝ ↦ w ^ 2) W :=
    Integrable.of_mem_Icc (-1) 1 (by fun_prop)
      (hae.mono fun w hw ↦ ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩)
  have hw4 : Integrable (fun w : ℝ ↦ w ^ 4) W :=
    Integrable.of_mem_Icc (-1) 1 (by fun_prop)
      (hae.mono fun w hw ↦ by
        have hsq : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
        exact ⟨by nlinarith [sq_nonneg (w ^ 2)], by nlinarith [sq_nonneg w]⟩)
  have hc4 : Integrable (fun w : ℝ ↦ (s ^ 4 + 3 * s ^ 2 * t ^ 2 + 3 / 4 * t ^ 4) * w ^ 4) W :=
    hw4.const_mul _
  have hc2 : Integrable (fun w : ℝ ↦ (3 * s ^ 2 * t ^ 2 + 3 / 2 * t ^ 4) * w ^ 2) W :=
    hw2.const_mul _
  have hc12 : Integrable (fun w : ℝ ↦
      (s ^ 4 + 3 * s ^ 2 * t ^ 2 + 3 / 4 * t ^ 4) * w ^ 4 +
        (3 * s ^ 2 * t ^ 2 + 3 / 2 * t ^ 4) * w ^ 2) W := hc4.add hc2
  rw [integral_add hc12 (integrable_const _), integral_add hc4 hc2,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_pow_four_centered_betaMeasure hr, integral_sq_centered_betaMeasure hr,
    symKappa4_def, symVar_def]
  have hr1 : 2 * r + 1 ≠ 0 := by positivity
  have hr3 : 2 * r + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- The fourth cumulant of `symG2M2Measure s r t` is `symKappa4 s r t` (`lem:cumulants`). -/
theorem cumulant_symG2M2Measure_four {s r t : ℝ} (hr : 0 < r) :
    cumulant (symG2M2Measure s r t) 4 = symKappa4 s r t := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (symG2M2Measure s r t)) := by
    rw [integrableExpSet_symG2M2Measure hr]; simp
  have hsq : ∫ x, x ^ 2 ∂(symG2M2Measure s r t) = symVar s r t := by
    have hmem : MemLp id 2 (symG2M2Measure s r t) := memLp_of_mem_interior_integrableExpSet h0 2
    have hv := variance_eq_sub hmem
    have hm : ∫ x, x ∂(symG2M2Measure s r t) = 0 := integral_id_symG2M2Measure hr
    simp only [id_eq, Pi.pow_apply, hm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hv
    rw [← hv, variance_id_symG2M2Measure hr, symVar_def]
  rw [cumulant_four_of_isNegInvariant h0, integral_pow_four_symG2M2Measure hr, hsq]
  ring

/-- The excess kurtosis of `symG2M2Measure s r t` equals `symKurtosis s r t` (`lem:cumulants`). -/
theorem excessKurtosis_symG2M2Measure {s r t : ℝ} (hr : 0 < r) (ht : t ≠ 0 ∨ s ≠ 0) :
    excessKurtosis (symG2M2Measure s r t) = symKurtosis s r t := by
  let _ := ht
  rw [excessKurtosis_def, cumulant_symG2M2Measure_four hr, cumulant_symG2M2Measure_two hr,
    symKurtosis_def]

/-! ### Kurtosis range, sign threshold, and asymptotics (`prop:range`) -/

/-- The regime boundary `c₀(d) = 4 d⁴ / (4 d² + 1)` separating platykurtic and leptokurtic
symmetric graded Gaussian mixtures. -/
def regimeBoundary (d : ℝ) : ℝ := 4 * d ^ 4 / (4 * d ^ 2 + 1)

/-- Unfolding lemma for `regimeBoundary`. -/
theorem regimeBoundary_def (d : ℝ) : regimeBoundary d = 4 * d ^ 4 / (4 * d ^ 2 + 1) := (rfl)

/-- For `r > 0` and `(t ≠ 0 ∨ s ≠ 0)`, `symVar s r t` is strictly positive. -/
theorem symVar_pos {s r t : ℝ} (hr : 0 < r) (ht : t ≠ 0 ∨ s ≠ 0) :
    0 < symVar s r t := by
  rw [symVar_def]
  refine div_pos ?_ (by positivity)
  rcases ht with ht | hs
  · exact add_pos_of_nonneg_of_pos (sq_nonneg s) (mul_pos (by linarith) (sq_pos_of_ne_zero ht))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (mul_nonneg (by linarith) (sq_nonneg t))

/-- Lower bound `-2 < symKurtosis s r t` for `r > 0` and `(t ≠ 0 ∨ s ≠ 0)`. -/
theorem symKurtosis_gt_neg_two {s r t : ℝ} (hr : 0 < r) (ht : t ≠ 0 ∨ s ≠ 0) :
    -2 < symKurtosis s r t := by
  have hv : 0 < symVar s r t := symVar_pos hr ht
  rw [← sub_pos]
  have hid : symKurtosis s r t - (-2) =
      (4 * r * s ^ 4 + (8 * r ^ 2 + 32 * r + 12) * s ^ 2 * t ^ 2 +
        (4 * r ^ 3 + 14 * r ^ 2 + 19 * r + 6) * t ^ 4) /
        ((2 * r + 1) ^ 2 * (2 * r + 3) * (symVar s r t) ^ 2) := by
    have hden : (2 * r + 1) ^ 2 * (2 * r + 3) * (symVar s r t) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden, symKurtosis_def, symKappa4_def]
    have h1 : 2 * r + 1 ≠ 0 := by positivity
    have h3 : 2 * r + 3 ≠ 0 := by positivity
    have hv0 : symVar s r t ≠ 0 := hv.ne'
    field_simp; rw [symVar_def]; field_simp; ring
  rw [hid]
  refine div_pos ?_ (by positivity)
  have hmid : 0 ≤ (8 * r ^ 2 + 32 * r + 12) * s ^ 2 * t ^ 2 := by positivity
  rcases ht with ht | hs
  · have ht4 : 0 < t ^ 4 := pow_pos (sq_pos_of_ne_zero ht) 2 |>.trans_eq (by ring)
    have h1 : 0 ≤ 4 * r * s ^ 4 := by positivity
    have h3 : 0 < (4 * r ^ 3 + 14 * r ^ 2 + 19 * r + 6) * t ^ 4 := by positivity
    linarith
  · have hs4 : 0 < s ^ 4 := pow_pos (sq_pos_of_ne_zero hs) 2 |>.trans_eq (by ring)
    have h1 : 0 < 4 * r * s ^ 4 := by positivity
    have h3 : 0 ≤ (4 * r ^ 3 + 14 * r ^ 2 + 19 * r + 6) * t ^ 4 := by positivity
    linarith

/-- Upper bound `symKurtosis s r t < 3` for `r > 0` and `(t ≠ 0 ∨ s ≠ 0)`. -/
theorem symKurtosis_lt_three {s r t : ℝ} (hr : 0 < r) (ht : t ≠ 0 ∨ s ≠ 0) :
    symKurtosis s r t < 3 := by
  have hv : 0 < symVar s r t := symVar_pos hr ht
  rw [← sub_pos]
  have hid : 3 - symKurtosis s r t =
      ((6 * r + 15) * s ^ 4 + (12 * r ^ 2 + 18 * r + 18) * s ^ 2 * t ^ 2 +
        (6 * r ^ 3 + 21 * r ^ 2 + 21 * r + 9) * t ^ 4) /
        ((2 * r + 1) ^ 2 * (2 * r + 3) * (symVar s r t) ^ 2) := by
    have hden : (2 * r + 1) ^ 2 * (2 * r + 3) * (symVar s r t) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden, symKurtosis_def, symKappa4_def]
    have h1 : 2 * r + 1 ≠ 0 := by positivity
    have h3 : 2 * r + 3 ≠ 0 := by positivity
    have hv0 : symVar s r t ≠ 0 := hv.ne'
    field_simp; rw [symVar_def]; field_simp; ring
  rw [hid]
  refine div_pos ?_ (by positivity)
  have hmid : 0 ≤ (12 * r ^ 2 + 18 * r + 18) * s ^ 2 * t ^ 2 := by positivity
  rcases ht with ht | hs
  · have ht4 : 0 < t ^ 4 := pow_pos (sq_pos_of_ne_zero ht) 2 |>.trans_eq (by ring)
    have h1 : 0 ≤ (6 * r + 15) * s ^ 4 := by positivity
    have h3 : 0 < (6 * r ^ 3 + 21 * r ^ 2 + 21 * r + 9) * t ^ 4 := by positivity
    linarith
  · have hs4 : 0 < s ^ 4 := pow_pos (sq_pos_of_ne_zero hs) 2 |>.trans_eq (by ring)
    have h1 : 0 < (6 * r + 15) * s ^ 4 := by positivity
    have h3 : 0 ≤ (6 * r ^ 3 + 21 * r ^ 2 + 21 * r + 9) * t ^ 4 := by positivity
    linarith

/-- Excess kurtosis of `symG2M2Measure s r t` always lies in `(-2, 3)` (`prop:range`). -/
theorem excessKurtosis_symG2M2Measure_range {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    -2 < excessKurtosis (symG2M2Measure s r t) ∧ excessKurtosis (symG2M2Measure s r t) < 3 := by
  rw [excessKurtosis_symG2M2Measure hr (Or.inl ht.ne')]
  exact ⟨symKurtosis_gt_neg_two hr (Or.inl ht.ne'), symKurtosis_lt_three hr (Or.inl ht.ne')⟩

private lemma symKappa4_eq_mul_sub_regimeBoundary {s r t : ℝ} (ht : 0 < t) :
    symKappa4 s r t =
      3 * t ^ 4 * (4 * (s / t) ^ 2 + 1) / (2 * ((2 * r + 1) ^ 2 * (2 * r + 3))) *
        (2 * r - regimeBoundary (s / t)) := by
  rw [symKappa4_def, regimeBoundary_def]
  have ht0 : t ≠ 0 := ht.ne'
  have hd : 4 * (s / t) ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- The symmetric model is platykurtic (`γ₂ < 0`) iff `2r < regimeBoundary (s / t)`
(`prop:range`). -/
theorem excessKurtosis_symG2M2Measure_lt_zero_iff {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    excessKurtosis (symG2M2Measure s r t) < 0 ↔ 2 * r < regimeBoundary (s / t) := by
  rw [excessKurtosis_symG2M2Measure hr (Or.inl ht.ne'), symKurtosis_def, div_neg_iff]
  have hvpos : 0 < (symVar s r t) ^ 2 := sq_pos_of_pos (symVar_pos hr (Or.inl ht.ne'))
  have hk_iff : symKappa4 s r t < 0 ↔ 2 * r < regimeBoundary (s / t) := by
    rw [symKappa4_eq_mul_sub_regimeBoundary ht]
    have hfac :
        0 < 3 * t ^ 4 * (4 * (s / t) ^ 2 + 1) / (2 * ((2 * r + 1) ^ 2 * (2 * r + 3))) := by
      positivity
    rw [mul_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h1, _⟩)
      · exact sub_neg.mp h
      · exact absurd h1 hfac.not_gt
    · intro h
      exact Or.inl ⟨hfac, sub_neg.mpr h⟩
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, _⟩)
    · exact absurd hvpos h.not_gt
    · exact hk_iff.mp h1
  · intro h
    exact Or.inr ⟨hk_iff.mpr h, hvpos⟩

/-- The symmetric model has zero excess kurtosis (`γ₂ = 0`) iff `2r = regimeBoundary (s / t)`
(`prop:range`). -/
theorem excessKurtosis_symG2M2Measure_eq_zero_iff {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    excessKurtosis (symG2M2Measure s r t) = 0 ↔ 2 * r = regimeBoundary (s / t) := by
  rw [excessKurtosis_symG2M2Measure hr (Or.inl ht.ne'), symKurtosis_def, div_eq_zero_iff]
  have hvne : (symVar s r t) ^ 2 ≠ 0 := (sq_pos_of_pos (symVar_pos hr (Or.inl ht.ne'))).ne'
  rw [symKappa4_eq_mul_sub_regimeBoundary ht]
  have hfac :
      3 * t ^ 4 * (4 * (s / t) ^ 2 + 1) / (2 * ((2 * r + 1) ^ 2 * (2 * r + 3))) ≠ 0 := by
    positivity
  simp [hvne, hfac, sub_eq_zero]

/-- Large-`d` asymptotic expansion `regimeBoundary d = d² - 1 / 4 + O(d⁻²)` (`prop:range`). -/
theorem regimeBoundary_sub_isBigO_atTop :
    (fun d : ℝ ↦ regimeBoundary d - (d ^ 2 - 1 / 4)) =O[atTop]
      (fun d : ℝ ↦ d ^ (-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 / 16) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
  have h4d : 4 * d ^ 2 + 1 ≠ 0 := by positivity
  have hid : regimeBoundary d - (d ^ 2 - 1 / 4) = 1 / (4 * (4 * d ^ 2 + 1)) := by
    rw [regimeBoundary_def]; field_simp; ring
  have hd0 : 0 < d := by linarith
  have hrpow : d ^ (-2 : ℝ) = (d ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd0.le, Real.rpow_natCast]
  rw [hid, Real.norm_of_nonneg (by positivity), hrpow, Real.norm_of_nonneg (by positivity),
    one_div]
  have hle : 16 * d ^ 2 ≤ 4 * (4 * d ^ 2 + 1) := by
    linarith [show (1 : ℝ) ≤ d ^ 2 by nlinarith]
  calc
    (4 * (4 * d ^ 2 + 1))⁻¹ ≤ (16 * d ^ 2)⁻¹ := by gcongr
    _ = 1 / 16 * (d ^ 2)⁻¹ := by ring

/-! ### The hard-membership look-alike (`prop:lookalike`) -/

/-- Half-separation `s_G = √(v √(-γ₂ / 2))` of the platykurtic look-alike mixture. -/
def lookalikeS (s r t : ℝ) : ℝ := √(symVar s r t * √(-symKurtosis s r t / 2))

/-- Unfolding lemma for `lookalikeS`. -/
theorem lookalikeS_def (s r t : ℝ) :
    lookalikeS s r t = √(symVar s r t * √(-symKurtosis s r t / 2)) := (rfl)

/-- Within-component standard deviation `t_G = √(v - s_G²)` of the platykurtic look-alike. -/
def lookalikeT (s r t : ℝ) : ℝ := √(symVar s r t - (lookalikeS s r t) ^ 2)

/-- Unfolding lemma for `lookalikeT`. -/
theorem lookalikeT_def (s r t : ℝ) :
    lookalikeT s r t = √(symVar s r t - (lookalikeS s r t) ^ 2) := (rfl)

/-- Upper component variance `v_+ = v (1 + √(γ₂ / 3))` of the leptokurtic look-alike. -/
def lookalikeVarPlus (s r t : ℝ) : ℝ := symVar s r t * (1 + √(symKurtosis s r t / 3))

/-- Unfolding lemma for `lookalikeVarPlus`. -/
theorem lookalikeVarPlus_def (s r t : ℝ) :
    lookalikeVarPlus s r t = symVar s r t * (1 + √(symKurtosis s r t / 3)) := (rfl)

/-- Lower component variance `v_- = v (1 - √(γ₂ / 3))` of the leptokurtic look-alike. -/
def lookalikeVarMinus (s r t : ℝ) : ℝ := symVar s r t * (1 - √(symKurtosis s r t / 3))

/-- Unfolding lemma for `lookalikeVarMinus`. -/
theorem lookalikeVarMinus_def (s r t : ℝ) :
    lookalikeVarMinus s r t = symVar s r t * (1 - √(symKurtosis s r t / 3)) := (rfl)

/-- The moment-matched two-component Gaussian mixture `G_θ` (`prop:lookalike`). -/
def lookalikeMeasure (s r t : ℝ) : Measure ℝ :=
  if symKurtosis s r t < 0 then
    (1 / 2 : ℝ≥0∞) • gaussianReal (lookalikeS s r t)
        (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) +
      (1 / 2 : ℝ≥0∞) • gaussianReal (-lookalikeS s r t)
        (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _))
  else if symKurtosis s r t = 0 then
    gaussianReal 0 (Real.toNNReal (symVar s r t))
  else
    (1 / 2 : ℝ≥0∞) • gaussianReal 0 (Real.toNNReal (lookalikeVarPlus s r t)) +
      (1 / 2 : ℝ≥0∞) • gaussianReal 0 (Real.toNNReal (lookalikeVarMinus s r t))

/-- Unfolding lemma for `lookalikeMeasure`. -/
theorem lookalikeMeasure_def (s r t : ℝ) :
    lookalikeMeasure s r t =
      if symKurtosis s r t < 0 then
        (1 / 2 : ℝ≥0∞) • gaussianReal (lookalikeS s r t)
            (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) +
          (1 / 2 : ℝ≥0∞) • gaussianReal (-lookalikeS s r t)
            (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _))
      else if symKurtosis s r t = 0 then
        gaussianReal 0 (Real.toNNReal (symVar s r t))
      else
        (1 / 2 : ℝ≥0∞) • gaussianReal 0 (Real.toNNReal (lookalikeVarPlus s r t)) +
          (1 / 2 : ℝ≥0∞) • gaussianReal 0 (Real.toNNReal (lookalikeVarMinus s r t)) :=
  (rfl)

/-- The Lebesgue density of the moment-matched two-component Gaussian mixture `G_θ`. -/
def lookalikeDensity (s r t x : ℝ) : ℝ :=
  if symKurtosis s r t < 0 then
    (1 / 2 : ℝ) * gaussianPDFReal (lookalikeS s r t)
        (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) x +
      (1 / 2 : ℝ) * gaussianPDFReal (-lookalikeS s r t)
        (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) x
  else if symKurtosis s r t = 0 then
    gaussianPDFReal 0 (Real.toNNReal (symVar s r t)) x
  else
    (1 / 2 : ℝ) * gaussianPDFReal 0 (Real.toNNReal (lookalikeVarPlus s r t)) x +
      (1 / 2 : ℝ) * gaussianPDFReal 0 (Real.toNNReal (lookalikeVarMinus s r t)) x

/-- Unfolding lemma for `lookalikeDensity`. -/
theorem lookalikeDensity_def (s r t x : ℝ) :
    lookalikeDensity s r t x =
      if symKurtosis s r t < 0 then
        (1 / 2 : ℝ) * gaussianPDFReal (lookalikeS s r t)
            (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) x +
          (1 / 2 : ℝ) * gaussianPDFReal (-lookalikeS s r t)
            (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) x
      else if symKurtosis s r t = 0 then
        gaussianPDFReal 0 (Real.toNNReal (symVar s r t)) x
      else
        (1 / 2 : ℝ) * gaussianPDFReal 0 (Real.toNNReal (lookalikeVarPlus s r t)) x +
          (1 / 2 : ℝ) * gaussianPDFReal 0 (Real.toNNReal (lookalikeVarMinus s r t)) x :=
  (rfl)

private lemma symVar_nonneg {s r t : ℝ} (hr : 0 < r) : 0 ≤ symVar s r t := by
  rw [symVar_def]; positivity

private lemma symKurtosis_nondegenerate {s r t : ℝ} (h : symKurtosis s r t ≠ 0) :
    t ≠ 0 ∨ s ≠ 0 := by
  by_contra h0
  rw [not_or, not_ne_iff, not_ne_iff] at h0
  rcases h0 with ⟨rfl, rfl⟩
  apply h
  simp [symKurtosis_def, symKappa4_def, symVar_def]

private lemma lookalikeS_sq {s r t : ℝ} (hr : 0 < r) :
    (lookalikeS s r t) ^ 2 = symVar s r t * √(-symKurtosis s r t / 2) := by
  have hnn : 0 ≤ symVar s r t * √(-symKurtosis s r t / 2) :=
    mul_nonneg (symVar_nonneg hr) (Real.sqrt_nonneg _)
  rw [lookalikeS_def, Real.sq_sqrt hnn]

private lemma lookalikeT_sq_pos_of_neg {s r t : ℝ} (hr : 0 < r) (hγ : symKurtosis s r t < 0) :
    0 < (lookalikeT s r t) ^ 2 := by
  have hne : t ≠ 0 ∨ s ≠ 0 := symKurtosis_nondegenerate hγ.ne
  have hv : 0 < symVar s r t := symVar_pos hr hne
  have hgt : -2 < symKurtosis s r t := symKurtosis_gt_neg_two hr hne
  have hrad : -symKurtosis s r t / 2 < 1 := by linarith
  have hsqrt : √(-symKurtosis s r t / 2) < 1 := by
    calc
      √(-symKurtosis s r t / 2) < √1 := Real.sqrt_lt_sqrt (by linarith) hrad
      _ = 1 := Real.sqrt_one
  have hsub : 0 < symVar s r t - (lookalikeS s r t) ^ 2 := by
    rw [lookalikeS_sq hr]
    nlinarith
  rw [lookalikeT_def, Real.sq_sqrt hsub.le]
  exact hsub

private lemma lookalikeT_sq_eq_of_neg {s r t : ℝ} (hr : 0 < r) (hγ : symKurtosis s r t < 0) :
    (lookalikeT s r t) ^ 2 = symVar s r t - (lookalikeS s r t) ^ 2 := by
  have hpos := lookalikeT_sq_pos_of_neg hr hγ
  rw [lookalikeT_def] at hpos ⊢
  by_contra hne
  have hlt : symVar s r t - (lookalikeS s r t) ^ 2 < 0 := by
    by_contra hge
    exact hne (Real.sq_sqrt (not_lt.mp hge))
  rw [Real.sqrt_eq_zero_of_nonpos hlt.le, sq, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma lookalikeVarPlus_pos_of_pos {s r t : ℝ} (hr : 0 < r) (hγ : 0 < symKurtosis s r t) :
    0 < lookalikeVarPlus s r t := by
  have hne : t ≠ 0 ∨ s ≠ 0 := symKurtosis_nondegenerate hγ.ne'
  have hv : 0 < symVar s r t := symVar_pos hr hne
  rw [lookalikeVarPlus_def]
  exact mul_pos hv (by linarith [Real.sqrt_nonneg (symKurtosis s r t / 3)])

private lemma lookalikeVarMinus_pos_of_pos {s r t : ℝ} (hr : 0 < r)
    (hγ : 0 < symKurtosis s r t) : 0 < lookalikeVarMinus s r t := by
  have hne : t ≠ 0 ∨ s ≠ 0 := symKurtosis_nondegenerate hγ.ne'
  have hv : 0 < symVar s r t := symVar_pos hr hne
  have hlt : symKurtosis s r t < 3 := symKurtosis_lt_three hr hne
  have hsqrt : √(symKurtosis s r t / 3) < 1 := by
    calc
      √(symKurtosis s r t / 3) < √1 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 1 := Real.sqrt_one
  rw [lookalikeVarMinus_def]
  exact mul_pos hv (sub_pos.mpr hsqrt)

private lemma isProbabilityMeasure_half_gaussianReal_add (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁ +
        (1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂) := by
  constructor
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- For `r > 0`, `lookalikeMeasure s r t` is a probability measure (`prop:lookalike`). -/
theorem isProbabilityMeasure_lookalikeMeasure {s r t : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (lookalikeMeasure s r t) := by
  let _ := hr
  rw [lookalikeMeasure_def]
  split_ifs
  · exact isProbabilityMeasure_half_gaussianReal_add _ _ _ _
  · infer_instance
  · exact isProbabilityMeasure_half_gaussianReal_add _ _ _ _

/-- The look-alike density is everywhere nonnegative. -/
theorem lookalikeDensity_nonneg (s r t x : ℝ) : 0 ≤ lookalikeDensity s r t x := by
  rw [lookalikeDensity_def]
  split_ifs
  · exact add_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
  · exact gaussianPDFReal_nonneg _ _ _
  · exact add_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))

/-- For `r, t > 0`, `lookalikeDensity s r t` is strictly positive everywhere. -/
theorem lookalikeDensity_pos {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    0 < lookalikeDensity s r t x := by
  rw [lookalikeDensity_def]
  split_ifs with hlt heq
  · have hv0 : NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _) ≠ 0 :=
      NNReal.coe_ne_zero.mp (lookalikeT_sq_pos_of_neg hr hlt).ne'
    exact add_pos (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ hv0))
      (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ hv0))
  · have hv : 0 < symVar s r t := symVar_pos hr (Or.inl ht.ne')
    have hv0 : Real.toNNReal (symVar s r t) ≠ 0 := by simp [hv]
    exact gaussianPDFReal_pos _ _ _ hv0
  · have hgt : 0 < symKurtosis s r t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hvp0 : Real.toNNReal (lookalikeVarPlus s r t) ≠ 0 := by
      simp [lookalikeVarPlus_pos_of_pos hr hgt]
    have hvm0 : Real.toNNReal (lookalikeVarMinus s r t) ≠ 0 := by
      simp [lookalikeVarMinus_pos_of_pos hr hgt]
    exact add_pos (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ hvp0))
      (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ hvm0))

private lemma continuous_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal m v) := by
  unfold gaussianPDFReal
  fun_prop

/-- For `r, t > 0`, `lookalikeDensity s r t` is continuous on `ℝ`. -/
theorem continuous_lookalikeDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Continuous (lookalikeDensity s r t) := by
  let _ := hr
  let _ := ht
  rw [funext (lookalikeDensity_def s r t)]
  split_ifs
  · exact ((continuous_gaussianPDFReal _ _).const_mul _).add
      ((continuous_gaussianPDFReal _ _).const_mul _)
  · exact continuous_gaussianPDFReal _ _
  · exact ((continuous_gaussianPDFReal _ _).const_mul _).add
      ((continuous_gaussianPDFReal _ _).const_mul _)

private lemma half_smul_gaussianReal_add_half_smul_eq_withDensity
    (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁ +
        (1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂ =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        ((1 / 2 : ℝ) * gaussianPDFReal m₁ v₁ x +
          (1 / 2 : ℝ) * gaussianPDFReal m₂ v₂ x)) := by
  rw [gaussianReal_of_var_ne_zero m₁ hv₁, gaussianReal_of_var_ne_zero m₂ hv₂]
  have hsmul (m : ℝ) (v : ℝ≥0) :
      (1 / 2 : ℝ≥0∞) • volume.withDensity (gaussianPDF m v) =
        volume.withDensity (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * gaussianPDFReal m v x)) := by
    rw [← withDensity_smul' (μ := (volume : Measure ℝ)) (1 / 2 : ℝ≥0∞) (gaussianPDF m v)
      (by norm_num)]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, gaussianPDF, ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hsmul m₁ v₁, hsmul m₂ v₂,
    ← withDensity_add_left (by fun_prop : Measurable fun x ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * gaussianPDFReal m₁ v₁ x))]
  congr 1
  funext x
  exact (ENNReal.ofReal_add (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
    (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))).symm

/-- For `r, t > 0`, `lookalikeMeasure s r t` is Lebesgue measure weighted by `lookalikeDensity`. -/
theorem lookalikeMeasure_eq_withDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    lookalikeMeasure s r t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (lookalikeDensity s r t x)) := by
  rw [lookalikeMeasure_def, funext (lookalikeDensity_def s r t)]
  split_ifs with hlt heq
  · have hv0 : NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _) ≠ 0 :=
      NNReal.coe_ne_zero.mp (lookalikeT_sq_pos_of_neg hr hlt).ne'
    exact half_smul_gaussianReal_add_half_smul_eq_withDensity _ _ hv0 hv0
  · have hv0 : Real.toNNReal (symVar s r t) ≠ 0 := by
      simp [symVar_pos hr (Or.inl ht.ne')]
    rw [gaussianReal_of_var_ne_zero 0 hv0]
    rfl
  · have hgt : 0 < symKurtosis s r t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hvp0 : Real.toNNReal (lookalikeVarPlus s r t) ≠ 0 := by
      simp [lookalikeVarPlus_pos_of_pos hr hgt]
    have hvm0 : Real.toNNReal (lookalikeVarMinus s r t) ≠ 0 := by
      simp [lookalikeVarMinus_pos_of_pos hr hgt]
    exact half_smul_gaussianReal_add_half_smul_eq_withDensity _ _ hvp0 hvm0

/-- Any random variable with law `lookalikeMeasure s r t` (`r, t > 0`) admits a Lebesgue PDF. -/
theorem hasPDF_lookalikeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hX : HasLaw X (lookalikeMeasure s r t) P) :
    HasPDF X P volume := by
  refine TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (f := fun x ↦ ENNReal.ofReal (lookalikeDensity s r t x))
    (continuous_lookalikeDensity hr ht).measurable.ennreal_ofReal.aemeasurable ?_
  rwa [← lookalikeMeasure_eq_withDensity hr ht]

/-- `lookalikeMeasure s r t` is invariant under negation `x ↦ -x` for all parameters. -/
instance isNegInvariant_lookalikeMeasure (s r t : ℝ) :
    (lookalikeMeasure s r t).IsNegInvariant where
  neg_eq_self := by
    change (lookalikeMeasure s r t).map (fun x : ℝ ↦ -x) = lookalikeMeasure s r t
    rw [lookalikeMeasure_def]
    split_ifs
    · rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
        gaussianReal_map_neg, gaussianReal_map_neg, neg_neg, add_comm] <;> fun_prop
    · rw [gaussianReal_map_neg, neg_zero]
    · rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
        gaussianReal_map_neg, gaussianReal_map_neg, neg_zero] <;> fun_prop

private lemma integrableExpSet_lookalikeMeasure_all (s r t : ℝ) :
    integrableExpSet id (lookalikeMeasure s r t) = Set.univ := by
  ext z
  simp only [mem_univ, iff_true, integrableExpSet, mem_ofPred_eq, id_eq]
  rw [lookalikeMeasure_def]
  split_ifs
  · exact ((integrable_exp_mul_gaussianReal z).smul_measure (by norm_num)).add_measure
      ((integrable_exp_mul_gaussianReal z).smul_measure (by norm_num))
  · exact integrable_exp_mul_gaussianReal z
  · exact ((integrable_exp_mul_gaussianReal z).smul_measure (by norm_num)).add_measure
      ((integrable_exp_mul_gaussianReal z).smul_measure (by norm_num))

/-- Every real exponential moment of `lookalikeMeasure s r t` is finite. -/
@[simp]
theorem integrableExpSet_lookalikeMeasure {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    integrableExpSet id (lookalikeMeasure s r t) = Set.univ := by
  let _ := hr; let _ := ht; exact integrableExpSet_lookalikeMeasure_all s r t

/-! ### Scale equivariance of `lookalikeMeasure` and `lookalikeDensity` -/

private lemma symVar_scale {s r t : ℝ} (ht : 0 < t) :
    symVar s r t = t ^ 2 * symVar (s / t) r 1 := by
  rw [symVar_def, symVar_def]; have ht0 : t ≠ 0 := ht.ne'; field_simp

private lemma symKappa4_scale {s r t : ℝ} (ht : 0 < t) :
    symKappa4 s r t = t ^ 4 * symKappa4 (s / t) r 1 := by
  rw [symKappa4_def, symKappa4_def]; have ht0 : t ≠ 0 := ht.ne'; field_simp

private lemma symKurtosis_scale {s r t : ℝ} (ht : 0 < t) :
    symKurtosis s r t = symKurtosis (s / t) r 1 := by
  rw [symKurtosis_def, symKurtosis_def, symKappa4_scale ht, symVar_scale ht]
  have ht0 : t ≠ 0 := ht.ne'
  by_cases hv : symVar (s / t) r 1 = 0
  · simp [hv]
  · field_simp

private lemma lookalikeS_scale {s r t : ℝ} (ht : 0 < t) :
    lookalikeS s r t = t * lookalikeS (s / t) r 1 := by
  rw [lookalikeS_def, lookalikeS_def, symVar_scale ht, symKurtosis_scale ht, mul_assoc,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

private lemma lookalikeT_scale {s r t : ℝ} (ht : 0 < t) :
    lookalikeT s r t = t * lookalikeT (s / t) r 1 := by
  rw [lookalikeT_def, lookalikeT_def, symVar_scale ht, lookalikeS_scale ht, mul_pow, ← mul_sub,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

private lemma lookalikeVarPlus_scale {s r t : ℝ} (ht : 0 < t) :
    lookalikeVarPlus s r t = t ^ 2 * lookalikeVarPlus (s / t) r 1 := by
  rw [lookalikeVarPlus_def, lookalikeVarPlus_def, symVar_scale ht, symKurtosis_scale ht, mul_assoc]

private lemma lookalikeVarMinus_scale {s r t : ℝ} (ht : 0 < t) :
    lookalikeVarMinus s r t = t ^ 2 * lookalikeVarMinus (s / t) r 1 := by
  rw [lookalikeVarMinus_def, lookalikeVarMinus_def, symVar_scale ht, symKurtosis_scale ht,
    mul_assoc]

/-- **Scale equivariance (measure form):** For `t > 0`, `lookalikeMeasure s r t` is the
pushforward of `lookalikeMeasure (s / t) r 1` under `y ↦ t * y`. -/
theorem lookalikeMeasure_scale {s r t : ℝ} (ht : 0 < t) :
    lookalikeMeasure s r t = (lookalikeMeasure (s / t) r 1).map (fun y ↦ t * y) := by
  symm
  rw [lookalikeMeasure_def, lookalikeMeasure_def, symKurtosis_scale ht]
  have ht2 : Real.toNNReal (t ^ 2) = NNReal.mk (t ^ 2) (sq_nonneg t) :=
    Real.toNNReal_of_nonneg (sq_nonneg t)
  split_ifs
  · rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
      gaussianReal_map_const_mul, gaussianReal_map_const_mul]
    · congr 2
      · congr 1
        · exact (lookalikeS_scale ht).symm
        · ext; simp [lookalikeT_scale ht, mul_pow]
      · congr 1
        · rw [mul_neg, lookalikeS_scale ht]
        · ext; simp [lookalikeT_scale ht, mul_pow]
    all_goals fun_prop
  · rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    rw [symVar_scale ht, Real.toNNReal_mul (sq_nonneg t), ht2]
  · rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
      gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero]
    · congr 2
      · congr 1
        rw [lookalikeVarPlus_scale ht, Real.toNNReal_mul (sq_nonneg t), ht2]
      · congr 1
        rw [lookalikeVarMinus_scale ht, Real.toNNReal_mul (sq_nonneg t), ht2]
    all_goals fun_prop

/-- **Scale equivariance (density form):** For `t > 0`,
`lookalikeDensity s r t x = t⁻¹ * lookalikeDensity (s / t) r 1 (x / t)`. -/
theorem lookalikeDensity_scale {s r t : ℝ} (ht : 0 < t) (x : ℝ) :
    lookalikeDensity s r t x = t⁻¹ * lookalikeDensity (s / t) r 1 (x / t) := by
  rw [lookalikeDensity_def, lookalikeDensity_def, symKurtosis_scale ht]
  have ht0 : t ≠ 0 := ht.ne'
  have hpdf (m : ℝ) (v : ℝ≥0) :
      t⁻¹ * gaussianPDFReal m v (x / t) =
        gaussianPDFReal (t * m) (NNReal.mk (t ^ 2) (sq_nonneg t) * v) x := by
    have h := gaussianPDFReal_inv_mul (μ := m) (v := v) ht0 x
    rw [abs_of_pos ht] at h
    rw [div_eq_inv_mul, h, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  have ht2 : Real.toNNReal (t ^ 2) = NNReal.mk (t ^ 2) (sq_nonneg t) :=
    Real.toNNReal_of_nonneg (sq_nonneg t)
  split_ifs
  · have hv : NNReal.mk (t ^ 2) (sq_nonneg t) *
        NNReal.mk ((lookalikeT (s / t) r 1) ^ 2) (sq_nonneg _) =
        NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _) := by
      ext; simp [lookalikeT_scale ht, mul_pow]
    rw [mul_add, mul_left_comm t⁻¹ (1 / 2 : ℝ), mul_left_comm t⁻¹ (1 / 2 : ℝ),
      hpdf, hpdf, lookalikeS_scale ht, mul_neg, hv]
  · rw [hpdf, mul_zero, symVar_scale ht, Real.toNNReal_mul (sq_nonneg t), ht2]
  · rw [mul_add, mul_left_comm t⁻¹ (1 / 2 : ℝ), mul_left_comm t⁻¹ (1 / 2 : ℝ),
      hpdf, hpdf, mul_zero, lookalikeVarPlus_scale ht, lookalikeVarMinus_scale ht,
      Real.toNNReal_mul (sq_nonneg t), Real.toNNReal_mul (sq_nonneg t), ht2]

/-! ### Exact MGF and 5-cumulant match (`prop:lookalike`) -/

private lemma mgf_half_gaussianReal_add (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) (z : ℝ) :
    mgf id ((1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁ +
        (1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂) z =
      (1 / 2 : ℝ) * Real.exp (m₁ * z + (v₁ : ℝ) * z ^ 2 / 2) +
        (1 / 2 : ℝ) * Real.exp (m₂ * z + (v₂ : ℝ) * z ^ 2 / 2) := by
  have hint₁ : Integrable (fun x : ℝ ↦ Real.exp (z * x))
      ((1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁) :=
    (integrable_exp_mul_gaussianReal z).smul_measure (by norm_num)
  have hint₂ : Integrable (fun x : ℝ ↦ Real.exp (z * x))
      ((1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂) :=
    (integrable_exp_mul_gaussianReal z).smul_measure (by norm_num)
  simp only [mgf, id_eq]
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure]
  have h12 : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  have hm₁ := congrFun (mgf_id_gaussianReal (μ := m₁) (v := v₁)) z
  have hm₂ := congrFun (mgf_id_gaussianReal (μ := m₂) (v := v₂)) z
  simp only [mgf, id_eq] at hm₁ hm₂
  rw [h12, smul_eq_mul, smul_eq_mul, hm₁, hm₂]

/-- Exact MGF of `lookalikeMeasure` in the platykurtic regime `γ₂ < 0`. -/
theorem mgf_lookalikeMeasure_of_lt {s r t : ℝ} (hr : 0 < r) (hγ : symKurtosis s r t < 0)
    (z : ℝ) :
    mgf id (lookalikeMeasure s r t) z =
      (1 / 2 : ℝ) * Real.exp (lookalikeS s r t * z + (lookalikeT s r t) ^ 2 * z ^ 2 / 2) +
        (1 / 2 : ℝ) * Real.exp (-lookalikeS s r t * z + (lookalikeT s r t) ^ 2 * z ^ 2 / 2) := by
  let _ := hr
  rw [lookalikeMeasure_def]
  split_ifs
  exact mgf_half_gaussianReal_add _ _ _ _ z

/-- Exact MGF of `lookalikeMeasure` in the mesokurtic regime `γ₂ = 0`. -/
theorem mgf_lookalikeMeasure_of_eq {s r t : ℝ} (hr : 0 < r) (hγ : symKurtosis s r t = 0)
    (z : ℝ) :
    mgf id (lookalikeMeasure s r t) z = Real.exp (symVar s r t * z ^ 2 / 2) := by
  rw [lookalikeMeasure_def]
  split_ifs with hlt
  · exact absurd hγ hlt.ne
  · have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := Real.toNNReal (symVar s r t))) z
    simpa [Real.coe_toNNReal _ (symVar_nonneg hr)] using hm

/-- Exact MGF of `lookalikeMeasure` in the leptokurtic regime `γ₂ > 0`. -/
theorem mgf_lookalikeMeasure_of_gt {s r t : ℝ} (hr : 0 < r) (hγ : 0 < symKurtosis s r t)
    (z : ℝ) :
    mgf id (lookalikeMeasure s r t) z =
      (1 / 2 : ℝ) * Real.exp (lookalikeVarPlus s r t * z ^ 2 / 2) +
        (1 / 2 : ℝ) * Real.exp (lookalikeVarMinus s r t * z ^ 2 / 2) := by
  rw [lookalikeMeasure_def]
  split_ifs with hlt heq
  · exact absurd hγ (lt_asymm hlt)
  · exact absurd heq hγ.ne'
  · rw [mgf_half_gaussianReal_add, Real.coe_toNNReal _ (lookalikeVarPlus_pos_of_pos hr hγ).le,
      Real.coe_toNNReal _ (lookalikeVarMinus_pos_of_pos hr hγ).le]
    simp

/-- Exact moment-generating function of `lookalikeMeasure s r t` across all three regimes. -/
theorem mgf_lookalikeMeasure {s r t : ℝ} (hr : 0 < r) (z : ℝ) :
    mgf id (lookalikeMeasure s r t) z =
      if symKurtosis s r t < 0 then
        (1 / 2 : ℝ) * Real.exp (lookalikeS s r t * z + (lookalikeT s r t) ^ 2 * z ^ 2 / 2) +
          (1 / 2 : ℝ) * Real.exp (-lookalikeS s r t * z + (lookalikeT s r t) ^ 2 * z ^ 2 / 2)
      else if symKurtosis s r t = 0 then
        Real.exp (symVar s r t * z ^ 2 / 2)
      else
        (1 / 2 : ℝ) * Real.exp (lookalikeVarPlus s r t * z ^ 2 / 2) +
          (1 / 2 : ℝ) * Real.exp (lookalikeVarMinus s r t * z ^ 2 / 2) := by
  split_ifs with hlt heq
  · exact mgf_lookalikeMeasure_of_lt hr hlt z
  · exact mgf_lookalikeMeasure_of_eq hr heq z
  · exact mgf_lookalikeMeasure_of_gt hr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)) z

private lemma integral_sq_half_gaussianReal_add (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    ∫ x, x ^ 2 ∂((1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁ +
        (1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂) =
      (1 / 2 : ℝ) * ((v₁ : ℝ) + m₁ ^ 2) + (1 / 2 : ℝ) * ((v₂ : ℝ) + m₂ ^ 2) := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2) ((1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁) :=
    (TauCeti.integrable_pow_gaussianReal m₁ v₁ 2).smul_measure (by norm_num)
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) ((1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂) :=
    (TauCeti.integrable_pow_gaussianReal m₂ v₂ 2).smul_measure (by norm_num)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    TauCeti.Probability.integral_sq_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal]
  norm_num [smul_eq_mul]

private lemma integral_pow_four_half_gaussianReal_add (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    ∫ x, x ^ 4 ∂((1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁ +
        (1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂) =
      (1 / 2 : ℝ) * (m₁ ^ 4 + 6 * m₁ ^ 2 * (v₁ : ℝ) + 3 * (v₁ : ℝ) ^ 2) +
        (1 / 2 : ℝ) * (m₂ ^ 4 + 6 * m₂ ^ 2 * (v₂ : ℝ) + 3 * (v₂ : ℝ) ^ 2) := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 4) ((1 / 2 : ℝ≥0∞) • gaussianReal m₁ v₁) :=
    (TauCeti.integrable_pow_gaussianReal m₁ v₁ 4).smul_measure (by norm_num)
  have h2 : Integrable (fun x : ℝ ↦ x ^ 4) ((1 / 2 : ℝ≥0∞) • gaussianReal m₂ v₂) :=
    (TauCeti.integrable_pow_gaussianReal m₂ v₂ 4).smul_measure (by norm_num)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_pow_four_gaussianReal, integral_pow_four_gaussianReal]
  norm_num [smul_eq_mul]

private lemma cumulant_lookalikeMeasure_two {s r t : ℝ} (hr : 0 < r) :
    cumulant (lookalikeMeasure s r t) 2 = symVar s r t := by
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (lookalikeMeasure s r t)) := by
    rw [integrableExpSet_lookalikeMeasure_all]; simp
  have hmem : MemLp id 2 (lookalikeMeasure s r t) := memLp_of_mem_interior_integrableExpSet h0 2
  have hm : ∫ x, x ∂(lookalikeMeasure s r t) = 0 := integral_eq_zero_of_odd fun x ↦ by simp
  rw [cumulant_two_eq_variance h0, variance_eq_sub hmem]
  simp only [id_eq, Pi.pow_apply, hm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero]
  rw [lookalikeMeasure_def]
  split_ifs with hlt heq
  · rw [integral_sq_half_gaussianReal_add]
    simp only [NNReal.coe_mk, neg_sq, lookalikeT_sq_eq_of_neg hr hlt]
    ring
  · rw [TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ (symVar_nonneg hr)]
    ring
  · have hgt : 0 < symKurtosis s r t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    rw [integral_sq_half_gaussianReal_add,
      Real.coe_toNNReal _ (lookalikeVarPlus_pos_of_pos hr hgt).le,
      Real.coe_toNNReal _ (lookalikeVarMinus_pos_of_pos hr hgt).le,
      lookalikeVarPlus_def, lookalikeVarMinus_def]
    ring

private lemma cumulant_lookalikeMeasure_four {s r t : ℝ} (hr : 0 < r) :
    cumulant (lookalikeMeasure s r t) 4 = symKappa4 s r t := by
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (lookalikeMeasure s r t)) := by
    rw [integrableExpSet_lookalikeMeasure_all]; simp
  have hmem : MemLp id 2 (lookalikeMeasure s r t) := memLp_of_mem_interior_integrableExpSet h0 2
  have hm : ∫ x, x ∂(lookalikeMeasure s r t) = 0 := integral_eq_zero_of_odd fun x ↦ by simp
  have hsq : ∫ x, x ^ 2 ∂(lookalikeMeasure s r t) = symVar s r t := by
    have hv := variance_eq_sub hmem
    simp only [id_eq, Pi.pow_apply, hm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hv
    rw [← hv, ← cumulant_two_eq_variance h0, cumulant_lookalikeMeasure_two hr]
  rw [cumulant_four_of_isNegInvariant h0, hsq, lookalikeMeasure_def]
  split_ifs with hlt heq
  · rw [integral_pow_four_half_gaussianReal_add]
    simp only [NNReal.coe_mk]
    have ht_eq := lookalikeT_sq_eq_of_neg hr hlt
    have hs4 : (lookalikeS s r t) ^ 4 = (symVar s r t) ^ 2 * (-symKurtosis s r t / 2) := by
      have hs2 := lookalikeS_sq (s := s) (t := t) hr
      calc
        (lookalikeS s r t) ^ 4 = ((lookalikeS s r t) ^ 2) ^ 2 := by ring
        _ = (symVar s r t * √(-symKurtosis s r t / 2)) ^ 2 := by rw [hs2]
        _ = (symVar s r t) ^ 2 * (√(-symKurtosis s r t / 2)) ^ 2 := by ring
        _ = (symVar s r t) ^ 2 * (-symKurtosis s r t / 2) := by rw [Real.sq_sqrt (by linarith)]
    have hcalc :
        (1 / 2 : ℝ) * ((lookalikeS s r t) ^ 4 +
            6 * (lookalikeS s r t) ^ 2 * (lookalikeT s r t) ^ 2 +
            3 * ((lookalikeT s r t) ^ 2) ^ 2) +
          (1 / 2 : ℝ) * ((-lookalikeS s r t) ^ 4 +
            6 * (-lookalikeS s r t) ^ 2 * (lookalikeT s r t) ^ 2 +
            3 * ((lookalikeT s r t) ^ 2) ^ 2) - 3 * (symVar s r t) ^ 2 =
        -2 * (lookalikeS s r t) ^ 4 := by
      rw [ht_eq]; ring
    rw [hcalc, hs4, symKurtosis_def]
    have hv0 : symVar s r t ≠ 0 := (symVar_pos hr (symKurtosis_nondegenerate hlt.ne)).ne'
    field_simp
  · rw [integral_pow_four_gaussianReal, Real.coe_toNNReal _ (symVar_nonneg hr)]
    ring_nf
    by_cases hst : t ≠ 0 ∨ s ≠ 0
    · have hv0 : (symVar s r t) ^ 2 ≠ 0 := (sq_pos_of_pos (symVar_pos hr hst)).ne'
      rw [symKurtosis_def, div_eq_zero_iff] at heq
      exact (heq.resolve_right hv0).symm
    · rw [not_or, not_ne_iff, not_ne_iff] at hst
      rcases hst with ⟨rfl, rfl⟩
      simp [symKappa4_def]
  · have hgt : 0 < symKurtosis s r t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    rw [integral_pow_four_half_gaussianReal_add,
      Real.coe_toNNReal _ (lookalikeVarPlus_pos_of_pos hr hgt).le,
      Real.coe_toNNReal _ (lookalikeVarMinus_pos_of_pos hr hgt).le,
      lookalikeVarPlus_def, lookalikeVarMinus_def]
    have hsq3 : (√(symKurtosis s r t / 3)) ^ 2 = symKurtosis s r t / 3 :=
      Real.sq_sqrt (by linarith)
    have hcalc :
        (1 / 2 : ℝ) * (0 ^ 4 + 6 * 0 ^ 2 * (symVar s r t * (1 + √(symKurtosis s r t / 3))) +
            3 * (symVar s r t * (1 + √(symKurtosis s r t / 3))) ^ 2) +
          (1 / 2 : ℝ) * (0 ^ 4 + 6 * 0 ^ 2 * (symVar s r t * (1 - √(symKurtosis s r t / 3))) +
            3 * (symVar s r t * (1 - √(symKurtosis s r t / 3))) ^ 2) - 3 * (symVar s r t) ^ 2 =
        3 * (symVar s r t) ^ 2 * (√(symKurtosis s r t / 3)) ^ 2 := by ring
    rw [hcalc, hsq3, symKurtosis_def]
    have hv0 : symVar s r t ≠ 0 := (symVar_pos hr (symKurtosis_nondegenerate hgt.ne')).ne'
    field_simp

/-- **Five-cumulant match (`prop:lookalike`):** For `r > 0`, `lookalikeMeasure s r t` and
`symG2M2Measure s r t` have identical cumulants of orders `1, 2, 3, 4, 5`. -/
theorem cumulant_lookalikeMeasure_eq {s r t : ℝ} (hr : 0 < r) : ∀ k ∈ Set.Icc 1 5,
    cumulant (lookalikeMeasure s r t) k = cumulant (symG2M2Measure s r t) k := by
  intro k hk
  rcases hk with ⟨hk1, hk5⟩
  interval_cases k
  · exact (cumulant_odd_of_isNegInvariant (lookalikeMeasure s r t) 0).trans
      (cumulant_symG2M2Measure_odd hr 0).symm
  · exact (cumulant_lookalikeMeasure_two hr).trans (cumulant_symG2M2Measure_two hr).symm
  · exact (cumulant_odd_of_isNegInvariant (lookalikeMeasure s r t) 1).trans
      (cumulant_symG2M2Measure_odd hr 1).symm
  · exact (cumulant_lookalikeMeasure_four hr).trans (cumulant_symG2M2Measure_four hr).symm
  · exact (cumulant_odd_of_isNegInvariant (lookalikeMeasure s r t) 2).trans
      (cumulant_symG2M2Measure_odd hr 2).symm

/-- **Hard-membership weak limit (`prop:lookalike`):** When `r > 0`, `t > 0`, and `γ₂ < 0`,
as concentration `c → 0⁺` (`𝓝[>] 0`), the symmetric graded mixture
`symG2M2Measure (lookalikeS s r t) (c / 2) (lookalikeT s r t)` converges weakly to
`lookalikeMeasure s r t`. -/
theorem tendsto_symG2M2Measure_lookalike_nhdsGT_zero {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hγ : excessKurtosis (symG2M2Measure s r t) < 0) :
    Tendsto (fun c : ℝ ↦
      if hc : 0 < c then
        let _ := isProbabilityMeasure_symG2M2Measure (s := lookalikeS s r t)
          (r := c / 2) (t := lookalikeT s r t) (half_pos hc)
        (symG2M2Measure (lookalikeS s r t) (c / 2) (lookalikeT s r t)).toProbabilityMeasure
      else (Measure.dirac (0 : ℝ)).toProbabilityMeasure) (𝓝[>] 0)
      (𝓝 (let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
        (lookalikeMeasure s r t).toProbabilityMeasure)) := by
  have hlt : symKurtosis s r t < 0 := by
    rwa [← excessKurtosis_symG2M2Measure hr (Or.inl ht.ne')]
  have hp : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hbase := tendsto_g2m2Measure_concentration_nhdsGT_zero hp
    (lookalikeS s r t) (-lookalikeS s r t) (lookalikeT s r t) (lookalikeT s r t)
  have hlim_eq :
      (ENNReal.ofReal (1 / 2 : ℝ) •
          gaussianReal (lookalikeS s r t) (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) +
        ENNReal.ofReal (1 - 1 / 2 : ℝ) •
          gaussianReal (-lookalikeS s r t) (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _))) =
      lookalikeMeasure s r t := by
    rw [lookalikeMeasure_def]
    split_ifs
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    have hhalf' : ENNReal.ofReal (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [hhalf, hhalf']
  have hlim_prob :
      (let _ := isProbabilityMeasure_twoPointGaussianMixture hp
          (lookalikeS s r t) (-lookalikeS s r t) (lookalikeT s r t) (lookalikeT s r t);
        (ENNReal.ofReal (1 / 2 : ℝ) •
            gaussianReal (lookalikeS s r t) (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _)) +
          ENNReal.ofReal (1 - 1 / 2 : ℝ) •
            gaussianReal (-lookalikeS s r t)
              (NNReal.mk ((lookalikeT s r t) ^ 2) (sq_nonneg _))).toProbabilityMeasure) =
      (let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr;
        (lookalikeMeasure s r t).toProbabilityMeasure) := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [Measure.coe_toProbabilityMeasure] using hlim_eq
  rw [hlim_prob] at hbase
  refine hbase.congr fun c ↦ ?_
  dsimp only
  split_ifs with hc
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, symG2M2Measure_def]
    have h12 : c * (1 / 2 : ℝ) = c / 2 := by ring
    have h12' : c * (1 - 1 / 2 : ℝ) = c / 2 := by ring
    rw [h12, h12']
  · rfl

/-- Hard-membership weak limit (`prop:lookalike`) indexed by `Ioi (0 : ℝ)` along `atBot`. -/
theorem tendsto_symG2M2Measure_lookalike_atBot {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hγ : excessKurtosis (symG2M2Measure s r t) < 0) :
    Tendsto (fun c : Ioi (0 : ℝ) ↦
      let _ := isProbabilityMeasure_symG2M2Measure (s := lookalikeS s r t)
        (r := (c : ℝ) / 2) (t := lookalikeT s r t) (half_pos c.2)
      (symG2M2Measure (lookalikeS s r t) ((c : ℝ) / 2) (lookalikeT s r t)).toProbabilityMeasure)
      atBot
      (𝓝 (let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
        (lookalikeMeasure s r t).toProbabilityMeasure)) := by
  have ht' := (tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ))).mpr
    (tendsto_symG2M2Measure_lookalike_nhdsGT_zero hr ht hγ)
  refine ht'.congr fun c ↦ ?_
  dsimp only [Function.comp_def]
  split_ifs with h
  · rfl
  · exact absurd c.2 h

end Papers.arxiv_2611_21863
end
