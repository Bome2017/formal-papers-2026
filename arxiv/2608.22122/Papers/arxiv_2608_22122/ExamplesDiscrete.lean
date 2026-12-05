/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2608_22122.FinalSizeAndSurvival

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete Susceptibility Distributions and Finite ODE Closures

This module formalizes Sections 4.2 and 4.4 of Izyumtseva, KhudaBukhsh, Gomes, and Rempala
(`arXiv:2608.22122`), deriving explicit Laplace transforms, tilted mean susceptibilities,
resistant atoms, divergent inverse moments, and closed compartmental ODE systems for Poisson
and finite discrete susceptibility laws. (Section 4.3 on negative-binomial susceptibility is
formalized in `Papers/arxiv-2608.22122/ExampleNegBin.lean`.)

## Main declarations

- `Papers.«arxiv-2608.22122».poissonSusceptibilityMeasure`: the `Poisson(θ)` susceptibility law
  on `ℝ`, its Laplace transform `exp(θ (exp(-a) - 1))`, tilted mean `θ exp(-a)`, resistant
  atom `exp(-θ)`, infinite inverse moment `𝔼[1 / Λ] = ∞`, accessible range
  `exp(-θ) < s(t) / s₀ ≤ 1`, and reduced logarithmic ODE closures `hasDerivAt_detSusceptible_*`
  and `hasDerivAt_detInfectious_*`.
- `Papers.«arxiv-2608.22122».finiteDiscreteSusceptibilityMeasure` and
  `Papers.«arxiv-2608.22122».discreteClassSusceptible`: finite discrete susceptibility laws,
  their Laplace transform and tilted mean, and the exact `(m + 2)`-dimensional multigroup ODE
  closure for `detSusceptible` and `detInfectious`.

## Source correspondence

- Section 4.2: `poissonSusceptibilityMeasure`,
  `susceptibilityLaplace_poissonSusceptibilityMeasure`,
  `tiltedSusceptibilityMean_poissonSusceptibilityMeasure`,
  `poissonSusceptibilityMeasure_real_singleton_zero`,
  `lintegral_inv_poissonSusceptibilityMeasure_eq_top`,
  `susceptibilityLaplaceInv_poissonSusceptibilityMeasure`,
  `compartmentIncidenceCoeff_poissonSusceptibilityMeasure`,
  `accessible_range_poissonSusceptibilityMeasure`,
  `detSusceptible_div_mem_Ioc_poissonSusceptibilityMeasure`,
  `hasDerivAt_susceptible_poissonSusceptibilityMeasure`,
  `hasDerivAt_detSusceptible_poissonSusceptibilityMeasure`, and
  `hasDerivAt_detInfectious_poissonSusceptibilityMeasure`.
- Section 4.4: `finiteDiscreteSusceptibilityMeasure`,
  `susceptibilityLaplace_finiteDiscreteSusceptibilityMeasure`,
  `tiltedSusceptibilityMean_finiteDiscreteSusceptibilityMeasure`,
  `discreteClassSusceptible`, `sum_discreteClassSusceptible`,
  `detSusceptible_eq_sum_discreteClassSusceptible`,
  `hasDerivAt_discreteClassSusceptible`,
  `hasDerivAt_discreteClassSusceptible_detPressure`,
  `hasDerivAt_sum_discreteClassSusceptible`,
  `hasDerivAt_detSusceptible_finiteDiscrete`,
  `hasDerivAt_infectious_discreteClassSusceptible`, and
  `hasDerivAt_detInfectious_finiteDiscrete`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

section Poisson

/-- The `Poisson(θ)` susceptibility distribution pushed forward from `ℕ` to `ℝ`. -/
@[expose] noncomputable def poissonSusceptibilityMeasure (θ : ℝ) : Measure ℝ :=
  (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `poissonSusceptibilityMeasure`. -/
theorem poissonSusceptibilityMeasure_def (θ : ℝ) :
    poissonSusceptibilityMeasure θ = (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) :=
  rfl

/-- `poissonSusceptibilityMeasure θ` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_poissonSusceptibilityMeasure (θ : ℝ) :
    IsProbabilityMeasure (poissonSusceptibilityMeasure θ) :=
  ⟨by
    rw [poissonSusceptibilityMeasure_def, Measure.map_apply measurable_from_top MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `poissonSusceptibilityMeasure θ` is supported on `[0, ∞)`. -/
theorem poissonSusceptibilityMeasure_Iio_zero (θ : ℝ) :
    poissonSusceptibilityMeasure θ (Iio 0) = 0 := by
  rw [poissonSusceptibilityMeasure_def, Measure.map_apply measurable_from_top measurableSet_Iio]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
    ext n
    simp
  simp [hpre]

/-- The identity is integrable under `poissonSusceptibilityMeasure θ`. -/
theorem integrable_id_poissonSusceptibilityMeasure (θ : ℝ) :
    Integrable id (poissonSusceptibilityMeasure θ) :=
  memLp_one_iff_integrable.mp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure θ.toNNReal 1)

/-- First moment `∫ x, x ∂(poissonSusceptibilityMeasure θ) = θ` for `0 ≤ θ`. -/
theorem integral_id_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x, x ∂(poissonSusceptibilityMeasure θ) = θ := by
  rw [poissonSusceptibilityMeasure_def,
    TauCeti.Probability.integral_id_map_cast_poissonMeasure θ.toNNReal,
    Real.coe_toNNReal θ hθ]

/-- Laplace transform `G(a) = exp(θ * (exp(-a) - 1))` for `Poisson(θ)` susceptibility. -/
theorem susceptibilityLaplace_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    susceptibilityLaplace (poissonSusceptibilityMeasure θ) a =
      Real.exp (θ * (Real.exp (-a) - 1)) := by
  rw [susceptibilityLaplace_eq_mgf_neg, poissonSusceptibilityMeasure_def]
  have hmgf := congr_fun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure θ.toNNReal) (-a)
  change mgf (fun x : ℝ ↦ x) _ (-a) = Real.exp (θ * (Real.exp (-a) - 1))
  rw [hmgf, Real.coe_toNNReal θ hθ]

/-- Derivative `G'(a) = -θ * exp(-a) * exp(θ * (exp(-a) - 1))` for `a ≥ 0`. -/
theorem susceptibilityLaplaceDeriv_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 ≤ θ)
    {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplaceDeriv (poissonSusceptibilityMeasure θ) a =
      -θ * Real.exp (-a) * Real.exp (θ * (Real.exp (-a) - 1)) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp [integral_id_poissonSusceptibilityMeasure hθ]
  · have hd1 : HasDerivAt (susceptibilityLaplace (poissonSusceptibilityMeasure θ))
        (susceptibilityLaplaceDeriv (poissonSusceptibilityMeasure θ) a) a :=
      hasDerivAt_susceptibilityLaplace (poissonSusceptibilityMeasure_Iio_zero θ)
        (integrable_id_poissonSusceptibilityMeasure θ) hpos
    have hd2 : HasDerivAt (fun b ↦ Real.exp (θ * (Real.exp (-b) - 1)))
        (-θ * Real.exp (-a) * Real.exp (θ * (Real.exp (-a) - 1))) a := by
      have hinner : HasDerivAt (fun b ↦ θ * (Real.exp (-b) - 1))
          (θ * (Real.exp (-a) * (-1))) a :=
        (((hasDerivAt_id a).neg.exp.sub_const (1 : ℝ)).const_mul θ)
      refine (hinner.exp).congr_deriv ?_
      ring
    have heq : susceptibilityLaplace (poissonSusceptibilityMeasure θ) =
        fun b ↦ Real.exp (θ * (Real.exp (-b) - 1)) :=
      funext (susceptibilityLaplace_poissonSusceptibilityMeasure hθ)
    rw [heq] at hd1
    exact hd1.unique hd2

/-- Exponentially tilted mean susceptibility `λ̄(a) = θ * exp(-a)` for `Poisson(θ)`. -/
theorem tiltedSusceptibilityMean_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 ≤ θ)
    {a : ℝ} (ha : 0 ≤ a) :
    tiltedSusceptibilityMean (poissonSusceptibilityMeasure θ) a = θ * Real.exp (-a) := by
  rw [tiltedSusceptibilityMean_eq_neg_deriv_div,
    susceptibilityLaplaceDeriv_poissonSusceptibilityMeasure hθ ha,
    susceptibilityLaplace_poissonSusceptibilityMeasure hθ]
  have hexp : Real.exp (θ * (Real.exp (-a) - 1)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]

/-- Resistant subpopulation mass `ℙ(Λ = 0) = exp(-θ)` for `Poisson(θ)` susceptibility. -/
theorem poissonSusceptibilityMeasure_real_singleton_zero {θ : ℝ} (hθ : 0 ≤ θ) :
    (poissonSusceptibilityMeasure θ).real {0} = Real.exp (-θ) := by
  rw [poissonSusceptibilityMeasure_def, Measure.real,
    Measure.map_apply measurable_from_top (measurableSet_singleton 0)]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by
    ext n
    simp
  rw [hpre]
  have h0 := TauCeti.Probability.poissonMeasure_real_singleton_zero θ.toNNReal
  simpa [Measure.real, Real.coe_toNNReal θ hθ] using h0

private lemma poisson_inv_arg_mem_Ioc {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ioc (Real.exp (-θ)) 1) :
    1 + Real.log x / θ ∈ Ioc (0 : ℝ) 1 := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos (-θ)) hx.1
  have hlog_gt : -θ < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos (-θ)) hx.1
    rwa [Real.log_exp] at this
  have hlog_le : Real.log x ≤ 0 := by
    have := Real.log_le_log hx_pos hx.2
    rwa [Real.log_one] at this
  have hdiv_gt : -1 < Real.log x / θ := by
    rw [lt_div_iff₀ hθ]
    linarith
  have hdiv_le : Real.log x / θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_le hθ.le
  exact ⟨by linarith, by linarith⟩

/-- Inverse Laplace transform `G⁻¹(x) = -log(1 + log(x) / θ)` for `x ∈ (exp(-θ), 1]`. -/
theorem susceptibilityLaplaceInv_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 < θ)
    {x : ℝ} (hx : x ∈ Ioc (Real.exp (-θ)) 1) :
    susceptibilityLaplaceInv (poissonSusceptibilityMeasure θ) x =
      -Real.log (1 + Real.log x / θ) := by
  have harg := poisson_inv_arg_mem_Ioc hθ hx
  have hx_pos : 0 < x := lt_trans (Real.exp_pos (-θ)) hx.1
  let a : ℝ := -Real.log (1 + Real.log x / θ)
  have ha_nonneg : 0 ≤ a := by
    have hle : Real.log (1 + Real.log x / θ) ≤ 0 := by
      have := Real.log_le_log harg.1 harg.2
      rwa [Real.log_one] at this
    dsimp [a]
    linarith
  have hGa : susceptibilityLaplace (poissonSusceptibilityMeasure θ) a = x := by
    rw [susceptibilityLaplace_poissonSusceptibilityMeasure hθ.le]
    have hna : -a = Real.log (1 + Real.log x / θ) := neg_neg _
    rw [hna, Real.exp_log harg.1]
    have hmul : θ * (1 + Real.log x / θ - 1) = Real.log x := by
      field_simp [hθ.ne']
      ring
    rw [hmul, Real.exp_log hx_pos]
  have hp0 : (poissonSusceptibilityMeasure θ).real {0} < 1 := by
    rw [poissonSusceptibilityMeasure_real_singleton_zero hθ.le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hinv := susceptibilityLaplaceInv_susceptibilityLaplace
    (poissonSusceptibilityMeasure_Iio_zero θ) hp0 ha_nonneg
  rwa [hGa] at hinv

/-- Compartment-variable incidence coefficient `ψ(x) = θ + log(x)` on `(exp(-θ), 1]`. -/
theorem compartmentIncidenceCoeff_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 < θ)
    {x : ℝ} (hx : x ∈ Ioc (Real.exp (-θ)) 1) :
    compartmentIncidenceCoeff (poissonSusceptibilityMeasure θ) x = θ + Real.log x := by
  have harg := poisson_inv_arg_mem_Ioc hθ hx
  have ha_nonneg : 0 ≤ -Real.log (1 + Real.log x / θ) := by
    have hle : Real.log (1 + Real.log x / θ) ≤ 0 := by
      have := Real.log_le_log harg.1 harg.2
      rwa [Real.log_one] at this
    linarith
  rw [compartmentIncidenceCoeff_def,
    susceptibilityLaplaceInv_poissonSusceptibilityMeasure hθ hx,
    tiltedSusceptibilityMean_poissonSusceptibilityMeasure hθ.le ha_nonneg,
    neg_neg, Real.exp_log harg.1]
  field_simp [hθ.ne']

/-- For `a ≥ 0` and `θ > 0`, `G(a) ∈ (exp(-θ), 1]`. -/
theorem susceptibilityLaplace_mem_Ioc_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 < θ)
    {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplace (poissonSusceptibilityMeasure θ) a ∈ Ioc (Real.exp (-θ)) 1 := by
  rw [susceptibilityLaplace_poissonSusceptibilityMeasure hθ.le]
  have hexp_pos : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have hexp_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨Real.exp_lt_exp.mpr (by nlinarith), Real.exp_le_one_iff.mpr (by nlinarith)⟩

/-- Dynamically accessible susceptible range `exp(-θ) ≤ G(a) ≤ 1` for `a ≥ 0`. -/
theorem accessible_range_poissonSusceptibilityMeasure {θ : ℝ} (hθ : 0 < θ)
    {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-θ) ≤ susceptibilityLaplace (poissonSusceptibilityMeasure θ) a ∧
      susceptibilityLaplace (poissonSusceptibilityMeasure θ) a ≤ 1 := by
  have hmem := susceptibilityLaplace_mem_Ioc_poissonSusceptibilityMeasure hθ ha
  exact ⟨hmem.1.le, hmem.2⟩

/-- Reduced logarithmic ODE closure for `Poisson(θ)` susceptibility:
`s'(t) = -τ (θ + log(s(t)/s₀)) s(t) ι(t)`. -/
theorem hasDerivAt_susceptible_poissonSusceptibilityMeasure {θ s₀ τ t : ℝ}
    (hθ : 0 < θ) (hs₀ : 0 < s₀) {A s ι : ℝ → ℝ}
    (hs : ∀ u, s u = s₀ * susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A u))
    (ha : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) :
    HasDerivAt s (-τ * (θ + Real.log (s t / s₀)) * s t * ι t) t := by
  have hG_mem := susceptibilityLaplace_mem_Ioc_poissonSusceptibilityMeasure hθ ha
  have hψ := compartmentIncidenceCoeff_poissonSusceptibilityMeasure hθ hG_mem
  have hratio : s t / s₀ = susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A t) := by
    rw [hs t]
    exact mul_div_cancel_left₀ _ hs₀.ne'
  have hG_deriv : HasDerivAt (susceptibilityLaplace (poissonSusceptibilityMeasure θ))
      (susceptibilityLaplaceDeriv (poissonSusceptibilityMeasure θ) (A t)) (A t) := by
    rcases eq_or_lt_of_le ha with h0 | hpos
    · have hd : HasDerivAt (fun b ↦ Real.exp (θ * (Real.exp (-b) - 1)))
          (-θ * Real.exp (-A t) * Real.exp (θ * (Real.exp (-A t) - 1))) (A t) := by
        have hinner : HasDerivAt (fun b ↦ θ * (Real.exp (-b) - 1))
            (θ * (Real.exp (-A t) * (-1))) (A t) :=
          (((hasDerivAt_id (A t)).neg.exp.sub_const (1 : ℝ)).const_mul θ)
        refine (hinner.exp).congr_deriv ?_
        ring
      have heq : susceptibilityLaplace (poissonSusceptibilityMeasure θ) =
          fun b ↦ Real.exp (θ * (Real.exp (-b) - 1)) :=
        funext (susceptibilityLaplace_poissonSusceptibilityMeasure hθ.le)
      rw [heq, susceptibilityLaplaceDeriv_poissonSusceptibilityMeasure hθ.le ha]
      exact hd
    · exact hasDerivAt_susceptibilityLaplace (poissonSusceptibilityMeasure_Iio_zero θ)
        (integrable_id_poissonSusceptibilityMeasure θ) hpos
  have hcomp : HasDerivAt
      (fun u ↦ s₀ * susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A u))
      (s₀ * (susceptibilityLaplaceDeriv (poissonSusceptibilityMeasure θ) (A t) * (τ * ι t))) t :=
    (hG_deriv.comp t hA).const_mul s₀
  have hseq : s = fun u ↦ s₀ * susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A u) :=
    funext hs
  rw [hseq]
  refine hcomp.congr_deriv ?_
  have hG_pos : 0 < susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A t) :=
    susceptibilityLaplace_pos (poissonSusceptibilityMeasure_Iio_zero θ) ha
  have hG_ne : susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A t) ≠ 0 := hG_pos.ne'
  have htilt : tiltedSusceptibilityMean (poissonSusceptibilityMeasure θ) (A t) =
      θ + Real.log (s t / s₀) := by
    rw [hratio, ← hψ,
      compartmentIncidenceCoeff_comp_susceptibilityLaplace
        (poissonSusceptibilityMeasure_Iio_zero θ)
        (by
          rw [poissonSusceptibilityMeasure_real_singleton_zero hθ.le]
          exact Real.exp_lt_one_iff.mpr (by linarith)) ha]
  rw [tiltedSusceptibilityMean_eq_neg_deriv_div] at htilt
  have hderiv_eq : susceptibilityLaplaceDeriv (poissonSusceptibilityMeasure θ) (A t) =
      -(θ + Real.log (s t / s₀)) *
        susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A t) := by
    have := congr_arg
      (fun z ↦ -(z * susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A t))) htilt
    field_simp [hG_ne] at this ⊢
    linarith
  rw [hderiv_eq, hs t]
  ring

/-- Reduced infectious ODE closure for `Poisson(θ)` susceptibility:
`ι'(t) = τ (θ + log(s(t)/s₀)) s(t) ι(t) - γ ι(t)`. -/
theorem hasDerivAt_infectious_poissonSusceptibilityMeasure {θ s₀ τ γ t : ℝ}
    (hθ : 0 < θ) (hs₀ : 0 < s₀) {A s ι r : ℝ → ℝ}
    (hs : ∀ u, s u = s₀ * susceptibilityLaplace (poissonSusceptibilityMeasure θ) (A u))
    (hι : ∀ u, ι u = 1 - s u - r u)
    (ha : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) (hr : HasDerivAt r (γ * ι t) t) :
    HasDerivAt ι (τ * (θ + Real.log (s t / s₀)) * s t * ι t - γ * ι t) t := by
  have hιeq : ι = fun u ↦ 1 - s u - r u := funext hι
  rw [hιeq]
  refine (((hasDerivAt_const t (1 : ℝ)).sub
    (hasDerivAt_susceptible_poissonSusceptibilityMeasure hθ hs₀ hs ha hA)).sub hr).congr_deriv ?_
  rw [hι t]
  ring

/-- Because `Poisson(θ)` assigns positive mass `exp(-θ)` to `0`, `𝔼[1 / Λ] = ∞`. -/
theorem lintegral_inv_poissonSusceptibilityMeasure_eq_top {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂(poissonSusceptibilityMeasure θ)) = ⊤ := by
  refine lintegral_inv_eq_top_of_singleton_zero_pos ?_
  rw [pos_iff_ne_zero]
  intro h0
  have hreal : (poissonSusceptibilityMeasure θ).real {0} = 0 := by simp [Measure.real, h0]
  rw [poissonSusceptibilityMeasure_real_singleton_zero hθ] at hreal
  exact (Real.exp_pos (-θ)).ne' hreal

/-- Dynamically accessible susceptible range `s(t) / s₀ ∈ (exp(-θ), 1]` for `t ≥ 0` under
`Poisson(θ)` susceptibility. -/
theorem detSusceptible_div_mem_Ioc_poissonSusceptibilityMeasure {θ τ γ s₀ r₀ t : ℝ}
    (hθ : 0 < θ) (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (ht : 0 ≤ t) :
    detSusceptible (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t / s₀ ∈
      Ioc (Real.exp (-θ)) 1 := by
  have hμ := poissonSusceptibilityMeasure_Iio_zero θ
  have hm1 := integrable_id_poissonSusceptibilityMeasure θ
  have hp0_lt : (poissonSusceptibilityMeasure θ).real {0} < 1 := by
    rw [poissonSusceptibilityMeasure_real_singleton_zero hθ.le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hmem := detSusceptible_div_mem_Ioc hμ hm1 hp0_lt hτ hγ hs₀ hinit ht
  rwa [poissonSusceptibilityMeasure_real_singleton_zero hθ.le] at hmem

/-- Reduced logarithmic ODE closure for `detSusceptible` under `Poisson(θ)` susceptibility
(`t > 0`). -/
theorem hasDerivAt_detSusceptible_poissonSusceptibilityMeasure {θ τ γ s₀ r₀ t : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (ht : 0 < t) :
    HasDerivAt (detSusceptible (poissonSusceptibilityMeasure θ) τ γ s₀ r₀)
      (-τ * (θ + Real.log (detSusceptible (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t / s₀)) *
        detSusceptible (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t *
        detInfectious (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t) t := by
  have hμ := poissonSusceptibilityMeasure_Iio_zero θ
  have hm1 := integrable_id_poissonSusceptibilityMeasure θ
  exact hasDerivAt_susceptible_poissonSusceptibilityMeasure hθ hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)

/-- Reduced logarithmic ODE closure for `detInfectious` under `Poisson(θ)` susceptibility
(`t > 0`). -/
theorem hasDerivAt_detInfectious_poissonSusceptibilityMeasure {θ τ γ s₀ r₀ t : ℝ}
    (hθ : 0 < θ) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1)
    (ht : 0 < t) :
    HasDerivAt (detInfectious (poissonSusceptibilityMeasure θ) τ γ s₀ r₀)
      (τ * (θ + Real.log (detSusceptible (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t / s₀)) *
        detSusceptible (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t *
        detInfectious (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t -
        γ * detInfectious (poissonSusceptibilityMeasure θ) τ γ s₀ r₀ t) t := by
  have hμ := poissonSusceptibilityMeasure_Iio_zero θ
  have hm1 := integrable_id_poissonSusceptibilityMeasure θ
  exact hasDerivAt_infectious_poissonSusceptibilityMeasure hθ hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (fun u ↦ detInfectious_def _ _ _ _ _ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)
    (hasDerivAt_detRemoved hμ hm1 hτ hγ hs₀.le hinit ht)

end Poisson

section FiniteDiscrete

/-- Finite discrete susceptibility distribution `∑ j, p_j δ_{λ_j}`. -/
@[expose] noncomputable def finiteDiscreteSusceptibilityMeasure {m : ℕ}
    (lam p : Fin m → ℝ) : Measure ℝ :=
  ∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (lam j)

/-- Definitional unfolding of `finiteDiscreteSusceptibilityMeasure`. -/
theorem finiteDiscreteSusceptibilityMeasure_def {m : ℕ}
    (lam p : Fin m → ℝ) :
    finiteDiscreteSusceptibilityMeasure lam p =
      ∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac (lam j) :=
  rfl

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ j ∈ s, μ j) E = ∑ j ∈ s, μ j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- `finiteDiscreteSusceptibilityMeasure lam p` is a probability measure when `p ≥ 0` and
`∑ j, p j = 1`. -/
theorem isProbabilityMeasure_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    (lam p : Fin m → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j : Fin m, p j = 1) :
    IsProbabilityMeasure (finiteDiscreteSusceptibilityMeasure lam p) := by
  refine ⟨?_⟩
  rw [finiteDiscreteSusceptibilityMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp0 j), hpsum, ENNReal.ofReal_one]

/-- `finiteDiscreteSusceptibilityMeasure lam p` is supported on `[0, ∞)` when `lam ≥ 0`. -/
theorem finiteDiscreteSusceptibilityMeasure_Iio_zero {m : ℕ}
    {lam : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j) (p : Fin m → ℝ) :
    finiteDiscreteSusceptibilityMeasure lam p (Iio 0) = 0 := by
  rw [finiteDiscreteSusceptibilityMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [smul_apply, not_lt.mpr (hlam j)]

/-- Every function is integrable under `finiteDiscreteSusceptibilityMeasure lam p`. -/
theorem integrable_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    (lam p : Fin m → ℝ) (f : ℝ → ℝ) :
    Integrable f (finiteDiscreteSusceptibilityMeasure lam p) := by
  rw [finiteDiscreteSusceptibilityMeasure_def, integrable_finsetSum_measure]
  intro j _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- In particular, `id` is integrable under `finiteDiscreteSusceptibilityMeasure lam p`. -/
theorem integrable_id_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    (lam p : Fin m → ℝ) :
    Integrable id (finiteDiscreteSusceptibilityMeasure lam p) :=
  integrable_finiteDiscreteSusceptibilityMeasure lam p id

/-- Expectation `∫ x, f x ∂(finiteDiscreteSusceptibilityMeasure lam p) = ∑ j, p_j f(λ_j)`
for `p ≥ 0`. -/
theorem integral_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    {lam p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (f : ℝ → ℝ) :
    ∫ x, f x ∂(finiteDiscreteSusceptibilityMeasure lam p) =
      ∑ j : Fin m, p j * f (lam j) := by
  rw [finiteDiscreteSusceptibilityMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp j), integral_dirac, smul_eq_mul]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Mean susceptibility `𝔼[Λ] = ∑ j, p_j λ_j` for finite discrete susceptibility. -/
theorem integral_id_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    {lam p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∫ x, x ∂(finiteDiscreteSusceptibilityMeasure lam p) =
      ∑ j : Fin m, p j * lam j :=
  integral_finiteDiscreteSusceptibilityMeasure hp id

/-- Laplace transform `G(a) = ∑ j, p_j exp(-λ_j a)` for finite discrete susceptibility. -/
theorem susceptibilityLaplace_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    {lam p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (a : ℝ) :
    susceptibilityLaplace (finiteDiscreteSusceptibilityMeasure lam p) a =
      ∑ j : Fin m, p j * Real.exp (-lam j * a) := by
  rw [susceptibilityLaplace_def, integral_finiteDiscreteSusceptibilityMeasure hp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Derivative `G'(a) = -∑ j, λ_j p_j exp(-λ_j a)` for finite discrete susceptibility. -/
theorem susceptibilityLaplaceDeriv_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    {lam p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (a : ℝ) :
    susceptibilityLaplaceDeriv (finiteDiscreteSusceptibilityMeasure lam p) a =
      -∑ j : Fin m, lam j * p j * Real.exp (-lam j * a) := by
  rw [susceptibilityLaplaceDeriv_def, integral_finiteDiscreteSusceptibilityMeasure hp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Exponentially tilted mean susceptibility
`λ̄(a) = (∑ j, λ_j p_j exp(-λ_j a)) / (∑ j, p_j exp(-λ_j a))`. -/
theorem tiltedSusceptibilityMean_finiteDiscreteSusceptibilityMeasure {m : ℕ}
    {lam p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (a : ℝ) :
    tiltedSusceptibilityMean (finiteDiscreteSusceptibilityMeasure lam p) a =
      (∑ j : Fin m, lam j * p j * Real.exp (-lam j * a)) /
        (∑ j : Fin m, p j * Real.exp (-lam j * a)) := by
  rw [tiltedSusceptibilityMean_eq_neg_deriv_div,
    susceptibilityLaplaceDeriv_finiteDiscreteSusceptibilityMeasure hp a,
    susceptibilityLaplace_finiteDiscreteSusceptibilityMeasure hp a,
    neg_neg]

/-- Resistant subpopulation mass `(finiteDiscreteSusceptibilityMeasure lam p).real {0}` equals
the combined probability mass of classes with `λ_j = 0`. -/
theorem finiteDiscreteSusceptibilityMeasure_real_singleton_zero {m : ℕ}
    {lam p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) :
    (finiteDiscreteSusceptibilityMeasure lam p).real {0} =
      ∑ j : Fin m with lam j = 0, p j := by
  rw [Measure.real, finiteDiscreteSusceptibilityMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hj : lam j = 0 <;> simp [hj])),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : lam j = 0
  · simp [hj, ENNReal.toReal_ofReal (hp j)]
  · simp [hj]

/-- Susceptible fraction `s_j(t) = s₀ p_j exp(-λ_j A(t))` in susceptibility class `j`. -/
@[expose] noncomputable def discreteClassSusceptible {m : ℕ} (s₀ : ℝ)
    (lam p : Fin m → ℝ) (A : ℝ → ℝ) (j : Fin m) (t : ℝ) : ℝ :=
  s₀ * p j * Real.exp (-lam j * A t)

/-- Definitional unfolding of `discreteClassSusceptible`. -/
theorem discreteClassSusceptible_def {m : ℕ} (s₀ : ℝ)
    (lam p : Fin m → ℝ) (A : ℝ → ℝ) (j : Fin m) (t : ℝ) :
    discreteClassSusceptible s₀ lam p A j t = s₀ * p j * Real.exp (-lam j * A t) :=
  rfl

/-- Applied evaluation of `discreteClassSusceptible`. -/
@[simp]
theorem discreteClassSusceptible_apply {m : ℕ} (s₀ : ℝ)
    (lam p : Fin m → ℝ) (A : ℝ → ℝ) (j : Fin m) (t : ℝ) :
    discreteClassSusceptible s₀ lam p A j t = s₀ * p j * Real.exp (-lam j * A t) :=
  rfl

/-- Total susceptible fraction `∑ j, s_j(t) = s₀ G(A(t))`. -/
theorem sum_discreteClassSusceptible {m : ℕ} (s₀ : ℝ)
    (lam : Fin m → ℝ) {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (A : ℝ → ℝ) (t : ℝ) :
    ∑ j : Fin m, discreteClassSusceptible s₀ lam p A j t =
      s₀ * susceptibilityLaplace (finiteDiscreteSusceptibilityMeasure lam p) (A t) := by
  simp only [discreteClassSusceptible_apply,
    susceptibilityLaplace_finiteDiscreteSusceptibilityMeasure hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Class-wise susceptible differential equation `s_j'(t) = -τ λ_j s_j(t) ι(t)`. -/
theorem hasDerivAt_discreteClassSusceptible {m : ℕ} (s₀ : ℝ)
    (lam p : Fin m → ℝ) {A ι : ℝ → ℝ} {τ t : ℝ}
    (hA : HasDerivAt A (τ * ι t) t) (j : Fin m) :
    HasDerivAt (discreteClassSusceptible s₀ lam p A j)
      (-τ * lam j * discreteClassSusceptible s₀ lam p A j t * ι t) t := by
  have hd : HasDerivAt (fun u ↦ s₀ * p j * Real.exp (-lam j * A u))
      (s₀ * p j * (Real.exp (-lam j * A t) * (-lam j * (τ * ι t)))) t :=
    ((hA.const_mul (-lam j)).exp).const_mul (s₀ * p j)
  refine hd.congr_deriv ?_
  simp only [discreteClassSusceptible_apply]
  ring

/-- Total susceptible differential equation `s'(t) = -τ (∑ j, λ_j s_j(t)) ι(t)`. -/
theorem hasDerivAt_sum_discreteClassSusceptible {m : ℕ} (s₀ : ℝ)
    (lam p : Fin m → ℝ) {A s ι : ℝ → ℝ} {τ t : ℝ}
    (hs : ∀ u, s u = ∑ j : Fin m, discreteClassSusceptible s₀ lam p A j u)
    (hA : HasDerivAt A (τ * ι t) t) :
    HasDerivAt s
      (-τ * (∑ j : Fin m, lam j * discreteClassSusceptible s₀ lam p A j t) * ι t) t := by
  have hsum : HasDerivAt (fun u ↦ ∑ j : Fin m, discreteClassSusceptible s₀ lam p A j u)
      (∑ j : Fin m, -τ * lam j * discreteClassSusceptible s₀ lam p A j t * ι t) t :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_discreteClassSusceptible s₀ lam p hA j
  have hseq : s = fun u ↦ ∑ j : Fin m, discreteClassSusceptible s₀ lam p A j u := funext hs
  rw [hseq]
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact `(m + 2)`-dimensional ODE closure for the infectious compartment:
`ι'(t) = τ ι(t) (∑ j, λ_j s_j(t)) - γ ι(t)`. -/
theorem hasDerivAt_infectious_discreteClassSusceptible {m : ℕ} (s₀ : ℝ)
    (lam p : Fin m → ℝ) {A s ι r : ℝ → ℝ} {τ γ t : ℝ}
    (hs : ∀ u, s u = ∑ j : Fin m, discreteClassSusceptible s₀ lam p A j u)
    (hι : ∀ u, ι u = 1 - s u - r u)
    (hA : HasDerivAt A (τ * ι t) t)
    (hr : HasDerivAt r (γ * ι t) t) :
    HasDerivAt ι
      (τ * ι t * (∑ j : Fin m, lam j * discreteClassSusceptible s₀ lam p A j t) - γ * ι t) t := by
  have hιeq : ι = fun u ↦ 1 - s u - r u := funext hι
  rw [hιeq]
  refine (((hasDerivAt_const t (1 : ℝ)).sub
    (hasDerivAt_sum_discreteClassSusceptible s₀ lam p hs hA)).sub hr).congr_deriv ?_
  rw [hι t]
  ring

/-- Class-wise susceptible ODE `s_j'(t) = -τ λ_j s_j(t) ι(t)` along `A = detPressure`
(`t > 0`). -/
theorem hasDerivAt_discreteClassSusceptible_detPressure {m : ℕ}
    {lam p : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hp : ∀ j, 0 ≤ p j)
    (hpsum : ∑ j : Fin m, p j = 1)
    {τ γ s₀ r₀ t : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    (ht : 0 < t) (j : Fin m) :
    HasDerivAt
      (discreteClassSusceptible s₀ lam p
        (detPressure (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀) j)
      (-τ * lam j *
        discreteClassSusceptible s₀ lam p
          (detPressure (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀) j t *
        detInfectious (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_finiteDiscreteSusceptibilityMeasure lam p hp hpsum
  have hμ := finiteDiscreteSusceptibilityMeasure_Iio_zero hlam p
  have hm1 := integrable_id_finiteDiscreteSusceptibilityMeasure lam p
  exact hasDerivAt_discreteClassSusceptible s₀ lam p
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀ hinit ht) j

/-- Total deterministic susceptible fraction equals the sum of class-wise fractions:
`detSusceptible μ ... t = ∑ j, s_j(t)`. -/
theorem detSusceptible_eq_sum_discreteClassSusceptible {m : ℕ}
    {lam p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (τ γ s₀ r₀ t : ℝ) :
    detSusceptible (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀ t =
      ∑ j : Fin m, discreteClassSusceptible s₀ lam p
        (detPressure (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀) j t := by
  rw [detSusceptible_def, sum_discreteClassSusceptible s₀ lam hp]

/-- Total susceptible ODE `s'(t) = -τ (∑ j, λ_j s_j(t)) ι(t)` for finite discrete
susceptibility (`t > 0`). -/
theorem hasDerivAt_detSusceptible_finiteDiscrete {m : ℕ}
    {lam p : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hp : ∀ j, 0 ≤ p j)
    (hpsum : ∑ j : Fin m, p j = 1)
    {τ γ s₀ r₀ t : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    (ht : 0 < t) :
    HasDerivAt (detSusceptible (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀)
      (-τ *
        (∑ j : Fin m, lam j *
          discreteClassSusceptible s₀ lam p
            (detPressure (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀) j t) *
        detInfectious (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_finiteDiscreteSusceptibilityMeasure lam p hp hpsum
  have hμ := finiteDiscreteSusceptibilityMeasure_Iio_zero hlam p
  have hm1 := integrable_id_finiteDiscreteSusceptibilityMeasure lam p
  exact hasDerivAt_sum_discreteClassSusceptible s₀ lam p
    (fun u ↦ detSusceptible_eq_sum_discreteClassSusceptible hp τ γ s₀ r₀ u)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀ hinit ht)

/-- Exact `(m + 2)`-dimensional ODE closure for `detInfectious` under finite discrete
susceptibility (`t > 0`): `ι'(t) = τ ι(t) (∑ j, λ_j s_j(t)) - γ ι(t)`. -/
theorem hasDerivAt_detInfectious_finiteDiscrete {m : ℕ}
    {lam p : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hp : ∀ j, 0 ≤ p j)
    (hpsum : ∑ j : Fin m, p j = 1)
    {τ γ s₀ r₀ t : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    (ht : 0 < t) :
    HasDerivAt (detInfectious (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀)
      (τ * detInfectious (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀ t *
          (∑ j : Fin m, lam j *
            discreteClassSusceptible s₀ lam p
              (detPressure (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀) j t) -
        γ * detInfectious (finiteDiscreteSusceptibilityMeasure lam p) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_finiteDiscreteSusceptibilityMeasure lam p hp hpsum
  have hμ := finiteDiscreteSusceptibilityMeasure_Iio_zero hlam p
  have hm1 := integrable_id_finiteDiscreteSusceptibilityMeasure lam p
  exact hasDerivAt_infectious_discreteClassSusceptible s₀ lam p
    (fun u ↦ detSusceptible_eq_sum_discreteClassSusceptible hp τ γ s₀ r₀ u)
    (fun u ↦ detInfectious_def _ _ _ _ _ u)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀ hinit ht)
    (hasDerivAt_detRemoved hμ hm1 hτ hγ hs₀ hinit ht)

end FiniteDiscrete

end Papers.arxiv_2608_22122
