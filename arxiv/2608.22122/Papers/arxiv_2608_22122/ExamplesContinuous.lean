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

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import Papers.arxiv_2608_22122.DeterministicLimit

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Transforms

/-!
# Continuous Susceptibility Examples: Gamma and Inverse-Gaussian Closures

This module formalizes the two continuous susceptibility distributions admitting explicit
closed compartmental ODE reductions in Section 4 of Izyumtseva, KhudaBukhsh, Gomes, and Rempala:
the Gamma family (benchmark power-law incidence model and its homogeneous limit) and the
Inverse-Gaussian family (rational-logarithmic incidence model).

## Main declarations

- `Papers.«arxiv-2608.22122».susceptibilityLaplace_gammaMeasure`,
  `Papers.«arxiv-2608.22122».tiltedSusceptibilityMean_gammaMeasure`,
  `Papers.«arxiv-2608.22122».susceptibilityLaplaceInv_gammaMeasure`,
  `Papers.«arxiv-2608.22122».compartmentIncidenceCoeff_gammaMeasure`: closed-form transforms and
  incidence coefficient `ψ(x) = (α / κ) x ^ (1 / α)` for `Gamma(α, κ)`.
- `Papers.«arxiv-2608.22122».hasDerivAt_detSusceptible_gammaMeasure`,
  `Papers.«arxiv-2608.22122».hasDerivAt_detSusceptible_gammaMeasure_rpow`, and
  `Papers.«arxiv-2608.22122».hasDerivAt_detInfectious_gammaMeasure`: reduced power-law
  compartmental ODEs for `detSusceptible` and `detInfectious`.
- `Papers.«arxiv-2608.22122».tendsto_susceptibilityLaplace_gammaMeasure_atTop`,
  `Papers.«arxiv-2608.22122».tendsto_tiltedSusceptibilityMean_gammaMeasure_atTop`, and
  `Papers.«arxiv-2608.22122».tendsto_compartmentIncidenceCoeff_gammaMeasure_atTop`: convergence to
  the homogeneous SIR model as `α → ∞` with fixed mean `m₁ = α / κ`.
- `Papers.«arxiv-2608.22122».susceptibilityLaplace_inverseGaussianMeasure`,
  `Papers.«arxiv-2608.22122».tiltedSusceptibilityMean_inverseGaussianMeasure`,
  `Papers.«arxiv-2608.22122».susceptibilityLaplaceInv_inverseGaussianMeasure`,
  `Papers.«arxiv-2608.22122».compartmentIncidenceCoeff_inverseGaussianMeasure`: closed-form
  transforms and rational-logarithmic incidence coefficient `ψ(x) = m / (1 - (m / ν) log x)`
  for `IG(m, ν)`.
- `Papers.«arxiv-2608.22122».hasDerivAt_detSusceptible_inverseGaussianMeasure` and
  `Papers.«arxiv-2608.22122».hasDerivAt_detInfectious_inverseGaussianMeasure`: reduced
  rational-logarithmic compartmental ODEs for `detSusceptible` and `detInfectious`.

## Source correspondence

- Section 4.1 (Gamma: the benchmark power-law model): `gammaMeasure_Iio_zero`,
  `gammaMeasure_real_singleton_zero`, `tiltedSusceptibilityMean_gammaMeasure_zero`,
  `susceptibilityLaplace_gammaMeasure`, `susceptibilityLaplaceDeriv_gammaMeasure`,
  `tiltedSusceptibilityMean_gammaMeasure`, `susceptibilityLaplaceInv_gammaMeasure`,
  `compartmentIncidenceCoeff_gammaMeasure`, `hasDerivAt_susceptible_gammaMeasure`,
  `hasDerivAt_infectious_gammaMeasure`, `hasDerivAt_detSusceptible_gammaMeasure`,
  `hasDerivAt_detSusceptible_gammaMeasure_rpow`, `hasDerivAt_detInfectious_gammaMeasure`,
  `tendsto_susceptibilityLaplace_gammaMeasure_atTop`,
  `tendsto_tiltedSusceptibilityMean_gammaMeasure_atTop`, and
  `tendsto_compartmentIncidenceCoeff_gammaMeasure_atTop`.
- Section 4.5 (Inverse-Gaussian logarithmic-incidence model):
  `inverseGaussianMeasure_Iio_zero`, `inverseGaussianMeasure_real_singleton_zero`,
  `tiltedSusceptibilityMean_inverseGaussianMeasure_zero`,
  `susceptibilityLaplace_inverseGaussianMeasure`,
  `susceptibilityLaplaceDeriv_inverseGaussianMeasure`,
  `tiltedSusceptibilityMean_inverseGaussianMeasure`,
  `susceptibilityLaplaceInv_inverseGaussianMeasure`,
  `compartmentIncidenceCoeff_inverseGaussianMeasure`,
  `hasDerivAt_susceptible_inverseGaussianMeasure`, `hasDerivAt_infectious_inverseGaussianMeasure`,
  `hasDerivAt_detSusceptible_inverseGaussianMeasure`, and
  `hasDerivAt_detInfectious_inverseGaussianMeasure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

/-! ### Section 4.1: Gamma susceptibility distribution -/

section GammaExample

private lemma integrable_id_gammaMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Integrable id (gammaMeasure α κ) := by
  convert integrable_pow_gammaMeasure hα hκ 1 using 1
  ext x
  simp

/-- `gammaMeasure α κ` assigns zero mass to `(-∞, 0)`. -/
theorem gammaMeasure_Iio_zero (α κ : ℝ) : gammaMeasure α κ (Iio 0) = 0 :=
  measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
    (ae_iff.mp (ae_pos_gammaMeasure α κ))

/-- `gammaMeasure α κ` has no atom at `0`. -/
theorem gammaMeasure_real_singleton_zero (α κ : ℝ) : (gammaMeasure α κ).real {0} = 0 := by
  simp [Measure.real]

/-- Mean susceptibility under `Gamma(α, κ)` equals `α / κ`. -/
@[simp]
theorem tiltedSusceptibilityMean_gammaMeasure_zero {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    tiltedSusceptibilityMean (gammaMeasure α κ) 0 = α / κ := by
  have _ := isProbabilityMeasure_gammaMeasure hα hκ
  rw [tiltedSusceptibilityMean_zero, integral_id_gammaMeasure hα hκ]

private lemma susceptibilityLaplace_gammaMeasure_of_gt {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {a : ℝ} (ha : -κ < a) :
    susceptibilityLaplace (gammaMeasure α κ) a = (κ / (κ + a)) ^ α := by
  rw [susceptibilityLaplace_eq_mgf_neg, mgf_id_gammaMeasure hα hκ (by linarith)]
  have h1 : 1 - (-a) / κ = (κ + a) / κ := by
    field_simp [hκ.ne']
    ring
  have hpos : 0 < (κ + a) / κ := div_pos (by linarith) hκ
  rw [h1, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]

/-- Laplace transform `G(a) = (κ / (κ + a)) ^ α` for `Λ ~ Gamma(α, κ)` and `a ≥ 0`. -/
theorem susceptibilityLaplace_gammaMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplace (gammaMeasure α κ) a = (κ / (κ + a)) ^ α :=
  susceptibilityLaplace_gammaMeasure_of_gt hα hκ (by linarith)

private lemma hasDerivAt_susceptibilityLaplace_gammaMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {a : ℝ} (ha : -κ < a) :
    HasDerivAt (susceptibilityLaplace (gammaMeasure α κ))
      (-(α / (κ + a)) * (κ / (κ + a)) ^ α) a := by
  have hka : 0 < κ + a := by linarith
  have hq : HasDerivAt (fun b : ℝ ↦ κ / (κ + b)) (κ * (-1 / (κ + a) ^ 2)) a := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id a).const_add κ).inv hka.ne').const_mul κ
  have hrpow := hq.rpow_const (Or.inl (div_pos hκ hka).ne') (p := α)
  have hev : susceptibilityLaplace (gammaMeasure α κ) =ᶠ[𝓝 a]
      fun b : ℝ ↦ (κ / (κ + b)) ^ α := by
    filter_upwards [Ioi_mem_nhds ha] with b hb
    exact susceptibilityLaplace_gammaMeasure_of_gt hα hκ hb
  refine (hrpow.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsub : (κ / (κ + a)) ^ (α - 1) = (κ / (κ + a)) ^ α / (κ / (κ + a)) := by
    rw [Real.rpow_sub (div_pos hκ hka), Real.rpow_one]
  rw [hsub]
  field_simp [hκ.ne', hka.ne']

/-- Derivative `G'(a) = -(α / (κ + a)) (κ / (κ + a)) ^ α` for `Λ ~ Gamma(α, κ)` and `a ≥ 0`. -/
theorem susceptibilityLaplaceDeriv_gammaMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplaceDeriv (gammaMeasure α κ) a =
      -(α / (κ + a)) * (κ / (κ + a)) ^ α := by
  have _ := isProbabilityMeasure_gammaMeasure hα hκ
  have hd1 := (hasDerivAt_susceptibilityLaplace_gammaMeasure hα hκ (by linarith)).hasDerivWithinAt
    (s := Ici 0)
  have hd2 := hasDerivWithinAt_susceptibilityLaplace_Ici (gammaMeasure_Iio_zero α κ)
    (integrable_id_gammaMeasure hα hκ) ha
  exact (uniqueDiffOn_Ici 0 a ha).eq_deriv _ hd2 hd1

/-- Tilted mean susceptibility `λ̄(a) = α / (κ + a)` for `Λ ~ Gamma(α, κ)` and `a ≥ 0`. -/
theorem tiltedSusceptibilityMean_gammaMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {a : ℝ} (ha : 0 ≤ a) :
    tiltedSusceptibilityMean (gammaMeasure α κ) a = α / (κ + a) := by
  rw [tiltedSusceptibilityMean_eq_neg_deriv_div,
    susceptibilityLaplaceDeriv_gammaMeasure hα hκ ha,
    susceptibilityLaplace_gammaMeasure hα hκ ha]
  have hka : 0 < κ + a := by linarith
  have hpow : (κ / (κ + a)) ^ α ≠ 0 := (Real.rpow_pos_of_pos (div_pos hκ hka) α).ne'
  field_simp [hka.ne', hpow]

/-- Inverse Laplace transform `G⁻¹(x) = κ (x ^ (-(1 / α)) - 1)` on `(0, 1]` for `Gamma(α, κ)`. -/
theorem susceptibilityLaplaceInv_gammaMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {x : ℝ} (hx : x ∈ Ioc 0 1) :
    susceptibilityLaplaceInv (gammaMeasure α κ) x = κ * (x ^ (-(1 / α)) - 1) := by
  have _ := isProbabilityMeasure_gammaMeasure hα hκ
  let a : ℝ := κ * (x ^ (-(1 / α)) - 1)
  have hexp_nonpos : -(1 / α) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hα.le)
  have h1le : 1 ≤ x ^ (-(1 / α)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 hexp_nonpos
  have ha0 : 0 ≤ a := mul_nonneg hκ.le (sub_nonneg.mpr h1le)
  have hGa : susceptibilityLaplace (gammaMeasure α κ) a = x := by
    rw [susceptibilityLaplace_gammaMeasure hα hκ ha0]
    have hka : κ + a = κ * x ^ (-(1 / α)) := by
      dsimp only [a]
      ring
    rw [hka, div_mul_cancel_left₀ hκ.ne', Real.rpow_neg hx.1.le, inv_inv,
      ← Real.rpow_mul hx.1.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hp0 : (gammaMeasure α κ).real {0} < 1 := by
    rw [gammaMeasure_real_singleton_zero]
    exact zero_lt_one
  conv_lhs => rw [← hGa]
  exact susceptibilityLaplaceInv_susceptibilityLaplace (gammaMeasure_Iio_zero α κ) hp0 ha0

/-- Compartment-variable incidence coefficient `ψ(x) = (α / κ) x ^ (1 / α)` on `(0, 1]` for
`Gamma(α, κ)`. -/
theorem compartmentIncidenceCoeff_gammaMeasure {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {x : ℝ} (hx : x ∈ Ioc 0 1) :
    compartmentIncidenceCoeff (gammaMeasure α κ) x = (α / κ) * x ^ (1 / α) := by
  have hexp_nonpos : -(1 / α) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hα.le)
  have h1le : 1 ≤ x ^ (-(1 / α)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 hexp_nonpos
  have ha0 : 0 ≤ κ * (x ^ (-(1 / α)) - 1) := mul_nonneg hκ.le (sub_nonneg.mpr h1le)
  change tiltedSusceptibilityMean (gammaMeasure α κ)
    (susceptibilityLaplaceInv (gammaMeasure α κ) x) = _
  rw [susceptibilityLaplaceInv_gammaMeasure hα hκ hx,
    tiltedSusceptibilityMean_gammaMeasure hα hκ ha0]
  have hka : κ + κ * (x ^ (-(1 / α)) - 1) = κ * x ^ (-(1 / α)) := by ring
  rw [hka, div_mul_eq_div_div, Real.rpow_neg hx.1.le, div_inv_eq_mul]

/-- Reduced power-law ODE closure for Gamma susceptibility:
`s'(t) = -τ (α / κ) (s(t) / s₀) ^ (1 / α) s(t) ι(t)`. -/
theorem hasDerivAt_susceptible_gammaMeasure {α κ τ s₀ t : ℝ} {s A ι : ℝ → ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hs₀ : 0 < s₀)
    (hs_eq : ∀ u, s u = s₀ * susceptibilityLaplace (gammaMeasure α κ) (A u))
    (hAt : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) :
    HasDerivAt s (-τ * (α / κ) * (s t / s₀) ^ (1 / α) * s t * ι t) t := by
  have hG := hasDerivAt_susceptibilityLaplace_gammaMeasure hα hκ (by linarith : -κ < A t)
  have hcomp := (hG.comp t hA).const_mul s₀
  have hfun : (fun u ↦ s₀ * (susceptibilityLaplace (gammaMeasure α κ) ∘ A) u) = s :=
    funext fun u ↦ (hs_eq u).symm
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have hka : 0 < κ + A t := by linarith
  have hst : s t = s₀ * (κ / (κ + A t)) ^ α := by
    rw [hs_eq t, susceptibilityLaplace_gammaMeasure hα hκ hAt]
  have hdiv : s t / s₀ = (κ / (κ + A t)) ^ α := by
    rw [hst, mul_div_cancel_left₀ _ hs₀.ne']
  have hrpow : (s t / s₀) ^ (1 / α) = κ / (κ + A t) := by
    rw [hdiv, ← Real.rpow_mul (div_pos hκ hka).le, mul_one_div_cancel hα.ne', Real.rpow_one]
  rw [hrpow, hst]
  field_simp [hκ.ne', hka.ne']

/-- Equivalent power-law form `s'(t) = -τ (α / (κ s₀ ^ (1 / α))) s(t) ^ (1 + 1 / α) ι(t)`. -/
theorem hasDerivAt_susceptible_gammaMeasure_rpow {α κ τ s₀ t : ℝ} {s A ι : ℝ → ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hs₀ : 0 < s₀)
    (hs_eq : ∀ u, s u = s₀ * susceptibilityLaplace (gammaMeasure α κ) (A u))
    (hAt : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) :
    HasDerivAt s (-τ * (α / (κ * s₀ ^ (1 / α))) * s t ^ (1 + 1 / α) * ι t) t := by
  refine (hasDerivAt_susceptible_gammaMeasure hα hκ hs₀ hs_eq hAt hA).congr_deriv ?_
  have hka : 0 < κ + A t := by linarith
  have hst_pos : 0 < s t := by
    rw [hs_eq t, susceptibilityLaplace_gammaMeasure hα hκ hAt]
    exact mul_pos hs₀ (Real.rpow_pos_of_pos (div_pos hκ hka) α)
  rw [Real.div_rpow hst_pos.le hs₀.le, Real.rpow_add hst_pos, Real.rpow_one]
  have hs₀_ne : s₀ ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hs₀ (1 / α)).ne'
  field_simp [hκ.ne', hs₀_ne]

/-- Reduced power-law infectious ODE closure for Gamma susceptibility:
`ι'(t) = τ (α / κ) (s(t) / s₀) ^ (1 / α) s(t) ι(t) - γ ι(t)`. -/
theorem hasDerivAt_infectious_gammaMeasure {α κ τ γ s₀ t : ℝ} {s ι r A : ℝ → ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hs₀ : 0 < s₀)
    (hs_eq : ∀ u, s u = s₀ * susceptibilityLaplace (gammaMeasure α κ) (A u))
    (hsum : ∀ u, s u + ι u + r u = 1)
    (hAt : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) (hr : HasDerivAt r (γ * ι t) t) :
    HasDerivAt ι (τ * (α / κ) * (s t / s₀) ^ (1 / α) * s t * ι t - γ * ι t) t := by
  have hs := hasDerivAt_susceptible_gammaMeasure hα hκ hs₀ hs_eq hAt hA
  refine ((((hasDerivAt_const t (1 : ℝ)).sub hs).sub hr).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by simp only [Pi.sub_apply]; linarith [hsum u])).congr_deriv ?_
  ring

/-- Homogeneous limit of the Gamma Laplace transform: as `α → ∞` with fixed mean `m₁ = α / κ`,
`G(a) → exp(-m₁ * a)`. -/
theorem tendsto_susceptibilityLaplace_gammaMeasure_atTop {m₁ a : ℝ} (hm₁ : 0 < m₁) (ha : 0 ≤ a) :
    Tendsto (fun α : ℝ ↦ susceptibilityLaplace (gammaMeasure α (α / m₁)) a)
      atTop (𝓝 (Real.exp (-m₁ * a))) := by
  have hlim0 : Tendsto (fun α : ℝ ↦ ((1 + m₁ * a / α) ^ α)⁻¹) atTop
      (𝓝 ((Real.exp (m₁ * a))⁻¹)) :=
    (Real.tendsto_one_add_div_rpow_exp (m₁ * a)).inv₀ (Real.exp_ne_zero _)
  rw [← Real.exp_neg, ← neg_mul] at hlim0
  refine hlim0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hκ : 0 < α / m₁ := div_pos hα hm₁
  rw [susceptibilityLaplace_gammaMeasure hα hκ ha]
  have hbase : 0 ≤ 1 + m₁ * a / α := by positivity
  have hquot : (α / m₁) / (α / m₁ + a) = (1 + m₁ * a / α)⁻¹ := by
    have hden : α / m₁ + a ≠ 0 := by positivity
    have hden2 : 1 + m₁ * a / α ≠ 0 := by positivity
    field_simp [hm₁.ne', hα.ne', hden, hden2]
  rw [hquot, Real.inv_rpow hbase]

/-- Homogeneous limit of the Gamma compartment incidence coefficient: as `α → ∞` with fixed
mean `m₁ = α / κ`, `ψ(x) → m₁` for every `x ∈ (0, 1]`. -/
theorem tendsto_compartmentIncidenceCoeff_gammaMeasure_atTop {m₁ x : ℝ}
    (hm₁ : 0 < m₁) (hx : x ∈ Ioc 0 1) :
    Tendsto (fun α : ℝ ↦ compartmentIncidenceCoeff (gammaMeasure α (α / m₁)) x)
      atTop (𝓝 m₁) := by
  have hinv : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrpow : Tendsto (fun α : ℝ ↦ x ^ ((1 : ℝ) / α)) atTop (𝓝 (x ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hx.1.ne').tendsto.comp hinv
  have hlim : Tendsto (fun α : ℝ ↦ m₁ * x ^ ((1 : ℝ) / α)) atTop (𝓝 (m₁ * 1)) := by
    simpa [Real.rpow_zero] using tendsto_const_nhds.mul hrpow
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hκ : 0 < α / m₁ := div_pos hα hm₁
  rw [compartmentIncidenceCoeff_gammaMeasure hα hκ hx, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hα.ne']

/-- Reduced power-law ODE closure for `detSusceptible` under Gamma susceptibility (`t > 0`). -/
theorem hasDerivAt_detSusceptible_gammaMeasure {α κ τ γ s₀ r₀ t : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀)
    (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detSusceptible (gammaMeasure α κ) τ γ s₀ r₀)
      (-τ * (α / κ) *
          (detSusceptible (gammaMeasure α κ) τ γ s₀ r₀ t / s₀) ^ (1 / α) *
        detSusceptible (gammaMeasure α κ) τ γ s₀ r₀ t *
        detInfectious (gammaMeasure α κ) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_gammaMeasure hα hκ
  have hμ := gammaMeasure_Iio_zero α κ
  have hm1 := integrable_id_gammaMeasure hα hκ
  exact hasDerivAt_susceptible_gammaMeasure hα hκ hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)

/-- Equivalent power-law `detSusceptible` ODE `s' = -τ (α / (κ s₀ ^ (1 / α))) s ^ (1 + 1 / α) ι`
for Gamma susceptibility (`t > 0`). -/
theorem hasDerivAt_detSusceptible_gammaMeasure_rpow {α κ τ γ s₀ r₀ t : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀)
    (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detSusceptible (gammaMeasure α κ) τ γ s₀ r₀)
      (-τ * (α / (κ * s₀ ^ (1 / α))) *
        detSusceptible (gammaMeasure α κ) τ γ s₀ r₀ t ^ (1 + 1 / α) *
        detInfectious (gammaMeasure α κ) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_gammaMeasure hα hκ
  have hμ := gammaMeasure_Iio_zero α κ
  have hm1 := integrable_id_gammaMeasure hα hκ
  exact hasDerivAt_susceptible_gammaMeasure_rpow hα hκ hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)

/-- Reduced power-law ODE closure for `detInfectious` under Gamma susceptibility (`t > 0`). -/
theorem hasDerivAt_detInfectious_gammaMeasure {α κ τ γ s₀ r₀ t : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀)
    (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detInfectious (gammaMeasure α κ) τ γ s₀ r₀)
      (τ * (α / κ) *
          (detSusceptible (gammaMeasure α κ) τ γ s₀ r₀ t / s₀) ^ (1 / α) *
        detSusceptible (gammaMeasure α κ) τ γ s₀ r₀ t *
        detInfectious (gammaMeasure α κ) τ γ s₀ r₀ t -
        γ * detInfectious (gammaMeasure α κ) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_gammaMeasure hα hκ
  have hμ := gammaMeasure_Iio_zero α κ
  have hm1 := integrable_id_gammaMeasure hα hκ
  exact hasDerivAt_infectious_gammaMeasure hα hκ hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (fun u ↦ detCompartments_sum_eq_one (gammaMeasure α κ) τ γ s₀ r₀ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)
    (hasDerivAt_detRemoved hμ hm1 hτ hγ hs₀.le hinit ht)

/-- Homogeneous limit of the Gamma tilted mean susceptibility: as `α → ∞` with fixed mean
`m₁ = α / κ`, `λ̄(a) → m₁` for every `a ≥ 0`. -/
theorem tendsto_tiltedSusceptibilityMean_gammaMeasure_atTop {m₁ a : ℝ}
    (hm₁ : 0 < m₁) (ha : 0 ≤ a) :
    Tendsto (fun α : ℝ ↦ tiltedSusceptibilityMean (gammaMeasure α (α / m₁)) a)
      atTop (𝓝 m₁) := by
  have hdiv : Tendsto (fun α : ℝ ↦ (m₁ * a) / α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun α : ℝ ↦ 1 + (m₁ * a) / α) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hden
  have hlim : Tendsto (fun α : ℝ ↦ m₁ / (1 + (m₁ * a) / α)) atTop (𝓝 (m₁ / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hκ : 0 < α / m₁ := div_pos hα hm₁
  rw [tiltedSusceptibilityMean_gammaMeasure hα hκ ha]
  have hden1 : α / m₁ + a ≠ 0 := by positivity
  have hden2 : 1 + (m₁ * a) / α ≠ 0 := by positivity
  field_simp [hm₁.ne', hα.ne', hden1, hden2]

end GammaExample

/-! ### Section 4.5: Inverse-Gaussian logarithmic-incidence model -/

section InverseGaussianExample

private lemma integrable_id_inverseGaussianMeasure (m ν : ℝ) :
    Integrable id (inverseGaussianMeasure m ν) :=
  (memLp_id_inverseGaussianMeasure m ν 1).integrable le_rfl

/-- `inverseGaussianMeasure m ν` assigns zero mass to `(-∞, 0)`. -/
theorem inverseGaussianMeasure_Iio_zero (m ν : ℝ) :
    inverseGaussianMeasure m ν (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (inverseGaussianMeasure_Iic_zero m ν)

/-- `inverseGaussianMeasure m ν` has no atom at `0`. -/
theorem inverseGaussianMeasure_real_singleton_zero (m ν : ℝ) :
    (inverseGaussianMeasure m ν).real {0} = 0 := by
  simp [Measure.real]

/-- Mean susceptibility under `IG(m, ν)` equals `m`. -/
theorem tiltedSusceptibilityMean_inverseGaussianMeasure_zero {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) :
    tiltedSusceptibilityMean (inverseGaussianMeasure m ν) 0 = m := by
  have _ := isProbabilityMeasure_inverseGaussianMeasure hm hν
  rw [tiltedSusceptibilityMean_zero, integral_id_inverseGaussianMeasure hm hν]

private lemma susceptibilityLaplace_inverseGaussianMeasure_of_ge {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) {a : ℝ} (ha : -(ν / (2 * m ^ 2)) ≤ a) :
    susceptibilityLaplace (inverseGaussianMeasure m ν) a =
      Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * a / ν))) := by
  rw [susceptibilityLaplace_eq_mgf_neg, mgf_id_inverseGaussianMeasure hm hν (by linarith)]
  congr 2
  ring_nf

/-- Laplace transform `G(a) = exp((ν / m) (1 - √(1 + 2 m² a / ν)))` for `Λ ~ IG(m, ν)` and
`a ≥ 0`. -/
theorem susceptibilityLaplace_inverseGaussianMeasure {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplace (inverseGaussianMeasure m ν) a =
      Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * a / ν))) :=
  susceptibilityLaplace_inverseGaussianMeasure_of_ge hm hν
    (by linarith [show 0 ≤ ν / (2 * m ^ 2) by positivity])

private lemma hasDerivAt_susceptibilityLaplace_inverseGaussianMeasure {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) {a : ℝ} (ha : -(ν / (2 * m ^ 2)) < a) :
    HasDerivAt (susceptibilityLaplace (inverseGaussianMeasure m ν))
      (-(m / Real.sqrt (1 + 2 * m ^ 2 * a / ν)) *
        Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * a / ν)))) a := by
  have hrad : 0 < 1 + 2 * m ^ 2 * a / ν := by
    have hlt : -ν < 2 * m ^ 2 * a := by
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * m ^ 2)).mp (neg_lt.mp ha)
      linarith
    have hdiv : -1 < 2 * m ^ 2 * a / ν := by
      rw [lt_div_iff₀ hν]
      linarith
    linarith
  have hlin : HasDerivAt (fun b : ℝ ↦ 1 + 2 * m ^ 2 * b / ν) (2 * m ^ 2 * 1 / ν) a :=
    (((hasDerivAt_id a).const_mul (2 * m ^ 2)).div_const ν).const_add 1
  have hsqrt := hlin.sqrt hrad.ne'
  have hexp : HasDerivAt
      (fun b : ℝ ↦ Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * b / ν))))
      (Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * a / ν))) *
        ((ν / m) * (-((2 * m ^ 2 * 1 / ν) / (2 * Real.sqrt (1 + 2 * m ^ 2 * a / ν)))))) a :=
    (hsqrt.const_sub 1 |>.const_mul (ν / m)).exp
  have hev : susceptibilityLaplace (inverseGaussianMeasure m ν) =ᶠ[𝓝 a]
      fun b : ℝ ↦ Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * b / ν))) := by
    filter_upwards [Ioi_mem_nhds ha] with b hb
    exact susceptibilityLaplace_inverseGaussianMeasure_of_ge hm hν hb.le
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsqrt_ne : Real.sqrt (1 + 2 * m ^ 2 * a / ν) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  field_simp [hm.ne', hν.ne', hsqrt_ne]

/-- Derivative `G'(a) = -(m / √(1 + 2 m² a / ν)) G(a)` for `Λ ~ IG(m, ν)` and `a ≥ 0`. -/
theorem susceptibilityLaplaceDeriv_inverseGaussianMeasure {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplaceDeriv (inverseGaussianMeasure m ν) a =
      -(m / Real.sqrt (1 + 2 * m ^ 2 * a / ν)) *
        Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * a / ν))) := by
  have _ := isProbabilityMeasure_inverseGaussianMeasure hm hν
  have ha' : -(ν / (2 * m ^ 2)) < a := by
    linarith [show 0 < ν / (2 * m ^ 2) by positivity]
  have hd1 := (hasDerivAt_susceptibilityLaplace_inverseGaussianMeasure hm hν ha').hasDerivWithinAt
    (s := Ici 0)
  have hd2 := hasDerivWithinAt_susceptibilityLaplace_Ici (inverseGaussianMeasure_Iio_zero m ν)
    (integrable_id_inverseGaussianMeasure m ν) ha
  exact (uniqueDiffOn_Ici 0 a ha).eq_deriv _ hd2 hd1

/-- Tilted mean susceptibility `λ̄(a) = m / √(1 + 2 m² a / ν)` for `Λ ~ IG(m, ν)` and `a ≥ 0`. -/
theorem tiltedSusceptibilityMean_inverseGaussianMeasure {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) {a : ℝ} (ha : 0 ≤ a) :
    tiltedSusceptibilityMean (inverseGaussianMeasure m ν) a =
      m / Real.sqrt (1 + 2 * m ^ 2 * a / ν) := by
  rw [tiltedSusceptibilityMean_eq_neg_deriv_div,
    susceptibilityLaplaceDeriv_inverseGaussianMeasure hm hν ha,
    susceptibilityLaplace_inverseGaussianMeasure hm hν ha]
  have hexp_ne : Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * a / ν))) ≠ 0 :=
    Real.exp_ne_zero _
  field_simp [hexp_ne]

/-- Inverse Laplace transform `G⁻¹(x) = (ν / (2 m²)) ((1 - (m / ν) log x)² - 1)` on `(0, 1]`
for `IG(m, ν)`. -/
theorem susceptibilityLaplaceInv_inverseGaussianMeasure {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    susceptibilityLaplaceInv (inverseGaussianMeasure m ν) x =
      (ν / (2 * m ^ 2)) * ((1 - (m / ν) * Real.log x) ^ 2 - 1) := by
  have _ := isProbabilityMeasure_inverseGaussianMeasure hm hν
  let a : ℝ := (ν / (2 * m ^ 2)) * ((1 - (m / ν) * Real.log x) ^ 2 - 1)
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
  have h1le : 1 ≤ 1 - (m / ν) * Real.log x := by
    nlinarith [div_pos hm hν]
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) (by nlinarith)
  have hGa : susceptibilityLaplace (inverseGaussianMeasure m ν) a = x := by
    rw [susceptibilityLaplace_inverseGaussianMeasure hm hν ha0]
    have hrad : 1 + 2 * m ^ 2 * a / ν = (1 - (m / ν) * Real.log x) ^ 2 := by
      dsimp only [a]
      field_simp [hm.ne', hν.ne']
      ring
    rw [hrad, Real.sqrt_sq (by linarith)]
    have hexp_arg : (ν / m) * (1 - (1 - (m / ν) * Real.log x)) = Real.log x := by
      field_simp [hm.ne', hν.ne']
      ring
    rw [hexp_arg, Real.exp_log hx.1]
  have hp0 : (inverseGaussianMeasure m ν).real {0} < 1 := by
    rw [inverseGaussianMeasure_real_singleton_zero]
    exact zero_lt_one
  conv_lhs => rw [← hGa]
  exact susceptibilityLaplaceInv_susceptibilityLaplace (inverseGaussianMeasure_Iio_zero m ν)
    hp0 ha0

/-- Compartment-variable incidence coefficient `ψ(x) = m / (1 - (m / ν) log x)` on `(0, 1]` for
`IG(m, ν)`. -/
theorem compartmentIncidenceCoeff_inverseGaussianMeasure {m ν : ℝ}
    (hm : 0 < m) (hν : 0 < ν) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    compartmentIncidenceCoeff (inverseGaussianMeasure m ν) x =
      m / (1 - (m / ν) * Real.log x) := by
  let a : ℝ := (ν / (2 * m ^ 2)) * ((1 - (m / ν) * Real.log x) ^ 2 - 1)
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
  have h1le : 1 ≤ 1 - (m / ν) * Real.log x := by
    nlinarith [div_pos hm hν]
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) (by nlinarith)
  change tiltedSusceptibilityMean (inverseGaussianMeasure m ν)
    (susceptibilityLaplaceInv (inverseGaussianMeasure m ν) x) = _
  rw [susceptibilityLaplaceInv_inverseGaussianMeasure hm hν hx,
    tiltedSusceptibilityMean_inverseGaussianMeasure hm hν ha0]
  have hrad : 1 + 2 * m ^ 2 * a / ν = (1 - (m / ν) * Real.log x) ^ 2 := by
    dsimp only [a]
    field_simp [hm.ne', hν.ne']
    ring
  rw [hrad, Real.sqrt_sq (by linarith)]

/-- Reduced rational-logarithmic ODE closure for Inverse-Gaussian susceptibility:
`s'(t) = -τ (m / (1 - (m / ν) log (s(t) / s₀))) s(t) ι(t)`. -/
theorem hasDerivAt_susceptible_inverseGaussianMeasure {m ν τ s₀ t : ℝ} {s A ι : ℝ → ℝ}
    (hm : 0 < m) (hν : 0 < ν) (hs₀ : 0 < s₀)
    (hs_eq : ∀ u, s u = s₀ * susceptibilityLaplace (inverseGaussianMeasure m ν) (A u))
    (hAt : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) :
    HasDerivAt s (-τ * (m / (1 - (m / ν) * Real.log (s t / s₀))) * s t * ι t) t := by
  have ha' : -(ν / (2 * m ^ 2)) < A t := by
    linarith [show 0 < ν / (2 * m ^ 2) by positivity]
  have hG := hasDerivAt_susceptibilityLaplace_inverseGaussianMeasure hm hν ha'
  have hcomp := (hG.comp t hA).const_mul s₀
  have hfun : (fun u ↦ s₀ * (susceptibilityLaplace (inverseGaussianMeasure m ν) ∘ A) u) = s :=
    funext fun u ↦ (hs_eq u).symm
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have hst : s t = s₀ * Real.exp ((ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * A t / ν))) := by
    rw [hs_eq t, susceptibilityLaplace_inverseGaussianMeasure hm hν hAt]
  have hlog : Real.log (s t / s₀) = (ν / m) * (1 - Real.sqrt (1 + 2 * m ^ 2 * A t / ν)) := by
    rw [hst, mul_div_cancel_left₀ _ hs₀.ne', Real.log_exp]
  have hden : 1 - (m / ν) * Real.log (s t / s₀) = Real.sqrt (1 + 2 * m ^ 2 * A t / ν) := by
    rw [hlog]
    field_simp [hm.ne', hν.ne']
    ring
  have hrad_pos : 0 < 1 + 2 * m ^ 2 * A t / ν := by
    have : 0 ≤ 2 * m ^ 2 * A t / ν := by positivity
    linarith
  have hsqrt_ne : Real.sqrt (1 + 2 * m ^ 2 * A t / ν) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  rw [hden, hst]
  field_simp [hsqrt_ne]

/-- Reduced rational-logarithmic infectious ODE closure for Inverse-Gaussian susceptibility:
`ι'(t) = τ (m / (1 - (m / ν) log (s(t) / s₀))) s(t) ι(t) - γ ι(t)`. -/
theorem hasDerivAt_infectious_inverseGaussianMeasure {m ν τ γ s₀ t : ℝ} {s ι r A : ℝ → ℝ}
    (hm : 0 < m) (hν : 0 < ν) (hs₀ : 0 < s₀)
    (hs_eq : ∀ u, s u = s₀ * susceptibilityLaplace (inverseGaussianMeasure m ν) (A u))
    (hsum : ∀ u, s u + ι u + r u = 1)
    (hAt : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) (hr : HasDerivAt r (γ * ι t) t) :
    HasDerivAt ι (τ * (m / (1 - (m / ν) * Real.log (s t / s₀))) * s t * ι t - γ * ι t) t := by
  have hs := hasDerivAt_susceptible_inverseGaussianMeasure hm hν hs₀ hs_eq hAt hA
  refine ((((hasDerivAt_const t (1 : ℝ)).sub hs).sub hr).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by simp only [Pi.sub_apply]; linarith [hsum u])).congr_deriv ?_
  ring

/-- Reduced rational-logarithmic ODE closure for `detSusceptible` under Inverse-Gaussian
susceptibility (`t > 0`). -/
theorem hasDerivAt_detSusceptible_inverseGaussianMeasure {m ν τ γ s₀ r₀ t : ℝ}
    (hm : 0 < m) (hν : 0 < ν) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀)
    (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detSusceptible (inverseGaussianMeasure m ν) τ γ s₀ r₀)
      (-τ * (m / (1 - (m / ν) * Real.log
          (detSusceptible (inverseGaussianMeasure m ν) τ γ s₀ r₀ t / s₀))) *
        detSusceptible (inverseGaussianMeasure m ν) τ γ s₀ r₀ t *
        detInfectious (inverseGaussianMeasure m ν) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_inverseGaussianMeasure hm hν
  have hμ := inverseGaussianMeasure_Iio_zero m ν
  have hm1 := integrable_id_inverseGaussianMeasure m ν
  exact hasDerivAt_susceptible_inverseGaussianMeasure hm hν hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)

/-- Reduced rational-logarithmic ODE closure for `detInfectious` under Inverse-Gaussian
susceptibility (`t > 0`). -/
theorem hasDerivAt_detInfectious_inverseGaussianMeasure {m ν τ γ s₀ r₀ t : ℝ}
    (hm : 0 < m) (hν : 0 < ν) (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀)
    (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detInfectious (inverseGaussianMeasure m ν) τ γ s₀ r₀)
      (τ * (m / (1 - (m / ν) * Real.log
          (detSusceptible (inverseGaussianMeasure m ν) τ γ s₀ r₀ t / s₀))) *
        detSusceptible (inverseGaussianMeasure m ν) τ γ s₀ r₀ t *
        detInfectious (inverseGaussianMeasure m ν) τ γ s₀ r₀ t -
        γ * detInfectious (inverseGaussianMeasure m ν) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_inverseGaussianMeasure hm hν
  have hμ := inverseGaussianMeasure_Iio_zero m ν
  have hm1 := integrable_id_inverseGaussianMeasure m ν
  exact hasDerivAt_infectious_inverseGaussianMeasure hm hν hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (fun u ↦ detCompartments_sum_eq_one (inverseGaussianMeasure m ν) τ γ s₀ r₀ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)
    (hasDerivAt_detRemoved hμ hm1 hτ hγ hs₀.le hinit ht)

end InverseGaussianExample

end Papers.arxiv_2608_22122
