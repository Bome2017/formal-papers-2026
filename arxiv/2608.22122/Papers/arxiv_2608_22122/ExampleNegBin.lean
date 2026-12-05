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

public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import Papers.arxiv_2608_22122.FinalSizeAndSurvival

import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Negative-Binomial Susceptibility Distribution and Difference-of-Powers Closure

This module formalizes Section 4.3 of Izyumtseva, KhudaBukhsh, Gomes, and Rempala
(`arXiv:2608.22122`), deriving the probability mass function, mean, variance, overdispersion
(`𝔼[Λ] < Var(Λ)`), Laplace transform, tilted mean susceptibility, resistant atom, divergent
inverse moment, accessible susceptible range, and reduced difference-of-powers ODE closure for
the negative-binomial susceptibility distribution `NegBin(r, p)`.

## Main declarations

- `Papers.«arxiv-2608.22122».negBinSusceptibilityMeasure`: the `NegBin(r, p)` susceptibility law
  on `ℝ`, with PMF `negBinSusceptibilityMeasure_real_singleton`, mean `r (1 - p) / p`, variance
  `r (1 - p) / p ^ 2`, and overdispersion `integral_id_lt_variance_id_negBinSusceptibilityMeasure`.
- `Papers.«arxiv-2608.22122».susceptibilityLaplace_negBinSusceptibilityMeasure`,
  `Papers.«arxiv-2608.22122».tiltedSusceptibilityMean_negBinSusceptibilityMeasure`,
  `Papers.«arxiv-2608.22122».susceptibilityLaplaceInv_negBinSusceptibilityMeasure`, and
  `Papers.«arxiv-2608.22122».compartmentIncidenceCoeff_negBinSusceptibilityMeasure`: closed-form
  transforms and incidence coefficient `ψ(x) = r (x ^ (1 / r) / p - 1)`.
- `Papers.«arxiv-2608.22122».negBinSusceptibilityMeasure_real_singleton_zero`,
  `Papers.«arxiv-2608.22122».lintegral_inv_negBinSusceptibilityMeasure_eq_top`, and
  `Papers.«arxiv-2608.22122».detSusceptible_div_mem_Ioc_negBinSusceptibilityMeasure`: resistant
  atom `p ^ r`, infinite harmonic expectation, and accessible range `p ^ r < s(t) / s₀ ≤ 1`.
- `Papers.«arxiv-2608.22122».hasDerivAt_detSusceptible_negBinSusceptibilityMeasure`,
  `Papers.«arxiv-2608.22122».hasDerivAt_detSusceptible_negBinSusceptibilityMeasure_diff_of_powers`,
  and `Papers.«arxiv-2608.22122».hasDerivAt_detInfectious_negBinSusceptibilityMeasure`: reduced
  difference-of-powers compartmental ODE closures.

## Source correspondence

- Section 4.3: `negBinSusceptibilityMeasure`, `negBinSusceptibilityMeasure_real_singleton`,
  `integral_id_negBinSusceptibilityMeasure`, `variance_id_negBinSusceptibilityMeasure`,
  `integral_id_lt_variance_id_negBinSusceptibilityMeasure`,
  `susceptibilityLaplace_negBinSusceptibilityMeasure`,
  `tiltedSusceptibilityMean_negBinSusceptibilityMeasure`,
  `negBinSusceptibilityMeasure_real_singleton_zero`,
  `lintegral_inv_negBinSusceptibilityMeasure_eq_top`,
  `susceptibilityLaplaceInv_negBinSusceptibilityMeasure`,
  `compartmentIncidenceCoeff_negBinSusceptibilityMeasure`,
  `accessible_range_negBinSusceptibilityMeasure`,
  `detSusceptible_div_mem_Ioc_negBinSusceptibilityMeasure`,
  `hasDerivAt_susceptible_negBinSusceptibilityMeasure`,
  `hasDerivAt_detSusceptible_negBinSusceptibilityMeasure`,
  `hasDerivAt_detSusceptible_negBinSusceptibilityMeasure_diff_of_powers`, and
  `hasDerivAt_detInfectious_negBinSusceptibilityMeasure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

section NegativeBinomial

/-- The `NegBin(r, p)` susceptibility distribution pushed forward from `ℕ` to `ℝ`. -/
@[expose] noncomputable def negBinSusceptibilityMeasure (r p : ℝ) : Measure ℝ :=
  (TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `negBinSusceptibilityMeasure`. -/
theorem negBinSusceptibilityMeasure_def (r p : ℝ) :
    negBinSusceptibilityMeasure r p =
      (TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ) :=
  rfl

/-- `negBinSusceptibilityMeasure r p` is a probability measure for `r ≥ 0` and `0 < p ≤ 1`. -/
theorem isProbabilityMeasure_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (negBinSusceptibilityMeasure r p) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp0 hp1
  exact ⟨by
    rw [negBinSusceptibilityMeasure_def, Measure.map_apply measurable_from_top MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `negBinSusceptibilityMeasure r p` is supported on `[0, ∞)`. -/
theorem negBinSusceptibilityMeasure_Iio_zero (r p : ℝ) :
    negBinSusceptibilityMeasure r p (Iio 0) = 0 := by
  rw [negBinSusceptibilityMeasure_def, Measure.map_apply measurable_from_top measurableSet_Iio]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
    ext n
    simp
  simp [hpre]

/-- First-moment integrability of `negBinSusceptibilityMeasure r p`. -/
theorem integrable_id_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Integrable id (negBinSusceptibilityMeasure r p) := by
  have _ : 0 ≤ r ∧ 0 < p ∧ p ≤ 1 := ⟨hr, hp0, hp1⟩
  exact memLp_one_iff_integrable.mp
    (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1)

/-- Second-moment integrability of `negBinSusceptibilityMeasure r p`. -/
theorem integrable_sq_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Integrable (fun x : ℝ ↦ x ^ 2) (negBinSusceptibilityMeasure r p) := by
  have _ : 0 ≤ r ∧ 0 < p ∧ p ≤ 1 := ⟨hr, hp0, hp1⟩
  have h2 : MemLp id 2 (negBinSusceptibilityMeasure r p) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp h2

/-- Probability mass function
`ℙ(Λ = k) = Γ(k + r) / (k! Γ(r)) * p ^ r * (1 - p) ^ k` for `NegBin(r, p)`. -/
theorem negBinSusceptibilityMeasure_real_singleton {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    (negBinSusceptibilityMeasure r p).real {(k : ℝ)} =
      Real.Gamma ((k : ℝ) + r) / ((k.factorial : ℝ) * Real.Gamma r) * p ^ r * (1 - p) ^ k := by
  rw [negBinSusceptibilityMeasure_def, Measure.real,
    Measure.map_apply measurable_from_top (measurableSet_singleton (k : ℝ))]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(k : ℝ)} = {k} := by
    ext n
    simp
  rw [hpre]
  have h0 := TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1 k
  rw [Measure.real] at h0
  rw [h0, TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne' k]
  rfl

/-- Mean susceptibility `𝔼[Λ] = r (1 - p) / p` for `NegBin(r, p)`. -/
theorem integral_id_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, x ∂(negBinSusceptibilityMeasure r p) = r * (1 - p) / p :=
  TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr hp0 hp1

/-- Variance `Var(Λ) = r (1 - p) / p ^ 2` for `NegBin(r, p)`. -/
theorem variance_id_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    variance id (negBinSusceptibilityMeasure r p) = r * (1 - p) / p ^ 2 :=
  TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr hp0 hp1

/-- Overdispersion `𝔼[Λ] < Var(Λ)` for `NegBin(r, p)` with `r > 0` and `0 < p < 1`. -/
theorem integral_id_lt_variance_id_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x, x ∂(negBinSusceptibilityMeasure r p) < variance id (negBinSusceptibilityMeasure r p) := by
  rw [integral_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le,
    variance_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le]
  have hrew : r * (1 - p) / p = r * (1 - p) * p / p ^ 2 := by
    field_simp [hp0.ne']
  rw [hrew]
  exact div_lt_div_of_pos_right (by nlinarith [mul_pos hr (sub_pos.mpr hp1)]) (sq_pos_of_pos hp0)

private lemma negBin_denom_bounds {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 ≤ a) :
    (1 - p) * Real.exp (-a) < 1 ∧ p ≤ 1 - (1 - p) * Real.exp (-a) ∧
      0 < 1 - (1 - p) * Real.exp (-a) := by
  have hexp_pos : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have hexp_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlt : (1 - p) * Real.exp (-a) < 1 := by nlinarith
  have hge : p ≤ 1 - (1 - p) * Real.exp (-a) := by nlinarith
  exact ⟨hlt, hge, lt_of_lt_of_le hp0 hge⟩

private lemma negBin_laplace_eq_of_gt_log {r p b : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hb : Real.log (1 - p) < b) :
    susceptibilityLaplace (negBinSusceptibilityMeasure r p) b =
      (p / (1 - (1 - p) * Real.exp (-b))) ^ r := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hexp_lt : Real.exp (-b) < (1 - p)⁻¹ := by
    have h1 := Real.exp_lt_exp.mpr (neg_lt_neg hb)
    rw [Real.exp_neg, Real.exp_neg, Real.exp_log h1p] at h1
    rw [Real.exp_neg]
    exact h1
  have hmul_lt : (1 - p) * Real.exp (-b) < 1 := by
    calc
      (1 - p) * Real.exp (-b) < (1 - p) * (1 - p)⁻¹ :=
        mul_lt_mul_of_pos_left hexp_lt h1p
      _ = 1 := mul_inv_cancel₀ h1p.ne'
  rw [susceptibilityLaplace_eq_mgf_neg, negBinSusceptibilityMeasure_def]
  exact TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hr.le hp0 hp1.le hmul_lt

private lemma hasDerivAt_negBin_laplace_formula {r p a : ℝ} (hr : 0 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (ha : 0 ≤ a) :
    HasDerivAt (fun b ↦ (p / (1 - (1 - p) * Real.exp (-b))) ^ r)
      (-r * (1 - p) * Real.exp (-a) / (1 - (1 - p) * Real.exp (-a)) *
        (p / (1 - (1 - p) * Real.exp (-a))) ^ r) a := by
  have hD_pos : 0 < 1 - (1 - p) * Real.exp (-a) := (negBin_denom_bounds hp0 hp1 ha).2.2
  have hD_ne : 1 - (1 - p) * Real.exp (-a) ≠ 0 := hD_pos.ne'
  have hq_pos : 0 < p / (1 - (1 - p) * Real.exp (-a)) := div_pos hp0 hD_pos
  have hden_deriv : HasDerivAt (fun b ↦ 1 - (1 - p) * Real.exp (-b))
      ((1 - p) * Real.exp (-a)) a := by
    have h1 : HasDerivAt (fun b ↦ (1 - p) * Real.exp (-b))
        ((1 - p) * (Real.exp (-a) * (-1))) a :=
      ((hasDerivAt_id a).neg.exp).const_mul (1 - p)
    refine ((hasDerivAt_const a (1 : ℝ)).sub h1).congr_deriv ?_
    ring
  have hq_deriv : HasDerivAt (fun b ↦ p / (1 - (1 - p) * Real.exp (-b)))
      (-p * ((1 - p) * Real.exp (-a)) / (1 - (1 - p) * Real.exp (-a)) ^ 2) a := by
    refine ((hasDerivAt_const a p).div hden_deriv hD_ne).congr_deriv ?_
    ring
  refine (hq_deriv.rpow_const (Or.inl hq_pos.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hq_pos.ne' r]
  field_simp [hq_pos.ne', hD_ne, hp0.ne']

/-- Laplace transform `G(a) = (p / (1 - (1 - p) exp(-a))) ^ r` for `a ≥ 0`. -/
theorem susceptibilityLaplace_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplace (negBinSusceptibilityMeasure r p) a =
      (p / (1 - (1 - p) * Real.exp (-a))) ^ r := by
  rw [susceptibilityLaplace_eq_mgf_neg, negBinSusceptibilityMeasure_def]
  exact TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure hr.le hp0 hp1.le
    (negBin_denom_bounds hp0 hp1 ha).1

/-- Derivative `G'(a) = -r (1 - p) exp(-a) / (1 - (1 - p) exp(-a)) * G(a)` for `a ≥ 0`. -/
theorem susceptibilityLaplaceDeriv_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplaceDeriv (negBinSusceptibilityMeasure r p) a =
      -r * (1 - p) * Real.exp (-a) / (1 - (1 - p) * Real.exp (-a)) *
        (p / (1 - (1 - p) * Real.exp (-a))) ^ r := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp [integral_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le, hp0.ne']
    ring
  · have _ := isProbabilityMeasure_negBinSusceptibilityMeasure hr.le hp0 hp1.le
    have hd1 : HasDerivAt (susceptibilityLaplace (negBinSusceptibilityMeasure r p))
        (susceptibilityLaplaceDeriv (negBinSusceptibilityMeasure r p) a) a :=
      hasDerivAt_susceptibilityLaplace (negBinSusceptibilityMeasure_Iio_zero r p)
        (integrable_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le) hpos
    have hev : susceptibilityLaplace (negBinSusceptibilityMeasure r p) =ᶠ[𝓝 a]
        fun b ↦ (p / (1 - (1 - p) * Real.exp (-b))) ^ r := by
      filter_upwards [Ioi_mem_nhds hpos] with b hb
      exact susceptibilityLaplace_negBinSusceptibilityMeasure hr hp0 hp1 (le_of_lt hb)
    have hd2 : HasDerivAt (susceptibilityLaplace (negBinSusceptibilityMeasure r p))
        (-r * (1 - p) * Real.exp (-a) / (1 - (1 - p) * Real.exp (-a)) *
          (p / (1 - (1 - p) * Real.exp (-a))) ^ r) a :=
      (hasDerivAt_negBin_laplace_formula hr hp0 hp1 ha).congr_of_eventuallyEq hev
    exact hd1.unique hd2

/-- Exponentially tilted mean susceptibility
`λ̄(a) = r (1 - p) exp(-a) / (1 - (1 - p) exp(-a))` for `NegBin(r, p)`. -/
theorem tiltedSusceptibilityMean_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 ≤ a) :
    tiltedSusceptibilityMean (negBinSusceptibilityMeasure r p) a =
      r * (1 - p) * Real.exp (-a) / (1 - (1 - p) * Real.exp (-a)) := by
  rw [tiltedSusceptibilityMean_eq_neg_deriv_div,
    susceptibilityLaplaceDeriv_negBinSusceptibilityMeasure hr hp0 hp1 ha,
    susceptibilityLaplace_negBinSusceptibilityMeasure hr hp0 hp1 ha]
  have hD_pos : 0 < 1 - (1 - p) * Real.exp (-a) := (negBin_denom_bounds hp0 hp1 ha).2.2
  have hG_pos : 0 < (p / (1 - (1 - p) * Real.exp (-a))) ^ r :=
    Real.rpow_pos_of_pos (div_pos hp0 hD_pos) r
  field_simp [hG_pos.ne', hD_pos.ne']

/-- Resistant subpopulation mass `ℙ(Λ = 0) = p ^ r` for `NegBin(r, p)` susceptibility. -/
theorem negBinSusceptibilityMeasure_real_singleton_zero {r p : ℝ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (negBinSusceptibilityMeasure r p).real {0} = p ^ r := by
  rw [negBinSusceptibilityMeasure_def, Measure.real,
    Measure.map_apply measurable_from_top (measurableSet_singleton 0)]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by
    ext n
    simp
  rw [hpre]
  exact TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hr hp0 hp1

/-- Because `NegBin(r, p)` assigns positive mass `p ^ r` to `0`, `𝔼[1 / Λ] = ∞`. -/
theorem lintegral_inv_negBinSusceptibilityMeasure_eq_top {r p : ℝ}
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂(negBinSusceptibilityMeasure r p)) = ⊤ := by
  refine lintegral_inv_eq_top_of_singleton_zero_pos ?_
  rw [pos_iff_ne_zero]
  intro h0
  have hreal : (negBinSusceptibilityMeasure r p).real {0} = 0 := by simp [Measure.real, h0]
  rw [negBinSusceptibilityMeasure_real_singleton_zero hr hp0 hp1] at hreal
  exact (Real.rpow_pos_of_pos hp0 r).ne' hreal

private lemma negBin_inv_arg_mem_Ioc {r p x : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hx : x ∈ Ioc (p ^ r) 1) :
    (1 - p * x ^ (-(1 / r))) / (1 - p) ∈ Ioc (0 : ℝ) 1 := by
  have hpr_pos : 0 < p ^ r := Real.rpow_pos_of_pos hp0 r
  have hx_pos : 0 < x := lt_trans hpr_pos hx.1
  have hxr_gt : p < x ^ (1 / r) := by
    have h1 := Real.rpow_lt_rpow hpr_pos.le hx.1 (one_div_pos.mpr hr)
    rwa [← Real.rpow_mul hp0.le, mul_one_div_cancel hr.ne', Real.rpow_one] at h1
  have hxr_le : x ^ (1 / r) ≤ 1 :=
    Real.rpow_le_one hx_pos.le hx.2 (one_div_nonneg.mpr hr.le)
  have hxr_pos : 0 < x ^ (1 / r) := lt_trans hp0 hxr_gt
  have hxneg : x ^ (-(1 / r)) = (x ^ (1 / r))⁻¹ := Real.rpow_neg hx_pos.le (1 / r)
  have hpx_lt : p * x ^ (-(1 / r)) < 1 := by
    rw [hxneg, ← div_eq_mul_inv, div_lt_one hxr_pos]
    exact hxr_gt
  have hp_le : p ≤ p * x ^ (-(1 / r)) := by
    rw [hxneg, ← div_eq_mul_inv, le_div_iff₀ hxr_pos]
    nlinarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  exact ⟨div_pos (by linarith) h1p, (div_le_one h1p).mpr (by linarith)⟩

/-- Inverse Laplace transform `G⁻¹(x) = -log((1 - p x ^ (-1 / r)) / (1 - p))`
for `x ∈ (p ^ r, 1]`. -/
theorem susceptibilityLaplaceInv_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : x ∈ Ioc (p ^ r) 1) :
    susceptibilityLaplaceInv (negBinSusceptibilityMeasure r p) x =
      -Real.log ((1 - p * x ^ (-(1 / r))) / (1 - p)) := by
  have _ := isProbabilityMeasure_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have harg := negBin_inv_arg_mem_Ioc hr hp0 hp1 hx
  have hx_pos : 0 < x := lt_trans (Real.rpow_pos_of_pos hp0 r) hx.1
  let a : ℝ := -Real.log ((1 - p * x ^ (-(1 / r))) / (1 - p))
  have ha_nonneg : 0 ≤ a := by
    have hle : Real.log ((1 - p * x ^ (-(1 / r))) / (1 - p)) ≤ 0 := by
      have := Real.log_le_log harg.1 harg.2
      rwa [Real.log_one] at this
    dsimp [a]
    linarith
  have hGa : susceptibilityLaplace (negBinSusceptibilityMeasure r p) a = x := by
    rw [susceptibilityLaplace_negBinSusceptibilityMeasure hr hp0 hp1 ha_nonneg]
    have hna : -a = Real.log ((1 - p * x ^ (-(1 / r))) / (1 - p)) := neg_neg _
    rw [hna, Real.exp_log harg.1]
    have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    have hden : 1 - (1 - p) * ((1 - p * x ^ (-(1 / r))) / (1 - p)) = p * x ^ (-(1 / r)) := by
      field_simp [h1p]
      ring
    rw [hden, Real.rpow_neg hx_pos.le (1 / r)]
    have hxr_pos : 0 < x ^ (1 / r) := Real.rpow_pos_of_pos hx_pos (1 / r)
    have hquot : p / (p * (x ^ (1 / r))⁻¹) = x ^ (1 / r) := by
      field_simp [hp0.ne', hxr_pos.ne']
    rw [hquot, ← Real.rpow_mul hx_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
  have hp0_lt : (negBinSusceptibilityMeasure r p).real {0} < 1 := by
    rw [negBinSusceptibilityMeasure_real_singleton_zero hr.le hp0 hp1.le]
    exact Real.rpow_lt_one hp0.le hp1 hr
  have hinv := susceptibilityLaplaceInv_susceptibilityLaplace
    (negBinSusceptibilityMeasure_Iio_zero r p) hp0_lt ha_nonneg
  rwa [hGa] at hinv

/-- Compartment-variable incidence coefficient `ψ(x) = r (x ^ (1 / r) / p - 1)`
on `(p ^ r, 1]`. -/
theorem compartmentIncidenceCoeff_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : x ∈ Ioc (p ^ r) 1) :
    compartmentIncidenceCoeff (negBinSusceptibilityMeasure r p) x =
      r * (x ^ (1 / r) / p - 1) := by
  have harg := negBin_inv_arg_mem_Ioc hr hp0 hp1 hx
  have hx_pos : 0 < x := lt_trans (Real.rpow_pos_of_pos hp0 r) hx.1
  have ha_nonneg : 0 ≤ -Real.log ((1 - p * x ^ (-(1 / r))) / (1 - p)) := by
    have hle : Real.log ((1 - p * x ^ (-(1 / r))) / (1 - p)) ≤ 0 := by
      have := Real.log_le_log harg.1 harg.2
      rwa [Real.log_one] at this
    linarith
  rw [compartmentIncidenceCoeff_def,
    susceptibilityLaplaceInv_negBinSusceptibilityMeasure hr hp0 hp1 hx,
    tiltedSusceptibilityMean_negBinSusceptibilityMeasure hr hp0 hp1 ha_nonneg,
    neg_neg, Real.exp_log harg.1, Real.rpow_neg hx_pos.le (1 / r)]
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hxr_pos : 0 < x ^ (1 / r) := Real.rpow_pos_of_pos hx_pos (1 / r)
  field_simp [h1p, hp0.ne', hxr_pos.ne']
  ring

/-- For `a ≥ 0`, `r > 0`, and `0 < p < 1`, `G(a) ∈ (p ^ r, 1]`. -/
theorem susceptibilityLaplace_mem_Ioc_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplace (negBinSusceptibilityMeasure r p) a ∈ Ioc (p ^ r) 1 := by
  rw [susceptibilityLaplace_negBinSusceptibilityMeasure hr hp0 hp1 ha]
  have hb := negBin_denom_bounds hp0 hp1 ha
  have hexp_pos : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hD_lt : 1 - (1 - p) * Real.exp (-a) < 1 := by nlinarith
  have hq_gt : p < p / (1 - (1 - p) * Real.exp (-a)) := by
    rw [lt_div_iff₀ hb.2.2]
    nlinarith
  have hq_le : p / (1 - (1 - p) * Real.exp (-a)) ≤ 1 :=
    (div_le_one hb.2.2).mpr hb.2.1
  exact ⟨Real.rpow_lt_rpow hp0.le hq_gt hr, Real.rpow_le_one (lt_trans hp0 hq_gt).le hq_le hr.le⟩

/-- Dynamically accessible susceptible range `p ^ r ≤ G(a) ≤ 1` for `a ≥ 0`. -/
theorem accessible_range_negBinSusceptibilityMeasure {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 ≤ a) :
    p ^ r ≤ susceptibilityLaplace (negBinSusceptibilityMeasure r p) a ∧
      susceptibilityLaplace (negBinSusceptibilityMeasure r p) a ≤ 1 := by
  have hmem := susceptibilityLaplace_mem_Ioc_negBinSusceptibilityMeasure hr hp0 hp1 ha
  exact ⟨hmem.1.le, hmem.2⟩

/-- Dynamically accessible susceptible range `s(t) / s₀ ∈ (p ^ r, 1]` for `t ≥ 0` under
`NegBin(r, p)` susceptibility. -/
theorem detSusceptible_div_mem_Ioc_negBinSusceptibilityMeasure {r p τ γ s₀ r₀ t : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1) (ht : 0 ≤ t) :
    detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t / s₀ ∈ Ioc (p ^ r) 1 := by
  have _ := isProbabilityMeasure_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have hμ := negBinSusceptibilityMeasure_Iio_zero r p
  have hm1 := integrable_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have hp0_lt : (negBinSusceptibilityMeasure r p).real {0} < 1 := by
    rw [negBinSusceptibilityMeasure_real_singleton_zero hr.le hp0 hp1.le]
    exact Real.rpow_lt_one hp0.le hp1 hr
  have hmem := detSusceptible_div_mem_Ioc hμ hm1 hp0_lt hτ hγ hs₀ hinit ht
  rwa [negBinSusceptibilityMeasure_real_singleton_zero hr.le hp0 hp1.le] at hmem

/-- Difference-of-powers identity `r ((s / s₀) ^ (1 / r) / p - 1) s =
r (s ^ (1 + 1 / r) / (p * s₀ ^ (1 / r)) - s)`. -/
theorem negBin_incidence_eq_diff_of_powers {r p s₀ s : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hs₀ : 0 < s₀) (hs : 0 ≤ s) :
    r * ((s / s₀) ^ (1 / r) / p - 1) * s =
      r * (s ^ (1 + 1 / r) / (p * s₀ ^ (1 / r)) - s) := by
  have hs₀_pow : s₀ ^ (1 / r) ≠ 0 := (Real.rpow_pos_of_pos hs₀ (1 / r)).ne'
  have hsum_ne : 1 + 1 / r ≠ 0 := by positivity
  rw [Real.div_rpow hs hs₀.le, Real.rpow_add' hs hsum_ne, Real.rpow_one]
  field_simp [hp0.ne', hs₀_pow]

/-- Reduced difference-of-powers ODE closure for `NegBin(r, p)` susceptibility:
`s'(t) = -τ r ((s(t)/s₀) ^ (1/r) / p - 1) s(t) ι(t)`. -/
theorem hasDerivAt_susceptible_negBinSusceptibilityMeasure {r p s₀ τ t : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (hs₀ : 0 < s₀) {A s ι : ℝ → ℝ}
    (hs : ∀ u, s u = s₀ * susceptibilityLaplace (negBinSusceptibilityMeasure r p) (A u))
    (ha : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) :
    HasDerivAt s (-τ * r * ((s t / s₀) ^ (1 / r) / p - 1) * s t * ι t) t := by
  have _ := isProbabilityMeasure_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have hG_mem := susceptibilityLaplace_mem_Ioc_negBinSusceptibilityMeasure hr hp0 hp1 ha
  have hψ := compartmentIncidenceCoeff_negBinSusceptibilityMeasure hr hp0 hp1 hG_mem
  have hratio : s t / s₀ = susceptibilityLaplace (negBinSusceptibilityMeasure r p) (A t) := by
    rw [hs t]
    exact mul_div_cancel_left₀ _ hs₀.ne'
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_lt : Real.log (1 - p) < A t :=
    lt_of_lt_of_le (Real.log_neg h1p (sub_lt_self 1 hp0)) ha
  have hev : susceptibilityLaplace (negBinSusceptibilityMeasure r p) =ᶠ[𝓝 (A t)]
      fun b ↦ (p / (1 - (1 - p) * Real.exp (-b))) ^ r := by
    filter_upwards [Ioi_mem_nhds hlog_lt] with b hb
    exact negBin_laplace_eq_of_gt_log hr hp0 hp1 hb
  have hG_deriv : HasDerivAt (susceptibilityLaplace (negBinSusceptibilityMeasure r p))
      (-r * (1 - p) * Real.exp (-A t) / (1 - (1 - p) * Real.exp (-A t)) *
        (p / (1 - (1 - p) * Real.exp (-A t))) ^ r) (A t) :=
    (hasDerivAt_negBin_laplace_formula hr hp0 hp1 ha).congr_of_eventuallyEq hev
  have hcomp : HasDerivAt
      (fun u ↦ s₀ * susceptibilityLaplace (negBinSusceptibilityMeasure r p) (A u))
      (s₀ * ((-r * (1 - p) * Real.exp (-A t) / (1 - (1 - p) * Real.exp (-A t)) *
        (p / (1 - (1 - p) * Real.exp (-A t))) ^ r) * (τ * ι t))) t :=
    (hG_deriv.comp t hA).const_mul s₀
  have hseq : s = fun u ↦ s₀ * susceptibilityLaplace (negBinSusceptibilityMeasure r p) (A u) :=
    funext hs
  rw [hseq]
  refine hcomp.congr_deriv ?_
  dsimp only
  have htilt : tiltedSusceptibilityMean (negBinSusceptibilityMeasure r p) (A t) =
      r * ((s t / s₀) ^ (1 / r) / p - 1) := by
    rw [hratio, ← hψ,
      compartmentIncidenceCoeff_comp_susceptibilityLaplace
        (negBinSusceptibilityMeasure_Iio_zero r p)
        (by
          rw [negBinSusceptibilityMeasure_real_singleton_zero hr.le hp0 hp1.le]
          exact Real.rpow_lt_one hp0.le hp1 hr) ha]
  rw [tiltedSusceptibilityMean_negBinSusceptibilityMeasure hr hp0 hp1 ha] at htilt
  rw [← susceptibilityLaplace_negBinSusceptibilityMeasure hr hp0 hp1 ha, ← hs t]
  have hneg : -r * (1 - p) * Real.exp (-A t) / (1 - (1 - p) * Real.exp (-A t)) =
      -(r * ((s t / s₀) ^ (1 / r) / p - 1)) := by
    rw [← htilt]
    ring
  rw [hneg, hs t]
  ring

/-- Reduced difference-of-powers ODE closure for `detSusceptible` under `NegBin(r, p)`
susceptibility (`t > 0`). -/
theorem hasDerivAt_detSusceptible_negBinSusceptibilityMeasure {r p τ γ s₀ r₀ t : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀)
      (-τ * r *
          ((detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t / s₀) ^ (1 / r) / p - 1) *
        detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t *
        detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have hμ := negBinSusceptibilityMeasure_Iio_zero r p
  have hm1 := integrable_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  exact hasDerivAt_susceptible_negBinSusceptibilityMeasure hr hp0 hp1 hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)

/-- Equivalent difference-of-powers ODE closure for `detSusceptible` under `NegBin(r, p)`
susceptibility (`t > 0`):
`s'(t) = -τ r (s(t) ^ (1 + 1 / r) / (p s₀ ^ (1 / r)) - s(t)) ι(t)`. -/
theorem hasDerivAt_detSusceptible_negBinSusceptibilityMeasure_diff_of_powers
    {r p τ γ s₀ r₀ t : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀)
      (-τ * r *
          (detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t ^ (1 + 1 / r) /
              (p * s₀ ^ (1 / r)) -
            detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t) *
        detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have hμ := negBinSusceptibilityMeasure_Iio_zero r p
  have hm1 := integrable_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have hs_nn : 0 ≤ detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t :=
    (detSusceptible_pos_and_le hμ hm1 hτ.le hγ hs₀ hinit ht.le).1.le
  refine (hasDerivAt_detSusceptible_negBinSusceptibilityMeasure hr hp0 hp1 hτ hγ hs₀ hinit
    ht).congr_deriv ?_
  have hid := negBin_incidence_eq_diff_of_powers hr hp0 hs₀ hs_nn
  calc
    -τ * r *
        ((detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t / s₀) ^ (1 / r) / p - 1) *
      detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t *
      detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t
      = -τ * (r *
          ((detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t / s₀) ^ (1 / r) / p -
            1) *
          detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t) *
        detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t := by ring
    _ = -τ * (r *
          (detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t ^ (1 + 1 / r) /
              (p * s₀ ^ (1 / r)) -
            detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t)) *
        detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t := by rw [hid]
    _ = -τ * r *
        (detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t ^ (1 + 1 / r) /
            (p * s₀ ^ (1 / r)) -
          detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t) *
        detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t := by ring

/-- Reduced infectious ODE closure for `NegBin(r, p)` susceptibility:
`ι'(t) = τ r ((s(t)/s₀) ^ (1/r) / p - 1) s(t) ι(t) - γ ι(t)`. -/
theorem hasDerivAt_infectious_negBinSusceptibilityMeasure {r p s₀ τ γ t : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (hs₀ : 0 < s₀) {A s ι rem : ℝ → ℝ}
    (hs : ∀ u, s u = s₀ * susceptibilityLaplace (negBinSusceptibilityMeasure r p) (A u))
    (hι : ∀ u, ι u = 1 - s u - rem u)
    (ha : 0 ≤ A t) (hA : HasDerivAt A (τ * ι t) t) (hrem : HasDerivAt rem (γ * ι t) t) :
    HasDerivAt ι (τ * r * ((s t / s₀) ^ (1 / r) / p - 1) * s t * ι t - γ * ι t) t := by
  have hιeq : ι = fun u ↦ 1 - s u - rem u := funext hι
  rw [hιeq]
  refine (((hasDerivAt_const t (1 : ℝ)).sub
    (hasDerivAt_susceptible_negBinSusceptibilityMeasure hr hp0 hp1 hs₀ hs ha hA)).sub
      hrem).congr_deriv ?_
  rw [hι t]
  ring

/-- Reduced difference-of-powers ODE closure for `detInfectious` under `NegBin(r, p)`
susceptibility (`t > 0`). -/
theorem hasDerivAt_detInfectious_negBinSusceptibilityMeasure {r p τ γ s₀ r₀ t : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hinit : s₀ + r₀ ≤ 1) (ht : 0 < t) :
    HasDerivAt (detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀)
      (τ * r *
          ((detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t / s₀) ^ (1 / r) / p - 1) *
        detSusceptible (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t *
        detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t -
        γ * detInfectious (negBinSusceptibilityMeasure r p) τ γ s₀ r₀ t) t := by
  have _ := isProbabilityMeasure_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  have hμ := negBinSusceptibilityMeasure_Iio_zero r p
  have hm1 := integrable_id_negBinSusceptibilityMeasure hr.le hp0 hp1.le
  exact hasDerivAt_infectious_negBinSusceptibilityMeasure hr hp0 hp1 hs₀
    (fun u ↦ detSusceptible_def _ _ _ _ _ u)
    (fun u ↦ detInfectious_def _ _ _ _ _ u)
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht.le)
    (hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀.le hinit ht)
    (hasDerivAt_detRemoved hμ hm1 hτ hγ hs₀.le hinit ht)

end NegativeBinomial

end Papers.arxiv_2608_22122
