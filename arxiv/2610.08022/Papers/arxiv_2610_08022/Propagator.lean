module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther D. Gutiérrez, Alexander López, R. K.
   Singh, Sébastien Fumeron, Malte Henkel, Trifce Sandev, "Heterogeneous diffusion with
   recruitment and mortality", arXiv:2610.08022 (v1), https://arxiv.org/abs/2610.08022v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08022.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Propagator, Fokker-Planck PDE, Normalization, and Stationary State

Effective Brownian coordinate calculus, Stratonovich Fokker-Planck equation, total-mass
normalization, Laplace-space renewal relation, closed-form Laplace transform, long-time
non-equilibrium stationary limit, and large-deviation rate function for the one-dimensional
heterogeneous diffusion process (HDP) with independent recruitment rate `λ` and mortality rate `μ`.

## Main declarations

* `hasDerivAt_effCoord`, `effCoord_strictMono`, `integral_eq_integral_effCoord`: derivative,
  strict monotonicity, and global Jacobian change-of-variables formula for the effective
  coordinate `y(x) = p sgn(x) |x|^(1/p)`.
* `freePropagator_nonneg`, `freePropagator_pos`, `integral_freePropagator`,
  `freePropagator_fokkerPlanck_pde`: non-negativity, strict positivity off the origin, unit
  normalization, and Stratonovich Fokker-Planck PDE for the free HDP propagator `P₀(x, t)`.
* `rmPropagator_nonneg`, `integral_rmPropagator`, `integral_normPropagator`,
  `laplace_rmPropagator_eq`: non-negativity, total-mass integral `N(t)`, normalization of
  `P_N(x, t)`, and Laplace-space renewal identity `P̂(x, s) = ((s + λ) / s) P̂₀(x, s + μ)`.
* `laplace_freePropagator_eq`, `tendsto_rmPropagator`,
  `transitionRateFn_eq_sInf_transitionPhase`: exact Laplace transform `P̂₀(x, μ)`, convergence
  `P(x, t) → P_st(x)` as `t → ∞`, and variational representation `I(w) = inf_{τ ∈ (0, 1]} Φ(τ, w)`.

## Source correspondence

* Section 2: Eqs. `\label{diffusion eq heterogeneous}`,
  `\label{PDF str final}`.
* Section 3 & Appendix A:
  Eqs. `\label{diffusion eq heterogeneous rm}`, and Subsection `\label{sec_long}`
  (`arXiv:2610.08022v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08022

open MeasureTheory Set Filter Topology

/-! ### Effective coordinate calculus and Jacobian change of variables -/

private lemma effCoord_of_pos {α x : ℝ} (hx : 0 < x) :
    effCoord α x = anomExponent α * x ^ (1 / anomExponent α) := by
  rw [effCoord_def, realSgn_of_pos hx, abs_of_pos hx]
  ring

private lemma effCoord_of_neg {α x : ℝ} (hx : x < 0) :
    effCoord α x = -(anomExponent α * (-x) ^ (1 / anomExponent α)) := by
  rw [effCoord_def, realSgn_of_neg hx, abs_of_neg hx]
  ring

private lemma effCoord_pos_iff {α x : ℝ} (hα : α < 2) :
    0 < effCoord α x ↔ 0 < x := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  constructor
  · intro hy
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [effCoord_of_neg hx] at hy
      have hpow : 0 < (-x) ^ (1 / anomExponent α) :=
        Real.rpow_pos_of_pos (neg_pos.mpr hx) _
      linarith [mul_pos hp hpow]
    · simp at hy
    · exact hx
  · intro hx
    rw [effCoord_of_pos hx]
    exact mul_pos hp (Real.rpow_pos_of_pos hx _)

private lemma effCoord_neg_iff {α x : ℝ} (hα : α < 2) :
    effCoord α x < 0 ↔ x < 0 := by
  have h := effCoord_pos_iff hα (x := -x)
  rw [effCoord_neg, neg_pos, neg_pos] at h
  exact h

/-- Pointwise derivative `y'(x) = |x|^(1/p - 1)` of the effective coordinate away from `0`. -/
theorem hasDerivAt_effCoord {α x : ℝ} (hα : α < 2) (hx : x ≠ 0) :
    HasDerivAt (effCoord α) (|x| ^ (1 / anomExponent α - 1)) x := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · have hmem : Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx_neg
    have heq : effCoord α =ᶠ[𝓝 x]
        fun z ↦ -(anomExponent α * (-z) ^ (1 / anomExponent α)) := by
      filter_upwards [hmem] with z hz using effCoord_of_neg hz
    have hneg_pos : 0 < -x := neg_pos.mpr hx_neg
    have hd1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) x := (hasDerivAt_id x).neg
    have hd2 : HasDerivAt (fun z : ℝ ↦ (-z) ^ (1 / anomExponent α))
        (1 / anomExponent α * (-x) ^ (1 / anomExponent α - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hneg_pos.ne')).comp x hd1
    have hd3 : HasDerivAt (fun z ↦ -(anomExponent α * (-z) ^ (1 / anomExponent α)))
        (-(anomExponent α * (1 / anomExponent α * (-x) ^ (1 / anomExponent α - 1) * (-1)))) x :=
      (hd2.const_mul (anomExponent α)).neg
    refine (hd3.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_neg hx_neg]
    field_simp [hp.ne']
  · have hmem : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx_pos
    have heq : effCoord α =ᶠ[𝓝 x]
        fun z ↦ anomExponent α * z ^ (1 / anomExponent α) := by
      filter_upwards [hmem] with z hz using effCoord_of_pos hz
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (1 / anomExponent α))
        (1 / anomExponent α * x ^ (1 / anomExponent α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hd2 : HasDerivAt (fun z ↦ anomExponent α * z ^ (1 / anomExponent α))
        (anomExponent α * (1 / anomExponent α * x ^ (1 / anomExponent α - 1))) x :=
      hd1.const_mul (anomExponent α)
    refine (hd2.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hx_pos]
    field_simp [hp.ne']

/-- Strict monotonicity of the effective Brownian coordinate `y(x)` for `α < 2`. -/
theorem effCoord_strictMono {α : ℝ} (hα : α < 2) : StrictMono (effCoord α) := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  have h1p : 0 < 1 / anomExponent α := div_pos one_pos hp
  have hpos_mono : ∀ {a b : ℝ}, 0 ≤ a → a < b → effCoord α a < effCoord α b := by
    intro a b ha hab
    have hb : 0 < b := lt_of_le_of_lt ha hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [effCoord_zero]
      exact (effCoord_pos_iff hα).mpr hb
    · rw [effCoord_of_pos ha_pos, effCoord_of_pos hb]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha_pos.le hab h1p) hp
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hpos_mono ha hab
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hba : -b < -a := neg_lt_neg hab
      have hnb : 0 ≤ -b := (neg_pos.mpr hb).le
      have hlt := hpos_mono hnb hba
      rw [effCoord_neg, effCoord_neg] at hlt
      linarith
    · rw [effCoord_zero]
      exact (effCoord_neg_iff hα).mpr ha
    · exact lt_trans ((effCoord_neg_iff hα).mpr ha) ((effCoord_pos_iff hα).mpr hb)

private lemma image_effCoord_Ioi {α : ℝ} (hα : α < 2) :
    effCoord α '' Ioi 0 = Ioi 0 := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (effCoord_pos_iff hα).mpr hx
  · intro hy
    refine ⟨effCoordInv α y, ?_, effCoord_effCoordInv hα y⟩
    have h := effCoord_effCoordInv hα y
    rwa [← effCoord_pos_iff hα, h]

private lemma image_effCoord_Iio {α : ℝ} (hα : α < 2) :
    effCoord α '' Iio 0 = Iio 0 := by
  ext y
  simp only [mem_image, mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (effCoord_neg_iff hα).mpr hx
  · intro hy
    refine ⟨effCoordInv α y, ?_, effCoord_effCoordInv hα y⟩
    have h := effCoord_effCoordInv hα y
    rwa [← effCoord_neg_iff hα, h]

private lemma integrable_jac_comp_effCoord_iff {α : ℝ} (hα : α < 2) (g : ℝ → ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ (1 / anomExponent α - 1) * g (effCoord α x)) ↔
      Integrable g := by
  set J : ℝ → ℝ := fun x ↦ |x| ^ (1 / anomExponent α - 1)
  have hinj : Function.Injective (effCoord α) := (effCoord_strictMono hα).injective
  have hd_pos : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (effCoord α) (J x) (Ioi 0) x :=
    fun x hx ↦ (hasDerivAt_effCoord hα (ne_of_gt hx)).hasDerivWithinAt
  have hd_neg : ∀ x ∈ Iio (0 : ℝ), HasDerivWithinAt (effCoord α) (J x) (Iio 0) x :=
    fun x hx ↦ (hasDerivAt_effCoord hα (ne_of_lt hx)).hasDerivWithinAt
  have hIoi := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd_pos hinj.injOn g
  have hIio := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Iio hd_neg hinj.injOn g
  rw [image_effCoord_Ioi hα] at hIoi
  rw [image_effCoord_Iio hα] at hIio
  have hcongr_pos :
      IntegrableOn (fun x ↦ |J x| • g (effCoord α x)) (Ioi 0) ↔
        IntegrableOn (fun x ↦ J x * g (effCoord α x)) (Ioi 0) := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hJ : 0 ≤ J x := Real.rpow_nonneg (abs_nonneg x) _
    simp [smul_eq_mul, abs_of_nonneg hJ]
  have hcongr_neg :
      IntegrableOn (fun x ↦ |J x| • g (effCoord α x)) (Iio 0) ↔
        IntegrableOn (fun x ↦ J x * g (effCoord α x)) (Iio 0) := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    have hJ : 0 ≤ J x := Real.rpow_nonneg (abs_nonneg x) _
    simp [smul_eq_mul, abs_of_nonneg hJ]
  rw [hcongr_pos] at hIoi
  rw [hcongr_neg] at hIio
  have huniv_eq : (Iio (0 : ℝ) ∪ Ioi 0) =ᵐ[volume] (univ : Set ℝ) := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = {(0 : ℝ)} := by
      ext x
      simp
    rw [ae_eq_univ, hcompl, measure_singleton]
  have hint_split (f : ℝ → ℝ) :
      Integrable f ↔ IntegrableOn f (Iio 0) ∧ IntegrableOn f (Ioi 0) := by
    rw [← integrableOn_univ, integrableOn_congr_set_ae huniv_eq.symm, integrableOn_union]
  rw [hint_split, hint_split g, hIio, hIoi]

/-- Global change-of-variables identity `∫ |x|^(1/p - 1) g(y(x)) dx = ∫ g(y) dy` for `α < 2`. -/
theorem integral_eq_integral_effCoord {α : ℝ} (hα : α < 2) (g : ℝ → ℝ) :
    (∫ x : ℝ, |x| ^ (1 / anomExponent α - 1) * g (effCoord α x)) = ∫ y : ℝ, g y := by
  set J : ℝ → ℝ := fun x ↦ |x| ^ (1 / anomExponent α - 1)
  by_cases hg : Integrable g
  · have hf : Integrable (fun x : ℝ ↦ J x * g (effCoord α x)) :=
      (integrable_jac_comp_effCoord_iff hα g).mpr hg
    have hinj : Function.Injective (effCoord α) := (effCoord_strictMono hα).injective
    have hd_pos : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (effCoord α) (J x) (Ioi 0) x :=
      fun x hx ↦ (hasDerivAt_effCoord hα (ne_of_gt hx)).hasDerivWithinAt
    have hd_neg : ∀ x ∈ Iio (0 : ℝ), HasDerivWithinAt (effCoord α) (J x) (Iio 0) x :=
      fun x hx ↦ (hasDerivAt_effCoord hα (ne_of_lt hx)).hasDerivWithinAt
    have eq_pos := integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hd_pos hinj.injOn g
    have eq_neg := integral_image_eq_integral_abs_deriv_smul
      measurableSet_Iio hd_neg hinj.injOn g
    rw [image_effCoord_Ioi hα] at eq_pos
    rw [image_effCoord_Iio hα] at eq_neg
    have hsmul (x : ℝ) : |J x| • g (effCoord α x) = J x * g (effCoord α x) := by
      have hJ : 0 ≤ J x := Real.rpow_nonneg (abs_nonneg x) _
      simp [smul_eq_mul, abs_of_nonneg hJ]
    simp_rw [hsmul] at eq_pos eq_neg
    have hsplit_f := intervalIntegral.integral_Iic_add_Ioi (b := 0)
      hf.integrableOn hf.integrableOn
    have hsplit_g := intervalIntegral.integral_Iic_add_Ioi (b := 0)
      hg.integrableOn hg.integrableOn
    rw [integral_Iic_eq_integral_Iio] at hsplit_f hsplit_g
    rw [← hsplit_f, ← hsplit_g, eq_neg, eq_pos]
  · have hf : ¬Integrable (fun x : ℝ ↦ J x * g (effCoord α x)) :=
      mt (integrable_jac_comp_effCoord_iff hα g).mp hg
    rw [integral_undef hf, integral_undef hg]

/-! ### Free HDP propagator and Stratonovich Fokker-Planck equation -/

private lemma freePropagator_eq_jac_mul_brownian (Dα α x₀ x t : ℝ) :
    freePropagator Dα α x₀ x t =
      |x| ^ (1 / anomExponent α - 1) *
        brownianPropagator Dα (effCoord α x₀) (effCoord α x) t := by
  rw [freePropagator_def, brownianPropagator_def]
  ring

private lemma rpow_half_alpha_mul_jac {α z : ℝ} (hz : z ≠ 0) :
    |z| ^ (α / 2) * |z| ^ (1 / anomExponent α - 1) = 1 := by
  have habs : 0 < |z| := abs_pos.mpr hz
  rw [← Real.rpow_add habs, one_div_anomExponent]
  have hexp : α / 2 + ((2 - α) / 2 - 1) = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- Non-negativity of the free Stratonovich HDP propagator `P₀(x, t)` for `D_α > 0`, `t > 0`. -/
theorem freePropagator_nonneg {Dα α x₀ x t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    0 ≤ freePropagator Dα α x₀ x t := by
  rw [freePropagator_def]
  have hden : 0 < Real.sqrt (4 * Real.pi * Dα * t) :=
    Real.sqrt_pos.mpr (by positivity)
  exact mul_nonneg
    (div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) hden.le)
    (Real.exp_nonneg _)

/-- Strict positivity of `P₀(x, t)` away from `x = 0` for `D_α > 0` and `t > 0`. -/
theorem freePropagator_pos {Dα α x₀ x t : ℝ} (hD : 0 < Dα) (ht : 0 < t) (hx : x ≠ 0) :
    0 < freePropagator Dα α x₀ x t := by
  rw [freePropagator_def]
  have hjac : 0 < |x| ^ (1 / anomExponent α - 1) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hx) _
  have hden : 0 < Real.sqrt (4 * Real.pi * Dα * t) :=
    Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (div_pos hjac hden) (Real.exp_pos _)

private lemma integral_brownianPropagator {Dα y₀ t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    (∫ y : ℝ, brownianPropagator Dα y₀ y t) = 1 := by
  have hc : 0 < 4 * Dα * t := by positivity
  have hb : 0 < (4 * Dα * t)⁻¹ := inv_pos.mpr hc
  have hrew : (fun y : ℝ ↦ brownianPropagator Dα y₀ y t) =
      fun y ↦ (1 / Real.sqrt (4 * Real.pi * Dα * t)) *
        Real.exp (-(4 * Dα * t)⁻¹ * (y - y₀) ^ 2) := by
    ext y
    rw [brownianPropagator_def]
    congr 2
    ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self
    (fun u : ℝ ↦ Real.exp (-(4 * Dα * t)⁻¹ * u ^ 2)) y₀, integral_gaussian]
  rw [div_inv_eq_mul]
  have hpi : 0 < Real.pi * (4 * Dα * t) := by positivity
  have h4 : (4 * Real.pi * Dα * t : ℝ) = Real.pi * (4 * Dα * t) := by ring
  rw [h4]
  field_simp [(Real.sqrt_pos.mpr hpi).ne']

private lemma integrable_freePropagator {Dα α x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ freePropagator Dα α x₀ x t) := by
  have hrew : (fun x : ℝ ↦ freePropagator Dα α x₀ x t) =
      fun x ↦ |x| ^ (1 / anomExponent α - 1) *
        brownianPropagator Dα (effCoord α x₀) (effCoord α x) t := by
    ext x
    exact freePropagator_eq_jac_mul_brownian Dα α x₀ x t
  rw [hrew, integrable_jac_comp_effCoord_iff hα (fun y ↦ brownianPropagator Dα (effCoord α x₀) y t)]
  have hc : 0 < 4 * Dα * t := by positivity
  have hb : 0 < (4 * Dα * t)⁻¹ := inv_pos.mpr hc
  have hgauss : Integrable (fun y : ℝ ↦ Real.exp (-(4 * Dα * t)⁻¹ * (y - effCoord α x₀) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right (effCoord α x₀)
  have hb_eq : (fun y : ℝ ↦ brownianPropagator Dα (effCoord α x₀) y t) =
      fun y ↦ (1 / Real.sqrt (4 * Real.pi * Dα * t)) *
        Real.exp (-(4 * Dα * t)⁻¹ * (y - effCoord α x₀) ^ 2) := by
    ext y
    rw [brownianPropagator_def]
    congr 2
    ring
  rw [hb_eq]
  exact hgauss.const_mul _

/-- Unit normalization `∫_{-∞}^∞ P₀(x, t) dx = 1` of the free HDP propagator for `α < 2`. -/
theorem integral_freePropagator {Dα α x₀ t : ℝ} (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    (∫ x : ℝ, freePropagator Dα α x₀ x t) = 1 := by
  simp_rw [freePropagator_eq_jac_mul_brownian]
  rw [integral_eq_integral_effCoord hα (fun y ↦ brownianPropagator Dα (effCoord α x₀) y t),
    integral_brownianPropagator hD ht]

private lemma hasDerivAt_brownianPropagator_space {Dα y₀ y t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    HasDerivAt (fun z ↦ brownianPropagator Dα y₀ z t)
      (-(y - y₀) / (2 * Dα * t) * brownianPropagator Dα y₀ y t) y := by
  have hc : 4 * Dα * t ≠ 0 := by positivity
  have hd_sub : HasDerivAt (fun z : ℝ ↦ z - y₀) 1 y := (hasDerivAt_id y).sub_const y₀
  have hd_sq : HasDerivAt (fun z : ℝ ↦ (z - y₀) ^ 2) (2 * (y - y₀) ^ (2 - 1) * 1) y :=
    hd_sub.pow 2
  have hd_arg : HasDerivAt (fun z : ℝ ↦ -((z - y₀) ^ 2) / (4 * Dα * t))
      (-(2 * (y - y₀) ^ (2 - 1) * 1) / (4 * Dα * t)) y :=
    hd_sq.neg.div_const (4 * Dα * t)
  have hd_exp := hd_arg.exp
  have hd_tot := hd_exp.const_mul (1 / Real.sqrt (4 * Real.pi * Dα * t))
  have hfn : (fun z ↦ brownianPropagator Dα y₀ z t) =
      fun z ↦ 1 / Real.sqrt (4 * Real.pi * Dα * t) *
        Real.exp (-((z - y₀) ^ 2) / (4 * Dα * t)) := by
    ext z; exact brownianPropagator_def Dα y₀ z t
  rw [hfn]
  refine hd_tot.congr_deriv ?_
  rw [brownianPropagator_def]
  field_simp [hc, hD.ne', ht.ne']
  ring

private lemma hasDerivAt_brownianPropagator_space2 {Dα y₀ y t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    HasDerivAt (fun z ↦ -(z - y₀) / (2 * Dα * t) * brownianPropagator Dα y₀ z t)
      (((y - y₀) ^ 2 / (4 * Dα ^ 2 * t ^ 2) - 1 / (2 * Dα * t)) *
        brownianPropagator Dα y₀ y t) y := by
  have hd1 : HasDerivAt (fun z : ℝ ↦ -(z - y₀) / (2 * Dα * t)) (-1 / (2 * Dα * t)) y :=
    (((hasDerivAt_id y).sub_const y₀).neg.div_const (2 * Dα * t)).congr_deriv (by ring)
  have hd2 := hasDerivAt_brownianPropagator_space (y₀ := y₀) (y := y) hD ht
  refine (hd1.mul hd2).congr_deriv ?_
  field_simp [hD.ne', ht.ne']
  ring

private lemma hasDerivAt_brownianPropagator_time {Dα y₀ y t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    HasDerivAt (fun s ↦ brownianPropagator Dα y₀ y s)
      (Dα * (((y - y₀) ^ 2 / (4 * Dα ^ 2 * t ^ 2) - 1 / (2 * Dα * t)) *
        brownianPropagator Dα y₀ y t)) t := by
  have h4piD : 0 < 4 * Real.pi * Dα := by positivity
  have hinner_pos : 0 < 4 * Real.pi * Dα * t := mul_pos h4piD ht
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * Dα * t) := Real.sqrt_pos.mpr hinner_pos
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * Dα * s) (4 * Real.pi * Dα) t :=
    ((hasDerivAt_id t).const_mul (4 * Real.pi * Dα)).congr_deriv (mul_one _)
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (4 * Real.pi * Dα * s))
      ((4 * Real.pi * Dα) / (2 * Real.sqrt (4 * Real.pi * Dα * t))) t :=
    ((Real.hasDerivAt_sqrt hinner_pos.ne').comp t hd_lin).congr_deriv (by ring)
  have hd_pref : HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (4 * Real.pi * Dα * s))
      (0 - (4 * Real.pi * Dα / (2 * Real.sqrt (4 * Real.pi * Dα * t))) /
        Real.sqrt (4 * Real.pi * Dα * t) ^ 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div hd_sqrt hsqrt_pos.ne'
    exact h.congr_deriv (by ring)
  have hd_4Dt : HasDerivAt (fun s : ℝ ↦ 4 * Dα * s) (4 * Dα) t :=
    ((hasDerivAt_id t).const_mul (4 * Dα)).congr_deriv (mul_one _)
  have h4Dt_pos : 0 < 4 * Dα * t := by positivity
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -((y - y₀) ^ 2) / (4 * Dα * s))
      ((y - y₀) ^ 2 * (4 * Dα) / (4 * Dα * t) ^ 2) t :=
    ((hasDerivAt_const t (-((y - y₀) ^ 2))).div hd_4Dt h4Dt_pos.ne').congr_deriv (by ring)
  have hd_exp := hd_arg.exp
  have hfn : (fun s ↦ brownianPropagator Dα y₀ y s) =
      fun s ↦ (1 / Real.sqrt (4 * Real.pi * Dα * s)) *
        Real.exp (-((y - y₀) ^ 2) / (4 * Dα * s)) := by
    ext s; exact brownianPropagator_def Dα y₀ y s
  rw [hfn]
  refine (hd_pref.mul hd_exp).congr_deriv ?_
  rw [brownianPropagator_def, Real.sq_sqrt hinner_pos.le]
  field_simp [hD.ne', ht.ne', Real.pi_pos.ne', hsqrt_pos.ne']
  ring

/-- The free Stratonovich HDP propagator satisfies the Fokker-Planck PDE
`∂_t P₀ = D_α ∂_x (|x|^(α/2) ∂_x (|x|^(α/2) P₀))` for `x ≠ 0` and `t > 0`. -/
theorem freePropagator_fokkerPlanck_pde {Dα α x₀ x t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hx : x ≠ 0) (ht : 0 < t) :
    deriv (fun s ↦ freePropagator Dα α x₀ x s) t =
      Dα * deriv (fun z ↦ |z| ^ (α / 2) *
        deriv (fun w ↦ |w| ^ (α / 2) * freePropagator Dα α x₀ w t) z) x := by
  set y₀ := effCoord α x₀
  have hlhs : deriv (fun s ↦ freePropagator Dα α x₀ x s) t =
      |x| ^ (1 / anomExponent α - 1) *
        (Dα * (((effCoord α x - y₀) ^ 2 / (4 * Dα ^ 2 * t ^ 2) - 1 / (2 * Dα * t)) *
          brownianPropagator Dα y₀ (effCoord α x) t)) := by
    have hfn : (fun s ↦ freePropagator Dα α x₀ x s) =
        fun s ↦ |x| ^ (1 / anomExponent α - 1) *
          brownianPropagator Dα y₀ (effCoord α x) s := by
      ext s; exact freePropagator_eq_jac_mul_brownian Dα α x₀ x s
    rw [hfn]
    exact ((hasDerivAt_brownianPropagator_time hD ht).const_mul _).deriv
  have hinner_deriv : ∀ z ≠ (0 : ℝ),
      deriv (fun w ↦ |w| ^ (α / 2) * freePropagator Dα α x₀ w t) z =
        |z| ^ (1 / anomExponent α - 1) *
          (-(effCoord α z - y₀) / (2 * Dα * t) *
            brownianPropagator Dα y₀ (effCoord α z) t) := by
    intro z hz
    have hnhds : {0}ᶜ ∈ 𝓝 z := compl_singleton_mem_nhds hz
    have heq : (fun w ↦ |w| ^ (α / 2) * freePropagator Dα α x₀ w t) =ᶠ[𝓝 z]
        fun w ↦ brownianPropagator Dα y₀ (effCoord α w) t := by
      filter_upwards [hnhds] with w hw
      rw [freePropagator_eq_jac_mul_brownian, ← mul_assoc, rpow_half_alpha_mul_jac hw, one_mul]
    have hd := (hasDerivAt_brownianPropagator_space (y₀ := y₀) (y := effCoord α z) hD ht).comp z
      (hasDerivAt_effCoord hα hz)
    rw [(hd.congr_of_eventuallyEq heq).deriv]
    ring
  have houter_eq :
      (fun z ↦ |z| ^ (α / 2) *
        deriv (fun w ↦ |w| ^ (α / 2) * freePropagator Dα α x₀ w t) z) =ᶠ[𝓝 x]
        fun z ↦ -(effCoord α z - y₀) / (2 * Dα * t) *
          brownianPropagator Dα y₀ (effCoord α z) t := by
    filter_upwards [compl_singleton_mem_nhds hx] with z hz
    rw [hinner_deriv z hz, ← mul_assoc, rpow_half_alpha_mul_jac hz, one_mul]
  have hd_outer := (hasDerivAt_brownianPropagator_space2 (y₀ := y₀)
    (y := effCoord α x) hD ht).comp x (hasDerivAt_effCoord hα hx)
  rw [hlhs, (hd_outer.congr_of_eventuallyEq houter_eq).deriv]
  ring

/-! ### Recruitment-mortality propagator, normalization, and Laplace renewal identity -/

private lemma continuousOn_freePropagator_Ioi {Dα : ℝ} (hD : 0 < Dα) (α x₀ x : ℝ) :
    ContinuousOn (fun t' : ℝ ↦ freePropagator Dα α x₀ x t') (Ioi 0) := by
  have hfn : (fun t' : ℝ ↦ freePropagator Dα α x₀ x t') =
      fun t' ↦ |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t') *
        Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t')) := by
    ext t'; exact freePropagator_def Dα α x₀ x t'
  rw [hfn]
  intro t' ht'
  have ht'_pos : 0 < t' := ht'
  have h1 : 4 * Real.pi * Dα * t' ≠ 0 := by positivity
  have h2 : Real.sqrt (4 * Real.pi * Dα * t') ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : 4 * Dα * t' ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := assumption)

private lemma freePropagator_mul_exp_bound {Dα : ℝ} (hD : 0 < Dα) (α mu x₀ x : ℝ) :
    ∃ C > 0, ∀ t' ∈ Ioc (0 : ℝ) 1,
      Real.exp (-mu * t') * freePropagator Dα α x₀ x t' ≤ C * (t' ^ (-(1 / 2 : ℝ))) := by
  set A := |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.sqrt_nonneg _)
  set B := max 1 (Real.exp (|mu|))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(A + 1) * B, by positivity, fun t' ht' ↦ ?_⟩
  have ht'_pos : 0 < t' := ht'.1
  have hsqrt_inv : (Real.sqrt t')⁻¹ = t' ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht'_pos.le]
  have hfree_le : freePropagator Dα α x₀ x t' ≤ A * (Real.sqrt t')⁻¹ := by
    rw [freePropagator_def]
    have hexp_le : Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t')) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hsqrt_mul : Real.sqrt (4 * Real.pi * Dα * t') =
        Real.sqrt (4 * Real.pi * Dα) * Real.sqrt t' :=
      Real.sqrt_mul (by positivity) t'
    calc
      |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t') *
          Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t'))
          ≤ |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t') * 1 :=
        mul_le_mul_of_nonneg_left hexp_le
          (div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.sqrt_nonneg _))
      _ = A * (Real.sqrt t')⁻¹ := by
        rw [mul_one, hsqrt_mul, div_eq_mul_inv, mul_inv]
        dsimp [A]
        ring
  have hexp_mu : Real.exp (-mu * t') ≤ B := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
    calc
      -mu * t' ≤ |-mu * t'| := le_abs_self _
      _ = |mu| * |t'| := by rw [abs_mul, abs_neg]
      _ = |mu| * t' := by rw [abs_of_pos ht'_pos]
      _ ≤ |mu| * 1 := mul_le_mul_of_nonneg_left ht'.2 (abs_nonneg mu)
      _ = |mu| := mul_one _
  calc
    Real.exp (-mu * t') * freePropagator Dα α x₀ x t'
        ≤ B * (A * (Real.sqrt t')⁻¹) :=
      mul_le_mul hexp_mu hfree_le (freePropagator_nonneg hD ht'_pos) hB.le
    _ = B * A * t' ^ (-(1 / 2 : ℝ)) := by rw [hsqrt_inv, mul_assoc]
    _ ≤ (A + 1) * B * t' ^ (-(1 / 2 : ℝ)) := by
      have hrpow_nonneg : 0 ≤ t' ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht'_pos.le _
      have hBA : B * A ≤ (A + 1) * B := by nlinarith
      exact mul_le_mul_of_nonneg_right hBA hrpow_nonneg

private lemma integrableOn_exp_mul_freePropagator_Ioc {Dα : ℝ} (hD : 0 < Dα)
    (α mu x₀ x t : ℝ) :
    IntegrableOn (fun t' : ℝ ↦ Real.exp (-mu * t') * freePropagator Dα α x₀ x t') (Ioc 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioc_eq_empty_of_le ht]
    exact integrableOn_empty
  · have hcont : ContinuousOn (fun t' : ℝ ↦ Real.exp (-mu * t') *
        freePropagator Dα α x₀ x t') (Ioi 0) :=
      (Continuous.continuousOn (by fun_prop)).mul (continuousOn_freePropagator_Ioi hD α x₀ x)
    have hmeas : AEStronglyMeasurable (fun t' : ℝ ↦ Real.exp (-mu * t') *
        freePropagator Dα α x₀ x t') (volume.restrict (Ioc 0 t)) :=
      (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    rcases le_or_gt t 1 with ht1 | ht1
    · obtain ⟨C, _hC, hbd⟩ := freePropagator_mul_exp_bound hD α mu x₀ x
      have hint_rpow : IntegrableOn (fun t' : ℝ ↦ C * t' ^ (-(1 / 2 : ℝ))) (Ioc 0 t) := by
        refine (IntegrableOn.mono_set ?_ (Ioc_subset_Ioc_right ht1)).const_mul C
        have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (r := -(1 / 2 : ℝ)) (by norm_num)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h
      refine hint_rpow.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t' ht'
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht'.1))]
      exact hbd t' ⟨ht'.1, ht'.2.trans ht1⟩
    · have hsplit : Ioc (0 : ℝ) t = Ioc 0 1 ∪ Ioc 1 t :=
        (Ioc_union_Ioc_eq_Ioc zero_le_one ht1.le).symm
      rw [hsplit, integrableOn_union]
      constructor
      · obtain ⟨C, _hC, hbd⟩ := freePropagator_mul_exp_bound hD α mu x₀ x
        have hint_rpow : IntegrableOn (fun t' : ℝ ↦ C * t' ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
          have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
            (r := -(1 / 2 : ℝ)) (by norm_num)
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h).const_mul C
        refine hint_rpow.mono' ?_ ?_
        · exact (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t' ht'
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht'.1))]
          exact hbd t' ht'
      · have hIcc : Icc (1 : ℝ) t ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le zero_lt_one hs.1
        exact ((hcont.mono hIcc).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Non-negativity of the recruitment-mortality propagator `P(x, t)` for `D_α > 0`, `λ ≥ 0`,
`t ≥ 0`. -/
theorem rmPropagator_nonneg {Dα α lam mu x₀ x t : ℝ}
    (hD : 0 < Dα) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    0 ≤ rmPropagator Dα α lam mu x₀ x t := by
  rw [rmPropagator_def]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [freePropagator_def]
    simp
  · have h1 : 0 ≤ Real.exp (-mu * t) * freePropagator Dα α x₀ x t :=
      mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht_pos)
    have h2 : 0 ≤ ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_nonneg measurableSet_Ioc fun t' ht' ↦ ?_
      exact mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht'.1)
    exact add_nonneg h1 (mul_nonneg hlam h2)

private lemma measurable_realSgn : Measurable realSgn := by
  have hfn : realSgn = fun x : ℝ ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
    ext x; exact realSgn_def x
  rw [hfn]
  exact Measurable.ite (measurableSet_Ioi) measurable_const
    (Measurable.ite (measurableSet_Iio) measurable_const measurable_const)

private lemma measurable_effCoord (α : ℝ) : Measurable (effCoord α) := by
  have hfn : effCoord α =
      fun x : ℝ ↦ anomExponent α * realSgn x * |x| ^ (1 / anomExponent α) := by
    ext x; exact effCoord_def α x
  rw [hfn]
  exact (measurable_const.mul measurable_realSgn).mul
    ((continuous_abs.measurable).pow_const _)

private lemma measurable_freePropagator_time (Dα α x₀ x : ℝ) :
    Measurable (fun t' : ℝ ↦ freePropagator Dα α x₀ x t') := by
  have hfn : (fun t' : ℝ ↦ freePropagator Dα α x₀ x t') =
      fun t' ↦ |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t') *
        Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t')) := by
    ext t'; exact freePropagator_def Dα α x₀ x t'
  rw [hfn]
  have hm_sqrt : Measurable (fun t' : ℝ ↦ Real.sqrt (4 * Real.pi * Dα * t')) :=
    Continuous.measurable (by fun_prop)
  have hm_gauss : Measurable (fun t' : ℝ ↦
      Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t'))) :=
    Real.measurable_exp.comp
      (measurable_const.div (measurable_const.mul measurable_id))
  exact (measurable_const.div hm_sqrt).mul hm_gauss

private lemma integrable_freePropagator_prod_Ioc {Dα α mu x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (_ht : 0 < t) :
    Integrable (Function.uncurry fun t' x : ℝ ↦
        Real.exp (-mu * t') * freePropagator Dα α x₀ x t')
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  set F : ℝ × ℝ → ℝ :=
    Function.uncurry fun t' x ↦ Real.exp (-mu * t') * freePropagator Dα α x₀ x t'
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioc 0 t)).prod volume) := by
    have hfn : F = fun p : ℝ × ℝ ↦
        Real.exp (-mu * p.1) *
          (|p.2| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * p.1) *
            Real.exp (-((effCoord α p.2 - effCoord α x₀) ^ 2) / (4 * Dα * p.1))) := by
      ext p
      exact congrArg (Real.exp (-mu * p.1) * ·) (freePropagator_def Dα α x₀ p.2 p.1)
    have hm : Measurable F := by
      rw [hfn]
      have hm_exp : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-mu * p.1)) :=
        Continuous.measurable (by fun_prop)
      have hm_jac : Measurable (fun p : ℝ × ℝ ↦ |p.2| ^ (1 / anomExponent α - 1)) :=
        (continuous_abs.measurable.comp measurable_snd).pow_const _
      have hm_sqrt : Measurable (fun p : ℝ × ℝ ↦ Real.sqrt (4 * Real.pi * Dα * p.1)) :=
        Continuous.measurable (by fun_prop)
      have hm_gauss : Measurable (fun p : ℝ × ℝ ↦
          Real.exp (-((effCoord α p.2 - effCoord α x₀) ^ 2) / (4 * Dα * p.1))) :=
        Real.measurable_exp.comp
          ((((((measurable_effCoord α).comp measurable_snd).sub_const _).pow_const 2).neg).div
            (measurable_const.mul measurable_fst))
      exact hm_exp.mul ((hm_jac.div hm_sqrt).mul hm_gauss)
    exact hm.aestronglyMeasurable
  rw [integrable_prod_iff hF_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t' ht'
    exact (integrable_freePropagator hD hα ht'.1).const_mul (Real.exp (-mu * t'))
  · have hnorm : (fun t' : ℝ ↦ ∫ x : ℝ, ‖F (t', x)‖) =ᶠ[ae (volume.restrict (Ioc 0 t))]
        fun t' ↦ Real.exp (-mu * t') := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t' ht'
      have hpos : ∀ x : ℝ, 0 ≤ F (t', x) := fun x ↦
        mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht'.1)
      have heq : (fun x : ℝ ↦ ‖F (t', x)‖) =
          fun x ↦ Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
        ext x; exact Real.norm_of_nonneg (hpos x)
      rw [heq, integral_const_mul, integral_freePropagator hD hα ht'.1, mul_one]
    have hexp_int : Integrable (fun t' : ℝ ↦ Real.exp (-mu * t')) (volume.restrict (Ioc 0 t)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (integrable_congr hnorm).mpr hexp_int

/-- Total spatial mass `∫_{-∞}^∞ P(x, t) dx = N(t)` of the recruitment-mortality propagator
for `α < 2`, `D_α > 0`, and `t > 0`. -/
theorem integral_rmPropagator {Dα α lam mu x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (ht : 0 < t) :
    (∫ x : ℝ, rmPropagator Dα α lam mu x₀ x t) = totalMass lam mu t := by
  have hfn : (fun x : ℝ ↦ rmPropagator Dα α lam mu x₀ x t) =
      fun x ↦ Real.exp (-mu * t) * freePropagator Dα α x₀ x t +
        lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
    ext x; exact rmPropagator_def Dα α lam mu x₀ x t
  have hprod := integrable_freePropagator_prod_Ioc (mu := mu) (x₀ := x₀) hD hα ht
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (-mu * t) * freePropagator Dα α x₀ x t) :=
    (integrable_freePropagator hD hα ht).const_mul _
  have hint2 : Integrable (fun x : ℝ ↦
      lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') := by
    have hswap : Integrable (fun x : ℝ ↦
        ∫ t' in Ioc 0 t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') :=
      hprod.integral_prod_right
    have heq : (fun x : ℝ ↦ lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') *
          freePropagator Dα α x₀ x t') =
        fun x ↦ lam * ∫ t' in Ioc 0 t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
      ext x; rw [intervalIntegral.integral_of_le ht.le]
    rw [heq]
    exact hswap.const_mul lam
  rw [hfn, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_freePropagator hD hα ht, mul_one]
  have hfub :
      (∫ x : ℝ, ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') =
        ∫ t' in (0 : ℝ)..t, ∫ x : ℝ, Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
    have hu : (volume.restrict (uIoc 0 t)).prod (volume : Measure ℝ) =
        (volume.restrict (Ioc 0 t)).prod volume := by
      rw [uIoc_of_le ht.le]
    have hprod' : Integrable (Function.uncurry fun t' x : ℝ ↦
        Real.exp (-mu * t') * freePropagator Dα α x₀ x t')
        ((volume.restrict (uIoc 0 t)).prod volume) := by
      rwa [hu]
    exact (intervalIntegral_integral_swap hprod').symm
  rw [hfub]
  have heq_inner :
      (∫ t' in (0 : ℝ)..t, ∫ x : ℝ, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') =
        ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t' ht'
    rw [uIoc_of_le ht.le] at ht'
    rw [integral_const_mul, integral_freePropagator hD hα ht'.1, mul_one]
  rw [heq_inner, totalMass_def]

/-- Unit normalization `∫_{-∞}^∞ P_N(x, t) dx = 1` of `P_N(x, t) = P(x, t) / N(t)`. -/
theorem integral_normPropagator {Dα α lam mu x₀ t : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hlam : 0 ≤ lam) (hmu : 0 < mu) (ht : 0 < t) :
    (∫ x : ℝ, normPropagator Dα α lam mu x₀ x t) = 1 := by
  have hfn : (fun x : ℝ ↦ normPropagator Dα α lam mu x₀ x t) =
      fun x ↦ (totalMass lam mu t)⁻¹ * rmPropagator Dα α lam mu x₀ x t := by
    ext x
    rw [normPropagator_def, div_eq_inv_mul]
  rw [hfn, integral_const_mul, integral_rmPropagator hD hα ht,
    inv_mul_cancel₀ (totalMass_pos hlam hmu ht.le).ne']

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t)) (Ioi a) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-r * t)) := by fun_prop
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := Real.exp (-r * a) / r)
    (l := atTop) (a := a) (b := fun n : ℕ ↦ a + (n : ℝ)) ?_ ?_ ?_
  · intro n
    exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  · filter_upwards with n
    have heq_norm : (∫ t in a..(a + (n : ℝ)), ‖Real.exp (-r * t)‖) =
        ∫ t in a..(a + (n : ℝ)), Real.exp (-r * t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t _
      exact Real.norm_of_nonneg (Real.exp_nonneg _)
    rw [heq_norm]
    have hd : ∀ t ∈ uIcc a (a + (n : ℝ)),
        HasDerivAt (fun u : ℝ ↦ -(Real.exp (-r * u) / r)) (Real.exp (-r * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) t :=
        ((hasDerivAt_id t).const_mul (-r)).congr_deriv (mul_one _)
      refine ((h1.exp.div_const r).neg).congr_deriv ?_
      field_simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have hnonneg : 0 ≤ Real.exp (-r * (a + (n : ℝ))) / r :=
      div_nonneg (Real.exp_nonneg _) hr.le
    linarith

private lemma integral_exp_neg_mul_Ioi_of_pos {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ t in Ioi a, Real.exp (-r * t)) = Real.exp (-r * a) / r := by
  have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) a hr
  simp only [smul_eq_mul] at hcomp
  have hrew : (fun t : ℝ ↦ Real.exp (-r * t)) = fun t ↦ Real.exp (-(r * t)) := by
    ext t; rw [neg_mul]
  rw [hrew, hcomp, integral_exp_neg_Ioi, div_eq_inv_mul, mul_comm, neg_mul]
  ring

private lemma integrableOn_exp_neg_mul_freePropagator {Dα α mu x₀ x : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) :
    IntegrableOn (fun t' : ℝ ↦ Real.exp (-mu * t') * freePropagator Dα α x₀ x t') (Ioi 0) := by
  have hcont : ContinuousOn (fun t' : ℝ ↦ Real.exp (-mu * t') *
      freePropagator Dα α x₀ x t') (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_freePropagator_Ioi hD α x₀ x)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  refine ⟨integrableOn_exp_mul_freePropagator_Ioc hD α mu x₀ x 1, ?_⟩
  set A := |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα)
  have hdom : IntegrableOn (fun t' : ℝ ↦ A * Real.exp (-mu * t')) (Ioi 1) :=
    (integrableOn_exp_neg_mul_Ioi hmu 1).const_mul A
  refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t' ht'
  have ht'_pos : 0 < t' := lt_trans zero_lt_one ht'
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht'_pos))]
  have hfree_le : freePropagator Dα α x₀ x t' ≤ A := by
    rw [freePropagator_def]
    have hexp_le : Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t')) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hsqrt_ge : Real.sqrt (4 * Real.pi * Dα) ≤ Real.sqrt (4 * Real.pi * Dα * t') :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht'.le)
    have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * Dα) := Real.sqrt_pos.mpr (by positivity)
    calc
      |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t') *
          Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t'))
          ≤ |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t') * 1 :=
        mul_le_mul_of_nonneg_left hexp_le
          (div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.sqrt_nonneg _))
      _ = |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t') := mul_one _
      _ ≤ A := by
        dsimp [A]
        gcongr
  exact (mul_le_mul_of_nonneg_left hfree_le (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

/-- Laplace-space renewal relation `P̂(x, s) = ((s + λ) / s) P̂₀(x, s + μ)` for `D_α > 0`,
`α < 2`, `μ ≥ 0`, `s > 0`, and `x ≠ 0`. -/
theorem laplace_rmPropagator_eq {Dα α lam mu x₀ x s : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hmu : 0 ≤ mu) (hs : 0 < s) (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * rmPropagator Dα α lam mu x₀ x t) =
      ((s + lam) / s) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s + mu) * t) * freePropagator Dα α x₀ x t := by
  have hsmu : 0 < s + mu := by linarith
  have h_pos_part : IntegrableOn (fun t : ℝ ↦
      Real.exp (-s * t) * (Real.exp (-mu * t) * freePropagator Dα α x₀ x t)) (Ioi 0) := by
    have hrew : (fun t : ℝ ↦ Real.exp (-s * t) *
        (Real.exp (-mu * t) * freePropagator Dα α x₀ x t)) =
        fun t ↦ Real.exp (-(s + mu) * t) * freePropagator Dα α x₀ x t := by
      ext t
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hrew]
    exact integrableOn_exp_neg_mul_freePropagator hD hsmu
  set F : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then Real.exp (-s * p.1) * (Real.exp (-mu * p.2) * freePropagator Dα α x₀ x p.2)
    else 0
  have hF_meas :
      AEStronglyMeasurable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable F := by
      refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
      have h1 : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1)) :=
        Continuous.measurable (by fun_prop)
      have h2 : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-mu * p.2)) :=
        Continuous.measurable (by fun_prop)
      exact h1.mul (h2.mul ((measurable_freePropagator_time Dα α x₀ x).comp measurable_snd))
    exact hm.aestronglyMeasurable
  have hF_prod : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t' ht'
      have heq_t : (fun t : ℝ ↦ F (t, t')) =
          (Ioi t').indicator (fun t ↦
            Real.exp (-s * t) * (Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) := by
        ext t
        dsimp [F]
        simp [indicator, mem_Ioi]
      rw [heq_t]
      have hint_ind : Integrable ((Ioi t').indicator fun t : ℝ ↦
          Real.exp (-s * t) * (Real.exp (-mu * t') * freePropagator Dα α x₀ x t'))
          (volume.restrict (Ioi 0)) := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict
          measurableSet_Ioi]
        have hinter : Ioi t' ∩ Ioi (0 : ℝ) = Ioi t' := inter_eq_left.mpr (Ioi_subset_Ioi ht'.le)
        rw [hinter]
        exact (integrableOn_exp_neg_mul_Ioi hs t').mul_const _
      exact hint_ind
    · have hnorm_int :
          (fun t' : ℝ ↦ ∫ t in Ioi (0 : ℝ), ‖F (t, t')‖) =ᶠ[ae (volume.restrict (Ioi 0))]
          fun t' ↦ s⁻¹ * (Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t') := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t' ht'
        have ht'_pos : 0 < t' := ht'
        have heq_t : (fun t : ℝ ↦ ‖F (t, t')‖) =
            (Ioi t').indicator (fun t ↦
              Real.exp (-s * t) * (Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) := by
          ext t
          dsimp [F]
          split_ifs with h
          · simp only [mem_Ioi, h, indicator_of_mem]
            exact Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
              (mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht'_pos)))
          · simp [mem_Ioi, h]
        rw [heq_t, setIntegral_indicator measurableSet_Ioi]
        have hinter : Ioi (0 : ℝ) ∩ Ioi t' = Ioi t' := inter_eq_right.mpr (Ioi_subset_Ioi ht'.le)
        rw [hinter, integral_mul_const, integral_exp_neg_mul_Ioi_of_pos hs t', div_eq_inv_mul]
        calc
          s⁻¹ * Real.exp (-s * t') * (Real.exp (-mu * t') * freePropagator Dα α x₀ x t')
              = s⁻¹ *
                ((Real.exp (-s * t') * Real.exp (-mu * t')) * freePropagator Dα α x₀ x t') := by
            ring
          _ = s⁻¹ * (Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t') := by
            rw [← Real.exp_add]
            congr 3
            ring
      have hbd_int : Integrable (fun t' : ℝ ↦
          s⁻¹ * (Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t'))
          (volume.restrict (Ioi 0)) :=
        (integrableOn_exp_neg_mul_freePropagator hD hsmu).const_mul s⁻¹
      exact (integrable_congr hnorm_int).mpr hbd_int
  have hF_swap := integral_integral_swap (f := fun t t' ↦ F (t, t')) hF_prod
  have hlhs_inner : (fun t : ℝ ↦ ∫ t' in Ioi (0 : ℝ), F (t, t')) =ᶠ[ae (volume.restrict (Ioi 0))]
      fun t ↦ Real.exp (-s * t) *
        ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have heq_t' : (fun t' : ℝ ↦ F (t, t')) =
        (Iio t).indicator (fun t' ↦
          Real.exp (-s * t) * (Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) := by
      ext t'
      dsimp [F]
      simp [indicator, mem_Iio]
    rw [heq_t', setIntegral_indicator measurableSet_Iio]
    have hinter : Ioi (0 : ℝ) ∩ Iio t = Ioo 0 t := by ext u; simp [and_comm]
    rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_const_mul]
  have hrhs_inner : (fun t' : ℝ ↦ ∫ t in Ioi (0 : ℝ), F (t, t')) =ᶠ[ae (volume.restrict (Ioi 0))]
      fun t' ↦ s⁻¹ * (Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t') := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t' ht'
    have heq_t : (fun t : ℝ ↦ F (t, t')) =
        (Ioi t').indicator (fun t ↦
          Real.exp (-s * t) * (Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) := by
      ext t
      dsimp [F]
      simp [indicator, mem_Ioi]
    rw [heq_t, setIntegral_indicator measurableSet_Ioi]
    have hinter : Ioi (0 : ℝ) ∩ Ioi t' = Ioi t' := inter_eq_right.mpr (Ioi_subset_Ioi ht'.le)
    rw [hinter, integral_mul_const, integral_exp_neg_mul_Ioi_of_pos hs t', div_eq_inv_mul]
    calc
      s⁻¹ * Real.exp (-s * t') * (Real.exp (-mu * t') * freePropagator Dα α x₀ x t')
          = s⁻¹ * ((Real.exp (-s * t') * Real.exp (-mu * t')) * freePropagator Dα α x₀ x t') := by
        ring
      _ = s⁻¹ * (Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t') := by
        rw [← Real.exp_add]
        congr 3
        ring
  have hdouble :
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') =
      s⁻¹ * ∫ t' in Ioi (0 : ℝ), Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t' := by
    calc
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t')
          = ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ), F (t, t') :=
        integral_congr_ae hlhs_inner.symm
      _ = ∫ t' in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F (t, t') := hF_swap
      _ = ∫ t' in Ioi (0 : ℝ), s⁻¹ *
          (Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t') :=
        integral_congr_ae hrhs_inner
      _ = s⁻¹ * ∫ t' in Ioi (0 : ℝ), Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t' :=
        integral_const_mul _ _
  have h_second_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
      (lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) (Ioi 0) := by
    have heq_f : (fun t : ℝ ↦ Real.exp (-s * t) *
        (lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) =
        fun t ↦ lam * (Real.exp (-s * t) *
          ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') := by
      ext t; ring
    rw [heq_f]
    have h1 : Integrable (fun t : ℝ ↦ ∫ t' in Ioi (0 : ℝ), F (t, t')) (volume.restrict (Ioi 0)) :=
      hF_prod.integral_prod_left
    exact ((integrable_congr hlhs_inner).mp h1).const_mul lam
  have hrm_eq : (fun t : ℝ ↦ Real.exp (-s * t) * rmPropagator Dα α lam mu x₀ x t) =
      fun t ↦ Real.exp (-s * t) * (Real.exp (-mu * t) * freePropagator Dα α x₀ x t) +
        Real.exp (-s * t) *
          (lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') := by
    ext t
    rw [rmPropagator_def, mul_add]
  rw [hrm_eq, integral_add h_pos_part h_second_int]
  have hfirst : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      (Real.exp (-mu * t) * freePropagator Dα α x₀ x t)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s + mu) * t) * freePropagator Dα α x₀ x t := by
    congr 1 with t
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hsecond : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      (lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) =
      lam * (s⁻¹ *
        ∫ t' in Ioi (0 : ℝ), Real.exp (-(s + mu) * t') * freePropagator Dα α x₀ x t') := by
    have heq_f : (fun t : ℝ ↦ Real.exp (-s * t) *
        (lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) =
        fun t ↦ lam * (Real.exp (-s * t) *
          ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t') := by
      ext t; ring
    rw [heq_f, integral_const_mul, hdouble]
  have _hx := hx
  have _hα := hα
  rw [hfirst, hsecond]
  field_simp [hs.ne']

/-! ### Stationary profile, long-time limit, and dynamical transition rate function -/

private lemma integral_exp_neg_mul_sq_sub_div_sq_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-a * u ^ 2 - c ^ 2 / u ^ 2)) =
      Real.sqrt Real.pi / (2 * Real.sqrt a) * Real.exp (-2 * Real.sqrt a * c) := by
  set sqA := Real.sqrt a
  have hsqA : 0 < sqA := Real.sqrt_pos.mpr ha
  set ψ : ℝ → ℝ := fun u ↦ sqA * u - c / u
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (sqA + c / u ^ 2) (Ioi 0) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have h1 : HasDerivAt (fun z : ℝ ↦ sqA * z) sqA u :=
      ((hasDerivAt_id u).const_mul sqA).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun z : ℝ ↦ c / z) (-c / u ^ 2) u := by
      have h := (hasDerivAt_const u c).div (hasDerivAt_id u) hu_pos.ne'
      refine h.congr_deriv ?_
      change (0 * u - c * 1) / u ^ 2 = -c / u ^ 2
      ring
    exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁_pos : 0 < u₁ := hu₁
    have hu₂_pos : 0 < u₂ := hu₂
    have hdiff : sqA * (u₁ - u₂) + c * (u₁ - u₂) / (u₁ * u₂) = 0 := by
      have h : sqA * u₁ - c / u₁ = sqA * u₂ - c / u₂ := heq
      field_simp [hu₁_pos.ne', hu₂_pos.ne'] at h ⊢
      linarith
    have hfac : (u₁ - u₂) * (sqA + c / (u₁ * u₂)) = 0 := by
      field_simp [hu₁_pos.ne', hu₂_pos.ne'] at hdiff ⊢
      linarith
    have hpos_fac : 0 < sqA + c / (u₁ * u₂) := add_pos hsqA (div_pos hc (mul_pos hu₁_pos hu₂_pos))
    rcases mul_eq_zero.mp hfac with hzero | hzero
    · linarith
    · linarith
  have hψ_img : ψ '' Ioi 0 = univ := by
    ext v
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hdisc : 0 < v ^ 2 + 4 * sqA * c := by positivity
    refine ⟨(v + Real.sqrt (v ^ 2 + 4 * sqA * c)) / (2 * sqA), ?_, ?_⟩
    · have hlt : |v| < Real.sqrt (v ^ 2 + 4 * sqA * c) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith [mul_pos hsqA hc])
      have hneg : -v < Real.sqrt (v ^ 2 + 4 * sqA * c) := lt_of_le_of_lt (neg_le_abs v) hlt
      exact div_pos (by linarith) (by positivity)
    · set D := Real.sqrt (v ^ 2 + 4 * sqA * c)
      have hD2 : D ^ 2 = v ^ 2 + 4 * sqA * c := Real.sq_sqrt hdisc.le
      have hlt : |v| < D := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith [mul_pos hsqA hc])
      have hnum : v + D ≠ 0 := by linarith [neg_le_abs v]
      dsimp [ψ]
      field_simp [hsqA.ne', hnum]
      nlinarith [hD2]
  set φ : ℝ → ℝ := fun u ↦ c / (sqA * u)
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-c / (sqA * u ^ 2)) (Ioi 0) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hlin : HasDerivAt (fun z : ℝ ↦ sqA * z) sqA u :=
      ((hasDerivAt_id u).const_mul sqA).congr_deriv (mul_one _)
    have hdiv := (hasDerivAt_const u c).div hlin (mul_pos hsqA hu_pos).ne'
    refine (hdiv.congr_deriv ?_).hasDerivWithinAt
    field_simp [hsqA.ne', hu_pos.ne']
    ring
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁_pos : 0 < u₁ := hu₁
    have hu₂_pos : 0 < u₂ := hu₂
    have h : c / (sqA * u₁) = c / (sqA * u₂) := heq
    field_simp [hsqA.ne', hu₁_pos.ne', hu₂_pos.ne'] at h
    nlinarith [hc, hsqA]
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact div_pos hc (mul_pos hsqA hu)
    · intro ht
      refine ⟨c / (sqA * t), div_pos hc (mul_pos hsqA ht), ?_⟩
      dsimp [φ]
      field_simp [hsqA.ne', hc.ne', ht.ne']
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
    (fun v : ℝ ↦ Real.exp (-v ^ 2))
  have hgauss_one : (∫ v : ℝ, Real.exp (-v ^ 2)) = Real.sqrt Real.pi := by
    simpa [one_mul, div_one] using integral_gaussian 1
  rw [hψ_img, setIntegral_univ, hgauss_one] at h1
  have hsmul1 : (∫ u in Ioi (0 : ℝ), |sqA + c / u ^ 2| • Real.exp (-ψ u ^ 2)) =
      ∫ u in Ioi (0 : ℝ), (sqA + c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hpos : 0 < sqA + c / u ^ 2 := add_pos hsqA (div_pos hc (sq_pos_of_pos hu))
    simp [smul_eq_mul, abs_of_pos hpos, ψ]
  rw [hsmul1] at h1
  have hsum_eq : (∫ u in Ioi (0 : ℝ), Real.exp (-(sqA * u - c / u) ^ 2)) =
      Real.sqrt Real.pi / (2 * sqA) := by
    have h_int : IntegrableOn (fun u : ℝ ↦ (sqA + c / u ^ 2) *
        Real.exp (-(sqA * u - c / u) ^ 2)) (Ioi 0) := by
      have h_gauss : Integrable (fun v : ℝ ↦ Real.exp (-1 * v ^ 2)) :=
        integrable_exp_neg_mul_sq one_pos
      have h_img := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hψ_deriv hψ_inj (fun v : ℝ ↦ Real.exp (-v ^ 2))).mp (by
          rw [hψ_img, integrableOn_univ]
          simpa using h_gauss)
      refine h_img.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hpos : 0 < sqA + c / u ^ 2 := add_pos hsqA (div_pos hc (sq_pos_of_pos hu))
      simp [smul_eq_mul, abs_of_pos hpos, ψ]
    have h_int_a : IntegrableOn (fun u : ℝ ↦ sqA * Real.exp (-(sqA * u - c / u) ^ 2)) (Ioi 0) := by
      have hsub : Set.EqOn (fun u : ℝ ↦ Real.exp (-(sqA * u - c / u) ^ 2))
          (fun u ↦ Real.exp (2 * sqA * c) * Real.exp (-a * u ^ 2 - c ^ 2 / u ^ 2)) (Ioi 0) := by
        intro u hu
        have hu0 : u ≠ 0 := (hu : 0 < u).ne'
        have hsq : sqA ^ 2 = a := Real.sq_sqrt ha.le
        have harg : -(sqA * u - c / u) ^ 2 = 2 * sqA * c + (-a * u ^ 2 - c ^ 2 / u ^ 2) := by
          calc
            -(sqA * u - c / u) ^ 2
                = 2 * (sqA * u) * (c / u) - sqA ^ 2 * u ^ 2 - (c / u) ^ 2 := by ring
            _ = 2 * sqA * c + (-a * u ^ 2 - c ^ 2 / u ^ 2) := by
                rw [hsq]
                field_simp [hu0]
                ring
        dsimp only
        rw [harg, Real.exp_add]
      have hle_dom : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) (Ioi 0) :=
        (integrable_exp_neg_mul_sq ha).integrableOn.mono_set (subset_univ _)
      have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(sqA * u - c / u) ^ 2)) (Ioi 0) := by
        refine (IntegrableOn.congr_fun ?_ hsub.symm measurableSet_Ioi)
        refine (hle_dom.const_mul (Real.exp (2 * sqA * c))).mono' ?_ ?_
        · have hm : Measurable (fun u : ℝ ↦ Real.exp (2 * sqA * c) *
              Real.exp (-a * u ^ 2 - c ^ 2 / u ^ 2)) :=
            measurable_const.mul (Real.measurable_exp.comp
              ((measurable_const.mul (measurable_id.pow_const 2)).sub
                (measurable_const.div (measurable_id.pow_const 2))))
          exact hm.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := hu
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
          have hsq : 0 ≤ c ^ 2 / u ^ 2 := div_nonneg (sq_nonneg c) (sq_nonneg u)
          linarith
      exact hint_exp.const_mul sqA
    have h_int_b : IntegrableOn (fun u : ℝ ↦ (c / u ^ 2) *
        Real.exp (-(sqA * u - c / u) ^ 2)) (Ioi 0) := by
      have hdiff : (fun u : ℝ ↦ (c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2)) =
          fun u ↦ (sqA + c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2) -
            sqA * Real.exp (-(sqA * u - c / u) ^ 2) := by
        ext u; ring
      rw [hdiff]
      exact h_int.sub h_int_a
    have h_eq_integrals :
        (∫ u in Ioi (0 : ℝ), (c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2)) =
          ∫ u in Ioi (0 : ℝ), sqA * Real.exp (-(sqA * u - c / u) ^ 2) := by
      have himg_c := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
        (fun w : ℝ ↦ sqA * Real.exp (-(sqA * w - c / w) ^ 2))
      rw [hφ_img] at himg_c
      have hsmul_c :
          (∫ u in Ioi (0 : ℝ), |-c / (sqA * u ^ 2)| •
            (sqA * Real.exp (-(sqA * φ u - c / φ u) ^ 2))) =
          ∫ u in Ioi (0 : ℝ), (c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu_pos : 0 < u := hu
        have hneg : -c / (sqA * u ^ 2) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (by positivity)
        rw [smul_eq_mul, abs_of_neg hneg]
        dsimp [φ]
        have harg : -((sqA * (c / (sqA * u)) - c / (c / (sqA * u))) ^ 2) =
            -((sqA * u - c / u) ^ 2) := by
          congr 1
          have hsub : sqA * (c / (sqA * u)) - c / (c / (sqA * u)) = -(sqA * u - c / u) := by
            field_simp [hsqA.ne', hc.ne', hu_pos.ne']
            ring
          rw [hsub, neg_sq]
        rw [harg]
        field_simp [hsqA.ne', hu_pos.ne']
      rw [hsmul_c] at himg_c
      exact himg_c.symm
    have h_add : 2 * (sqA * ∫ u in Ioi (0 : ℝ), Real.exp (-(sqA * u - c / u) ^ 2)) =
        Real.sqrt Real.pi := by
      have h1' : (∫ u in Ioi (0 : ℝ), (sqA + c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2)) =
          Real.sqrt Real.pi := by
        simpa [div_one] using h1.symm
      have hsum : (fun u : ℝ ↦ (sqA + c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2)) =
          fun u ↦ sqA * Real.exp (-(sqA * u - c / u) ^ 2) +
            (c / u ^ 2) * Real.exp (-(sqA * u - c / u) ^ 2) := by
        ext u; ring
      rw [hsum, integral_add h_int_a h_int_b, h_eq_integrals, integral_const_mul] at h1'
      linarith
    have hdiv : (∫ u in Ioi (0 : ℝ), Real.exp (-(sqA * u - c / u) ^ 2)) =
        Real.sqrt Real.pi / (2 * sqA) :=
      eq_div_of_mul_eq (mul_pos two_pos hsqA).ne' (by linarith [h_add])
    exact hdiv
  have hsub_exp : Set.EqOn (fun u : ℝ ↦ Real.exp (-a * u ^ 2 - c ^ 2 / u ^ 2))
      (fun u ↦ Real.exp (-2 * sqA * c) * Real.exp (-(sqA * u - c / u) ^ 2)) (Ioi 0) := by
    intro u hu
    have hu0 : u ≠ 0 := (hu : 0 < u).ne'
    have hsq : sqA ^ 2 = a := Real.sq_sqrt ha.le
    have harg : -a * u ^ 2 - c ^ 2 / u ^ 2 = -2 * sqA * c + -(sqA * u - c / u) ^ 2 := by
      calc
        -a * u ^ 2 - c ^ 2 / u ^ 2
            = -sqA ^ 2 * u ^ 2 - c ^ 2 / u ^ 2 := by rw [hsq]
        _ = -2 * sqA * c + -(sqA * u - c / u) ^ 2 := by
            field_simp [hu0]
            ring
    dsimp only
    rw [harg, Real.exp_add]
  rw [setIntegral_congr_fun measurableSet_Ioi hsub_exp, integral_const_mul, hsum_eq]
  ring

private lemma integral_rpow_half_exp_neg_sub_div_Ioi {mu b : ℝ} (hmu : 0 < mu) (hb : 0 ≤ b) :
    (∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-mu * t - b ^ 2 / t)) =
      Real.sqrt (Real.pi / mu) * Real.exp (-2 * Real.sqrt mu * b) := by
  set g : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-mu * t - b ^ 2 / t)
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * u) (Ioi 0) u := by
    intro u _
    have h := (hasDerivAt_id u).pow 2
    have h' : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u := by
      refine h.congr_deriv ?_
      change 2 * u ^ (2 - 1) * 1 = 2 * u
      ring
    exact h'.hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : 0 ≤ u₁ := (hu₁ : 0 < u₁).le
    have h2 : 0 ≤ u₂ := (hu₂ : 0 < u₂).le
    nlinarith [sq_nonneg (u₁ - u₂)]
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos hu
    · intro ht
      refine ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  rw [himg] at hsub
  have hsmul : (∫ u in Ioi (0 : ℝ), |2 * u| • g (u ^ 2)) =
      2 * ∫ u in Ioi (0 : ℝ), Real.exp (-mu * u ^ 2 - b ^ 2 / u ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hu_pos)]
    dsimp [g]
    have hrpow : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
    rw [hrpow]
    have hmul_u : 2 * u * u⁻¹ = 2 := by field_simp [hu_pos.ne']
    rw [← mul_assoc, hmul_u]
  rw [hsmul] at hsub
  rw [hsub]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      mul_zero, Real.exp_zero, mul_one]
    rw [integral_gaussian_Ioi]
    ring_nf
  · rw [integral_exp_neg_mul_sq_sub_div_sq_Ioi hmu hb_pos, Real.sqrt_div Real.pi_pos.le]
    ring

/-- Exact closed-form Laplace transform `P̂₀(x, μ)` of the free HDP propagator for `D_α > 0`,
`α < 2`, `μ > 0`, and `x ≠ 0`. -/
theorem laplace_freePropagator_eq {Dα α mu x₀ x : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hmu : 0 < mu) (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-mu * t) * freePropagator Dα α x₀ x t) =
      |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Dα * mu) *
        Real.exp (-effDist α x₀ x * Real.sqrt (mu / Dα)) := by
  have _hα := hα
  have _hx := hx
  set J := |x| ^ (1 / anomExponent α - 1)
  set c := Real.sqrt (4 * Real.pi * Dα)
  set d := effDist α x₀ x
  set b := d / Real.sqrt (4 * Dα)
  have hb : 0 ≤ b := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hfn : (fun t : ℝ ↦ Real.exp (-mu * t) * freePropagator Dα α x₀ x t) =ᶠ[
      ae (volume.restrict (Ioi 0))]
      fun t ↦ (J / c) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-mu * t - b ^ 2 / t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    rw [freePropagator_def]
    have hsqrt_t : Real.sqrt (4 * Real.pi * Dα * t) = c * Real.sqrt t :=
      Real.sqrt_mul (by positivity) t
    have hrpow : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]
    have hb2 : b ^ 2 / t = (effCoord α x - effCoord α x₀) ^ 2 / (4 * Dα * t) := by
      dsimp [b, d]
      rw [effDist_def, div_pow, sq_abs, Real.sq_sqrt (by positivity), div_div]
    rw [hsqrt_t, hb2, div_eq_mul_inv J, mul_inv, ← hrpow]
    calc
      Real.exp (-mu * t) * (J * (c⁻¹ * (Real.sqrt t)⁻¹) *
          Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t)))
          = J / c * ((Real.sqrt t)⁻¹ *
            (Real.exp (-mu * t) *
              Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t)))) := by
        ring
      _ = J / c * ((Real.sqrt t)⁻¹ *
            Real.exp (-mu * t - (effCoord α x - effCoord α x₀) ^ 2 / (4 * Dα * t))) := by
        rw [← Real.exp_add]
        congr 3
        ring
  rw [integral_congr_ae hfn, integral_const_mul,
    integral_rpow_half_exp_neg_sub_div_Ioi hmu hb]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpref : J / c * Real.sqrt (Real.pi / mu) = J / Real.sqrt (4 * Dα * mu) := by
    dsimp [c]
    rw [Real.sqrt_div Real.pi_pos.le,
      show 4 * Real.pi * Dα = Real.pi * (4 * Dα) by ring, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Dα)]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hmu).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 4 * Dα)).ne']
  have hexp_arg : -2 * Real.sqrt mu * b = -d * Real.sqrt (mu / Dα) := by
    dsimp [b]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4), hsqrt4, Real.sqrt_div hmu.le]
    field_simp [(Real.sqrt_pos.mpr hD).ne']
  rw [hexp_arg, ← mul_assoc, hpref]

/-- Long-time convergence `lim_{t → ∞} P(x, t) = P_st(x)` to the non-equilibrium stationary
profile for `D_α > 0`, `α < 2`, `μ > 0`, and `x ≠ 0`. -/
theorem tendsto_rmPropagator {Dα α lam mu x₀ x : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hmu : 0 < mu) (hx : x ≠ 0) :
    Tendsto (rmPropagator Dα α lam mu x₀ x) atTop (𝓝 (stationaryDensity Dα α lam mu x₀ x)) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) * freePropagator Dα α x₀ x t) atTop (𝓝 0) := by
    set A := |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα)
    have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.sqrt_nonneg _)
    have hexp0 : Tendsto (fun t : ℝ ↦ A * Real.exp (-mu * t)) atTop (𝓝 (A * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hmu) tendsto_id))
    rw [mul_zero] at hexp0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact mul_nonneg (Real.exp_nonneg _) (freePropagator_nonneg hD ht)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have hfree_le : freePropagator Dα α x₀ x t ≤ A := by
        rw [freePropagator_def]
        have hexp_le : Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        have hsqrt_ge : Real.sqrt (4 * Real.pi * Dα) ≤ Real.sqrt (4 * Real.pi * Dα * t) :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht)
        calc
          |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t) *
              Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t))
              ≤ |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le
              (div_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.sqrt_nonneg _))
          _ = |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t) := mul_one _
          _ ≤ A := by dsimp [A]; gcongr
      exact (mul_le_mul_of_nonneg_left hfree_le (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hint_oi : IntegrableOn (fun t' : ℝ ↦ Real.exp (-mu * t') * freePropagator Dα α x₀ x t')
      (Ioi 0) :=
    integrableOn_exp_neg_mul_freePropagator hD hmu
  have h2 : Tendsto (fun t : ℝ ↦ ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') *
      freePropagator Dα α x₀ x t') atTop
      (𝓝 (∫ t' in Ioi (0 : ℝ), Real.exp (-mu * t') * freePropagator Dα α x₀ x t')) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_oi tendsto_id
  have hst : stationaryDensity Dα α lam mu x₀ x =
      0 + lam * ∫ t' in Ioi (0 : ℝ), Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
    rw [zero_add, laplace_freePropagator_eq hD hα hmu hx, stationaryDensity_def]
    ring
  have hfn : rmPropagator Dα α lam mu x₀ x =
      fun t ↦ Real.exp (-mu * t) * freePropagator Dα α x₀ x t +
        lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := by
    ext t; exact rmPropagator_def Dα α lam mu x₀ x t
  rw [hfn, hst]
  exact h1.add (tendsto_const_nhds.mul h2)

/-- Variational representation `I(w) = inf_{τ ∈ (0, 1]} Φ(τ, w)` of the large-deviation rate
function governing the transient-to-stationary transition for `D_α > 0`, `α < 2`, `μ > 0`, and
`w ≥ 0`. -/
theorem transitionRateFn_eq_sInf_transitionPhase {Dα α mu w : ℝ}
    (hD : 0 < Dα) (hα : α < 2) (hmu : 0 < mu) (hw : 0 ≤ w) :
    IsGLB ((fun tau ↦ transitionPhase Dα α mu tau w) '' Ioc 0 1)
      (transitionRateFn Dα α mu w) := by
  set p := anomExponent α
  have hp : 0 < p := anomExponent_pos hα
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hphase_ge : ∀ tau ∈ Ioc (0 : ℝ) 1,
      p * Real.sqrt (mu / Dα) * w ≤ transitionPhase Dα α mu tau w := by
    intro tau htau
    have htau_pos : 0 < tau := htau.1
    rw [transitionPhase_def]
    have hsq : 0 ≤ (Real.sqrt (mu * tau) - p * w / Real.sqrt (4 * Dα * tau)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (mu * tau) ^ 2 = mu * tau := Real.sq_sqrt (mul_nonneg hmu.le htau_pos.le)
    have h2 : (p * w / Real.sqrt (4 * Dα * tau)) ^ 2 = p ^ 2 * w ^ 2 / (4 * Dα * tau) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : Real.sqrt (mu * tau) * (p * w / Real.sqrt (4 * Dα * tau)) =
        p * Real.sqrt (mu / Dα) * w / 2 := by
      rw [Real.sqrt_mul hmu.le, show 4 * Dα * tau = 4 * (Dα * tau) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4), hsqrt4,
        Real.sqrt_mul hD.le, Real.sqrt_div hmu.le]
      field_simp [(Real.sqrt_pos.mpr htau_pos).ne', (Real.sqrt_pos.mpr hD).ne']
    nlinarith [hsq, h1, h2, h3]
  have hcrit_eq : ∀ {tau : ℝ}, 0 < tau →
      transitionPhase Dα α mu tau w =
        transitionPhase Dα α mu 1 w +
          (1 - tau) * (p ^ 2 * w ^ 2 / (4 * Dα * tau) - mu) := by
    intro tau htau
    rw [transitionPhase_def, transitionPhase_def]
    field_simp [hD.ne', htau.ne']
    ring
  rw [transitionRateFn_def]
  split_ifs with hle
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨tau, htau, rfl⟩
      exact hphase_ge tau htau
    · intro l hl
      rcases hw.eq_or_lt with rfl | hw_pos
      · simp only [mul_zero]
        by_contra! hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hlt hmu)
        set tau_n : ℝ := 1 / ((n : ℝ) + 1)
        have htau_pos : 0 < tau_n := by positivity
        have htau_le : tau_n ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)
        have hmem : mu * tau_n ∈ (fun tau ↦ transitionPhase Dα α mu tau 0) '' Ioc 0 1 := by
          refine ⟨tau_n, ⟨htau_pos, htau_le⟩, ?_⟩
          dsimp
          rw [transitionPhase_def]
          simp
        have h1 := hl hmem
        have h2 : mu * tau_n < l := by
          calc
            mu * tau_n < mu * (l / mu) := mul_lt_mul_of_pos_left hn hmu
            _ = l := mul_div_cancel₀ l hmu.ne'
        linarith
      · set tau0 := p * w / Real.sqrt (4 * Dα * mu)
        have htau0_pos : 0 < tau0 := div_pos (mul_pos hp hw_pos) (Real.sqrt_pos.mpr (by positivity))
        have htau0_le : tau0 ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (by
          calc
            p * w ≤ p * (Real.sqrt (4 * Dα * mu) / p) := mul_le_mul_of_nonneg_left hle hp.le
            _ = Real.sqrt (4 * Dα * mu) := mul_div_cancel₀ _ hp.ne')
        have heval : transitionPhase Dα α mu tau0 w = p * Real.sqrt (mu / Dα) * w := by
          rw [transitionPhase_def]
          dsimp [tau0]
          have hsqrt4Dmu : Real.sqrt (4 * Dα * mu) = 2 * Real.sqrt Dα * Real.sqrt mu := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Dα),
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4), hsqrt4]
          rw [hsqrt4Dmu, Real.sqrt_div hmu.le]
          have hd_ne : Real.sqrt Dα ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
          have hm_ne : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
          have hsd : Real.sqrt Dα ^ 2 = Dα := Real.sq_sqrt hD.le
          have hsm : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hmu.le
          have hterm1 : mu * (p * w / (2 * Real.sqrt Dα * Real.sqrt mu)) =
              p * Real.sqrt mu * w / (2 * Real.sqrt Dα) := by
            calc
              mu * (p * w / (2 * Real.sqrt Dα * Real.sqrt mu))
                  = Real.sqrt mu ^ 2 * (p * w / (2 * Real.sqrt Dα * Real.sqrt mu)) := by
                rw [hsm]
              _ = p * Real.sqrt mu * w / (2 * Real.sqrt Dα) := by
                field_simp [hd_ne, hm_ne]
          have hterm2 : anomExponent α ^ 2 * w ^ 2 /
              (4 * Dα * (p * w / (2 * Real.sqrt Dα * Real.sqrt mu))) =
              p * Real.sqrt mu * w / (2 * Real.sqrt Dα) := by
            change p ^ 2 * w ^ 2 / (4 * Dα * (p * w / (2 * Real.sqrt Dα * Real.sqrt mu))) =
              p * Real.sqrt mu * w / (2 * Real.sqrt Dα)
            calc
              p ^ 2 * w ^ 2 / (4 * Dα * (p * w / (2 * Real.sqrt Dα * Real.sqrt mu)))
                  = p ^ 2 * w ^ 2 /
                    (4 * Real.sqrt Dα ^ 2 * (p * w / (2 * Real.sqrt Dα * Real.sqrt mu))) := by
                rw [hsd]
              _ = p * Real.sqrt mu * w / (2 * Real.sqrt Dα) := by
                field_simp [hp.ne', hw_pos.ne', hd_ne, hm_ne]
                ring
          rw [hterm1, hterm2]
          ring
        rw [← heval]
        exact hl ⟨tau0, ⟨htau0_pos, htau0_le⟩, rfl⟩
  · push Not at hle
    have hw_gt : Real.sqrt (4 * Dα * mu) < p * w := by
      calc
        Real.sqrt (4 * Dα * mu) = p * (Real.sqrt (4 * Dα * mu) / p) := by field_simp [hp.ne']
        _ < p * w := mul_lt_mul_of_pos_left hle hp
    have hsq_gt : 4 * Dα * mu < p ^ 2 * w ^ 2 := by
      have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (4 * Dα * mu)]) hw_gt
      rw [Real.sq_sqrt (by positivity), mul_pow] at h
      exact h
    have h_at_one : transitionPhase Dα α mu 1 w = mu + p ^ 2 / (4 * Dα) * w ^ 2 := by
      rw [transitionPhase_def]
      ring
    refine ⟨?_, ?_⟩
    · rintro _ ⟨tau, htau, rfl⟩
      dsimp
      rw [← h_at_one, hcrit_eq htau.1]
      have h1tau : 0 ≤ 1 - tau := sub_nonneg.mpr htau.2
      have hquad : 0 ≤ p ^ 2 * w ^ 2 / (4 * Dα * tau) - mu := by
        rw [sub_nonneg, le_div_iff₀ (mul_pos (by positivity : 0 < 4 * Dα) htau.1)]
        calc
          mu * (4 * Dα * tau) ≤ mu * (4 * Dα * 1) := by gcongr; exact htau.2
          _ = 4 * Dα * mu := by ring
          _ ≤ p ^ 2 * w ^ 2 := hsq_gt.le
      exact le_add_of_nonneg_right (mul_nonneg h1tau hquad)
    · intro l hl
      rw [← h_at_one]
      exact hl ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

end Papers.arxiv_2610_08022
