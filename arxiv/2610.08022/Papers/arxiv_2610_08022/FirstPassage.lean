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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# First-Passage Survival, Arrival Probability, and Long-Time Asymptotics

Exact derivations, integral representations, positivity, monotonicity, asymptotic decay rates, and
trapezoidal quadrature bounds for first-passage time quantities of the heterogeneous diffusion
process (HDP) with power-law diffusivity, mortality rate `μ`, and recruitment rate `λ`.

## Main declarations

* `absorbingPropagator_boundary`, `integral_absorbingPropagator_left`,
  `integral_absorbingPropagator_right`: method-of-images boundary condition at `y_L` and integration
  over the accessible half-lines `(-∞, y_L]` and `[y_L, ∞)` yielding `freeSurvival`.
* `hasDerivAt_freeSurvival`, `freeSurvival_pos`, `freeSurvival_lt_one`,
  `tendsto_freeSurvival_atTop`, `integral_freeFptDensity`: free HDP survival derivative `-f₀(t)`,
  bounds, recurrence limit `S₀(t) → 0`, and unit normalization `∫₀^∞ f₀(t) dt = 1`.
* `hasDerivAt_mortalSurvival`, `tendsto_mortalSurvival_nhdsGT_zero`,
  `mortalSurvival_eq_one_sub_integral`, `freeSurvival_le_mortalSurvival`,
  `tendsto_mortalSurvival_atTop`, `laplace_freeFptDensity_eq_mortalArrivalProb`,
  `mortalSurvival_pos`, `mortalSurvival_lt_one`, `mortalSurvival_ge_limit`,
  `mortalPhase_minimizer`: single-trajectory mortal survival `S_μ(t)` derivative, integral
  representation, comparison with `S₀(t)`, saturation plateau `1 - P_μ`, Laplace transform
  `∫₀^∞ e^(-μ t) f₀(t) dt = P_μ`, bounds, and Laplace phase minimum.
* `hasDerivAt_drmSurvival`, `drmSurvival_pos`, `drmSurvival_anti_lam`,
  `tendsto_neg_log_drmSurvival_div`, `tendsto_drmSurvival_atTop`: full recruitment-mortality
  survival `S_{λ,μ}(t)` derivative `-f_{λ,μ}(t)`, positivity, monotonicity in `λ`, effective
  exponential decay rate `λ_eff = λ P_μ`, and vanishing long-time limit.
* `trapezoidRecruitmentIntegral_nonneg`, `trapezoidDrmSurvival_pos`,
  `trapezoidRecruitmentIntegral_error_bound_of_nonneg`,
  `trapezoidRecruitmentIntegral_error_bound`: positivity and explicit global quadratic mesh error
  bounds for the cumulative trapezoidal approximation of the recruitment integral.

## Source correspondence

* Section 4: Eqs. (13)–(26).
* Appendix B: Eqs. (75)–(103).
* Formalized from `arXiv:2610.08022v1`.

## Formalization Notes

* Because `freeSurvival` and `mortalSurvival` evaluate to `1` for `t ≤ 0`, `freeSurvival_lt_one`
  carries `0 < t` (alongside unconditional `freeSurvival_le_one`), and
  `trapezoidRecruitmentIntegral_error_bound` holds directly on grids starting at `grid 0 = 0` over
  `[0, grid n]` (via `trapezoidRecruitmentIntegral_error_bound_of_nonneg` for `0 ≤ grid 0`).
-/

public section

namespace Papers.arxiv_2610_08022

open MeasureTheory Set Filter Topology

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma continuousWithinAt_zero_ext {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) :
    ContinuousWithinAt (fun s : ℝ ↦ if 0 < s then 1 - f s else 0) (Ici 0) 0 := by
  rw [ContinuousWithinAt]
  simp only [lt_irrefl, ↓reduceIte, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlim : Tendsto (fun u : ℝ ↦ 1 - f u) (𝓝[>] 0) (𝓝 (1 - 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hf
  rw [sub_self, Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ, hball⟩ := hlim ε hε
  refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
  · simpa using hε
  · simpa [hu_pos] using hball hu_pos hdist

private lemma continuousOn_Icc_zero_ext {f f' : ℝ → ℝ} {t : ℝ}
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 1)) (hfd : ∀ s > 0, HasDerivAt f (-f' s) s) :
    ContinuousOn (fun s : ℝ ↦ if 0 < s then 1 - f s else 0) (Icc 0 t) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact (continuousWithinAt_zero_ext hf0).mono Icc_subset_Ici_self
  · have hc : ContinuousAt (fun u : ℝ ↦ 1 - f u) s := ((hfd s hs_pos).const_sub 1).continuousAt
    have heq : (fun u : ℝ ↦ if 0 < u then 1 - f u else 0) =ᶠ[𝓝 s] fun u : ℝ ↦ 1 - f u :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs_pos) fun u hu ↦ by simp [mem_Ioi.mp hu]
    exact (hc.congr heq.symm).continuousWithinAt

private lemma ftc_survival_representation {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 1)) (hfd : ∀ s > 0, HasDerivAt f (-f' s) s)
    (hnn : ∀ s > 0, 0 ≤ f' s) :
    f t = 1 - ∫ s in (0 : ℝ)..t, f' s ∧ IntervalIntegrable f' volume 0 t := by
  let g : ℝ → ℝ := fun s ↦ if 0 < s then 1 - f s else 0
  have hcont : ContinuousOn g (Icc 0 t) := continuousOn_Icc_zero_ext hf0 hfd
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt g (f' s) s := fun s hs ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - f u) (f' s) s := by
      simpa using (hfd s hs.1).const_sub 1
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun u hu ↦ by simp [g, mem_Ioi.mp hu])
  have hint : IntervalIntegrable f' volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun s hs ↦ hnn s hs.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcont hderiv hint
  have hgt : g t = 1 - f t := by simp [g, ht]
  have hg0 : g 0 = 0 := by simp [g]
  exact ⟨by linarith, hint⟩

private lemma integral_Ioi_survival_deriv {f f' : ℝ → ℝ} {c : ℝ}
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 1)) (hfd : ∀ s > 0, HasDerivAt f (-f' s) s)
    (hnn : ∀ s > 0, 0 ≤ f' s) (htop : Tendsto f atTop (𝓝 (1 - c))) :
    (∫ s in Ioi (0 : ℝ), f' s) = c := by
  let g : ℝ → ℝ := fun s ↦ if 0 < s then 1 - f s else 0
  have hcont : ContinuousWithinAt g (Ici 0) 0 := continuousWithinAt_zero_ext hf0
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (f' s) s := fun s hs ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - f u) (f' s) s := by simpa using (hfd s hs).const_sub 1
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun u hu ↦ by simp [g, mem_Ioi.mp hu])
  have hgtop : Tendsto g atTop (𝓝 c) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 - f s) atTop (𝓝 (1 - (1 - c))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub htop
    rw [sub_sub_cancel] at h1
    exact h1.congr' (Eventually.mp (eventually_gt_atTop 0)
      (Eventually.of_forall fun s hs ↦ by simp [g, hs]))
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun s hs ↦ hnn s hs) hgtop
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-! ### 1. Method-of-images absorbing propagator and free survival `S₀(t)` -/

/-- Method-of-images absorbing boundary condition `Π₀^(a)(y_L, t | y₀) = 0`. -/
theorem absorbingPropagator_boundary (Dα y₀ yL t : ℝ) :
    absorbingPropagator Dα y₀ yL yL t = 0 := by
  rw [absorbingPropagator_def, brownianPropagator_def, brownianPropagator_def]
  have hsq : (yL - (2 * yL - y₀)) ^ 2 = (yL - y₀) ^ 2 := by ring
  rw [hsq, sub_self]

private lemma hasDerivAt_brownianCdf {Dα y₀ t : ℝ} (hD : 0 < Dα) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + TauCeti.Real.erf ((u - y₀) / Real.sqrt (4 * Dα * t))) / 2)
      (brownianPropagator Dα y₀ y t) y := by
  have h4Dt : 0 < 4 * Dα * t := by positivity
  have hsqrt : Real.sqrt (4 * Dα * t) ≠ 0 := (Real.sqrt_pos.mpr h4Dt).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hin : HasDerivAt (fun u : ℝ ↦ (u - y₀) / Real.sqrt (4 * Dα * t))
      (1 / Real.sqrt (4 * Dα * t)) y := by
    simpa using ((hasDerivAt_id y).sub_const y₀).div_const (Real.sqrt (4 * Dα * t))
  have herf : HasDerivAt (fun u : ℝ ↦ TauCeti.Real.erf ((u - y₀) / Real.sqrt (4 * Dα * t)))
      (2 / Real.sqrt Real.pi * Real.exp (-(((y - y₀) / Real.sqrt (4 * Dα * t)) ^ 2)) *
        (1 / Real.sqrt (4 * Dα * t))) y :=
    (TauCeti.Real.hasDerivAt_erf ((y - y₀) / Real.sqrt (4 * Dα * t))).comp y hin
  refine ((herf.const_add 1).div_const 2).congr_deriv ?_
  rw [brownianPropagator_def]
  have hsq : -(((y - y₀) / Real.sqrt (4 * Dα * t)) ^ 2) = -((y - y₀) ^ 2) / (4 * Dα * t) := by
    rw [div_pow, Real.sq_sqrt h4Dt.le]; ring
  have hmul : Real.sqrt (4 * Real.pi * Dα * t) =
      Real.sqrt Real.pi * Real.sqrt (4 * Dα * t) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; ring_nf
  rw [hsq, hmul]
  field_simp [hsqrt, hpi]

private lemma integrable_brownianPropagator {Dα y₀ t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ brownianPropagator Dα y₀ y t) := by
  have h4Dt : 0 < 4 * Dα * t := by positivity
  have hg := (integrable_exp_neg_mul_sq (inv_pos.mpr h4Dt)).comp_sub_right y₀
  have hfn : (fun y : ℝ ↦ brownianPropagator Dα y₀ y t) =
      fun y : ℝ ↦ (1 / Real.sqrt (4 * Real.pi * Dα * t)) *
        Real.exp (-(4 * Dα * t)⁻¹ * (y - y₀) ^ 2) := by
    ext y; rw [brownianPropagator_def]; congr 2; ring
  rw [hfn]
  exact hg.const_mul _

private lemma integral_Iic_brownianPropagator {Dα y₀ yL t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    (∫ y in Iic yL, brownianPropagator Dα y₀ y t) =
      (1 + TauCeti.Real.erf ((yL - y₀) / Real.sqrt (4 * Dα * t))) / 2 := by
  have hsqrt : 0 < Real.sqrt (4 * Dα * t) := Real.sqrt_pos.mpr (by positivity)
  have hbot : Tendsto (fun u : ℝ ↦ (u - y₀) / Real.sqrt (4 * Dα * t)) atBot atBot :=
    (tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const hsqrt
  have hlim : Tendsto
      (fun u : ℝ ↦ (1 + TauCeti.Real.erf ((u - y₀) / Real.sqrt (4 * Dα * t))) / 2)
      atBot (𝓝 0) := by
    simpa using ((TauCeti.Real.tendsto_erf_atBot.comp hbot).const_add 1).div_const 2
  have hval := integral_Iic_of_hasDerivAt_of_tendsto' (a := yL)
    (fun y _ ↦ hasDerivAt_brownianCdf hD ht y)
    (integrable_brownianPropagator hD ht).integrableOn hlim
  linarith

private lemma integral_Ici_brownianPropagator {Dα y₀ yL t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    (∫ y in Ici yL, brownianPropagator Dα y₀ y t) =
      (1 - TauCeti.Real.erf ((yL - y₀) / Real.sqrt (4 * Dα * t))) / 2 := by
  have hsqrt : 0 < Real.sqrt (4 * Dα * t) := Real.sqrt_pos.mpr (by positivity)
  have htop : Tendsto (fun u : ℝ ↦ (u - y₀) / Real.sqrt (4 * Dα * t)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hsqrt
  have hlim : Tendsto
      (fun u : ℝ ↦ (1 + TauCeti.Real.erf ((u - y₀) / Real.sqrt (4 * Dα * t))) / 2)
      atTop (𝓝 1) := by
    have h1 := ((TauCeti.Real.tendsto_erf_atTop.comp htop).const_add 1).div_const 2
    norm_num at h1; exact h1
  rw [integral_Ici_eq_integral_Ioi]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (a := yL)
    (fun y _ ↦ hasDerivAt_brownianCdf hD ht y)
    (integrable_brownianPropagator hD ht).integrableOn hlim
  linarith

/-- Integrating the absorbing propagator over `(-∞, y_L]` for `y₀ < y_L` yields `freeSurvival`. -/
theorem integral_absorbingPropagator_left {Dα y₀ yL t : ℝ}
    (hD : 0 < Dα) (hy : y₀ < yL) (ht : 0 < t) :
    (∫ y in Iic yL, absorbingPropagator Dα y₀ yL y t) = freeSurvival Dα (yL - y₀) t := by
  have hpos : 0 < TauCeti.Real.erf ((yL - y₀) / Real.sqrt (4 * Dα * t)) :=
    TauCeti.Real.erf_pos (div_pos (sub_pos.mpr hy) (Real.sqrt_pos.mpr (by positivity)))
  have hfn : (fun y : ℝ ↦ absorbingPropagator Dα y₀ yL y t) =
      fun y : ℝ ↦ brownianPropagator Dα y₀ y t - brownianPropagator Dα (2 * yL - y₀) y t := by
    ext y; exact absorbingPropagator_def Dα y₀ yL y t
  rw [hfn, integral_sub (integrable_brownianPropagator hD ht).integrableOn
    (integrable_brownianPropagator hD ht).integrableOn,
    integral_Iic_brownianPropagator hD ht, integral_Iic_brownianPropagator hD ht,
    freeSurvival_of_pos Dα (yL - y₀) ht]
  have hneg : (yL - (2 * yL - y₀)) / Real.sqrt (4 * Dα * t) =
      -((yL - y₀) / Real.sqrt (4 * Dα * t)) := by ring
  rw [hneg, TauCeti.Real.erf_neg, ← abs_of_pos hpos, abs_of_pos hpos]
  ring

/-- Integrating the absorbing propagator over `[y_L, ∞)` for `y_L < y₀` yields `freeSurvival`. -/
theorem integral_absorbingPropagator_right {Dα y₀ yL t : ℝ}
    (hD : 0 < Dα) (hy : yL < y₀) (ht : 0 < t) :
    (∫ y in Ici yL, absorbingPropagator Dα y₀ yL y t) = freeSurvival Dα (y₀ - yL) t := by
  have hpos_erf : 0 < TauCeti.Real.erf ((y₀ - yL) / Real.sqrt (4 * Dα * t)) :=
    TauCeti.Real.erf_pos (div_pos (sub_pos.mpr hy) (Real.sqrt_pos.mpr (by positivity)))
  have hfn : (fun y : ℝ ↦ absorbingPropagator Dα y₀ yL y t) =
      fun y : ℝ ↦ brownianPropagator Dα y₀ y t - brownianPropagator Dα (2 * yL - y₀) y t := by
    ext y; exact absorbingPropagator_def Dα y₀ yL y t
  rw [hfn, integral_sub (integrable_brownianPropagator hD ht).integrableOn
    (integrable_brownianPropagator hD ht).integrableOn,
    integral_Ici_brownianPropagator hD ht, integral_Ici_brownianPropagator hD ht,
    freeSurvival_of_pos Dα (y₀ - yL) ht]
  have hpos : (yL - (2 * yL - y₀)) / Real.sqrt (4 * Dα * t) =
      (y₀ - yL) / Real.sqrt (4 * Dα * t) := by ring
  have hneg : (yL - y₀) / Real.sqrt (4 * Dα * t) =
      -((y₀ - yL) / Real.sqrt (4 * Dα * t)) := by ring
  rw [hpos, hneg, TauCeti.Real.erf_neg, ← abs_of_pos hpos_erf, abs_of_pos hpos_erf]
  ring

private lemma hasDerivAt_inv_sqrt_four_D_t {Dα dy t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ dy / Real.sqrt (4 * Dα * s))
      (-dy / (2 * t * Real.sqrt (4 * Dα * t))) t := by
  have h4Dt : 0 < 4 * Dα * t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * Dα * t) := Real.sqrt_pos.mpr h4Dt
  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Dα * s) (4 * Dα) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Dα)
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (4 * Dα * s))
      ((1 / (2 * Real.sqrt (4 * Dα * t))) * (4 * Dα)) t :=
    (Real.hasDerivAt_sqrt h4Dt.ne').comp t hlin
  have hdiv : HasDerivAt (fun s : ℝ ↦ dy / Real.sqrt (4 * Dα * s))
      ((0 * Real.sqrt (4 * Dα * t) - dy * ((1 / (2 * Real.sqrt (4 * Dα * t))) * (4 * Dα))) /
        Real.sqrt (4 * Dα * t) ^ 2) t :=
    (hasDerivAt_const t dy).div hsq hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  rw [Real.sq_sqrt h4Dt.le]
  field_simp [hsqrt_pos.ne', ht.ne', hD.ne']
  ring

private lemma sqrt_four_pi_D_cube {Dα t : ℝ} (ht : 0 < t) :
    Real.sqrt (4 * Real.pi * Dα * t ^ 3) =
      Real.sqrt Real.pi * t * Real.sqrt (4 * Dα * t) := by
  have hrew : 4 * Real.pi * Dα * t ^ 3 = Real.pi * (t ^ 2 * (4 * Dα * t)) := by ring
  rw [hrew, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  ring

/-- Time derivative of the free survival probability `d S₀(t) / dt = -f₀(t)`. -/
theorem hasDerivAt_freeSurvival {Dα dy t : ℝ} (hD : 0 < Dα) (ht : 0 < t) :
    HasDerivAt (freeSurvival Dα dy) (-freeFptDensity Dα dy t) t := by
  have h4Dt : 0 < 4 * Dα * t := by positivity
  have hsqrt : Real.sqrt (4 * Dα * t) ≠ 0 := (Real.sqrt_pos.mpr h4Dt).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hin := hasDerivAt_inv_sqrt_four_D_t (dy := dy) hD ht
  have hd : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erf (dy / Real.sqrt (4 * Dα * s)))
      (2 / Real.sqrt Real.pi * Real.exp (-((dy / Real.sqrt (4 * Dα * t)) ^ 2)) *
        (-dy / (2 * t * Real.sqrt (4 * Dα * t)))) t :=
    (TauCeti.Real.hasDerivAt_erf (dy / Real.sqrt (4 * Dα * t))).comp t hin
  refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
    fun s hs ↦ freeSurvival_of_pos Dα dy hs)).congr_deriv ?_
  rw [freeFptDensity_def, sqrt_four_pi_D_cube ht]
  have hsq : -((dy / Real.sqrt (4 * Dα * t)) ^ 2) = -(dy ^ 2) / (4 * Dα * t) := by
    rw [div_pow, Real.sq_sqrt h4Dt.le]; ring
  rw [hsq]
  field_simp [hsqrt, hpi, ht.ne']

/-- Strict positivity of the free survival probability `0 < S₀(t)` for `D_α, Δy, t > 0`. -/
theorem freeSurvival_pos {Dα dy t : ℝ} (hD : 0 < Dα) (hdy : 0 < dy) (ht : 0 < t) :
    0 < freeSurvival Dα dy t := by
  rw [freeSurvival_of_pos Dα dy ht]
  exact TauCeti.Real.erf_pos (div_pos hdy (Real.sqrt_pos.mpr (by positivity)))

/-- Strict upper bound `S₀(t) < 1` on the free survival probability for `t > 0`. -/
theorem freeSurvival_lt_one (Dα dy t : ℝ) (ht : 0 < t) : freeSurvival Dα dy t < 1 := by
  rw [freeSurvival_of_pos Dα dy ht]; exact TauCeti.Real.erf_lt_one _

/-- Non-strict upper bound `S₀(t) ≤ 1` on the free survival probability. -/
theorem freeSurvival_le_one (Dα dy t : ℝ) : freeSurvival Dα dy t ≤ 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [freeSurvival_of_nonpos Dα dy ht]
  · exact (freeSurvival_lt_one Dα dy t ht).le

/-- Long-time recurrence limit `lim_{t → ∞} S₀(t) = 0` for `D_α > 0`. -/
theorem tendsto_freeSurvival_atTop {Dα dy : ℝ} (hD : 0 < Dα) :
    Tendsto (freeSurvival Dα dy) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * Dα * t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  have hdiv : Tendsto (fun t : ℝ ↦ dy / Real.sqrt (4 * Dα * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have herf := (TauCeti.Real.continuous_erf.tendsto 0).comp hdiv
  rw [TauCeti.Real.erf_zero] at herf
  exact herf.congr' (Eventually.mp (eventually_gt_atTop 0)
    (Eventually.of_forall fun t ht ↦ (freeSurvival_of_pos Dα dy ht).symm))

private lemma tendsto_div_sqrt_nhdsGT_zero {Dα dy : ℝ} (hD : 0 < Dα) (hdy : 0 < dy) :
    Tendsto (fun t : ℝ ↦ dy / Real.sqrt (4 * Dα * t)) (𝓝[>] 0) atTop := by
  have hcont : Continuous (fun t : ℝ ↦ Real.sqrt (4 * Dα * t)) := by fun_prop
  have hsqrt0 : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * Dα * t)) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  have hsqrt_pos : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * Dα * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hsqrt0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mem_Ioi.mpr (Real.sqrt_pos.mpr (by positivity))
  exact (Tendsto.const_mul_atTop hdy (tendsto_inv_nhdsGT_zero.comp hsqrt_pos)).congr
    fun t ↦ (div_eq_mul_inv dy _).symm

private lemma tendsto_freeSurvival_nhdsGT_zero {Dα dy : ℝ} (hD : 0 < Dα) (hdy : 0 < dy) :
    Tendsto (freeSurvival Dα dy) (𝓝[>] 0) (𝓝 1) := by
  refine (TauCeti.Real.tendsto_erf_atTop.comp (tendsto_div_sqrt_nhdsGT_zero hD hdy)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (freeSurvival_of_pos Dα dy ht).symm

private lemma freeFptDensity_nonneg {Dα dy s : ℝ} (_hD : 0 < Dα) (hdy : 0 < dy) (_hs : 0 < s) :
    0 ≤ freeFptDensity Dα dy s := by
  rw [freeFptDensity_def]; positivity

/-- Unit normalization `∫₀^∞ f₀(t) dt = 1` of the free HDP first-passage time density. -/
theorem integral_freeFptDensity {Dα dy : ℝ} (hD : 0 < Dα) (hdy : 0 < dy) :
    (∫ t in Ioi (0 : ℝ), freeFptDensity Dα dy t) = 1 :=
  integral_Ioi_survival_deriv (tendsto_freeSurvival_nhdsGT_zero hD hdy)
    (fun _ hs ↦ hasDerivAt_freeSurvival hD hs) (fun _ hs ↦ freeFptDensity_nonneg hD hdy hs)
    (by simpa using tendsto_freeSurvival_atTop (dy := dy) hD)

/-! ### 2. Single-trajectory mortal survival `S_μ(t)` and arrival probability `P_μ` -/

private lemma hasDerivAt_sqrt_mul {mu t : ℝ} (hmu : 0 < mu) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (mu * s)) (mu / (2 * Real.sqrt (mu * t))) t := by
  have hmt : 0 < mu * t := mul_pos hmu ht
  have hlin : HasDerivAt (fun s : ℝ ↦ mu * s) mu t := by
    simpa using (hasDerivAt_id t).const_mul mu
  refine ((Real.hasDerivAt_sqrt hmt.ne').comp t hlin).congr_deriv ?_
  ring

private lemma mortal_exp_sub_identity {Dα mu dy t : ℝ} (hD : 0 < Dα) (hmu : 0 < mu) (ht : 0 < t) :
    -dy * Real.sqrt (mu / Dα) - (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)) ^ 2 =
      -mu * t - dy ^ 2 / (4 * Dα * t) := by
  have h4Dt : 0 < 4 * Dα * t := by positivity
  have hmt : 0 < mu * t := mul_pos hmu ht
  have hcross : 2 * (dy / Real.sqrt (4 * Dα * t)) * Real.sqrt (mu * t) =
      dy * Real.sqrt (mu / Dα) := by
    have hmul : Real.sqrt (4 * Dα * t) = 2 * Real.sqrt Dα * Real.sqrt t := by
      have hrew : 4 * Dα * t = 4 * (Dα * t) := by ring
      rw [hrew, Real.sqrt_mul (by norm_num), Real.sqrt_mul hD.le, sqrt_four]; ring
    rw [hmul, Real.sqrt_mul hmu.le, Real.sqrt_div hmu.le]
    field_simp [(Real.sqrt_pos.mpr hD).ne', (Real.sqrt_pos.mpr ht).ne']
  calc
    -dy * Real.sqrt (mu / Dα) - (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)) ^ 2 =
        -dy * Real.sqrt (mu / Dα) - ((dy / Real.sqrt (4 * Dα * t)) ^ 2 -
          2 * (dy / Real.sqrt (4 * Dα * t)) * Real.sqrt (mu * t) + Real.sqrt (mu * t) ^ 2) := by
      ring
    _ = -dy * Real.sqrt (mu / Dα) -
          (dy ^ 2 / (4 * Dα * t) - dy * Real.sqrt (mu / Dα) + mu * t) := by
      rw [div_pow, Real.sq_sqrt h4Dt.le, hcross, Real.sq_sqrt hmt.le]
    _ = -mu * t - dy ^ 2 / (4 * Dα * t) := by ring

private lemma mortal_exp_add_identity {Dα mu dy t : ℝ} (hD : 0 < Dα) (hmu : 0 < mu) (ht : 0 < t) :
    dy * Real.sqrt (mu / Dα) - (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)) ^ 2 =
      -mu * t - dy ^ 2 / (4 * Dα * t) := by
  have h := mortal_exp_sub_identity (dy := -dy) hD hmu ht
  have hrew : -(-dy) * Real.sqrt (mu / Dα) -
      (-dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)) ^ 2 =
      dy * Real.sqrt (mu / Dα) - (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)) ^ 2 := by
    ring
  rw [hrew] at h
  simpa using h

/-- Time derivative `d S_μ(t) / dt = -e^(-μ t) f₀(t)` of the single-trajectory mortal survival. -/
theorem hasDerivAt_mortalSurvival {Dα mu dy t : ℝ} (hD : 0 < Dα) (hmu : 0 < mu) (ht : 0 < t) :
    HasDerivAt (mortalSurvival Dα mu dy) (-(Real.exp (-mu * t) * freeFptDensity Dα dy t)) t := by
  have hd1 := hasDerivAt_inv_sqrt_four_D_t (dy := dy) hD ht
  have hd2 := hasDerivAt_sqrt_mul hmu ht
  set uminus := dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)
  set uplus := dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)
  set dminus := -dy / (2 * t * Real.sqrt (4 * Dα * t)) - mu / (2 * Real.sqrt (mu * t))
  set dplus := -dy / (2 * t * Real.sqrt (4 * Dα * t)) + mu / (2 * Real.sqrt (mu * t))
  have herfc1 : HasDerivAt
      (fun s : ℝ ↦ TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * s) - Real.sqrt (mu * s)))
      (-(2 / Real.sqrt Real.pi * Real.exp (-uminus ^ 2)) * dminus) t :=
    (TauCeti.Real.hasDerivAt_erfc uminus).comp t (hd1.sub hd2)
  have herfc2 : HasDerivAt
      (fun s : ℝ ↦ TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * s) + Real.sqrt (mu * s)))
      (-(2 / Real.sqrt Real.pi * Real.exp (-uplus ^ 2)) * dplus) t :=
    (TauCeti.Real.hasDerivAt_erfc uplus).comp t (hd1.add hd2)
  have hterm1 := herfc1.const_mul ((1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)))
  have hterm2 := herfc2.const_mul ((1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)))
  have hderiv := ((hasDerivAt_const t (1 : ℝ)).sub hterm1).sub hterm2
  refine (hderiv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
    fun s hs ↦ mortalSurvival_of_pos Dα mu dy hs)).congr_deriv ?_
  have hexp1 : Real.exp (-dy * Real.sqrt (mu / Dα)) * Real.exp (-uminus ^ 2) =
      Real.exp (-mu * t - dy ^ 2 / (4 * Dα * t)) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact congrArg Real.exp (mortal_exp_sub_identity hD hmu ht)
  have hexp2 : Real.exp (dy * Real.sqrt (mu / Dα)) * Real.exp (-uplus ^ 2) =
      Real.exp (-mu * t - dy ^ 2 / (4 * Dα * t)) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    exact congrArg Real.exp (mortal_exp_add_identity hD hmu ht)
  have hcomb : 0 - (1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)) *
        (-(2 / Real.sqrt Real.pi * Real.exp (-uminus ^ 2)) * dminus) -
      (1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)) *
        (-(2 / Real.sqrt Real.pi * Real.exp (-uplus ^ 2)) * dplus) =
      (1 / Real.sqrt Real.pi) * Real.exp (-mu * t - dy ^ 2 / (4 * Dα * t)) * (dminus + dplus) := by
    calc
      0 - (1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)) *
            (-(2 / Real.sqrt Real.pi * Real.exp (-uminus ^ 2)) * dminus) -
          (1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)) *
            (-(2 / Real.sqrt Real.pi * Real.exp (-uplus ^ 2)) * dplus) =
        (1 / Real.sqrt Real.pi) *
            (Real.exp (-dy * Real.sqrt (mu / Dα)) * Real.exp (-uminus ^ 2)) * dminus +
          (1 / Real.sqrt Real.pi) *
            (Real.exp (dy * Real.sqrt (mu / Dα)) * Real.exp (-uplus ^ 2)) * dplus := by ring
      _ = (1 / Real.sqrt Real.pi) * Real.exp (-mu * t - dy ^ 2 / (4 * Dα * t)) *
            (dminus + dplus) := by rw [hexp1, hexp2]; ring
  have hdsum : dminus + dplus = -dy / (t * Real.sqrt (4 * Dα * t)) := by
    dsimp [dminus, dplus]; ring
  have hexp_split : Real.exp (-mu * t - dy ^ 2 / (4 * Dα * t)) =
      Real.exp (-mu * t) * Real.exp (-(dy ^ 2) / (4 * Dα * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hcomb, hdsum, hexp_split, freeFptDensity_def, sqrt_four_pi_D_cube ht]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 4 * Dα * t)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', ht.ne']

/-- Short-time initial value `lim_{t → 0⁺} S_μ(t) = 1` for `D_α, μ, Δy > 0`. -/
theorem tendsto_mortalSurvival_nhdsGT_zero {Dα mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) :
    Tendsto (mortalSurvival Dα mu dy) (𝓝[>] 0) (𝓝 1) := by
  have hdiv := tendsto_div_sqrt_nhdsGT_zero hD hdy
  have hsqrt0 : Tendsto (fun t : ℝ ↦ Real.sqrt (mu * t)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.sqrt mu * Real.sqrt t) := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ Real.sqrt mu * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h0.congr fun t ↦ (Real.sqrt_mul hmu.le t).symm
  have harg1 : Tendsto (fun t : ℝ ↦ dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t))
      (𝓝[>] 0) atTop := by
    have hneg : Tendsto (fun t : ℝ ↦ -Real.sqrt (mu * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsqrt0.neg
    exact (hdiv.atTop_add hneg).congr fun t ↦ (sub_eq_add_neg _ _).symm
  have herfc1 : Tendsto
      (fun t : ℝ ↦ TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)))
      (𝓝[>] 0) (𝓝 0) := TauCeti.Real.tendsto_erfc_atTop.comp harg1
  have herfc2 : Tendsto
      (fun t : ℝ ↦ TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)))
      (𝓝[>] 0) (𝓝 0) := TauCeti.Real.tendsto_erfc_atTop.comp (hdiv.atTop_add hsqrt0)
  have h1 := herfc1.const_mul ((1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)))
  have h2 := herfc2.const_mul ((1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)))
  have htot : Tendsto
      (fun t : ℝ ↦ 1 - (1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)) *
          TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)) -
        (1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)) *
          TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mortalSurvival_of_pos Dα mu dy ht).symm

/-- Exact integral representation `S_μ(t) = 1 - ∫₀ᵗ e^(-μ t') f₀(t') dt'`. -/
theorem mortalSurvival_eq_one_sub_integral {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    mortalSurvival Dα mu dy t =
      1 - ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeFptDensity Dα dy t' :=
  (ftc_survival_representation ht (tendsto_mortalSurvival_nhdsGT_zero hD hmu hdy)
    (fun _ hs ↦ hasDerivAt_mortalSurvival hD hmu hs)
    (fun _ hs ↦ mul_nonneg (Real.exp_pos _).le (freeFptDensity_nonneg hD hdy hs))).1

/-- Free survival lower bounds single-trajectory mortal survival: `S₀(t) ≤ S_μ(t)` for `μ ≥ 0`. -/
theorem freeSurvival_le_mortalSurvival {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 ≤ mu) (hdy : 0 < dy) (ht : 0 < t) :
    freeSurvival Dα dy t ≤ mortalSurvival Dα mu dy t := by
  rcases eq_or_lt_of_le hmu with rfl | hmu_pos
  · exact (mortalSurvival_zero_mortality Dα dy t).ge
  · obtain ⟨hfree, hint_free⟩ := ftc_survival_representation ht
      (tendsto_freeSurvival_nhdsGT_zero hD hdy)
      (fun _ hs ↦ hasDerivAt_freeSurvival hD hs) (fun _ hs ↦ freeFptDensity_nonneg hD hdy hs)
    rw [hfree, mortalSurvival_eq_one_sub_integral hD hmu_pos hdy ht]
    have hint_mort : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-mu * s) * freeFptDensity Dα dy s) volume 0 t :=
      hint_free.continuousOn_mul
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-mu * s)).continuousOn)
    have hle : (∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeFptDensity Dα dy t') ≤
        ∫ t' in (0 : ℝ)..t, freeFptDensity Dα dy t' :=
      intervalIntegral.integral_mono_on_of_le_Ioo ht.le hint_mort hint_free fun s hs ↦
        mul_le_of_le_one_left (freeFptDensity_nonneg hD hdy hs.1)
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    linarith

/-- Long-time saturation plateau `lim_{t → ∞} S_μ(t) = 1 - P_μ` for `D_α, μ > 0`. -/
theorem tendsto_mortalSurvival_atTop {Dα mu dy : ℝ} (hD : 0 < Dα) (hmu : 0 < mu) :
    Tendsto (mortalSurvival Dα mu dy) atTop (𝓝 (1 - mortalArrivalProb Dα mu dy)) := by
  rw [mortalArrivalProb_def]
  have hdiv : Tendsto (fun t : ℝ ↦ dy / Real.sqrt (4 * Dα * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id))
  have hmu_top : Tendsto (fun t : ℝ ↦ Real.sqrt (mu * t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop hmu tendsto_id)
  have harg1 : Tendsto (fun t : ℝ ↦ dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t))
      atTop atBot :=
    (hdiv.add_atBot (tendsto_neg_atTop_atBot.comp hmu_top)).congr fun t ↦ (sub_eq_add_neg _ _).symm
  have herfc1 : Tendsto
      (fun t : ℝ ↦ TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)))
      atTop (𝓝 2) := TauCeti.Real.tendsto_erfc_atBot.comp harg1
  have herfc2 : Tendsto
      (fun t : ℝ ↦ TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)))
      atTop (𝓝 0) := TauCeti.Real.tendsto_erfc_atTop.comp (hdiv.add_atTop hmu_top)
  have htot := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (herfc1.const_mul ((1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα))))).sub
    (herfc2.const_mul ((1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα))))
  have hlim_eq : 1 - 1 / 2 * Real.exp (-dy * Real.sqrt (mu / Dα)) * 2 -
      1 / 2 * Real.exp (dy * Real.sqrt (mu / Dα)) * 0 =
      1 - Real.exp (-dy * Real.sqrt (mu / Dα)) := by ring
  rw [hlim_eq] at htot
  exact htot.congr' (Eventually.mp (eventually_gt_atTop 0)
    (Eventually.of_forall fun t ht ↦ (mortalSurvival_of_pos Dα mu dy ht).symm))

/-- Laplace transform `∫₀^∞ e^(-μ t) f₀(t) dt = P_μ` equals the single-trajectory arrival
probability before mortality. -/
theorem laplace_freeFptDensity_eq_mortalArrivalProb {Dα mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-mu * t) * freeFptDensity Dα dy t) =
      mortalArrivalProb Dα mu dy :=
  integral_Ioi_survival_deriv (tendsto_mortalSurvival_nhdsGT_zero hD hmu hdy)
    (fun _ hs ↦ hasDerivAt_mortalSurvival hD hmu hs)
    (fun _ hs ↦ mul_nonneg (Real.exp_pos _).le (freeFptDensity_nonneg hD hdy hs))
    (tendsto_mortalSurvival_atTop hD hmu)

/-- Strict positivity `0 < S_μ(t)` of the single-trajectory mortal survival probability. -/
theorem mortalSurvival_pos {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    0 < mortalSurvival Dα mu dy t :=
  lt_of_lt_of_le (freeSurvival_pos hD hdy ht) (freeSurvival_le_mortalSurvival hD hmu.le hdy ht)

/-- Strict upper bound `S_μ(t) < 1` on the single-trajectory mortal survival probability. -/
theorem mortalSurvival_lt_one {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    mortalSurvival Dα mu dy t < 1 := by
  obtain ⟨hmort, hint_full⟩ := ftc_survival_representation ht
    (tendsto_mortalSurvival_nhdsGT_zero hD hmu hdy)
    (fun _ hs ↦ hasDerivAt_mortalSurvival hD hmu hs)
    (fun _ hs ↦ mul_nonneg (Real.exp_pos _).le (freeFptDensity_nonneg hD hdy hs))
  rw [hmort]
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-mu * s) * freeFptDensity Dα dy s)
      (Icc (t / 2) t) := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hfn : (fun u : ℝ ↦ Real.exp (-mu * u) * freeFptDensity Dα dy u) =
        fun u : ℝ ↦ Real.exp (-mu * u) *
          (dy / Real.sqrt (4 * Real.pi * Dα * u ^ 3) * Real.exp (-(dy ^ 2) / (4 * Dα * u))) := by
      ext u; rw [freeFptDensity_def]
    rw [hfn]
    exact (by fun_prop (disch := positivity) : ContinuousAt _ s).continuousWithinAt
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-mu * s) * freeFptDensity Dα dy s) volume 0 (t / 2) :=
    hint_full.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht.le]; constructor <;> linarith))
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-mu * s) * freeFptDensity Dα dy s) volume (t / 2) t :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(t / 2), Real.exp (-mu * s) * freeFptDensity Dα dy s := by
    refine intervalIntegral.integral_nonneg_of_forall (by linarith) fun s ↦ ?_
    rcases le_or_gt s 0 with hs | hs
    · rw [freeFptDensity_def]
      have h4 : 4 * Real.pi * Dα * s ^ 3 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_nonneg s])
      rw [Real.sqrt_eq_zero_of_nonpos h4]; simp
    · exact mul_nonneg (Real.exp_pos _).le (freeFptDensity_nonneg hD hdy hs)
  have h2_pos : 0 < ∫ s in (t / 2)..t, Real.exp (-mu * s) * freeFptDensity Dα dy s := by
    refine intervalIntegral.integral_pos (by linarith) hcont
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le
        (freeFptDensity_nonneg hD hdy (by linarith [hs.1])))
      ⟨t, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [freeFptDensity_def]; positivity
  linarith

/-- Mortal survival stays above its long-time saturation plateau `1 - P_μ ≤ S_μ(t)`. -/
theorem mortalSurvival_ge_limit {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    1 - mortalArrivalProb Dα mu dy ≤ mortalSurvival Dα mu dy t := by
  have hanti : AntitoneOn (mortalSurvival Dα mu dy) (Ici t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t)
      (fun s hs ↦ (hasDerivAt_mortalSurvival hD hmu (lt_of_lt_of_le ht hs)).continuousAt
        |>.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hasDerivAt_mortalSurvival hD hmu (lt_trans ht hs)).differentiableAt
          |>.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := lt_trans ht hs
    rw [(hasDerivAt_mortalSurvival (dy := dy) hD hmu hs_pos).deriv]
    linarith [mul_nonneg (Real.exp_pos (-mu * s)).le (freeFptDensity_nonneg hD hdy hs_pos)]
  exact le_of_tendsto (tendsto_mortalSurvival_atTop (dy := dy) hD hmu)
    (Eventually.mp (eventually_ge_atTop t)
      (Eventually.of_forall fun s hs ↦ hanti (mem_Ici.mpr le_rfl) hs hs))

/-- Laplace phase lower bound `Δy √(μ / D_α) ≤ μ t' + Δy² / (4 D_α t')` for `D_α, μ, t' > 0`. -/
theorem mortalPhase_minimizer {Dα mu dy t' : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (ht' : 0 < t') :
    dy * Real.sqrt (mu / Dα) ≤ mu * t' + dy ^ 2 / (4 * Dα * t') := by
  linarith [sq_nonneg (dy / Real.sqrt (4 * Dα * t') - Real.sqrt (mu * t')),
    mortal_exp_sub_identity (dy := dy) hD hmu ht']

/-! ### 3. Full recruitment-mortality survival `S_{λ,μ}(t)` and effective decay rate `λ_eff` -/

private lemma integrableOn_one_sub_mortalSurvival {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ ↦ 1 - mortalSurvival Dα mu dy s) volume 0 t := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ if 0 < s then 1 - mortalSurvival Dα mu dy s else 0) volume 0 t :=
    (continuousOn_Icc_zero_ext (tendsto_mortalSurvival_nhdsGT_zero hD hmu hdy)
      (fun _ hs ↦ hasDerivAt_mortalSurvival hD hmu hs) (t := t)).intervalIntegrable_of_Icc ht.le
  refine hint.congr fun s hs ↦ ?_
  rw [uIoc_of_le ht.le] at hs; simp [hs.1]

/-- Time derivative `d S_{λ,μ}(t) / dt = -f_{λ,μ}(t)` of the full recruitment-mortality survival. -/
theorem hasDerivAt_drmSurvival {Dα lam mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    HasDerivAt (drmSurvival Dα lam mu dy) (-drmFptDensity Dα lam mu dy t) t := by
  have hfn : drmSurvival Dα lam mu dy = fun s : ℝ ↦
      mortalSurvival Dα mu dy s *
        Real.exp (-lam * ∫ t' in (0 : ℝ)..s, (1 - mortalSurvival Dα mu dy t')) := by
    ext s; exact drmSurvival_def Dα lam mu dy s
  rw [hfn, drmFptDensity_def]
  have hd_mort := hasDerivAt_mortalSurvival (dy := dy) hD hmu ht
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ 1 - mortalSurvival Dα mu dy s)
      (𝓝 t) volume := by
    have hcont_pos : ContinuousOn (fun s : ℝ ↦ 1 - mortalSurvival Dα mu dy s) (Ioi 0) :=
      fun s hs ↦ ((hasDerivAt_mortalSurvival (dy := dy) hD hmu hs).const_sub 1).continuousAt
        |>.continuousWithinAt
    exact (hcont_pos.stronglyMeasurableAtFilter isOpen_Ioi) t ht
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    (integrableOn_one_sub_mortalSurvival hD hmu hdy ht) hmeas (hd_mort.const_sub 1).continuousAt
  refine (hd_mort.mul (hd_int.const_mul (-lam)).exp).congr_deriv ?_
  ring

/-- Strict positivity `0 < S_{λ,μ}(t)` of the full recruitment-mortality survival probability. -/
theorem drmSurvival_pos {Dα lam mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    0 < drmSurvival Dα lam mu dy t := by
  rw [drmSurvival_def]; exact mul_pos (mortalSurvival_pos hD hmu hdy ht) (Real.exp_pos _)

private lemma one_sub_mortalSurvival_nonneg {Dα mu dy s : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (hs : 0 ≤ s) :
    0 ≤ 1 - mortalSurvival Dα mu dy s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · exact (sub_pos.mpr (mortalSurvival_lt_one hD hmu hdy hs_pos)).le

/-- Full survival `S_{λ,μ}(t)` is antitone in the recruitment rate `λ` for `D_α, μ, Δy, t > 0`. -/
theorem drmSurvival_anti_lam {Dα mu dy t lam₁ lam₂ : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) (hlam : lam₁ ≤ lam₂) :
    drmSurvival Dα lam₂ mu dy t ≤ drmSurvival Dα lam₁ mu dy t := by
  rw [drmSurvival_def, drmSurvival_def]
  have hint_nonneg : 0 ≤ ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t') :=
    intervalIntegral.integral_nonneg ht.le fun _ hs ↦
      one_sub_mortalSurvival_nonneg hD hmu hdy hs.1
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    (mortalSurvival_pos hD hmu hdy ht).le

private lemma tendsto_recruitment_integral_div {Dα mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) :
    Tendsto (fun t : ℝ ↦ (∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) / t)
      atTop (𝓝 (mortalArrivalProb Dα mu dy)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlim : Tendsto (fun s : ℝ ↦ 1 - mortalSurvival Dα mu dy s)
      atTop (𝓝 (mortalArrivalProb Dα mu dy)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mortalSurvival_atTop hD hmu)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  set T := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  let f : ℝ → ℝ := fun s ↦ (1 - mortalSurvival Dα mu dy s) - mortalArrivalProb Dα mu dy
  set C := |∫ s in (0 : ℝ)..T, f s|
  refine ⟨max T (2 * C / ε + 1), fun t ht ↦ ?_⟩
  have ht_ge_T : T ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht_ge_T
  have ht_large : 2 * C / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
  have hint_t := integrableOn_one_sub_mortalSurvival hD hmu hdy ht_pos
  have hint_f := hint_t.sub (intervalIntegrable_const (c := mortalArrivalProb Dα mu dy))
  have hint_f1 := hint_f.mono_set
    (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht_pos.le]; exact ⟨hT_pos.le, ht_ge_T⟩))
  have hint_f2 := hint_f.mono_set
    (uIcc_subset_uIcc_right (by rw [uIcc_of_le ht_pos.le]; exact ⟨hT_pos.le, ht_ge_T⟩))
  have hdiff : (∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) / t -
      mortalArrivalProb Dα mu dy = (∫ s in (0 : ℝ)..t, f s) / t := by
    have hsub := intervalIntegral.integral_sub hint_t
      (intervalIntegrable_const (c := mortalArrivalProb Dα mu dy))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub
    dsimp [f]; rw [hsub]; field_simp [ht_pos.ne']
  rw [Real.dist_eq, hdiff, ← intervalIntegral.integral_add_adjacent_intervals hint_f1 hint_f2,
    abs_div, abs_of_pos ht_pos]
  have htail : |∫ s in T..t, f s| ≤ (ε / 2) * (t - T) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := t)
      (C := ε / 2) (f := f) fun s hs ↦ by
        rw [uIoc_of_le ht_ge_T] at hs
        have hdist := (hT₀ s (le_trans (le_max_left T₀ 1) hs.1.le)).le
        rw [Real.dist_eq] at hdist; simpa [Real.norm_eq_abs, f] using hdist
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_ge_T)] using hnorm
  have hCt : 2 * C < ε * t := by
    have hmul : (2 * C / ε + 1) * ε ≤ t * ε := mul_le_mul_of_nonneg_right ht_large hε.le
    have hdiv_eq : (2 * C / ε + 1) * ε = 2 * C + ε := by field_simp [hε.ne']
    linarith [abs_nonneg (∫ s in (0 : ℝ)..T, f s)]
  exact (div_lt_iff₀ ht_pos).mpr (lt_of_le_of_lt (abs_add_le _ _) (by nlinarith))

/-- Effective long-time exponential decay rate `lim_{t → ∞} (-log S_{λ,μ}(t) / t) = λ_eff`. -/
theorem tendsto_neg_log_drmSurvival_div {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hlam : 0 < lam) (hmu : 0 < mu) (hdy : 0 < dy) :
    Tendsto (fun t ↦ -Real.log (drmSurvival Dα lam mu dy t) / t)
      atTop (𝓝 (effectiveDecayRate Dα lam mu dy)) := by
  rw [effectiveDecayRate_def, ← abs_of_pos hlam]
  have hplat_pos : 0 < 1 - mortalArrivalProb Dα mu dy := by
    rw [mortalArrivalProb_def]
    have hsq : 0 < Real.sqrt (mu / Dα) := Real.sqrt_pos.mpr (div_pos hmu hD)
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -dy * Real.sqrt (mu / Dα) < 0)]
  have hlog_div : Tendsto (fun t : ℝ ↦ -Real.log (mortalSurvival Dα mu dy t) / t)
      atTop (𝓝 0) := by
    simpa using (((Real.continuousAt_log hplat_pos.ne').tendsto.comp
      (tendsto_mortalSurvival_atTop (dy := dy) hD hmu)).neg).div_atTop tendsto_id
  have hsum : Tendsto
      (fun t : ℝ ↦ -Real.log (mortalSurvival Dα mu dy t) / t +
        |lam| * ((∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) / t))
      atTop (𝓝 (|lam| * mortalArrivalProb Dα mu dy)) := by
    simpa using hlog_div.add ((tendsto_recruitment_integral_div hD hmu hdy).const_mul |lam|)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [abs_of_pos hlam, drmSurvival_def,
    Real.log_mul (mortalSurvival_pos hD hmu hdy ht).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Full recruitment-mortality survival vanishes at long times: `lim_{t → ∞} S_{λ,μ}(t) = 0`. -/
theorem tendsto_drmSurvival_atTop {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hlam : 0 < lam) (hmu : 0 < mu) (hdy : 0 < dy) :
    Tendsto (drmSurvival Dα lam mu dy) atTop (𝓝 0) := by
  have hleff_pos : 0 < effectiveDecayRate Dα lam mu dy := by
    rw [effectiveDecayRate_def, mortalArrivalProb_def]; positivity
  have hev := (tendsto_neg_log_drmSurvival_div hD hlam hmu hdy).eventually
    (Ioi_mem_nhds (half_lt_self hleff_pos))
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(effectiveDecayRate Dα lam mu dy / 2) * t))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hleff_pos)) tendsto_id)
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (drmSurvival_pos hD hmu hdy ht).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with t ht hlt
    rw [← Real.exp_log (drmSurvival_pos (lam := lam) hD hmu hdy ht)]
    exact Real.exp_le_exp.mpr (by linarith [(lt_div_iff₀ ht).mp hlt])

/-! ### 4. Trapezoidal quadrature approximation -/

/-- Nonnegativity of the cumulative trapezoidal recruitment integral `I_μ(t_n) ≥ 0`. -/
theorem trapezoidRecruitmentIntegral_nonneg {Dα mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy)
    {grid : ℕ → ℝ} (hgrid0 : grid 0 = 0) (hmono : Monotone grid) (n : ℕ) :
    0 ≤ trapezoidRecruitmentIntegral Dα mu dy grid n := by
  rw [trapezoidRecruitmentIntegral_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hg_nonneg (k : ℕ) : 0 ≤ grid k := hgrid0 ▸ hmono (Nat.zero_le k)
  exact mul_nonneg (div_nonneg (add_nonneg (one_sub_mortalSurvival_nonneg hD hmu hdy (hg_nonneg j))
    (one_sub_mortalSurvival_nonneg hD hmu hdy (hg_nonneg (j - 1)))) zero_le_two)
    (sub_nonneg.mpr (hmono (Nat.sub_le j 1)))

/-- Strict positivity of the numerical full survival approximation `S_μ(t_n) exp(-λ I_μ(t_n)) > 0`
whenever `0 ≤ grid n` (e.g., for all `n` on a monotone grid starting at `grid 0 = 0`). -/
theorem trapezoidDrmSurvival_pos {Dα lam mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy)
    {grid : ℕ → ℝ} {n : ℕ} (hgn : 0 ≤ grid n) :
    0 < trapezoidDrmSurvival Dα lam mu dy grid n := by
  rw [trapezoidDrmSurvival_def]
  rcases eq_or_lt_of_le hgn with h0 | hpos
  · rw [← h0, mortalSurvival_of_nonpos Dα mu dy le_rfl]; positivity
  · exact mul_pos (mortalSurvival_pos hD hmu hdy hpos) (Real.exp_pos _)

private lemma freeFptDensity_global_bound {Dα mu dy t : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ht : 0 < t) :
    Real.exp (-mu * t) * freeFptDensity Dα dy t ≤
      Real.sqrt 54 / (Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2) := by
  rw [freeFptDensity_def]
  set u := dy ^ 2 / (4 * Dα * t)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hstep1 : Real.exp (-mu * t) *
      (dy / Real.sqrt (4 * Real.pi * Dα * t ^ 3) * Real.exp (-(dy ^ 2) / (4 * Dα * t))) ≤
      dy / Real.sqrt (4 * Real.pi * Dα * t ^ 3) * Real.exp (-u) := by
    have heq : -(dy ^ 2) / (4 * Dα * t) = -u := by dsimp [u]; ring
    rw [heq]; exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
  have halg : dy / Real.sqrt (4 * Real.pi * Dα * t ^ 3) =
      (4 / Real.sqrt Real.pi) * (Dα / dy ^ 2) * (u * Real.sqrt u) := by
    have ht_eq : u * Real.sqrt u = dy ^ 3 / (8 * Dα * t * Real.sqrt (Dα * t)) := by
      dsimp [u]
      have hrew : 4 * Dα * t = 4 * (Dα * t) := by ring
      rw [Real.sqrt_div (sq_nonneg dy), Real.sqrt_sq hdy.le, hrew,
        Real.sqrt_mul (by norm_num), sqrt_four]
      field_simp [hD.ne', ht.ne', (Real.sqrt_pos.mpr (mul_pos hD ht)).ne']; ring
    have hdenom : Real.sqrt (4 * Real.pi * Dα * t ^ 3) =
        2 * Real.sqrt Real.pi * t * Real.sqrt (Dα * t) := by
      have hrew : 4 * Real.pi * Dα * t ^ 3 = 4 * (Real.pi * (t ^ 2 * (Dα * t))) := by ring
      rw [hrew, Real.sqrt_mul (by norm_num), sqrt_four, Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]; ring
    rw [ht_eq, hdenom]
    field_simp [hD.ne', hdy.ne', ht.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr (mul_pos hD ht)).ne']; ring
  have hpeak : u * Real.sqrt u * Real.exp (-u) ≤
      (3 / 2) * Real.sqrt (3 / 2) / Real.exp (3 / 2) := by
    have hpow3 : (2 * u / 3) ^ 3 ≤ Real.exp (2 * u - 3) := by
      have h1 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (2 * u / 3 - 1)] : 2 * u / 3 ≤ Real.exp (2 * u / 3 - 1)) 3
      rwa [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (2 * u / 3 - 1) = 2 * u - 3 by
        push_cast; ring] at h1
    have hsq_le : (u * Real.sqrt u * Real.exp (-u)) ^ 2 ≤
        ((3 / 2) * Real.sqrt (3 / 2) / Real.exp (3 / 2)) ^ 2 := by
      have hlhs : (u * Real.sqrt u * Real.exp (-u)) ^ 2 = u ^ 3 * Real.exp (-2 * u) := by
        calc (u * Real.sqrt u * Real.exp (-u)) ^ 2 =
            u ^ 2 * (Real.sqrt u) ^ 2 * (Real.exp (-u)) ^ 2 := by ring
          _ = u ^ 3 * Real.exp (-2 * u) := by
            rw [Real.sq_sqrt hu_pos.le, ← Real.exp_nat_mul]
            rw [show ((2 : ℕ) : ℝ) * (-u) = -2 * u by push_cast; ring]; ring
      have hrhs : ((3 / 2) * Real.sqrt (3 / 2) / Real.exp (3 / 2)) ^ 2 =
          (27 / 8) * (Real.exp 3)⁻¹ := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]; norm_num; ring
      have hmul := mul_le_mul_of_nonneg_right hpow3 (Real.exp_pos (-2 * u)).le
      rw [← Real.exp_add, show (2 * u - 3) + (-2 * u) = -3 by ring, Real.exp_neg,
        show (2 * u / 3) ^ 3 * Real.exp (-2 * u) = (8 / 27) * (u ^ 3 * Real.exp (-2 * u)) by ring]
        at hmul
      rw [hlhs, hrhs]; linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
  have hconst : (4 / Real.sqrt Real.pi) * ((3 / 2) * Real.sqrt (3 / 2) / Real.exp (3 / 2)) =
      Real.sqrt 54 / (Real.sqrt Real.pi * Real.exp (3 / 2)) := by
    have h54 : Real.sqrt 54 = 6 * Real.sqrt (3 / 2) := by
      have h36 : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show (54 : ℝ) = 36 * (3 / 2) by norm_num, Real.sqrt_mul (by norm_num), h36]
    rw [h54]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos (3 / 2)).ne']; ring
  calc Real.exp (-mu * t) *
        (dy / Real.sqrt (4 * Real.pi * Dα * t ^ 3) * Real.exp (-(dy ^ 2) / (4 * Dα * t))) ≤
        dy / Real.sqrt (4 * Real.pi * Dα * t ^ 3) * Real.exp (-u) := hstep1
    _ = (4 / Real.sqrt Real.pi) * (Dα / dy ^ 2) * (u * Real.sqrt u * Real.exp (-u)) := by
      rw [halg]; ring
    _ ≤ (4 / Real.sqrt Real.pi) * (Dα / dy ^ 2) *
          ((3 / 2) * Real.sqrt (3 / 2) / Real.exp (3 / 2)) :=
      mul_le_mul_of_nonneg_left hpeak (by positivity)
    _ = Real.sqrt 54 / (Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2) := by
      rw [← hconst]; ring

private lemma one_sub_mortalSurvival_lipschitz {Dα mu dy a b : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ha : 0 ≤ a) (hab : a ≤ b) :
    |(1 - mortalSurvival Dα mu dy b) - (1 - mortalSurvival Dα mu dy a)| ≤
      (Real.sqrt 54 / (Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2)) * (b - a) := by
  set M := Real.sqrt 54 / (Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2)
  rcases eq_or_lt_of_le (le_trans ha hab) with hb0 | hb
  · have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) ha
    simp [ha0, ← hb0]
  · obtain ⟨hmb, hint_b⟩ := ftc_survival_representation hb
      (tendsto_mortalSurvival_nhdsGT_zero hD hmu hdy)
      (fun _ hs ↦ hasDerivAt_mortalSurvival hD hmu hs)
      (fun _ hs ↦ mul_nonneg (Real.exp_pos _).le (freeFptDensity_nonneg hD hdy hs))
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [hmb, mortalSurvival_of_nonpos Dα mu dy le_rfl]
      have hdiff : (1 - (1 - ∫ t' in (0 : ℝ)..b, Real.exp (-mu * t') * freeFptDensity Dα dy t')) -
          (1 - (1 : ℝ)) = ∫ t' in (0 : ℝ)..b, Real.exp (-mu * t') * freeFptDensity Dα dy t' := by
        ring
      rw [hdiff, sub_zero]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := b)
        (C := M) (f := fun s : ℝ ↦ Real.exp (-mu * s) * freeFptDensity Dα dy s) fun s hs ↦ by
          rw [uIoc_of_le hb.le] at hs
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (Real.exp_pos _).le (freeFptDensity_nonneg hD hdy hs.1))]
          exact freeFptDensity_global_bound hD hmu hdy hs.1
      simpa [Real.norm_eq_abs, abs_of_nonneg hb.le] using hnorm
    · rw [hmb, mortalSurvival_eq_one_sub_integral hD hmu hdy ha_pos]
      have hint_a := hint_b.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le hb.le]; exact ⟨ha_pos.le, hab⟩))
      have hint_ab := hint_b.mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le hb.le]; exact ⟨ha_pos.le, hab⟩))
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab
      have hdiff : (1 - (1 - ∫ t' in (0 : ℝ)..b, Real.exp (-mu * t') * freeFptDensity Dα dy t')) -
          (1 - (1 - ∫ t' in (0 : ℝ)..a, Real.exp (-mu * t') * freeFptDensity Dα dy t')) =
          ∫ t' in a..b, Real.exp (-mu * t') * freeFptDensity Dα dy t' := by linarith
      rw [hdiff]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
        (f := fun s : ℝ ↦ Real.exp (-mu * s) * freeFptDensity Dα dy s) fun s hs ↦ by
          rw [uIoc_of_le hab] at hs
          have hs_pos : 0 < s := lt_trans ha_pos hs.1
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (Real.exp_pos _).le (freeFptDensity_nonneg hD hdy hs_pos))]
          exact freeFptDensity_global_bound hD hmu hdy hs_pos
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm

private lemma intervalIntegrable_one_sub_mortalSurvival_of_nonneg {Dα mu dy a b : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ 1 - mortalSurvival Dα mu dy s) volume a b := by
  rcases eq_or_lt_of_le (le_trans ha hab) with hb0 | hb_pos
  · have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) ha
    simp [ha0, ← hb0]
  · exact (integrableOn_one_sub_mortalSurvival hD hmu hdy hb_pos).mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le hb_pos.le]; exact ⟨ha, hab⟩))

/-- Global quadratic mesh error bound for the cumulative trapezoidal recruitment integral on any
monotone nonnegative grid `0 ≤ grid 0`:
`|I_μ(t_n) - ∫_{t_0}^{t_n} (1 - S_μ(t')) dt'| ≤ (∑_{j=1}^n (t_j - t_{j-1})²) L` with explicit
derivative bound `L = (√54 / (2 √π e^(3/2))) (D_α / Δy²)`. -/
theorem trapezoidRecruitmentIntegral_error_bound_of_nonneg {Dα mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy)
    {grid : ℕ → ℝ} (hgrid0 : 0 ≤ grid 0) (hmono : Monotone grid) (n : ℕ) :
    |trapezoidRecruitmentIntegral Dα mu dy grid n -
        ∫ t' in (grid 0)..(grid n), (1 - mortalSurvival Dα mu dy t')| ≤
      (∑ j ∈ Finset.Icc 1 n, (grid j - grid (j - 1)) ^ 2) *
        (Real.sqrt 54 / (2 * Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2)) := by
  set M := Real.sqrt 54 / (Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2)
  set L := Real.sqrt 54 / (2 * Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2)
  have hLM : L = M / 2 := by
    dsimp [L, M]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos (3 / 2)).ne', hdy.ne']
  have hg_nonneg (k : ℕ) : 0 ≤ grid k := le_trans hgrid0 (hmono (Nat.zero_le k))
  induction n with
  | zero => rw [trapezoidRecruitmentIntegral_def]; simp
  | succ m ih =>
    have hm_le : grid m ≤ grid (m + 1) := hmono (Nat.le_succ m)
    have hint1 := intervalIntegrable_one_sub_mortalSurvival_of_nonneg hD hmu hdy hgrid0
      (hmono (Nat.zero_le m))
    have hint2 := intervalIntegrable_one_sub_mortalSurvival_of_nonneg hD hmu hdy (hg_nonneg m) hm_le
    have hsum_split : trapezoidRecruitmentIntegral Dα mu dy grid (m + 1) =
        trapezoidRecruitmentIntegral Dα mu dy grid m +
          (((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
              (1 - mortalSurvival Dα mu dy (grid m))) / 2) * (grid (m + 1) - grid m) := by
      rw [trapezoidRecruitmentIntegral_def, trapezoidRecruitmentIntegral_def,
        Finset.sum_Icc_succ_top (by omega)]; simp
    have hpanel : |(((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
            (1 - mortalSurvival Dα mu dy (grid m))) / 2) * (grid (m + 1) - grid m) -
          ∫ t' in (grid m)..(grid (m + 1)), (1 - mortalSurvival Dα mu dy t')| ≤
          (grid (m + 1) - grid m) ^ 2 * L := by
      have htrap_eq :
          (((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
              (1 - mortalSurvival Dα mu dy (grid m))) / 2) * (grid (m + 1) - grid m) -
            ∫ s in (grid m)..(grid (m + 1)), (1 - mortalSurvival Dα mu dy s) =
          ∫ s in (grid m)..(grid (m + 1)),
            (((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
                (1 - mortalSurvival Dα mu dy (grid m))) / 2 -
              (1 - mortalSurvival Dα mu dy s)) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint2,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [htrap_eq]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := grid m) (b := grid (m + 1)) (C := (M / 2) * (grid (m + 1) - grid m))
        (f := fun s ↦ ((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
            (1 - mortalSurvival Dα mu dy (grid m))) / 2 - (1 - mortalSurvival Dα mu dy s))
        fun s hs ↦ by
          rw [uIoc_of_le hm_le] at hs
          have hlip1 := one_sub_mortalSurvival_lipschitz hD hmu hdy (hg_nonneg m) hs.1.le
          have hlip2 := one_sub_mortalSurvival_lipschitz hD hmu hdy
            (le_trans (hg_nonneg m) hs.1.le) hs.2
          have hid : ((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
                (1 - mortalSurvival Dα mu dy (grid m))) / 2 -
              (1 - mortalSurvival Dα mu dy s) =
            (((1 - mortalSurvival Dα mu dy (grid (m + 1))) - (1 - mortalSurvival Dα mu dy s)) -
              ((1 - mortalSurvival Dα mu dy s) - (1 - mortalSurvival Dα mu dy (grid m)))) / 2 := by
            ring
          rw [Real.norm_eq_abs, hid, abs_div, abs_two]
          linarith [abs_sub ((1 - mortalSurvival Dα mu dy (grid (m + 1))) -
              (1 - mortalSurvival Dα mu dy s))
            ((1 - mortalSurvival Dα mu dy s) - (1 - mortalSurvival Dα mu dy (grid m)))]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_le)] at hnorm
      calc |∫ s in (grid m)..(grid (m + 1)),
            (((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
                (1 - mortalSurvival Dα mu dy (grid m))) / 2 - (1 - mortalSurvival Dα mu dy s))| ≤
            (M / 2) * (grid (m + 1) - grid m) * (grid (m + 1) - grid m) := hnorm
        _ = (grid (m + 1) - grid m) ^ 2 * L := by rw [hLM]; ring
    rw [hsum_split, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel, add_mul]
    have hrearr :
        trapezoidRecruitmentIntegral Dα mu dy grid m +
          (((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
              (1 - mortalSurvival Dα mu dy (grid m))) / 2) * (grid (m + 1) - grid m) -
          ((∫ t' in (grid 0)..(grid m), (1 - mortalSurvival Dα mu dy t')) +
            ∫ t' in (grid m)..(grid (m + 1)), (1 - mortalSurvival Dα mu dy t')) =
        (trapezoidRecruitmentIntegral Dα mu dy grid m -
            ∫ t' in (grid 0)..(grid m), (1 - mortalSurvival Dα mu dy t')) +
          ((((1 - mortalSurvival Dα mu dy (grid (m + 1))) +
              (1 - mortalSurvival Dα mu dy (grid m))) / 2) * (grid (m + 1) - grid m) -
            ∫ t' in (grid m)..(grid (m + 1)), (1 - mortalSurvival Dα mu dy t')) := by ring
    rw [hrearr]
    exact le_trans (abs_add_le _ _) (add_le_add ih hpanel)

/-- Global quadratic mesh error bound for the cumulative trapezoidal recruitment integral on any
monotone grid starting at `grid 0 = 0`:
`|I_μ(t_n) - ∫₀^{t_n} (1 - S_μ(t')) dt'| ≤ (∑_{j=1}^n (t_j - t_{j-1})²) L` with explicit
derivative bound `L = (√54 / (2 √π e^(3/2))) (D_α / Δy²)`. -/
theorem trapezoidRecruitmentIntegral_error_bound {Dα mu dy : ℝ}
    (hD : 0 < Dα) (hmu : 0 < mu) (hdy : 0 < dy)
    {grid : ℕ → ℝ} (hgrid0 : grid 0 = 0) (hmono : Monotone grid) (n : ℕ) :
    |trapezoidRecruitmentIntegral Dα mu dy grid n -
        ∫ t' in (0 : ℝ)..(grid n), (1 - mortalSurvival Dα mu dy t')| ≤
      (∑ j ∈ Finset.Icc 1 n, (grid j - grid (j - 1)) ^ 2) *
        (Real.sqrt 54 / (2 * Real.sqrt Real.pi * Real.exp (3 / 2)) * (Dα / dy ^ 2)) := by
  simpa [hgrid0] using
    trapezoidRecruitmentIntegral_error_bound_of_nonneg hD hmu hdy hgrid0.symm.le hmono n

end Papers.arxiv_2610_08022
