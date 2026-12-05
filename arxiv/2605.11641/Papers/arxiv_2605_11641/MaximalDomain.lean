module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The Newton's problem
   assuming non-constant density of the fluid", arXiv:2605.11641,
   https://arxiv.org/abs/2605.11641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11641.RadialExistence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Maximal Radial Domain, Global Qualitative Properties, and Numerical Enclosures

This module formalizes the global qualitative properties and maximal domain analysis (`\label{t2}`)
for smooth radial solutions of the stratified Newton resistance Euler–Lagrange equation in Rafael
López, *"The Newton's problem assuming non-constant density of the fluid"* (`arXiv:2605.11641`).

Starting from any classical `C²` solution `u` on `[0, b)` with `u'(0) = 0`, we integrate the
divergence form `\eqref{ur}` to obtain the flux integral identity
`r * slopeFlux (u'(r)) = ∫ t in 0..r, t * densitySource (u'(t))`. From this we establish:
1. Strict positivity `0 < u'(r)` on `(0, b)` and strict subcriticality `u'(r) < m₀ = 1 / √3` on
   `[0, b)`.
2. Uniform strict convexity `u''(r) ≥ 7 / 32 > 0` on `[0, b)`, yielding strict monotonicity of `u'`
   and `u` as well as strict convexity of `u` on `[0, b)`.
3. The universal finite-domain bound `b ≤ 4 * m₁ = 3√3 / 4`, global uniqueness on overlaps, and a
   Banach fixed-point continuation lemma whenever `lim_{r → b⁻} u'(r) < 1 / √3`.
4. Existence of a canonical maximal domain `[0, maximalRadius)` and unique maximal solution
   `maximalRadialSol` satisfying `u(0) = u'(0) = 0`, `lim_{r → r_M⁻} u'(r) = 1 / √3`, and
   finite terminal height `maximalTerminalHeight = lim_{r → r_M⁻} u(r)`.
5. Rigorous certified enclosures `1.230 < maximalRadius < 1.231` and
   `0.228 < maximalTerminalHeight < 0.229` via polynomial sub- and supersolutions on the inverse
   radial profile `R(v) = (u')⁻¹(v)` verified by positive Bernstein expansions.

## Main declarations

* `Papers.«arxiv-2605.11641».flux_integral_eq_of_isRadialODESolOn`:
  flux integral identity on `[0, b)`.
* `Papers.«arxiv-2605.11641».derivWithin_pos_of_isRadialODESolOn`,
  `Papers.«arxiv-2605.11641».derivWithin_lt_criticalSlope_of_isRadialODESolOn`:
  positivity and strict subcriticality of `u'` on `[0, b)`.
* `Papers.«arxiv-2605.11641».iteratedDerivWithin_two_ge_of_isRadialODESolOn`,
  `Papers.«arxiv-2605.11641».strictConvexOn_of_isRadialODESolOn`:
  uniform lower bound `7 / 32 ≤ u''` and strict convexity on `[0, b)`.
* `Papers.«arxiv-2605.11641».radius_le_four_mul_criticalFlux_of_isRadialODESolOn`,
  `Papers.«arxiv-2605.11641».eqOn_of_isRadialODESolOn`:
  universal upper bound and global uniqueness on `[0, min b₁ b₂)`.
* `Papers.«arxiv-2605.11641».maximalRadius`, `Papers.«arxiv-2605.11641».maximalRadialSol`,
  `Papers.«arxiv-2605.11641».maximalTerminalHeight`:
  canonical maximal radius `r_M`, maximal radial solution, and terminal height `u(r_M)`.
* `Papers.«arxiv-2605.11641».tendsto_deriv_maximalRadialSol_maximalRadius`,
  `Papers.«arxiv-2605.11641».not_exists_isRadialODESolOn_Icc_maximalRadius`:
  critical terminal slope limit `1 / √3` and failure of `C²` extension to `[0, r_M]`.
* `Papers.«arxiv-2605.11641».maximalRadius_gt`, `Papers.«arxiv-2605.11641».maximalRadius_lt`,
  `Papers.«arxiv-2605.11641».maximalTerminalHeight_gt`,
  `Papers.«arxiv-2605.11641».maximalTerminalHeight_lt`:
  certified enclosures `1.230 < r_M < 1.231` and `0.228 < u(r_M) < 0.229`.

## Source correspondence

* `\label{t2}`: `maximalRadius`, `maximalRadialSol`, `maximalTerminalHeight`,
  `maximalRadius_pos`, `maximalRadius_le`, `isRadialODESolOn_maximalRadialSol`,
  `maximalRadialSol_zero`, `derivWithin_maximalRadialSol_zero`,
  `not_exists_isRadialODESolOn_Icc_maximalRadius`,
  `tendsto_deriv_maximalRadialSol_maximalRadius`, `tendsto_maximalRadialSol_maximalRadius`,
  `strictConvexOn_maximalRadialSol`, `maximalRadius_gt`, `maximalRadius_lt`,
  `maximalTerminalHeight_gt`, `maximalTerminalHeight_lt`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal
open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

/-! ### Global Flux Identity, Positivity, Subcriticality, and Strict Convexity -/

private lemma hasDerivAt_mul_slopeFlux_derivWithin {b r : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) (hr : r ∈ Ioo 0 b) :
    HasDerivAt (fun t ↦ t * slopeFlux (derivWithin u (Ico 0 b) t))
      (r * densitySource (derivWithin u (Ico 0 b) r)) r := by
  have hu_oo : IsRadialODESolOn (Ioo 0 b) u := hu.Ioo_of_Ico
  have hdiv := (isRadialDivergenceSolOn_iff_isRadialODESolOn.2 hu_oo).2 r hr
  have hsub : Ioo 0 b ⊆ Ico 0 b := Ioo_subset_Ico_self
  have hd_eq : ∀ t ∈ Ioo 0 b, derivWithin u (Ico 0 b) t = deriv u t := fun t ht ↦ by
    rw [← derivWithin_subset hsub (uniqueDiffOn_Ioo 0 b t ht)
      ((hu.1.differentiableOn (by norm_num)) t (hsub ht)), derivWithin_of_isOpen isOpen_Ioo ht]
  have heq : (fun t ↦ t * slopeFlux (derivWithin u (Ico 0 b) t)) =ᶠ[𝓝 r]
      (fun t ↦ t * slopeFlux (deriv u t)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht; rw [hd_eq t ht]
  have hd_oo : HasDerivAt (fun t ↦ t * slopeFlux (deriv u t))
      (r * densitySource (deriv u r)) r := by
    have hdu : DifferentiableAt ℝ (deriv u) r :=
      ((hu_oo.1.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn one_ne_zero r
        hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)
    have hprim :=
      (hasDerivAt_id r).fun_mul ((hasDerivAt_slopeFlux (deriv u r)).comp r hdu.hasDerivAt)
    have hval : 1 * (slopeFlux ∘ deriv u) r +
        id r * ((1 - 3 * deriv u r ^ 2) / (1 + deriv u r ^ 2) ^ 3 * deriv (deriv u) r) =
        r * densitySource (deriv u r) := by
      have hderiv := hprim.deriv
      change deriv (fun s ↦ s * slopeFlux (deriv u s)) r = _ at hderiv
      rw [hdiv] at hderiv; exact hderiv.symm
    exact hprim.congr_deriv hval
  rw [← hd_eq r hr] at hd_oo
  exact hd_oo.congr_of_eventuallyEq heq

private lemma contDiffOn_one_derivWithin_Ico {b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ico 0 b)) :
    ContDiffOn ℝ 1 (derivWithin u (Ico 0 b)) (Ico 0 b) :=
  hu.derivWithin (uniqueDiffOn_Ico 0 b) (by norm_num)

/-- Flux integral identity on `[0, b)`: any classical `C²` radial solution on `[0, b)` satisfies
`r f(u'(r)) = ∫₀^r t g(u'(t)) dt` for all `r ∈ [0, b)`. -/
theorem flux_integral_eq_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) {r : ℝ} (hr : r ∈ Ico 0 b) :
    r * slopeFlux (derivWithin u (Ico 0 b) r) =
      ∫ t in (0 : ℝ)..r, t * densitySource (derivWithin u (Ico 0 b) t) := by
  set w := derivWithin u (Ico 0 b)
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp
  · have hw_cont : ContinuousOn w (Icc 0 r) :=
      (contDiffOn_one_derivWithin_Ico hu.1).continuousOn.mono
        (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_pos.le
      (continuousOn_id.mul (contDiff_slopeFlux.continuous.comp_continuousOn hw_cont))
      (fun t ht ↦ hasDerivAt_mul_slopeFlux_derivWithin hu ⟨ht.1, ht.2.trans hr.2⟩)
      ((continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
        hw_cont)).intervalIntegrable_of_Icc hr_pos.le)
    simpa [w] using hftc.symm

/-- At any interior point `r₁ ∈ (0, b)` where `u'(r₁) = 0`, the radial Euler–Lagrange equation
forces `u''(r₁) = 1 / 2`. -/
theorem iteratedDerivWithin_two_eq_half_of_derivWithin_eq_zero {b r₁ : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) (hr₁ : r₁ ∈ Ioo 0 b)
    (hw0 : derivWithin u (Ico 0 b) r₁ = 0) :
    iteratedDerivWithin 2 u (Ico 0 b) r₁ = 1 / 2 := by
  have hres := hu.2 r₁ (Ioo_subset_Ico_self hr₁)
  rw [radialODEResidual_def, hw0] at hres
  refine mul_left_cancel₀ hr₁.1.ne' ?_
  linear_combination -(1 / 2 : ℝ) * hres

/-- Strict slope positivity: any classical `C²` radial solution on `[0, b)` satisfies
`0 < u'(r)` for all `r ∈ (0, b)`. -/
theorem derivWithin_pos_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) {r : ℝ} (hr : r ∈ Ioo 0 b) :
    0 < derivWithin u (Ico 0 b) r := by
  set w := derivWithin u (Ico 0 b)
  have hflux := flux_integral_eq_of_isRadialODESolOn hu (Ioo_subset_Ico_self hr)
  have hw_cont : ContinuousOn w (Icc 0 r) :=
    (contDiffOn_one_derivWithin_Ico hu.1).continuousOn.mono
      (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩)
  have hint_pos : 0 < ∫ t in (0 : ℝ)..r, t * densitySource (w t) :=
    intervalIntegral.integral_pos hr.1
      (continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn hw_cont))
      (fun _ ht ↦ mul_nonneg ht.1.le (densitySource_pos _).le)
      ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.1]⟩,
        mul_pos (by linarith [hr.1]) (densitySource_pos _)⟩
  have hflux_pos : 0 < slopeFlux (w r) := (mul_pos_iff_of_pos_left hr.1).1 (hflux ▸ hint_pos)
  rw [slopeFlux_def] at hflux_pos
  exact (div_pos_iff_of_pos_right (by positivity : 0 < (1 + w r ^ 2) ^ 2)).1 hflux_pos

private lemma integral_mul_densitySource_le {w : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hw : ContinuousOn w (Icc 0 r)) :
    ∫ t in (0 : ℝ)..r, t * densitySource (w t) ≤ (9 / 32 : ℝ) * r ^ 2 := by
  calc ∫ t in (0 : ℝ)..r, t * densitySource (w t)
      ≤ ∫ t in (0 : ℝ)..r, (9 / 16 : ℝ) * t :=
        intervalIntegral.integral_mono_on hr
          ((continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
            hw)).intervalIntegrable_of_Icc hr)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 r) fun t ht ↦ by
            rw [mul_comm (9 / 16 : ℝ) t]
            exact mul_le_mul_of_nonneg_left (densitySource_le_nine_sixteenths (w t)) ht.1
    _ = (9 / 32 : ℝ) * r ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- Strict subcriticality: any classical `C²` radial solution on `[0, b)` with `u'(0) = 0`
satisfies `u'(r) < m₀ = 1 / √3` for all `r ∈ [0, b)`. -/
theorem derivWithin_lt_criticalSlope_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) (hdu0 : derivWithin u (Ico 0 b) 0 = 0)
    {r : ℝ} (hr : r ∈ Ico 0 b) :
    derivWithin u (Ico 0 b) r < criticalSlope := by
  set w := derivWithin u (Ico 0 b)
  by_contra! hle
  have hw_cont : ContinuousOn w (Icc 0 r) :=
    (contDiffOn_one_derivWithin_Ico hu.1).continuousOn.mono
      (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩)
  have hr_pos : 0 < r := (eq_or_lt_of_le hr.1).elim
    (fun h ↦ by exfalso; rw [← h, hdu0] at hle; linarith [criticalSlope_pos]) id
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hr_pos.le hw_cont
    ⟨by rw [hdu0]; exact criticalSlope_pos.le, hle⟩
  have hr₀_pos : 0 < r₀ := (eq_or_lt_of_le hr₀_mem.1).elim
    (fun h ↦ by exfalso; rw [← h, hdu0] at hr₀_eq; linarith [criticalSlope_pos]) id
  have hr₀_Ico : r₀ ∈ Ico 0 b := ⟨hr₀_mem.1, hr₀_mem.2.trans_lt hr.2⟩
  have hres := hu.2 r₀ hr₀_Ico
  rw [radialODEResidual_def] at hres
  change r₀ * (1 + 4 * w r₀ ^ 2 + 3 * w r₀ ^ 4) - 2 * w r₀ * (1 + w r₀ ^ 2) +
    2 * r₀ * iteratedDerivWithin 2 u (Ico 0 b) r₀ * (3 * w r₀ ^ 2 - 1) = 0 at hres
  rw [hr₀_eq] at hres
  have hpoly : r₀ * (1 + 4 * criticalSlope ^ 2 + 3 * criticalSlope ^ 4) -
      2 * criticalSlope * (1 + criticalSlope ^ 2) +
      2 * r₀ * iteratedDerivWithin 2 u (Ico 0 b) r₀ * (3 * criticalSlope ^ 2 - 1) =
      r₀ * (8 / 3) - 2 * criticalSlope * (4 / 3) := by
    have h4 : criticalSlope ^ 4 = (criticalSlope ^ 2) ^ 2 := by ring
    rw [h4, criticalSlope_sq]; ring
  have hr₀_eq_crit : r₀ = criticalSlope := by linarith
  have hflux_lhs : r₀ * slopeFlux (w r₀) = 3 / 16 := by
    rw [hr₀_eq, hr₀_eq_crit, slopeFlux_criticalSlope, criticalSlope_def, criticalFlux_def]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs3]
  have hflux_rhs : ∫ t in (0 : ℝ)..r₀, t * densitySource (w t) ≤ 3 / 32 :=
    (integral_mul_densitySource_le hr₀_pos.le
      (hw_cont.mono (Icc_subset_Icc_right hr₀_mem.2))).trans_eq
      (by rw [hr₀_eq_crit, criticalSlope_sq]; ring)
  linarith [flux_integral_eq_of_isRadialODESolOn hu hr₀_Ico]

/-- Fixed-point characterization on `[0, R]` for any radial solution on `[0, b)` (`0 < R < b`). -/
theorem derivWithin_eq_slopeFluxInv_radialAvgSource_of_isRadialODESolOn
    {b R : ℝ} {u : ℝ → ℝ} {W : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) (hdu0 : derivWithin u (Ico 0 b) 0 = 0)
    (hR : R < b) (hW : EqOn W (derivWithin u (Ico 0 b)) (Icc 0 R)) :
    ∀ r ∈ Icc 0 R, derivWithin u (Ico 0 b) r = slopeFluxInv (radialAvgSource W r) := by
  intro r hr
  have hr_Ico : r ∈ Ico 0 b := ⟨hr.1, hr.2.trans_lt hR⟩
  have hw_nonneg : 0 ≤ derivWithin u (Ico 0 b) r := (eq_or_lt_of_le hr.1).elim
    (fun h ↦ h ▸ hdu0.ge)
    fun hpos ↦ (derivWithin_pos_of_isRadialODESolOn hu ⟨hpos, hr_Ico.2⟩).le
  have hw_mem : derivWithin u (Ico 0 b) r ∈ Icc (-criticalSlope) criticalSlope :=
    ⟨by linarith [criticalSlope_pos],
      (derivWithin_lt_criticalSlope_of_isRadialODESolOn hu hdu0 hr_Ico).le⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [hdu0, radialAvgSource_zero, slopeFluxInv_zero]
  · have hflux := flux_integral_eq_of_isRadialODESolOn hu hr_Ico
    have hint_eq : ∫ t in (0 : ℝ)..r, t * densitySource (W t) =
        ∫ t in (0 : ℝ)..r, t * densitySource (derivWithin u (Ico 0 b) t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hr.1] at ht; rw [hW ⟨ht.1, ht.2.trans hr.2⟩]
    have havg : radialAvgSource W r = slopeFlux (derivWithin u (Ico 0 b) r) := by
      rw [radialAvgSource_def, ite_eq_right hr_pos.ne', hint_eq, ← hflux]; field_simp [hr_pos.ne']
    rw [havg, slopeFluxInv_slopeFlux hw_mem]

/-- Uniform strict convexity estimate: for any classical `C²` radial solution on `[0, b)` with
`u'(0) = 0`, the second derivative satisfies `7 / 32 ≤ u''(r)` for every `r ∈ [0, b)`. -/
theorem iteratedDerivWithin_two_ge_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hb : 0 < b) (hu : IsRadialODESolOn (Ico 0 b) u) (hdu0 : derivWithin u (Ico 0 b) 0 = 0)
    {r : ℝ} (hr : r ∈ Ico 0 b) :
    (7 / 32 : ℝ) ≤ iteratedDerivWithin 2 u (Ico 0 b) r := by
  set w := derivWithin u (Ico 0 b)
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have hsub : Icc 0 (b / 2) ⊆ Ico 0 b := fun _ hx ↦ ⟨hx.1, by linarith [hx.2, hb]⟩
    rw [iteratedDerivWithin_two_zero_of_isRadialODESolOn (uniqueDiffOn_Ico 0 b) (half_pos hb) hsub
      hu hdu0]
    norm_num
  · have hw_pos : 0 < w r := derivWithin_pos_of_isRadialODESolOn hu ⟨hr_pos, hr.2⟩
    have hw_lt : w r < criticalSlope := derivWithin_lt_criticalSlope_of_isRadialODESolOn hu hdu0 hr
    have hg_ge : (1 / 2 : ℝ) ≤ densitySource (w r) := half_le_densitySource_of_abs_le_one
      (by rw [abs_of_pos hw_pos]; exact (hw_lt.trans criticalSlope_lt_one).le)
    have hw_cont : ContinuousOn w (Icc 0 r) :=
      (contDiffOn_one_derivWithin_Ico hu.1).continuousOn.mono
        (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩)
    have hint_le := integral_mul_densitySource_le hr_pos.le hw_cont
    have havg_le : slopeFlux (w r) / r ≤ 9 / 32 := by
      have hmul_le : r * slopeFlux (w r) ≤ (9 / 32 : ℝ) * r ^ 2 :=
        (flux_integral_eq_of_isRadialODESolOn hu hr) ▸ hint_le
      rw [div_le_iff₀ hr_pos]; nlinarith [hmul_le]
    have hres := hu.2 r hr
    rw [radialODEResidual_eq_flux_source] at hres
    have hfac := (mul_eq_zero.1 hres).resolve_left (by positivity)
    set d : ℝ := (1 - 3 * w r ^ 2) / (1 + w r ^ 2) ^ 3
    have hd_eq : r * d * iteratedDerivWithin 2 u (Ico 0 b) r =
        r * (densitySource (w r) - slopeFlux (w r) / r) := by
      have hr0 : r ≠ 0 := hr_pos.ne'; field_simp [hr0]; linarith [hfac]
    have hmul_eq : d * iteratedDerivWithin 2 u (Ico 0 b) r =
        densitySource (w r) - slopeFlux (w r) / r :=
      mul_left_cancel₀ hr_pos.ne' (by linear_combination hd_eq)
    have hw_sq_lt : w r ^ 2 < 1 / 3 := by
      rw [← criticalSlope_sq, sq_lt_sq, abs_of_pos hw_pos, abs_of_pos criticalSlope_pos]
      exact hw_lt
    have hd_pos : 0 < d := div_pos (by linarith) (by positivity)
    have hd_le_one : d ≤ 1 := (div_le_one (by positivity)).2
      ((by linarith [sq_nonneg (w r)] : 1 - 3 * w r ^ 2 ≤ 1).trans
        (one_le_pow₀ (by linarith [sq_nonneg (w r)])))
    have hdiff_ge : (7 / 32 : ℝ) ≤ densitySource (w r) - slopeFlux (w r) / r := by linarith
    have hq_nonneg : 0 ≤ iteratedDerivWithin 2 u (Ico 0 b) r := by
      nlinarith [hd_pos, hdiff_ge, hmul_eq]
    nlinarith [hd_le_one, hmul_eq, hdiff_ge]

/-- Strict monotonicity of the first derivative `u'` on `[0, b)`. -/
theorem strictMonoOn_derivWithin_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hb : 0 < b) (hu : IsRadialODESolOn (Ico 0 b) u) (hdu0 : derivWithin u (Ico 0 b) 0 = 0) :
    StrictMonoOn (derivWithin u (Ico 0 b)) (Ico 0 b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 b)
    (contDiffOn_one_derivWithin_Ico hu.1).continuousOn fun r hr ↦ ?_
  rw [interior_Ico] at hr
  have hsub : Ioo 0 b ⊆ Ico 0 b := Ioo_subset_Ico_self
  have hnhds : Ico 0 b =ᶠ[𝓝 r] Ioo 0 b := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using ⟨fun _ ↦ ht, fun h ↦ hsub h⟩
  have hd_eq : deriv (derivWithin u (Ico 0 b)) r = iteratedDerivWithin 2 u (Ico 0 b) r := by
    rw [show iteratedDerivWithin 2 u (Ico 0 b) r =
      derivWithin (derivWithin u (Ico 0 b)) (Ico 0 b) r from by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one],
      derivWithin_congr_set hnhds, derivWithin_of_isOpen isOpen_Ioo hr]
  rw [hd_eq]; linarith [iteratedDerivWithin_two_ge_of_isRadialODESolOn hb hu hdu0 (hsub hr)]

/-- Strict monotonicity of a radial solution `u` on `[0, b)`. -/
theorem strictMonoOn_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) :
    StrictMonoOn u (Ico 0 b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 b) hu.1.continuousOn fun r hr ↦ ?_
  rw [interior_Ico] at hr
  have hnhds : Ioo 0 b =ᶠ[𝓝 r] Ico 0 b := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using
      ⟨fun h ↦ Ioo_subset_Ico_self h, fun _ ↦ ht⟩
  rw [← derivWithin_of_isOpen isOpen_Ioo hr, derivWithin_congr_set hnhds]
  exact derivWithin_pos_of_isRadialODESolOn hu hr

/-- Strict convexity of a radial solution `u` on `[0, b)`. -/
theorem strictConvexOn_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hb : 0 < b) (hu : IsRadialODESolOn (Ico 0 b) u) (hdu0 : derivWithin u (Ico 0 b) 0 = 0) :
    StrictConvexOn ℝ (Ico 0 b) u := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 b) hu.1.continuousOn ?_
  rw [interior_Ico]
  refine (strictMonoOn_derivWithin_of_isRadialODESolOn hb hu hdu0).mono Ioo_subset_Ico_self |>.congr
    fun r hr ↦ ?_
  have hnhds : Ioo 0 b =ᶠ[𝓝 r] Ico 0 b := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using
      ⟨fun h ↦ Ioo_subset_Ico_self h, fun _ ↦ ht⟩
  rw [← derivWithin_of_isOpen isOpen_Ioo hr, derivWithin_congr_set hnhds]

/-- Universal upper bound on the existence radius: any classical `C²` radial solution on `[0, b)`
with `u'(0) = 0` satisfies `b ≤ 4 m₁ = 3√3 / 4`. -/
theorem radius_le_four_mul_criticalFlux_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) (hdu0 : derivWithin u (Ico 0 b) 0 = 0) :
    b ≤ 4 * criticalFlux := by
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
  have hr_pos : 0 < r := lt_trans (by positivity [criticalFlux_pos]) hr_gt
  have hr_Ico : r ∈ Ico 0 b := ⟨hr_pos.le, hr_lt⟩
  set w := derivWithin u (Ico 0 b)
  have hw_cont : ContinuousOn w (Icc 0 r) :=
    (contDiffOn_one_derivWithin_Ico hu.1).continuousOn.mono
      (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hr_lt⟩)
  have hg_ge : ∀ t ∈ Icc 0 r, (1 / 2 : ℝ) ≤ densitySource (w t) := fun t ht ↦ by
    have ht_Ico : t ∈ Ico 0 b := ⟨ht.1, ht.2.trans_lt hr_lt⟩
    have hw_nonneg : 0 ≤ w t := (eq_or_lt_of_le ht.1).elim
      (fun h ↦ h ▸ hdu0.ge)
      fun hpos ↦ (derivWithin_pos_of_isRadialODESolOn hu ⟨hpos, ht_Ico.2⟩).le
    exact half_le_densitySource_of_abs_le_one (by
      rw [abs_of_nonneg hw_nonneg]
      exact ((derivWithin_lt_criticalSlope_of_isRadialODESolOn hu hdu0 ht_Ico).trans
        criticalSlope_lt_one).le)
  have hint_ge : r ^ 2 / 4 ≤ ∫ t in (0 : ℝ)..r, t * densitySource (w t) := by
    calc r ^ 2 / 4 = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..r, t := by rw [integral_id]; ring
      _ = ∫ t in (0 : ℝ)..r, t * (1 / 2 : ℝ) := by
          rw [← intervalIntegral.integral_const_mul]; simp_rw [mul_comm (1 / 2 : ℝ)]
      _ ≤ ∫ t in (0 : ℝ)..r, t * densitySource (w t) :=
          intervalIntegral.integral_mono_on hr_pos.le
            ((continuous_id.mul continuous_const).intervalIntegrable 0 r)
            ((continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
              hw_cont)).intervalIntegrable_of_Icc hr_pos.le)
            fun t ht ↦ mul_le_mul_of_nonneg_left (hg_ge t ht) ht.1
  have hflux_lt : r * slopeFlux (w r) < r * criticalFlux := by
    refine mul_lt_mul_of_pos_left ?_ hr_pos
    rw [← slopeFlux_criticalSlope]
    have hw_nonneg := (derivWithin_pos_of_isRadialODESolOn hu ⟨hr_pos, hr_lt⟩).le
    have hw_lt := derivWithin_lt_criticalSlope_of_isRadialODESolOn hu hdu0 hr_Ico
    exact strictMonoOn_slopeFlux ⟨by linarith [criticalSlope_pos, hw_nonneg], hw_lt.le⟩
      ⟨by linarith [criticalSlope_pos], le_rfl⟩ hw_lt
  have hflux_eq := flux_integral_eq_of_isRadialODESolOn hu hr_Ico
  have hquad : r ^ 2 / 4 < r * criticalFlux := by linarith
  have hlt_4 : r < 4 * criticalFlux := by nlinarith
  linarith

/-! ### Global Uniqueness and Subcritical Continuation -/

private lemma eqOn_derivWithin_Icc_of_isRadialODESolOn {b₁ b₂ R : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hR0 : 0 < R) (hR1 : R < b₁) (hR2 : R < b₂)
    (hu₁ : IsRadialODESolOn (Ico 0 b₁) u₁) (hdu₁ : derivWithin u₁ (Ico 0 b₁) 0 = 0)
    (hu₂ : IsRadialODESolOn (Ico 0 b₂) u₂) (hdu₂ : derivWithin u₂ (Ico 0 b₂) 0 = 0) :
    EqOn (derivWithin u₁ (Ico 0 b₁)) (derivWithin u₂ (Ico 0 b₂)) (Icc 0 R) := by
  set w₁ := derivWithin u₁ (Ico 0 b₁)
  set w₂ := derivWithin u₂ (Ico 0 b₂)
  have hw₁_cont : ContinuousOn w₁ (Icc 0 R) :=
    (contDiffOn_one_derivWithin_Ico hu₁.1).continuousOn.mono
      (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hR1⟩)
  have hw₂_cont : ContinuousOn w₂ (Icc 0 R) :=
    (contDiffOn_one_derivWithin_Ico hu₂.1).continuousOn.mono
      (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hR2⟩)
  set M := max (w₁ R) (w₂ R)
  have hM_nonneg : 0 ≤ M := le_max_of_le_left
    (derivWithin_pos_of_isRadialODESolOn hu₁ ⟨hR0, hR1⟩).le
  have hM_lt : M < criticalSlope := max_lt
    (derivWithin_lt_criticalSlope_of_isRadialODESolOn hu₁ hdu₁ ⟨hR0.le, hR1⟩)
    (derivWithin_lt_criticalSlope_of_isRadialODESolOn hu₂ hdu₂ ⟨hR0.le, hR2⟩)
  set m := slopeFlux M
  have hm_nonneg : 0 ≤ m := by
    have hle0 := strictMonoOn_slopeFlux.monotoneOn
      ⟨by linarith [criticalSlope_pos], criticalSlope_pos.le⟩
      ⟨by linarith [criticalSlope_pos], hM_lt.le⟩ hM_nonneg
    rwa [slopeFlux_zero] at hle0
  have hm_lt : m < criticalFlux := by
    rw [← slopeFlux_criticalSlope]
    exact strictMonoOn_slopeFlux ⟨by linarith [criticalSlope_pos], hM_lt.le⟩
      ⟨by linarith [criticalSlope_pos], le_rfl⟩ hM_lt
  obtain ⟨L_inv, hLip_inv⟩ := exists_lipschitzOnWith_slopeFluxInv ⟨hm_nonneg, hm_lt⟩
  obtain ⟨L_g, hLip_g⟩ := exists_lipschitzWith_densitySource
  have hmono₁ := strictMonoOn_derivWithin_of_isRadialODESolOn (hR0.trans hR1) hu₁ hdu₁
  have hmono₂ := strictMonoOn_derivWithin_of_isRadialODESolOn (hR0.trans hR2) hu₂ hdu₂
  have hw₁_bound : ∀ t ∈ Icc 0 R, w₁ t ∈ Icc 0 M := fun t ht ↦
    ⟨hdu₁ ▸ hmono₁.monotoneOn ⟨le_rfl, hR0.trans hR1⟩ ⟨ht.1, ht.2.trans_lt hR1⟩ ht.1,
      (hmono₁.monotoneOn ⟨ht.1, ht.2.trans_lt hR1⟩ ⟨hR0.le, hR1⟩ ht.2).trans (le_max_left _ _)⟩
  have hw₂_bound : ∀ t ∈ Icc 0 R, w₂ t ∈ Icc 0 M := fun t ht ↦
    ⟨hdu₂ ▸ hmono₂.monotoneOn ⟨le_rfl, hR0.trans hR2⟩ ⟨ht.1, ht.2.trans_lt hR2⟩ ht.1,
      (hmono₂.monotoneOn ⟨ht.1, ht.2.trans_lt hR2⟩ ⟨hR0.le, hR2⟩ ht.2).trans (le_max_right _ _)⟩
  have havg_mem : ∀ {b' : ℝ} {u' : ℝ → ℝ}, R < b' → IsRadialODESolOn (Ico 0 b') u' →
      derivWithin u' (Ico 0 b') 0 = 0 →
      (∀ t ∈ Icc 0 R, derivWithin u' (Ico 0 b') t ∈ Icc 0 M) →
      ∀ r ∈ Icc 0 R, radialAvgSource (derivWithin u' (Ico 0 b')) r ∈ Icc (-m) m := by
    intro b' u' hR' hu' _ hbnd r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [radialAvgSource_zero]; exact ⟨by linarith, hm_nonneg⟩
    · have hflux := flux_integral_eq_of_isRadialODESolOn hu' ⟨hr.1, hr.2.trans_lt hR'⟩
      change r * slopeFlux (derivWithin u' (Ico 0 b') r) =
        ∫ t in (0 : ℝ)..r, t * densitySource (derivWithin u' (Ico 0 b') t) at hflux
      rw [radialAvgSource_def, ite_eq_right hr_pos.ne', ← hflux, show (1 / r) * (r *
        slopeFlux (derivWithin u' (Ico 0 b') r)) = slopeFlux (derivWithin u' (Ico 0 b') r) by
          field_simp [hr_pos.ne']]
      have h1 := hbnd r hr
      have hle0 := strictMonoOn_slopeFlux.monotoneOn ⟨by linarith [criticalSlope_pos],
        criticalSlope_pos.le⟩ ⟨by linarith [criticalSlope_pos, h1.1],
          (h1.2.trans_lt hM_lt).le⟩ h1.1
      rw [slopeFlux_zero] at hle0
      exact ⟨by linarith, strictMonoOn_slopeFlux.monotoneOn ⟨by linarith [criticalSlope_pos, h1.1],
        (h1.2.trans_lt hM_lt).le⟩ ⟨by linarith [criticalSlope_pos], hM_lt.le⟩ h1.2⟩
  have havg_mem₁ := havg_mem hR1 hu₁ hdu₁ hw₁_bound
  have havg_mem₂ := havg_mem hR2 hu₂ hdu₂ hw₂_bound
  have hfix₁ := derivWithin_eq_slopeFluxInv_radialAvgSource_of_isRadialODESolOn hu₁ hdu₁ hR1
    (fun _ _ ↦ rfl)
  have hfix₂ := derivWithin_eq_slopeFluxInv_radialAvgSource_of_isRadialODESolOn hu₂ hdu₂ hR2
    (fun _ _ ↦ rfl)
  set K : ℝ := (L_inv : ℝ) * L_g
  obtain ⟨N, hN⟩ := exists_nat_gt (R * (K + 1))
  have hN_pos : 0 < N := by
    by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero] at hN
    linarith [mul_pos hR0 (by positivity : 0 < K + 1)]
  set δ : ℝ := R / N
  have hδ_pos : 0 < δ := div_pos hR0 (Nat.cast_pos.2 hN_pos)
  have hKδ : K * δ < 1 := by
    have hδ_lt : δ < 1 / (K + 1) := by
      rw [show δ = R / N from rfl, div_lt_div_iff₀ (Nat.cast_pos.2 hN_pos) (by positivity)]
      nlinarith
    calc K * δ ≤ K * (1 / (K + 1)) := by nlinarith [show 0 ≤ K by positivity]
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hmul_le : ∀ j : ℕ, j ≤ N → (j : ℝ) * δ ≤ R := fun j hj ↦
    calc (j : ℝ) * δ = (j : ℝ) / N * R := by rw [show δ = R / N from rfl]; ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right
          ((div_le_one (Nat.cast_pos.2 hN_pos)).2 (Nat.cast_le.2 hj)) hR0.le
      _ = R := one_mul R
  have hstep : ∀ k : ℕ, k ≤ N → ∀ r ∈ Icc 0 (k * δ), w₁ r = w₂ r := by
    intro k
    induction k with
    | zero =>
      intro _ r hr; simp only [Nat.cast_zero, zero_mul] at hr
      rw [le_antisymm hr.2 hr.1, hdu₁, hdu₂]
    | succ k ih =>
      intro hk r hr
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have ih_k := ih hk_le
      have ha_k_le : k * δ ≤ R := hmul_le k hk_le
      have hsucc_eq : ((k + 1 : ℕ) : ℝ) * δ ≤ R := by simpa using hmul_le (k + 1) hk
      have hD_cont : ContinuousOn (fun t ↦ |w₁ t - w₂ t|)
          (Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) :=
        (hw₁_cont.sub hw₂_cont).abs.mono
          (fun _ ht ↦ ⟨(by positivity : 0 ≤ (k : ℝ) * δ).trans ht.1, ht.2.trans hsucc_eq⟩)
      obtain ⟨r_max, hr_max_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨k * δ, le_rfl, by push_cast; linarith [hδ_pos]⟩ hD_cont
      set S : ℝ := |w₁ r_max - w₂ r_max|
      have hS_bound : ∀ t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * δ), |w₁ t - w₂ t| ≤ S := fun t ht ↦ by
        rcases le_or_gt t ((k : ℝ) * δ) with hle_k | hgt_k
        · rw [ih_k t ⟨ht.1, hle_k⟩, sub_self, abs_zero]; exact abs_nonneg _
        · exact hr_max ⟨hgt_k.le, ht.2⟩
      have hpoint_est : ∀ s ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * δ), |w₁ s - w₂ s| ≤ K * δ * S :=
          fun s hs ↦ by
        rcases le_or_gt s (k * δ) with hsk | hks
        · rw [ih_k s ⟨hs.1, hsk⟩, sub_self, abs_zero]; positivity [abs_nonneg (w₁ r_max - w₂ r_max)]
        · have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hks
          have hs_R : s ∈ Icc 0 R := ⟨hs.1, hs.2.trans hsucc_eq⟩
          have hlip1 := hLip_inv.dist_le_mul (radialAvgSource w₁ s) (havg_mem₁ s hs_R)
            (radialAvgSource w₂ s) (havg_mem₂ s hs_R)
          rw [← hfix₁ s hs_R, ← hfix₂ s hs_R, Real.dist_eq, Real.dist_eq] at hlip1
          have hcont_sub : ContinuousOn
              (fun t ↦ t * (densitySource (w₁ t) - densitySource (w₂ t))) (Icc 0 R) :=
            continuousOn_id.mul ((contDiff_densitySource.continuous.comp_continuousOn hw₁_cont).sub
              (contDiff_densitySource.continuous.comp_continuousOn hw₂_cont))
          have hI1 : IntervalIntegrable (fun t ↦ t * densitySource (w₁ t)) volume 0 s :=
            (continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
              (hw₁_cont.mono (Icc_subset_Icc_right hs_R.2)))).intervalIntegrable_of_Icc hs.1
          have hI2 : IntervalIntegrable (fun t ↦ t * densitySource (w₂ t)) volume 0 s :=
            (continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
              (hw₂_cont.mono (Icc_subset_Icc_right hs_R.2)))).intervalIntegrable_of_Icc hs.1
          have hIa := (hcont_sub.mono (Icc_subset_Icc_right ha_k_le)).intervalIntegrable_of_Icc
            (μ := volume) (by positivity)
          have hIb :=
            (hcont_sub.mono (Icc_subset_Icc (by positivity) hs_R.2)).intervalIntegrable_of_Icc
              (μ := volume) hks.le
          have hzero_a : ∫ t in (0 : ℝ)..(k * δ),
              t * (densitySource (w₁ t) - densitySource (w₂ t)) = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
              rw [uIcc_of_le (by positivity : 0 ≤ (k : ℝ) * δ)] at ht
              rw [ih_k t ht, sub_self, mul_zero], intervalIntegral.integral_zero]
          have hsub_int : radialAvgSource w₁ s - radialAvgSource w₂ s =
              (1 / s) * ∫ t in (k * δ)..s, t * (densitySource (w₁ t) - densitySource (w₂ t)) := by
            rw [radialAvgSource_def, radialAvgSource_def, ite_eq_right hs_pos.ne',
              ite_eq_right hs_pos.ne', ← mul_sub, ← intervalIntegral.integral_sub hI1 hI2,
              intervalIntegral.integral_congr (g := fun t ↦
                t * (densitySource (w₁ t) - densitySource (w₂ t))) (fun t _ ↦ by ring),
              ← intervalIntegral.integral_add_adjacent_intervals hIa hIb, hzero_a, zero_add]
          have hint_abs : |∫ t in (k * δ)..s,
              t * (densitySource (w₁ t) - densitySource (w₂ t))| ≤ s * (L_g : ℝ) * S * δ :=
            (intervalIntegral.abs_integral_le_integral_abs hks.le).trans <|
              (intervalIntegral.integral_mono_on (g := fun _ ↦ s * (L_g : ℝ) * S) hks.le hIb.norm
                (continuous_const.intervalIntegrable _ _) fun t ht ↦ by
                have ht_nonneg : 0 ≤ t := (by positivity : 0 ≤ (k : ℝ) * δ).trans ht.1
                have hg := hLip_g.dist_le_mul (w₁ t) (w₂ t)
                rw [Real.dist_eq, Real.dist_eq] at hg
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nonneg]
                have h1 := hg.trans (mul_le_mul_of_nonneg_left
                  (hS_bound t ⟨ht_nonneg, ht.2.trans hs.2⟩) L_g.2)
                exact (mul_le_mul ht.2 h1 (abs_nonneg _) hs.1).trans_eq (by ring)).trans
              (by rw [intervalIntegral.integral_const, smul_eq_mul]
                  have : 0 ≤ S := abs_nonneg _
                  have : s - k * δ ≤ δ := by push_cast at hs; linarith [hs.2]
                  nlinarith [show 0 ≤ s * (L_g : ℝ) * S by positivity])
          have havg_est : |radialAvgSource w₁ s - radialAvgSource w₂ s| ≤ (L_g : ℝ) * δ * S := by
            rw [hsub_int, abs_mul, one_div, abs_inv, abs_of_pos hs_pos]
            calc s⁻¹ * |∫ t in (k * δ)..s, t * (densitySource (w₁ t) - densitySource (w₂ t))|
                ≤ s⁻¹ * (s * (L_g : ℝ) * S * δ) :=
                  mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.2 hs.1)
              _ = (L_g : ℝ) * δ * S := by field_simp [hs_pos.ne']
          calc |w₁ s - w₂ s|
              ≤ (L_inv : ℝ) * |radialAvgSource w₁ s - radialAvgSource w₂ s| := hlip1
            _ ≤ (L_inv : ℝ) * ((L_g : ℝ) * δ * S) := mul_le_mul_of_nonneg_left havg_est L_inv.2
            _ = K * δ * S := by ring
      have hS_le : S ≤ K * δ * S :=
        hpoint_est r_max ⟨(by positivity : 0 ≤ (k : ℝ) * δ).trans hr_max_mem.1, hr_max_mem.2⟩
      have hS_zero : S = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith : (1 - K * δ) * S ≤ 0)
          (by linarith : 0 < 1 - K * δ)) (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (hS_zero ▸ hS_bound r hr) (abs_nonneg _)))
  intro r hr
  have heq : (N : ℝ) * δ = R := by
    rw [show δ = R / N from rfl]; field_simp [(Nat.cast_pos.2 hN_pos).ne']
  exact hstep N le_rfl r (heq ▸ hr)

private lemma integral_derivWithin_Ico_eq_sub {b r : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ico 0 b)) (hr0 : 0 ≤ r) (hrb : r < b) :
    ∫ t in (0 : ℝ)..r, derivWithin u (Ico 0 b) t = u r - u 0 := by
  have hdiff : ∀ t ∈ Ioo 0 r, HasDerivAt u (derivWithin u (Ico 0 b) t) t := fun t ht ↦ by
    have ht_Ioo : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans hrb⟩
    have hsub : Ioo 0 b ⊆ Ico 0 b := Ioo_subset_Ico_self
    have hd_at : DifferentiableAt ℝ u t :=
      ((hu.mono hsub).differentiableOn (by norm_num) t ht_Ioo).differentiableAt
        (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2)
    rw [← derivWithin_subset hsub (uniqueDiffOn_Ioo 0 b t ht_Ioo)
      ((hu.differentiableOn (by norm_num)) t (hsub ht_Ioo)),
      derivWithin_of_isOpen isOpen_Ioo ht_Ioo]
    exact hd_at.hasDerivAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0
    (hu.continuousOn.mono (Icc_subset_Ico_right hrb)) hdiff
    (((contDiffOn_one_derivWithin_Ico hu).continuousOn.mono
      (Icc_subset_Ico_right hrb)).intervalIntegrable_of_Icc hr0)

/-- Global uniqueness on `[0, min b₁ b₂)` for solutions with identical initial values
`u₁ 0 = u₂ 0` and `u₁' 0 = u₂' 0 = 0`. -/
theorem eqOn_of_isRadialODESolOn {b₁ b₂ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsRadialODESolOn (Ico 0 b₁) u₁) (hu₀₁ : u₁ 0 = u₂ 0)
    (hdu₁ : derivWithin u₁ (Ico 0 b₁) 0 = 0)
    (hu₂ : IsRadialODESolOn (Ico 0 b₂) u₂) (hdu₂ : derivWithin u₂ (Ico 0 b₂) 0 = 0) :
    EqOn u₁ u₂ (Ico 0 (min b₁ b₂)) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · exact hu₀₁
  · have hlt1 : r < b₁ := hr.2.trans_le (min_le_left _ _)
    have hlt2 : r < b₂ := hr.2.trans_le (min_le_right _ _)
    have hdw := eqOn_derivWithin_Icc_of_isRadialODESolOn hr_pos hlt1 hlt2 hu₁ hdu₁ hu₂ hdu₂
    have hftc1 := integral_derivWithin_Ico_eq_sub hu₁.1 hr_pos.le hlt1
    have hftc2 := integral_derivWithin_Ico_eq_sub hu₂.1 hr_pos.le hlt2
    have hint_eq : ∫ t in (0 : ℝ)..r, derivWithin u₁ (Ico 0 b₁) t =
        ∫ t in (0 : ℝ)..r, derivWithin u₂ (Ico 0 b₂) t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hr_pos.le] at ht; exact hdw ht
    linarith

private lemma continuousOn_deriv_slopeFluxInv' :
    ContinuousOn (deriv slopeFluxInv) (Ioo (-criticalFlux) criticalFlux) := by
  refine ContinuousOn.congr ?_ (fun _ hy ↦ deriv_slopeFluxInv hy)
  refine ContinuousOn.div
    ((continuousOn_const.add (continuous_slopeFluxInv.continuousOn.pow 2)).pow 3)
    (continuousOn_const.sub (continuousOn_const.mul (continuous_slopeFluxInv.continuousOn.pow 2)))
    fun y hy ↦ ?_
  have hlt : slopeFluxInv y ^ 2 < 1 / 3 := by
    rw [← criticalSlope_sq, sq_lt_sq, abs_of_pos criticalSlope_pos]
    exact abs_lt.2 (slopeFluxInv_mem_Ioo hy)
  change 1 - 3 * slopeFluxInv y ^ 2 ≠ 0; linarith

private lemma abs_integral_mul_le_half_sq' {h : ℝ → ℝ} {C s : ℝ}
    (hcont : Continuous h) (hs : 0 ≤ s) (hbound : ∀ t ∈ Icc 0 s, |h t| ≤ C) :
    |∫ t in (0 : ℝ)..s, t * h t| ≤ C * s ^ 2 / 2 := by
  calc |∫ t in (0 : ℝ)..s, t * h t|
      ≤ ∫ t in (0 : ℝ)..s, |t * h t| := intervalIntegral.abs_integral_le_integral_abs hs
    _ ≤ ∫ t in (0 : ℝ)..s, C * t := intervalIntegral.integral_mono_on hs
        ((continuous_id.mul hcont).intervalIntegrable 0 s).norm
        ((continuous_const.mul continuous_id).intervalIntegrable 0 s) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg ht.1, mul_comm]
          exact mul_le_mul_of_nonneg_right (hbound t ht) ht.1
    _ = C * s ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma tendsto_div_radialAvgSource_zero' {w : ℝ → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) :
    Tendsto (fun s ↦ radialAvgSource w s / s) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_close⟩ := Metric.continuousAt_iff.1
    (contDiff_densitySource.continuous.comp hw).continuousAt ε hε
  refine ⟨δ, hδ, fun s hs_gt hs_lt ↦ ?_⟩
  have hs_pos : 0 < s := mem_Ioi.1 hs_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_lt
  rw [Real.dist_eq, radialAvgSource_def, ite_eq_right hs_pos.ne']
  have h14 : (1 / 4 : ℝ) = (1 / s) * (∫ t in (0 : ℝ)..s, t * (1 / 2)) / s := by
    rw [show (∫ t in (0 : ℝ)..s, t * (1 / 2 : ℝ)) = (1 / 2) * ∫ t in (0 : ℝ)..s, t from by
      simp_rw [mul_comm _ (1 / 2 : ℝ)]; exact intervalIntegral.integral_const_mul _ _, integral_id]
    field_simp [hs_pos.ne']; ring
  have hsub_int : (∫ t in (0 : ℝ)..s, t * densitySource (w t)) - ∫ t in (0 : ℝ)..s, t * (1 / 2) =
      ∫ t in (0 : ℝ)..s, t * (densitySource (w t) - 1 / 2) := by
    have hint1 : IntervalIntegrable (fun t ↦ t * densitySource (w t)) volume 0 s :=
      (continuous_id.mul (contDiff_densitySource.continuous.comp hw)).intervalIntegrable 0 s
    have hint2 : IntervalIntegrable (fun t ↦ t * (1 / 2 : ℝ)) volume 0 s :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 s
    rw [← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h14, ← sub_div, ← mul_sub, hsub_int, abs_div, abs_mul, one_div, abs_inv, abs_of_pos hs_pos]
  have hint_bound := abs_integral_mul_le_half_sq' (h := fun t ↦ densitySource (w t) - 1 / 2)
    ((contDiff_densitySource.continuous.comp hw).sub continuous_const) hs_pos.le fun t ht ↦ by
      have hg_lt := hδ_close (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hs_lt)
      change |densitySource (w t) - densitySource (w 0)| < ε at hg_lt
      rw [hw0, densitySource_zero] at hg_lt; exact hg_lt.le
  have hle : s⁻¹ * |∫ t in (0 : ℝ)..s, t * (densitySource (w t) - 1 / 2)| / s ≤ ε / 2 :=
    (by gcongr : s⁻¹ * |∫ t in (0 : ℝ)..s, t * (densitySource (w t) - 1 / 2)| / s ≤
      s⁻¹ * (ε * s ^ 2 / 2) / s).trans_eq (by field_simp [hs_pos.ne'])
  linarith

private lemma isRadialODESolOn_Icc_of_slopeFluxInv_fixedPoint {R : ℝ} (hR0 : 0 < R)
    {W : ℝ → ℝ} (hW_cont : Continuous W)
    (havg_Ioo : ∀ s ∈ Icc 0 R, radialAvgSource W s ∈ Ioo (-criticalFlux) criticalFlux)
    (hW_eq : ∀ s ∈ Icc 0 R, W s = slopeFluxInv (radialAvgSource W s)) :
    let u : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, W s
    IsRadialODESolOn (Icc 0 R) u ∧ u 0 = 0 ∧ derivWithin u (Icc 0 R) 0 = 0 := by
  intro u
  have hu0 : u 0 = 0 := by simp [u]
  have hw0 : W 0 = 0 := by rw [hW_eq 0 ⟨le_rfl, hR0.le⟩, radialAvgSource_zero, slopeFluxInv_zero]
  have hu_hasDeriv : ∀ r : ℝ, HasDerivAt u (W r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hW_cont.intervalIntegrable 0 r)
      hW_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hW_cont.continuousAt
  have hdu_eq : EqOn (derivWithin u (Icc 0 R)) W (Icc 0 R) := fun s hs ↦
    ((hu_hasDeriv s).hasDerivWithinAt (s := Icc 0 R)).derivWithin (uniqueDiffOn_Icc hR0 s hs)
  have hdu0 : derivWithin u (Icc 0 R) 0 = 0 := by rw [hdu_eq ⟨le_rfl, hR0.le⟩, hw0]
  have hu_c1 : ContDiffOn ℝ 1 u (Icc 0 R) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR0)).2
      ⟨fun r _ ↦ (hu_hasDeriv r).differentiableAt.differentiableWithinAt,
        hW_cont.continuousOn.congr hdu_eq⟩
  have hhasDeriv_avg : ∀ s ∈ Ioc 0 R,
      HasDerivWithinAt (radialAvgSource W)
        (densitySource (W s) - radialAvgSource W s / s) (Icc 0 R) s := fun s hs ↦ by
    have hs_pos : 0 < s := hs.1
    have hcont_int : Continuous fun t ↦ t * densitySource (W t) :=
      continuous_id.mul (contDiff_densitySource.continuous.comp hW_cont)
    have hd_int := intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable 0 s)
      hcont_int.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_int.continuousAt
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / s ^ 2) s := by
      simpa [one_div, neg_div] using hasDerivAt_inv hs_pos.ne'
    have hval_eq : (-1 / s ^ 2) * (∫ t in (0 : ℝ)..s, t * densitySource (W t)) +
          (1 / s) * (s * densitySource (W s)) = densitySource (W s) - radialAvgSource W s / s := by
      rw [radialAvgSource_def, ite_eq_right hs_pos.ne']; field_simp [hs_pos.ne']; ring
    rw [← hval_eq]
    refine ((hd_inv.fun_mul hd_int).hasDerivWithinAt (s := Icc 0 R)).congr_of_eventuallyEq ?_
      (by rw [radialAvgSource_def, ite_eq_right hs_pos.ne'])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_pos)] with x hx
    rw [radialAvgSource_def, ite_eq_right (mem_Ioi.1 hx).ne']
  let qFun : ℝ → ℝ := fun s ↦
    if s = 0 then 1 / 4
    else deriv slopeFluxInv (radialAvgSource W s) * (densitySource (W s) - radialAvgSource W s / s)
  have hhasDeriv_W : ∀ s ∈ Icc 0 R, HasDerivWithinAt W (qFun s) (Icc 0 R) s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hhasDeriv_avg_zero : HasDerivWithinAt (radialAvgSource W) (1 / 4) (Icc 0 R) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        have hset : Icc 0 R \ {0} = Ioc 0 R := by
          ext x; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
          exact ⟨fun h ↦ ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩,
            fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
        rw [hset, nhdsWithin_Ioc_eq_nhdsGT hR0]
        refine (tendsto_div_radialAvgSource_zero' hW_cont hw0).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
        simp [slope, radialAvgSource_zero, div_eq_inv_mul]
      have h0_Ioo : radialAvgSource W 0 ∈ Ioo (-criticalFlux) criticalFlux := by
        rw [radialAvgSource_zero]; exact ⟨by linarith [criticalFlux_pos], criticalFlux_pos⟩
      have hd_inv0 : HasDerivAt slopeFluxInv 1 (radialAvgSource W 0) := by
        simpa [radialAvgSource_zero] using hasDerivAt_slopeFluxInv h0_Ioo
      rw [show qFun 0 = 1 * (1 / 4) by simp [qFun]]
      exact (hd_inv0.comp_hasDerivWithinAt 0 hhasDeriv_avg_zero).congr
        (fun x hx ↦ hW_eq x hx) (hW_eq 0 ⟨le_rfl, hR0.le⟩)
    · have hd_inv := hasDerivAt_slopeFluxInv (havg_Ioo s hs)
      rw [← deriv_slopeFluxInv (havg_Ioo s hs)] at hd_inv
      rw [show qFun s = deriv slopeFluxInv (radialAvgSource W s) *
        (densitySource (W s) - radialAvgSource W s / s) from ite_eq_right hs_pos.ne']
      exact (hd_inv.comp_hasDerivWithinAt s (hhasDeriv_avg s ⟨hs_pos, hs.2⟩)).congr
        (fun x hx ↦ hW_eq x hx) (hW_eq s hs)
  have hcont_q : ContinuousOn qFun (Icc 0 R) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have h0_Ioo : (0 : ℝ) ∈ Ioo (-criticalFlux) criticalFlux :=
        ⟨by linarith [criticalFlux_pos], criticalFlux_pos⟩
      have hlim_deriv : Tendsto (fun x ↦ deriv slopeFluxInv (radialAvgSource W x))
          (𝓝[>] 0) (𝓝 1) := by
        have hd0 : deriv slopeFluxInv 0 = 1 := by rw [deriv_slopeFluxInv h0_Ioo]; simp
        rw [← hd0]
        refine ((continuousOn_deriv_slopeFluxInv' 0 h0_Ioo).continuousAt
          (Ioo_mem_nhds h0_Ioo.1 h0_Ioo.2)).tendsto.comp ?_
        simpa [radialAvgSource_zero] using
          ((continuousOn_radialAvgSource hW_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
      have hlim_g : Tendsto (fun x ↦ densitySource (W x)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
        have ht : Tendsto (fun x ↦ densitySource (W x)) (𝓝[>] 0) (𝓝 (densitySource (W 0))) :=
          ((contDiff_densitySource.continuous.comp hW_cont).continuousAt
            (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [hw0, densitySource_zero] at ht
      have hlim_prod : Tendsto
          (fun x ↦ deriv slopeFluxInv (radialAvgSource W x) *
            (densitySource (W x) - radialAvgSource W x / x)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
        convert hlim_deriv.mul (hlim_g.sub (tendsto_div_radialAvgSource_zero' hW_cont hw0)) using 2
        norm_num
      have hcw_Ioc : ContinuousWithinAt qFun (Ioc 0 R) 0 := by
        have hcw_Ioi : ContinuousWithinAt qFun (Ioi 0) 0 := by
          change Tendsto qFun (𝓝[>] 0) (𝓝 (qFun 0))
          rw [show qFun 0 = 1 / 4 by simp [qFun]]
          refine hlim_prod.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); simp [qFun, hx.ne']
        exact hcw_Ioi.mono Ioc_subset_Ioi_self
      have hins : insert (0 : ℝ) (Ioc 0 R) = Icc 0 R := by
        ext x; simp only [mem_insert_iff, mem_Ioc, mem_Icc]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨hx.ge, hx ▸ hR0.le⟩) (fun hx ↦ ⟨hx.1.le, hx.2⟩),
          fun hx ↦ (eq_or_lt_of_le hx.1).imp Eq.symm (fun hpos ↦ ⟨hpos, hx.2⟩)⟩
      rwa [← continuousWithinAt_insert_self, hins] at hcw_Ioc
    · have hcont_avg : ContinuousWithinAt (radialAvgSource W) (Icc 0 R) s :=
        (continuousOn_radialAvgSource hW_cont s hs.1).mono (fun _ hx ↦ hx.1)
      have hcont_dinv := ((continuousOn_deriv_slopeFluxInv' _ (havg_Ioo s hs)).continuousAt
        (Ioo_mem_nhds (havg_Ioo s hs).1 (havg_Ioo s hs).2)).comp_continuousWithinAt hcont_avg
      have hcont_factor :=
        (contDiff_densitySource.continuous.comp hW_cont).continuousAt.continuousWithinAt.sub
          (hcont_avg.div continuousWithinAt_id hs_pos.ne')
      refine (hcont_dinv.mul hcont_factor).congr_of_eventuallyEq ?_ (ite_eq_right hs_pos.ne')
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs_pos)] with x hx
      simp [qFun, (mem_Ioi.1 hx).ne']
  have hW_deriv_eq : ∀ s ∈ Icc 0 R, derivWithin W (Icc 0 R) s = qFun s :=
    fun s hs ↦ (hhasDeriv_W s hs).derivWithin (uniqueDiffOn_Icc hR0 s hs)
  have hW_c1 : ContDiffOn ℝ 1 W (Icc 0 R) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR0)).2
      ⟨fun s hs ↦ (hhasDeriv_W s hs).differentiableWithinAt, hcont_q.congr hW_deriv_eq⟩
  have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 R) := by
    change ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) u (Icc 0 R)
    rw [contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hR0)]
    exact ⟨hu_c1, by rw [iteratedDerivWithin_one]; exact hW_c1.congr hdu_eq⟩
  refine ⟨⟨hu_c2, fun r hr ↦ ?_⟩, hu0, hdu0⟩
  have hq_eq : iteratedDerivWithin 2 u (Icc 0 R) r = qFun r := by
    rw [show iteratedDerivWithin 2 u (Icc 0 R) r =
        derivWithin (derivWithin u (Icc 0 R)) (Icc 0 R) r from by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one],
      derivWithin_congr hdu_eq (hdu_eq hr), hW_deriv_eq r hr]
  rw [hdu_eq hr, hq_eq]
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp [radialODEResidual_def, hw0]
  · rw [radialODEResidual_eq_flux_source]
    have hflux_W : slopeFlux (W r) = radialAvgSource W r :=
      hW_eq r hr ▸ slopeFlux_slopeFluxInv ⟨(havg_Ioo r hr).1.le, (havg_Ioo r hr).2.le⟩
    have hqr : qFun r = ((1 + W r ^ 2) ^ 3 / (1 - 3 * W r ^ 2)) *
        (densitySource (W r) - radialAvgSource W r / r) := by
      have hd_inv := deriv_slopeFluxInv (havg_Ioo r hr)
      rw [← hW_eq r hr] at hd_inv; simp only [qFun, ite_eq_right hr_pos.ne', hd_inv]
    have hcrit_ne : 1 - 3 * W r ^ 2 ≠ 0 := by
      have hlt : W r ^ 2 < 1 / 3 := by
        rw [← criticalSlope_sq, sq_lt_sq, abs_of_pos criticalSlope_pos]
        exact abs_lt.2 (hW_eq r hr ▸ slopeFluxInv_mem_Ioo (havg_Ioo r hr))
      linarith
    have hp2_ne : (1 + W r ^ 2) ^ 3 ≠ 0 := by positivity
    rw [hflux_W, hqr]
    have hcancel : ((1 - 3 * W r ^ 2) / (1 + W r ^ 2) ^ 3) *
        (((1 + W r ^ 2) ^ 3 / (1 - 3 * W r ^ 2)) *
          (densitySource (W r) - radialAvgSource W r / r)) =
        densitySource (W r) - radialAvgSource W r / r := by field_simp [hcrit_ne, hp2_ne]
    have hinner : r * densitySource (W r) - radialAvgSource W r -
        r * ((1 - 3 * W r ^ 2) / (1 + W r ^ 2) ^ 3) *
          (((1 + W r ^ 2) ^ 3 / (1 - 3 * W r ^ 2)) *
            (densitySource (W r) - radialAvgSource W r / r)) = 0 := by
      rw [mul_assoc, hcancel]; field_simp [hr_pos.ne']; ring
    rw [hinner, mul_zero]

private lemma isRadialODESolOn_Ico_of_Icc {R : ℝ} {u : ℝ → ℝ}
    (hR0 : 0 < R) (hu : IsRadialODESolOn (Icc 0 R) u) :
    IsRadialODESolOn (Ico 0 R) u ∧ derivWithin u (Ico 0 R) 0 = derivWithin u (Icc 0 R) 0 := by
  have hnhds : ∀ r ∈ Ico 0 R, Ico 0 R =ᶠ[𝓝 r] Icc 0 R := fun r hr ↦ by
    filter_upwards [Iio_mem_nhds hr.2] with t (ht : t < R)
    exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, ht⟩⟩
  have hderiv : ∀ r ∈ Ico 0 R, derivWithin u (Ico 0 R) r = derivWithin u (Icc 0 R) r :=
    fun r hr ↦ derivWithin_congr_set (hnhds r hr)
  refine ⟨⟨fun r hr ↦ (hu.1 r ⟨hr.1, hr.2.le⟩).congr_set (hnhds r hr).symm, fun r hr ↦ ?_⟩,
    hderiv 0 ⟨le_rfl, hR0⟩⟩
  have heq_deriv : derivWithin u (Ico 0 R) =ᶠ[𝓝 r] derivWithin u (Icc 0 R) := by
    filter_upwards [Iio_mem_nhds hr.2] with t (ht : t < R)
    exact derivWithin_congr_set (by
      filter_upwards [Iio_mem_nhds ht] with s (hs : s < R)
      exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, hs⟩⟩)
  have hd2 : iteratedDerivWithin 2 u (Ico 0 R) r = iteratedDerivWithin 2 u (Icc 0 R) r := by
    rw [show iteratedDerivWithin 2 u (Ico 0 R) r =
        derivWithin (derivWithin u (Ico 0 R)) (Ico 0 R) r from by simp [iteratedDerivWithin_succ],
      show iteratedDerivWithin 2 u (Icc 0 R) r =
        derivWithin (derivWithin u (Icc 0 R)) (Icc 0 R) r from by simp [iteratedDerivWithin_succ],
      derivWithin_congr_set (hnhds r hr)]
    exact (heq_deriv.filter_mono (nhdsWithin_le_nhds (s := Icc 0 R))).derivWithin_eq
      heq_deriv.eq_of_nhds
  rw [hderiv r hr, hd2]; exact hu.2 r ⟨hr.1, hr.2.le⟩

private lemma continuous_clampLeftRight {b L : ℝ} {w : ℝ → ℝ}
    (hb : 0 < b) (hw_cont : ContinuousOn w (Ico 0 b)) (hw0 : w 0 = 0)
    (hL : Tendsto w (𝓝[<] b) (𝓝 L)) :
    Continuous (fun s ↦ if s ≤ 0 then 0 else if s < b then w s else L) := by
  let f : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else if s < b then w s else L
  change Continuous f
  rw [continuous_iff_continuousAt]; intro s
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hs0] with t (ht : t < 0); simp only [f]; split_ifs <;> linarith
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨(continuousWithinAt_const (x := (0 : ℝ)) (s := Iic 0) (b := (0 : ℝ))).congr
      (fun t ht ↦ by simp only [f]; split_ifs <;> linarith [mem_Iic.1 ht])
      (by simp only [f]; split_ifs <;> linarith), ?_⟩
    have hleft : Tendsto w (𝓝[≥] (0 : ℝ)) (𝓝 (w 0)) :=
      (hw_cont 0 ⟨le_rfl, hb⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (Ico_mem_nhdsGE hb))
    have hev : f =ᶠ[𝓝[≥] (0 : ℝ)] w := by
      filter_upwards [self_mem_nhdsWithin, Ico_mem_nhdsGE hb] with t ht1 ht2
      rcases eq_or_lt_of_le (mem_Ici.1 ht1) with rfl | ht_pos
      · simp only [f]; split_ifs with h1
        · exact hw0.symm
        · linarith
      · simp only [f]; split_ifs with h1 h2
        · linarith
        · rfl
        · linarith [ht2.2]
    exact (hleft.congr' hev.symm).trans
      (by rw [show f 0 = w 0 by simp only [f, le_rfl, ↓reduceIte, hw0]])
  · rcases lt_trichotomy s b with hsb | hs_eq | hsb
    · refine ((hw_cont s ⟨hs0.le, hsb⟩).continuousAt
        (mem_nhds_iff.2 ⟨Ioo 0 b, Ioo_subset_Ico_self, isOpen_Ioo, hs0, hsb⟩)).congr ?_
      filter_upwards [Ioo_mem_nhds hs0 hsb] with t ht
      simp only [f]; split_ifs <;> linarith [ht.1, ht.2]
    · rw [hs_eq, continuousAt_iff_continuous_left_right]
      have hf_b : f b = L := by simp only [f]; split_ifs <;> linarith
      refine ⟨?_, (continuousWithinAt_const (x := b) (s := Ici b) (b := L)).congr
        (fun t ht ↦ by simp only [f]; split_ifs <;> linarith [mem_Ici.1 ht])
        (by simp only [f]; split_ifs <;> linarith)⟩
      rw [ContinuousWithinAt, hf_b, show (Iic b : Set ℝ) = Iio b ∪ {b} by
        ext x; simp [le_iff_lt_or_eq], nhdsWithin_union, tendsto_sup]
      exact ⟨hL.congr' (by
        filter_upwards [Ioo_mem_nhdsLT hb] with t ht
        simp only [f]; split_ifs <;> linarith [ht.1, ht.2]),
        by simpa [hf_b] using tendsto_pure_nhds f b⟩
    · refine (continuousAt_const (y := L)).congr ?_
      filter_upwards [Ioi_mem_nhds hsb] with t (ht : b < t); simp only [f]; split_ifs <;> linarith

/-- Subcritical continuation lemma: if a classical `C²` radial solution `u` on `[0, b)` with
`u(0) = u'(0) = 0` has left slope limit `L < m₀ = 1 / √3` as `r → b⁻`, then `u` extends to a
classical `C²` solution on `[0, b + δ)` for some `δ > 0`. -/
theorem exists_extension_of_tendsto_derivWithin_lt {b L : ℝ} {u : ℝ → ℝ}
    (hb : 0 < b) (hu : IsRadialODESolOn (Ico 0 b) u) (hu0 : u 0 = 0)
    (hdu0 : derivWithin u (Ico 0 b) 0 = 0)
    (hL_lim : Tendsto (derivWithin u (Ico 0 b)) (𝓝[<] b) (𝓝 L))
    (hL_lt : L < criticalSlope) :
    ∃ δ > 0, ∃ u_ext : ℝ → ℝ,
      IsRadialODESolOn (Ico 0 (b + δ)) u_ext ∧ u_ext 0 = 0 ∧
        derivWithin u_ext (Ico 0 (b + δ)) 0 = 0 ∧ EqOn u_ext u (Ico 0 b) := by
  set w := derivWithin u (Ico 0 b)
  have hL_nonneg : 0 ≤ L := ge_of_tendsto hL_lim (by
    filter_upwards [Ioo_mem_nhdsLT hb] with r hr
    exact (derivWithin_pos_of_isRadialODESolOn hu hr).le)
  have hL_mem : L ∈ Icc (-criticalSlope) criticalSlope :=
    ⟨by linarith [criticalSlope_pos], hL_lt.le⟩
  let w_bar : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else if s < b then w s else L
  have hw_bar_cont : Continuous w_bar :=
    continuous_clampLeftRight hb (contDiffOn_one_derivWithin_Ico hu.1).continuousOn hdu0 hL_lim
  set I_b : ℝ := ∫ t in (0 : ℝ)..b, t * densitySource (w_bar t)
  have hIb_eq : radialAvgSource w_bar b = slopeFlux L := by
    have hlim_left : Tendsto (radialAvgSource w_bar) (𝓝[<] b) (𝓝 (radialAvgSource w_bar b)) :=
      ((continuousOn_radialAvgSource hw_bar_cont) b hb.le).tendsto.mono_left
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hb) |>.trans (nhdsWithin_mono b fun _ h ↦ h.1.le))
    have hlim_right : Tendsto (fun s ↦ slopeFlux (w s)) (𝓝[<] b) (𝓝 (slopeFlux L)) :=
      contDiff_slopeFlux.continuous.continuousAt.tendsto.comp hL_lim
    refine tendsto_nhds_unique hlim_left (hlim_right.congr' (EventuallyEq.symm ?_))
    filter_upwards [Ioo_mem_nhdsLT hb] with s hs
    have hflux := flux_integral_eq_of_isRadialODESolOn hu (Ioo_subset_Ico_self hs)
    change s * slopeFlux (w s) = ∫ t in (0 : ℝ)..s, t * densitySource (w t) at hflux
    have hint_eq : ∫ t in (0 : ℝ)..s, t * densitySource (w_bar t) =
        ∫ t in (0 : ℝ)..s, t * densitySource (w t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hs.1.le] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp only [w_bar, le_rfl, ↓reduceIte, hdu0]
        · simp only [w_bar]; split_ifs <;> linarith [ht.2.trans_lt hs.2]
    rw [radialAvgSource_def, ite_eq_right hs.1.ne', hint_eq, ← hflux]; field_simp [hs.1.ne']
  have hIb_mul : I_b = b * slopeFlux L := by
    have h1 := hIb_eq; rw [radialAvgSource_def, ite_eq_right hb.ne'] at h1
    change (1 / b) * I_b = slopeFlux L at h1; field_simp [hb.ne'] at h1 ⊢; linarith
  have hfluxL_nonneg : 0 ≤ slopeFlux L := by
    have hle0 := strictMonoOn_slopeFlux.monotoneOn
      ⟨by linarith [criticalSlope_pos], criticalSlope_pos.le⟩ hL_mem hL_nonneg
    rwa [slopeFlux_zero] at hle0
  have hfluxL_lt : slopeFlux L < criticalFlux := by
    rw [← slopeFlux_criticalSlope]
    exact strictMonoOn_slopeFlux hL_mem ⟨by linarith [criticalSlope_pos], le_rfl⟩ hL_lt
  set m_star : ℝ := (slopeFlux L + criticalFlux) / 2
  have hm_nonneg : 0 ≤ m_star := by dsimp only [m_star]; linarith [criticalFlux_pos]
  have hm_lt : m_star < criticalFlux := by dsimp only [m_star]; linarith
  obtain ⟨L_inv, hLip_inv⟩ := exists_lipschitzOnWith_slopeFluxInv ⟨hm_nonneg, hm_lt⟩
  obtain ⟨L_g, hLip_g⟩ := exists_lipschitzWith_densitySource
  set C_b : ℝ := criticalFlux / b + 1
  have hCb_pos : 0 < C_b := by positivity [criticalFlux_pos]
  set δ : ℝ := min ((criticalFlux - slopeFlux L) / (2 * C_b)) (1 / (2 * ((L_inv : ℝ) * L_g + 1)))
  have hδ_pos : 0 < δ := lt_min (div_pos (by linarith) (by positivity)) (by positivity)
  have hb_le : b ≤ b + δ := by linarith
  let extV (v : C(Icc b (b + δ), ℝ)) (t : ℝ) : ℝ := v (projIcc b (b + δ) hb_le t)
  have hcont_extV : ∀ v : C(Icc b (b + δ), ℝ), Continuous (extV v) := fun v ↦
    v.continuous.comp continuous_projIcc
  let arg (v : C(Icc b (b + δ), ℝ)) (s : ℝ) : ℝ :=
    (I_b + ∫ t in b..s, t * densitySource (extV v t)) / s
  have harg_mem : ∀ (v : C(Icc b (b + δ), ℝ)) (s : ℝ), s ∈ Icc b (b + δ) →
      arg v s ∈ Icc (-m_star) m_star := fun v s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hb hs.1
    have hdiff : arg v s - slopeFlux L =
        ((b - s) * slopeFlux L + ∫ t in b..s, t * densitySource (extV v t)) / s := by
      rw [show arg v s = (I_b + ∫ t in b..s, t * densitySource (extV v t)) / s from rfl, hIb_mul]
      field_simp [hs_pos.ne']; ring
    have hint_bound : |∫ t in b..s, t * densitySource (extV v t)| ≤ (s - b) * s :=
      (intervalIntegral.abs_integral_le_integral_abs hs.1).trans <|
        (intervalIntegral.integral_mono_on hs.1
          (((continuous_id.mul (contDiff_densitySource.continuous.comp
            (hcont_extV v))).abs).intervalIntegrable b s)
          (continuous_const.intervalIntegrable b s) fun t ht ↦ by
            change |t * densitySource (extV v t)| ≤ s
            rw [abs_mul, abs_of_nonneg (hb.le.trans ht.1)]
            exact (mul_le_mul ht.2 (abs_densitySource_lt_one _).le
              (abs_nonneg _) hs_pos.le).trans_eq (mul_one s)).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have hdiff_abs : |arg v s - slopeFlux L| ≤ C_b * δ := by
      rw [hdiff, abs_div, abs_of_pos hs_pos]
      have htri : |(b - s) * slopeFlux L + ∫ t in b..s, t * densitySource (extV v t)| ≤
          (s - b) * criticalFlux + (s - b) * s := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hint_bound)
        rw [abs_mul, abs_of_nonpos (by linarith [hs.1]), neg_sub]
        exact mul_le_mul_of_nonneg_left (abs_slopeFlux_le L) (by linarith [hs.1])
      have h1 : (s - b) * criticalFlux + (s - b) * s ≤ δ * criticalFlux + δ * s :=
        by nlinarith [criticalFlux_pos, hs_pos, show s - b ≤ δ by linarith [hs.2]]
      have hdiv_le : (δ * criticalFlux + δ * s) / s ≤ C_b * δ :=
        calc (δ * criticalFlux + δ * s) / s = δ * (criticalFlux / s + 1) := by
              field_simp [hs_pos.ne']
          _ ≤ δ * C_b := mul_le_mul_of_nonneg_left
              (by linarith [div_le_div_of_nonneg_left criticalFlux_pos.le hb hs.1]) hδ_pos.le
          _ = C_b * δ := mul_comm _ _
      exact (div_le_div_of_nonneg_right (htri.trans h1) hs_pos.le).trans hdiv_le
    have hCb_bound : C_b * δ ≤ (criticalFlux - slopeFlux L) / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hCb_pos.le).trans_eq (by
        field_simp [hCb_pos.ne'])
    have htri : |arg v s| ≤ |slopeFlux L| + |arg v s - slopeFlux L| := by
      simpa [add_sub_cancel] using abs_add_le (slopeFlux L) (arg v s - slopeFlux L)
    rw [abs_of_nonneg hfluxL_nonneg] at htri
    exact abs_le.1 (by dsimp only [m_star]; linarith)
  let S (v : C(Icc b (b + δ), ℝ)) : C(Icc b (b + δ), ℝ) :=
    { toFun := fun s ↦ slopeFluxInv (arg v s.1)
      continuous_toFun := by
        refine continuous_slopeFluxInv.comp (Continuous.div ?_ continuous_subtype_val
          fun s ↦ (lt_of_lt_of_le hb s.2.1).ne')
        exact (continuous_const.add (intervalIntegral.differentiable_integral_of_continuous
          (continuous_id.mul (contDiff_densitySource.continuous.comp
            (hcont_extV v)))).continuous).comp continuous_subtype_val }
  have hS_contr : ContractingWith (1 / 2) S := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun v₁ v₂ ↦
      (ContinuousMap.dist_le (by positivity)).2 fun s ↦ ?_⟩
    have hs_pos : 0 < (s : ℝ) := lt_of_lt_of_le hb s.2.1
    have hlip1 := hLip_inv.dist_le_mul (arg v₁ s) (harg_mem v₁ s s.2)
      (arg v₂ s) (harg_mem v₂ s s.2)
    have harg_dist : dist (arg v₁ s) (arg v₂ s) ≤ (L_g : ℝ) * δ * dist v₁ v₂ := by
      rw [Real.dist_eq]
      have hsub : arg v₁ s - arg v₂ s = (1 / (s : ℝ)) *
          ∫ t in b..s, t * (densitySource (extV v₁ t) - densitySource (extV v₂ t)) := by
        have hI1 : IntervalIntegrable (fun t ↦ t * densitySource (extV v₁ t)) volume b s :=
          (continuous_id.mul (contDiff_densitySource.continuous.comp
            (hcont_extV v₁))).intervalIntegrable b s
        have hI2 : IntervalIntegrable (fun t ↦ t * densitySource (extV v₂ t)) volume b s :=
          (continuous_id.mul (contDiff_densitySource.continuous.comp
            (hcont_extV v₂))).intervalIntegrable b s
        simp only [arg]
        rw [← sub_div, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hI1 hI2,
          div_eq_inv_mul, one_div]
        congr 1; refine intervalIntegral.integral_congr fun t _ ↦ by ring
      have hint_abs : |∫ t in b..s, t * (densitySource (extV v₁ t) - densitySource (extV v₂ t))| ≤
          ((s : ℝ) - b) * ((s : ℝ) * (L_g : ℝ) * dist v₁ v₂) := by
        calc |∫ t in b..s, t * (densitySource (extV v₁ t) - densitySource (extV v₂ t))|
            ≤ ∫ t in b..s, |t * (densitySource (extV v₁ t) - densitySource (extV v₂ t))| :=
              intervalIntegral.abs_integral_le_integral_abs s.2.1
          _ ≤ ∫ _ in b..s, (s : ℝ) * (L_g : ℝ) * dist v₁ v₂ :=
              intervalIntegral.integral_mono_on s.2.1
                (((continuous_id.mul ((contDiff_densitySource.continuous.comp
                  (hcont_extV v₁)).sub (contDiff_densitySource.continuous.comp
                  (hcont_extV v₂)))).abs).intervalIntegrable b s)
                (continuous_const.intervalIntegrable b s) fun t ht ↦ by
                  have hg := hLip_g.dist_le_mul (extV v₁ t) (extV v₂ t)
                  rw [Real.dist_eq, Real.dist_eq] at hg
                  have hsup : |extV v₁ t - extV v₂ t| ≤ dist v₁ v₂ := by
                    simpa [extV, Real.dist_eq] using ContinuousMap.dist_apply_le_dist
                      (projIcc b (b + δ) hb_le t) (f := v₁) (g := v₂)
                  have h1 := hg.trans (mul_le_mul_of_nonneg_left hsup L_g.2)
                  rw [abs_mul, abs_of_nonneg (hb.le.trans ht.1)]
                  exact (mul_le_mul ht.2 h1 (abs_nonneg _) hs_pos.le).trans_eq (by ring)
          _ = ((s : ℝ) - b) * ((s : ℝ) * (L_g : ℝ) * dist v₁ v₂) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hsub, abs_mul, one_div, abs_inv, abs_of_pos hs_pos]
      have hprod_le : ((s : ℝ) - b) * ((s : ℝ) * (L_g : ℝ) * dist v₁ v₂) ≤
          δ * ((s : ℝ) * (L_g : ℝ) * dist v₁ v₂) :=
        mul_le_mul_of_nonneg_right (by linarith [s.2.2]) (by positivity)
      calc (s : ℝ)⁻¹ * |∫ t in b..s, t * (densitySource (extV v₁ t) - densitySource (extV v₂ t))|
          ≤ (s : ℝ)⁻¹ * (δ * ((s : ℝ) * (L_g : ℝ) * dist v₁ v₂)) :=
            mul_le_mul_of_nonneg_left (hint_abs.trans hprod_le) (inv_nonneg.2 hs_pos.le)
        _ = (L_g : ℝ) * δ * dist v₁ v₂ := by field_simp [hs_pos.ne']
    have hKδ : (L_inv : ℝ) * L_g * δ ≤ 1 / 2 := by
      have hpos_m : 0 < (L_inv : ℝ) * L_g + 1 := by positivity
      have hmul : ((L_inv : ℝ) * L_g + 1) * δ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos_m.le).trans_eq (by
          field_simp [hpos_m.ne'])
      nlinarith [hδ_pos]
    calc dist (S v₁ s) (S v₂ s) ≤ (L_inv : ℝ) * dist (arg v₁ s) (arg v₂ s) := hlip1
      _ ≤ (L_inv : ℝ) * ((L_g : ℝ) * δ * dist v₁ v₂) := mul_le_mul_of_nonneg_left harg_dist L_inv.2
      _ = ((L_inv : ℝ) * L_g * δ) * dist v₁ v₂ := by ring
      _ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := mul_le_mul_of_nonneg_right hKδ dist_nonneg
  obtain ⟨v, hv_fix, _⟩ := hS_contr.exists_fixedPoint (0 : C(Icc b (b + δ), ℝ)) (edist_ne_top _ _)
  have hv_b : v ⟨b, le_rfl, hb_le⟩ = L := by
    have hfix_b := ContinuousMap.congr_fun hv_fix ⟨b, le_rfl, hb_le⟩
    rw [← hfix_b]; change slopeFluxInv (arg v b) = L
    rw [show arg v b = slopeFlux L by
      simp only [arg, intervalIntegral.integral_same, add_zero, hIb_mul]; field_simp [hb.ne'],
      slopeFluxInv_slopeFlux hL_mem]
  let W : ℝ → ℝ := fun s ↦ if s ≤ b then w_bar s else extV v s
  have hW_cont : Continuous W := by
    rw [continuous_iff_continuousAt]; intro s
    rcases lt_trichotomy s b with hsb | hs_eq | hsb
    · refine hw_bar_cont.continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds hsb] with t (ht : t < b); simp only [W]; split_ifs <;> linarith
    · rw [hs_eq, continuousAt_iff_continuous_left_right]
      have hwbar_b : w_bar b = L := by simp only [w_bar]; split_ifs <;> linarith
      refine ⟨hw_bar_cont.continuousWithinAt.congr (fun t ht ↦ by
        simp only [W]; split_ifs <;> linarith [mem_Iic.1 ht])
        (by simp only [W, le_rfl, ↓reduceIte]), ?_⟩
      have hev : W =ᶠ[𝓝[≥] b] extV v := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : b ≤ t)
        rcases eq_or_lt_of_le ht with htb | ht_gt
        · rw [← htb]; simp only [W, le_rfl, ↓reduceIte, extV, projIcc_left, hv_b, hwbar_b]
        · simp only [W]; split_ifs <;> linarith
      exact (hcont_extV v).continuousWithinAt.congr_of_eventuallyEq hev
        (by simp only [W, le_rfl, ↓reduceIte, extV, projIcc_left, hv_b, hwbar_b])
    · refine (hcont_extV v).continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hsb] with t (ht : b < t); simp only [W]; split_ifs <;> linarith
  have hW_split : ∀ s ∈ Icc 0 (b + δ),
      radialAvgSource W s ∈ Ioo (-criticalFlux) criticalFlux ∧
        W s = slopeFluxInv (radialAvgSource W s) := fun s hs ↦ by
    rcases le_or_gt s b with hsb | hsb
    · have hint_W : radialAvgSource W s = radialAvgSource w_bar s := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp
        · rw [radialAvgSource_def, radialAvgSource_def, ite_eq_right hs_pos.ne',
            ite_eq_right hs_pos.ne']
          congr 1; exact intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hs.1] at ht; simp only [W]; split_ifs <;> linarith [ht.2.trans hsb]
      rw [hint_W, show W s = w_bar s by simp only [W]; split_ifs <;> linarith]
      rcases eq_or_lt_of_le hsb with hs_eq | hs_lt
      · rw [hs_eq, hIb_eq]
        refine ⟨⟨by linarith [criticalFlux_pos], hfluxL_lt⟩, ?_⟩
        simp only [w_bar]; split_ifs <;> try linarith
        exact (slopeFluxInv_slopeFlux hL_mem).symm
      · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · rw [radialAvgSource_zero]; refine ⟨⟨by linarith [criticalFlux_pos], criticalFlux_pos⟩, ?_⟩
          simp only [w_bar, le_rfl, ↓reduceIte, slopeFluxInv_zero]
        · have hs_Ico : s ∈ Ico 0 b := ⟨hs.1, hs_lt⟩
          have havg_s : radialAvgSource w_bar s = slopeFlux (w s) := by
            have hflux := flux_integral_eq_of_isRadialODESolOn hu hs_Ico
            change s * slopeFlux (w s) = ∫ t in (0 : ℝ)..s, t * densitySource (w t) at hflux
            have hint_eq : ∫ t in (0 : ℝ)..s, t * densitySource (w_bar t) =
                ∫ t in (0 : ℝ)..s, t * densitySource (w t) :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [uIcc_of_le hs.1] at ht
                rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
                · simp only [w_bar, le_rfl, ↓reduceIte, hdu0]
                · simp only [w_bar]; split_ifs <;> linarith [ht.2.trans_lt hs_lt]
            rw [radialAvgSource_def, ite_eq_right hs_pos.ne', hint_eq, ← hflux]
            field_simp [hs_pos.ne']
          have hw_mem : w s ∈ Ioo (-criticalSlope) criticalSlope :=
            ⟨by linarith [criticalSlope_pos,
                derivWithin_pos_of_isRadialODESolOn hu ⟨hs_pos, hs_lt⟩],
              derivWithin_lt_criticalSlope_of_isRadialODESolOn hu hdu0 hs_Ico⟩
          rw [show w_bar s = w s by simp only [w_bar]; split_ifs <;> linarith, havg_s]
          exact ⟨bijOn_slopeFlux_Ioo.mapsTo hw_mem,
            (slopeFluxInv_slopeFlux ⟨hw_mem.1.le, hw_mem.2.le⟩).symm⟩
    · have hs_pos : 0 < s := lt_trans hb hsb
      have hs_Icc : s ∈ Icc b (b + δ) := ⟨hsb.le, hs.2⟩
      have hI0b : IntervalIntegrable (fun t ↦ t * densitySource (W t)) volume 0 b :=
        (continuous_id.mul (contDiff_densitySource.continuous.comp hW_cont)).intervalIntegrable 0 b
      have hIbs : IntervalIntegrable (fun t ↦ t * densitySource (W t)) volume b s :=
        (continuous_id.mul (contDiff_densitySource.continuous.comp hW_cont)).intervalIntegrable b s
      have h1 : ∫ t in (0 : ℝ)..b, t * densitySource (W t) = I_b :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hb.le] at ht; simp only [W]; split_ifs <;> linarith [ht.2]
      have h2 : ∫ t in b..s, t * densitySource (W t) =
          ∫ t in b..s, t * densitySource (extV v t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hsb.le] at ht
          rcases eq_or_lt_of_le ht.1 with htb | ht_gt
          · rw [← htb]
            have hwbar_b : w_bar b = L := by simp only [w_bar]; split_ifs <;> linarith
            simp only [W, le_rfl, ↓reduceIte, extV, projIcc_left, hv_b, hwbar_b]
          · simp only [W]; split_ifs <;> linarith
      rw [show radialAvgSource W s = arg v s by
        rw [radialAvgSource_def, ite_eq_right hs_pos.ne',
          ← intervalIntegral.integral_add_adjacent_intervals hI0b hIbs, h1, h2]
        simp only [arg, div_eq_inv_mul, mul_one]]
      have hmem := harg_mem v s hs_Icc
      refine ⟨⟨by linarith [hmem.1, hm_lt], by linarith [hmem.2, hm_lt]⟩, ?_⟩
      rw [show W s = v ⟨s, hs_Icc⟩ by
        simp only [W, show ¬ s ≤ b from not_le.2 hsb, ↓reduceIte, extV,
          projIcc_of_mem hb_le hs_Icc], ← ContinuousMap.congr_fun hv_fix ⟨s, hs_Icc⟩]; rfl
  obtain ⟨hsol_icc, hu_ext0, hdu_ext0⟩ :=
    isRadialODESolOn_Icc_of_slopeFluxInv_fixedPoint (by linarith) hW_cont
      (fun s hs ↦ (hW_split s hs).1) (fun s hs ↦ (hW_split s hs).2)
  obtain ⟨hsol_ico, hdu_eq⟩ := isRadialODESolOn_Ico_of_Icc (by linarith) hsol_icc
  have hdu_ext0' := hdu_eq.trans hdu_ext0
  have heq_u : EqOn (fun r ↦ ∫ s in (0 : ℝ)..r, W s) u (Ico 0 b) := by
    simpa [min_eq_right (by linarith : b ≤ b + δ)] using
      eqOn_of_isRadialODESolOn hsol_ico (hu_ext0.trans hu0.symm) hdu_ext0' hu hdu0
  exact ⟨δ, hδ_pos, fun r ↦ ∫ s in (0 : ℝ)..r, W s, hsol_ico, hu_ext0, hdu_ext0', heq_u⟩

/-! ### Canonical Maximal Domain `[0, maximalRadius)` and Maximal Solution -/

/-- Set of positive radii `b` on which the radial initial value problem with `u(0) = u'(0) = 0`
admits a classical `C²` solution on `[0, b)`. -/
def radialSolRadii : Set ℝ :=
  {b : ℝ | 0 < b ∧ ∃ u : ℝ → ℝ,
    IsRadialODESolOn (Ico 0 b) u ∧ u 0 = 0 ∧ derivWithin u (Ico 0 b) 0 = 0}

theorem radialSolRadii_def : radialSolRadii = {b : ℝ | 0 < b ∧ ∃ u : ℝ → ℝ,
    IsRadialODESolOn (Ico 0 b) u ∧ u 0 = 0 ∧ derivWithin u (Ico 0 b) 0 = 0} := rfl

private lemma nonempty_radialSolRadii : radialSolRadii.Nonempty := by
  obtain ⟨R, hR0, u, hsol, hu0, hdu0⟩ := exists_radialODESolOn_Icc
  obtain ⟨hsol_ico, hdu_eq⟩ := isRadialODESolOn_Ico_of_Icc hR0 hsol
  exact ⟨R, hR0, u, hsol_ico, hu0, hdu_eq.trans hdu0⟩

private lemma bddAbove_radialSolRadii : BddAbove radialSolRadii :=
  ⟨4 * criticalFlux, fun _ ⟨_, _, hsol, _, hdu0⟩ ↦
    radius_le_four_mul_criticalFlux_of_isRadialODESolOn hsol hdu0⟩

/-- The canonical maximal radius of existence `r_M` for the radial initial value problem with
`u(0) = 0` and `u'(0) = 0`. -/
def maximalRadius : ℝ := sSup radialSolRadii

theorem maximalRadius_def : maximalRadius = sSup radialSolRadii := rfl

/-- Positivity `0 < r_M` of the maximal existence radius. -/
theorem maximalRadius_pos : 0 < maximalRadius := by
  obtain ⟨R, hR⟩ := nonempty_radialSolRadii
  exact lt_of_lt_of_le hR.1 (le_csSup bddAbove_radialSolRadii hR)

/-- Universal upper bound `r_M ≤ 4 m₁ = 3√3 / 4` on the maximal existence radius. -/
theorem maximalRadius_le : maximalRadius ≤ 4 * criticalFlux :=
  csSup_le nonempty_radialSolRadii fun _ ⟨_, _, hsol, _, hdu0⟩ ↦
    radius_le_four_mul_criticalFlux_of_isRadialODESolOn hsol hdu0

/-- Every radius `b > 0` admitting a radial solution on `[0, b)` with `u'(0) = 0` satisfies
`b ≤ maximalRadius`. -/
theorem le_maximalRadius_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hb : 0 < b) (hu : IsRadialODESolOn (Ico 0 b) u) (hdu0 : derivWithin u (Ico 0 b) 0 = 0) :
    b ≤ maximalRadius := by
  have hu' : IsRadialODESolOn (Ico 0 b) (fun r ↦ u r - u 0) := by
    simpa [sub_eq_add_neg] using hu.add_const (uniqueDiffOn_Ico 0 b) (-u 0)
  have hdu0' : derivWithin (fun r ↦ u r - u 0) (Ico 0 b) 0 = 0 := by
    rw [derivWithin_sub_const (u 0), hdu0]
  exact le_csSup bddAbove_radialSolRadii ⟨hb, fun r ↦ u r - u 0, hu', sub_self (u 0), hdu0'⟩

/-- The canonical maximal classical `C²` radial solution `u` on `[0, maximalRadius)` with
`u(0) = 0` and `u'(0) = 0`. -/
def maximalRadialSol (r : ℝ) : ℝ := by
  classical exact if h : 0 ≤ r ∧ ∃ b : ℝ, r < b ∧ ∃ u : ℝ → ℝ,
      IsRadialODESolOn (Ico 0 b) u ∧ u 0 = 0 ∧ derivWithin u (Ico 0 b) 0 = 0 then
    (Classical.choose (Classical.choose_spec h.2).2) r else 0

theorem maximalRadialSol_def (r : ℝ) : maximalRadialSol r = by
    classical exact if h : 0 ≤ r ∧ ∃ b : ℝ, r < b ∧ ∃ u : ℝ → ℝ,
        IsRadialODESolOn (Ico 0 b) u ∧ u 0 = 0 ∧ derivWithin u (Ico 0 b) 0 = 0 then
      (Classical.choose (Classical.choose_spec h.2).2) r else 0 := rfl

/-- Uniqueness / gluing: every radial solution `u` on `[0, b)` with `u(0) = 0` and
`u'(0) = 0` agrees with `maximalRadialSol` on `[0, b)`. -/
theorem eqOn_maximalRadialSol_of_isRadialODESolOn {b : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ico 0 b) u) (hu0 : u 0 = 0)
    (hdu0 : derivWithin u (Ico 0 b) 0 = 0) :
    EqOn maximalRadialSol u (Ico 0 b) := by
  intro r hr; classical
  have hcond : 0 ≤ r ∧ ∃ b' : ℝ, r < b' ∧ ∃ u' : ℝ → ℝ,
      IsRadialODESolOn (Ico 0 b') u' ∧ u' 0 = 0 ∧ derivWithin u' (Ico 0 b') 0 = 0 :=
    ⟨hr.1, b, hr.2, u, hu, hu0, hdu0⟩
  rw [maximalRadialSol_def, dite_eq_left hcond]
  have hb' : r < Classical.choose hcond.2 := (Classical.choose_spec hcond.2).1
  obtain ⟨hu', hu'0, hdu'0⟩ := Classical.choose_spec (Classical.choose_spec hcond.2).2
  exact eqOn_of_isRadialODESolOn hu' (hu'0.trans hu0.symm) hdu'0 hu hdu0 ⟨hr.1, lt_min hb' hr.2⟩

/-- Initial height `maximalRadialSol 0 = 0`. -/
theorem maximalRadialSol_zero : maximalRadialSol 0 = 0 := by
  obtain ⟨R, hR0, u, hsol, hu0, hdu0⟩ := nonempty_radialSolRadii
  rw [eqOn_maximalRadialSol_of_isRadialODESolOn hsol hu0 hdu0 ⟨le_rfl, hR0⟩, hu0]

/-- `maximalRadialSol` is a classical `C²` radial Euler–Lagrange solution on `[0, maximalRadius)`.
-/
theorem isRadialODESolOn_maximalRadialSol :
    IsRadialODESolOn (Ico 0 maximalRadius) maximalRadialSol := by
  have hcover : ∀ r ∈ Ico 0 maximalRadius, ∃ b > r, ∃ u : ℝ → ℝ,
      IsRadialODESolOn (Ico 0 b) u ∧ u 0 = 0 ∧ derivWithin u (Ico 0 b) 0 = 0 := fun r hr ↦ by
    obtain ⟨b, ⟨_, u, hu, hu0, hdu0⟩, hrb⟩ :=
      (lt_csSup_iff bddAbove_radialSolRadii nonempty_radialSolRadii).1 hr.2
    exact ⟨b, hrb, u, hu, hu0, hdu0⟩
  have hnhds_of : ∀ {b x : ℝ} {u : ℝ → ℝ}, 0 < b → IsRadialODESolOn (Ico 0 b) u →
      derivWithin u (Ico 0 b) 0 = 0 → x < b → Ico 0 b =ᶠ[𝓝 x] Ico 0 maximalRadius := by
    intro b x u hb hu hdu0 hxb
    have hb_le := le_maximalRadius_of_isRadialODESolOn hb hu hdu0
    filter_upwards [Iio_mem_nhds hxb] with t (ht : t < b)
    exact ⟨fun h ↦ ⟨h.1, h.2.trans_le hb_le⟩, fun h ↦ ⟨h.1, ht⟩⟩
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨b, hrb, u, hu, hu0, hdu0⟩ := hcover r hr
    have hb_pos : 0 < b := lt_of_le_of_lt hr.1 hrb
    have heq := eqOn_maximalRadialSol_of_isRadialODESolOn hu hu0 hdu0
    exact ((hu.1 r ⟨hr.1, hrb⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ ht ↦ heq ht) (heq ⟨hr.1, hrb⟩)).congr_set
      (hnhds_of hb_pos hu hdu0 hrb)
  · obtain ⟨b, hrb, u, hu, hu0, hdu0⟩ := hcover r hr
    have hb_pos : 0 < b := lt_of_le_of_lt hr.1 hrb
    have heq := eqOn_maximalRadialSol_of_isRadialODESolOn hu hu0 hdu0
    have hd1 : derivWithin maximalRadialSol (Ico 0 maximalRadius) r =
        derivWithin u (Ico 0 b) r := by
      rw [← derivWithin_congr_set (hnhds_of hb_pos hu hdu0 hrb)]
      exact derivWithin_congr heq (heq ⟨hr.1, hrb⟩)
    have hev_d1 : derivWithin maximalRadialSol (Ico 0 maximalRadius) =ᶠ[𝓝[Ico 0 b] r]
        derivWithin u (Ico 0 b) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrb)] with t ht1 ht2
      rw [← derivWithin_congr_set (hnhds_of hb_pos hu hdu0 ht2)]
      exact derivWithin_congr heq (heq ⟨ht1.1, ht2⟩)
    have hd2 : iteratedDerivWithin 2 maximalRadialSol (Ico 0 maximalRadius) r =
        iteratedDerivWithin 2 u (Ico 0 b) r := by
      rw [show iteratedDerivWithin 2 maximalRadialSol (Ico 0 maximalRadius) r =
          derivWithin (derivWithin maximalRadialSol (Ico 0 maximalRadius))
            (Ico 0 maximalRadius) r from by simp [iteratedDerivWithin_succ],
        show iteratedDerivWithin 2 u (Ico 0 b) r = derivWithin (derivWithin u (Ico 0 b)) (Ico 0 b) r
          from by simp [iteratedDerivWithin_succ],
        ← derivWithin_congr_set (hnhds_of hb_pos hu hdu0 hrb)]
      exact hev_d1.derivWithin_eq hd1
    rw [hd1, hd2]; exact hu.2 r ⟨hr.1, hrb⟩

/-- Initial slope `maximalRadialSol'(0) = 0`. -/
theorem derivWithin_maximalRadialSol_zero :
    derivWithin maximalRadialSol (Ico 0 maximalRadius) 0 = 0 := by
  obtain ⟨b, hb_pos, u, hu, hu0, hdu0⟩ := nonempty_radialSolRadii
  have hb_le := le_maximalRadius_of_isRadialODESolOn hb_pos hu hdu0
  have hnhds : Ico 0 b =ᶠ[𝓝 0] Ico 0 maximalRadius := by
    filter_upwards [Iio_mem_nhds hb_pos] with t (ht : t < b)
    exact ⟨fun h ↦ ⟨h.1, h.2.trans_le hb_le⟩, fun h ↦ ⟨h.1, ht⟩⟩
  have heq := eqOn_maximalRadialSol_of_isRadialODESolOn hu hu0 hdu0
  rw [← derivWithin_congr_set hnhds, derivWithin_congr heq (heq ⟨le_rfl, hb_pos⟩), hdu0]

/-- Strict monotonicity of the first derivative of `maximalRadialSol` on `[0, maximalRadius)`. -/
theorem strictMonoOn_derivWithin_maximalRadialSol :
    StrictMonoOn (derivWithin maximalRadialSol (Ico 0 maximalRadius)) (Ico 0 maximalRadius) :=
  strictMonoOn_derivWithin_of_isRadialODESolOn maximalRadius_pos
    isRadialODESolOn_maximalRadialSol derivWithin_maximalRadialSol_zero

/-- Strict monotonicity of `maximalRadialSol` on `[0, maximalRadius)`. -/
theorem strictMonoOn_maximalRadialSol :
    StrictMonoOn maximalRadialSol (Ico 0 maximalRadius) :=
  strictMonoOn_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol

/-- Strict convexity of `maximalRadialSol` on `[0, maximalRadius)`. -/
theorem strictConvexOn_maximalRadialSol :
    StrictConvexOn ℝ (Ico 0 maximalRadius) maximalRadialSol :=
  strictConvexOn_of_isRadialODESolOn maximalRadius_pos
    isRadialODESolOn_maximalRadialSol derivWithin_maximalRadialSol_zero

private lemma tendsto_nhdsLT_sSup_of_strictMonoOn {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Ico 0 maximalRadius))
    (hbdd : BddAbove (f '' Ico 0 maximalRadius)) :
    Tendsto f (𝓝[<] maximalRadius) (𝓝 (sSup (f '' Ico 0 maximalRadius))) := by
  have hne : (f '' Ico 0 maximalRadius).Nonempty := ⟨f 0, 0, ⟨le_rfl, maximalRadius_pos⟩, rfl⟩
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hy_gt⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup (f '' Ico 0 maximalRadius)) hε)
  refine ⟨maximalRadius - r₀, sub_pos.2 hr₀.2, fun r hr_lt hr_dist ↦ ?_⟩
  have hr_ge : r₀ < r := by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hr_lt)] at hr_dist; linarith
  have hr_Ico : r ∈ Ico 0 maximalRadius := ⟨hr₀.1.trans hr_ge.le, hr_lt⟩
  have hgt := hmono hr₀ hr_Ico hr_ge
  have hle : f r ≤ sSup (f '' Ico 0 maximalRadius) := le_csSup hbdd ⟨r, hr_Ico, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Critical terminal slope limit: `u'(r) → m₀ = 1 / √3` as `r → maximalRadius⁻`. -/
theorem tendsto_deriv_maximalRadialSol_maximalRadius :
    Tendsto (derivWithin maximalRadialSol (Ico 0 maximalRadius))
      (𝓝[<] maximalRadius) (𝓝 criticalSlope) := by
  set w := derivWithin maximalRadialSol (Ico 0 maximalRadius)
  have hne : (w '' Ico 0 maximalRadius).Nonempty := ⟨w 0, 0, ⟨le_rfl, maximalRadius_pos⟩, rfl⟩
  have hbdd : BddAbove (w '' Ico 0 maximalRadius) :=
    ⟨criticalSlope, fun _ ⟨r, hr, hrx⟩ ↦ hrx ▸ (derivWithin_lt_criticalSlope_of_isRadialODESolOn
      isRadialODESolOn_maximalRadialSol derivWithin_maximalRadialSol_zero hr).le⟩
  set L : ℝ := sSup (w '' Ico 0 maximalRadius)
  have hlim_L : Tendsto w (𝓝[<] maximalRadius) (𝓝 L) :=
    tendsto_nhdsLT_sSup_of_strictMonoOn strictMonoOn_derivWithin_maximalRadialSol hbdd
  have hL_eq : L = criticalSlope := by
    refine le_antisymm (csSup_le hne fun _ ⟨r, hr, hrx⟩ ↦ hrx ▸
      (derivWithin_lt_criticalSlope_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol
        derivWithin_maximalRadialSol_zero hr).le) ?_
    by_contra! hlt
    obtain ⟨δ, _, u_ext, hsol_ext, _, hdu_ext0, _⟩ :=
      exists_extension_of_tendsto_derivWithin_lt maximalRadius_pos
        isRadialODESolOn_maximalRadialSol maximalRadialSol_zero
        derivWithin_maximalRadialSol_zero hlim_L hlt
    linarith [le_maximalRadius_of_isRadialODESolOn (by linarith [maximalRadius_pos])
      hsol_ext hdu_ext0]
  rwa [hL_eq] at hlim_L

/-- Maximality: there is no classical `C²` solution on the closed interval `[0, maximalRadius]`
satisfying `u(0) = 0` and `u'(0) = 0`. -/
theorem not_exists_isRadialODESolOn_Icc_maximalRadius :
    ¬ ∃ u : ℝ → ℝ, IsRadialODESolOn (Icc 0 maximalRadius) u ∧
      u 0 = 0 ∧ derivWithin u (Icc 0 maximalRadius) 0 = 0 := by
  rintro ⟨u, hu_icc, hu0, hdu0⟩
  obtain ⟨hu_ico, hdu_eq⟩ := isRadialODESolOn_Ico_of_Icc maximalRadius_pos hu_icc
  have hdu0_ico : derivWithin u (Ico 0 maximalRadius) 0 = 0 := hdu_eq.trans hdu0
  have heq_u := eqOn_maximalRadialSol_of_isRadialODESolOn hu_ico hu0 hdu0_ico
  set w := derivWithin u (Icc 0 maximalRadius)
  have hw_c1 : ContDiffOn ℝ 1 w (Icc 0 maximalRadius) :=
    hu_icc.1.derivWithin (uniqueDiffOn_Icc maximalRadius_pos) (by norm_num)
  have hlim_u : Tendsto w (𝓝[<] maximalRadius) (𝓝 (w maximalRadius)) :=
    (hw_c1.continuousOn maximalRadius ⟨maximalRadius_pos.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT maximalRadius_pos) |>.trans
        (nhdsWithin_mono _ Ioo_subset_Icc_self))
  have hw_eq_ico : ∀ r ∈ Ioo 0 maximalRadius, w r = derivWithin u (Ico 0 maximalRadius) r :=
    fun r hr ↦ (derivWithin_congr_set (by
      filter_upwards [Iio_mem_nhds hr.2] with t (ht : t < maximalRadius)
      exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, ht⟩⟩)).symm
  have hev_w : w =ᶠ[𝓝[<] maximalRadius] derivWithin maximalRadialSol (Ico 0 maximalRadius) := by
    filter_upwards [Ioo_mem_nhdsLT maximalRadius_pos] with r hr
    have hnhds_sub : Ioo 0 maximalRadius =ᶠ[𝓝 r] Ico 0 maximalRadius := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using
        ⟨fun h ↦ Ioo_subset_Ico_self h, fun _ ↦ ht⟩
    have heq_oo := heq_u.mono Ioo_subset_Ico_self
    rw [hw_eq_ico r hr, ← derivWithin_congr_set hnhds_sub,
      derivWithin_congr heq_oo.symm (heq_oo hr).symm, derivWithin_congr_set hnhds_sub]
  have hw_crit : w maximalRadius = criticalSlope :=
    tendsto_nhds_unique hlim_u (tendsto_deriv_maximalRadialSol_maximalRadius.congr' hev_w.symm)
  have hres := hu_icc.2 maximalRadius ⟨maximalRadius_pos.le, le_rfl⟩
  rw [radialODEResidual_def] at hres
  change maximalRadius * (1 + 4 * w maximalRadius ^ 2 + 3 * w maximalRadius ^ 4) -
    2 * w maximalRadius * (1 + w maximalRadius ^ 2) +
    2 * maximalRadius * iteratedDerivWithin 2 u (Icc 0 maximalRadius) maximalRadius *
      (3 * w maximalRadius ^ 2 - 1) = 0 at hres
  rw [hw_crit] at hres
  have hpoly : maximalRadius * (1 + 4 * criticalSlope ^ 2 + 3 * criticalSlope ^ 4) -
      2 * criticalSlope * (1 + criticalSlope ^ 2) +
      2 * maximalRadius * iteratedDerivWithin 2 u (Icc 0 maximalRadius) maximalRadius *
        (3 * criticalSlope ^ 2 - 1) = maximalRadius * (8 / 3) - 2 * criticalSlope * (4 / 3) := by
    rw [show criticalSlope ^ 4 = (criticalSlope ^ 2) ^ 2 by ring, criticalSlope_sq]; ring
  have hrM_eq : maximalRadius = criticalSlope := by linarith
  have hlim_prod := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio maximalRadius))).mul
    (contDiff_slopeFlux.continuous.continuousAt.tendsto.comp hlim_u)
  have hprod_val : maximalRadius * slopeFlux (w maximalRadius) = 3 / 16 := by
    rw [hw_crit, hrM_eq, slopeFlux_criticalSlope, criticalSlope_def, criticalFlux_def]
    field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
  have hbound : ∀ᶠ r in 𝓝[<] maximalRadius, r * slopeFlux (w r) ≤ 3 / 32 := by
    filter_upwards [Ioo_mem_nhdsLT maximalRadius_pos] with r hr
    rw [hw_eq_ico r hr, flux_integral_eq_of_isRadialODESolOn hu_ico (Ioo_subset_Ico_self hr)]
    have hint_le := integral_mul_densitySource_le hr.1.le
      ((contDiffOn_one_derivWithin_Ico hu_ico.1).continuousOn.mono (Icc_subset_Ico_right hr.2))
    have hr_sq_le : r ^ 2 ≤ criticalSlope ^ 2 :=
      hrM_eq ▸ sq_le_sq' (by linarith [hr.1, maximalRadius_pos]) hr.2.le
    calc ∫ t in (0 : ℝ)..r, t * densitySource (derivWithin u (Ico 0 maximalRadius) t)
        ≤ (9 / 32 : ℝ) * r ^ 2 := hint_le
      _ ≤ (9 / 32 : ℝ) * criticalSlope ^ 2 := by nlinarith
      _ = 3 / 32 := by rw [criticalSlope_sq]; ring
  linarith [le_of_tendsto hlim_prod hbound]

/-- Finite terminal height `u(r_M) = sup_{0 ≤ r < r_M} u(r)` of the maximal radial solution. -/
def maximalTerminalHeight : ℝ :=
  sSup (maximalRadialSol '' Ico 0 maximalRadius)

theorem maximalTerminalHeight_def :
    maximalTerminalHeight = sSup (maximalRadialSol '' Ico 0 maximalRadius) := rfl

private lemma bddAbove_image_maximalRadialSol :
    BddAbove (maximalRadialSol '' Ico 0 maximalRadius) := by
  refine ⟨criticalSlope * maximalRadius, fun _ ⟨r, hr, hrx⟩ ↦ ?_⟩
  rw [← hrx]
  have hftc := integral_derivWithin_Ico_eq_sub isRadialODESolOn_maximalRadialSol.1 hr.1 hr.2
  rw [maximalRadialSol_zero, sub_zero] at hftc
  have hint_le : ∫ t in (0 : ℝ)..r, derivWithin maximalRadialSol (Ico 0 maximalRadius) t ≤
      criticalSlope * r :=
    (intervalIntegral.integral_mono_on hr.1
      (((contDiffOn_one_derivWithin_Ico isRadialODESolOn_maximalRadialSol.1).continuousOn.mono
        (Icc_subset_Ico_right hr.2)).intervalIntegrable_of_Icc hr.1)
      (continuous_const.intervalIntegrable 0 r) fun t ht ↦
      (derivWithin_lt_criticalSlope_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol
        derivWithin_maximalRadialSol_zero ⟨ht.1, ht.2.trans_lt hr.2⟩).le).trans_eq
      (by rw [intervalIntegral.integral_const]; ring)
  exact (hftc ▸ hint_le).trans (mul_le_mul_of_nonneg_left hr.2.le criticalSlope_pos.le)

/-- Terminal height limit: `maximalRadialSol r → maximalTerminalHeight` as `r → maximalRadius⁻`. -/
theorem tendsto_maximalRadialSol_maximalRadius :
    Tendsto maximalRadialSol (𝓝[<] maximalRadius) (𝓝 maximalTerminalHeight) :=
  tendsto_nhdsLT_sSup_of_strictMonoOn strictMonoOn_maximalRadialSol bddAbove_image_maximalRadialSol

/-- Continuous extension of `u'` to `ℝ` taking the value `0` for `r ≤ 0` and `1 / √3` for
`r ≥ maximalRadius`. -/
private def maximalSlopeExt (r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if r < maximalRadius then derivWithin maximalRadialSol (Ico 0 maximalRadius) r
  else criticalSlope

private lemma continuous_maximalSlopeExt : Continuous maximalSlopeExt :=
  continuous_clampLeftRight maximalRadius_pos
    (contDiffOn_one_derivWithin_Ico isRadialODESolOn_maximalRadialSol.1).continuousOn
    derivWithin_maximalRadialSol_zero tendsto_deriv_maximalRadialSol_maximalRadius

/-- Integral representation `maximalTerminalHeight = ∫₀^{r_M} u'(r) dr`. -/
theorem maximalTerminalHeight_eq_integral :
    maximalTerminalHeight =
      ∫ r in (0 : ℝ)..maximalRadius, derivWithin maximalRadialSol (Ico 0 maximalRadius) r := by
  have hlim1 : Tendsto (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, maximalSlopeExt t)
      (𝓝[<] maximalRadius) (𝓝 (∫ t in (0 : ℝ)..maximalRadius, maximalSlopeExt t)) :=
    (intervalIntegral.differentiable_integral_of_continuous
      continuous_maximalSlopeExt).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, maximalSlopeExt t) =ᶠ[𝓝[<] maximalRadius]
      maximalRadialSol := by
    filter_upwards [Ioo_mem_nhdsLT maximalRadius_pos] with r hr
    rw [intervalIntegral.integral_congr (g := derivWithin maximalRadialSol (Ico 0 maximalRadius))
      fun t ht ↦ by
        rw [uIcc_of_le hr.1.le] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [maximalSlopeExt, derivWithin_maximalRadialSol_zero]
        · simp [maximalSlopeExt, not_le.2 ht_pos, ht.2.trans_lt hr.2],
      integral_derivWithin_Ico_eq_sub isRadialODESolOn_maximalRadialSol.1 hr.1.le hr.2,
      maximalRadialSol_zero, sub_zero]
  refine (tendsto_nhds_unique (tendsto_maximalRadialSol_maximalRadius.congr' hev.symm) hlim1).trans
    (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [ae_iff.2 (by simp : volume {t : ℝ | ¬ t ≠ maximalRadius} = 0)]
    with t ht_ne ht_mem
  rw [uIoc_of_le maximalRadius_pos.le] at ht_mem
  simp [maximalSlopeExt, not_le.2 ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne]

end Papers.arxiv_2605_11641
