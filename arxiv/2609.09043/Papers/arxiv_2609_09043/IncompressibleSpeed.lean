module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Martina
   Conte, Tommaso Lorenzi, "Speed and stability of segregated waves in a pressure-based model of
   heterogeneous cell populations", arXiv:2609.09043 (v1), https://arxiv.org/abs/2609.09043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2609_09043.TravellingWaveShape

/-!
# Incompressible Wave Speed and One-Dimensional Linear Stability

This module formalizes the exact travelling wave speed formula in the incompressible limit
`γ → ∞` (Section 3.3) and the one-dimensional linear stability dispersion relation at the
segregation interface (Section 4.1).

## Main declarations

* `incompressible_first_integral`: energy conservation
  `(μ / 2) (p_∞'(z))² + ∫_{p̄}^{p_∞(z)} G(q) dq = 0` for `μ p_∞'' + G(p_∞) = 0`.
* `incompressible_wave_speed_implicit`: exact implicit characterization
  `c_∞² = 2 μ ∫_{c_∞ ℓ_∞ / ν}^{p̄} G(p) dp`.
* `incompressible_wave_speed_unique`: existence and uniqueness of the positive incompressible speed
  `c_∞ ∈ (0, ν p̄ / ℓ_∞)` for any monotone growth kinetics `G`.
* `incompressible_wave_speed_large_mobility_limit`: upper bound `c_∞(ν)² < 2 μ ∫_0^{p̄} G(p) dp`
  and convergence `lim_{ν → ∞} c_∞(ν)² = 2 μ ∫_0^{p̄} G(p) dp`.
* `incompressible_wave_speed_logistic_explicit`: quadratic equation and exact closed-form speed
  `c_∞ = p̄ / (m_{v_∞} / ν + √(p̄ / (α μ)))` for logistic kinetics `G(p) = α (1 - p / p̄)`.
* `oned_linear_perturbation_dispersion`: linear growth rate `λ = (c / L)(1 - ν / μ)` of
  short-wavelength non-proliferative perturbations `δ η(z, t) = ε e^{λ t + z / L}`, showing
  instability (`λ > 0`) if and only if `ν < μ`.

## Source correspondence

* Section 3.3 (`sec:wsinclim`, Eqs. `eq:c_incompressible_general`–`eq:c_incompressible_logistic`).
* Section 4.1 (`sec:stab1d`, Eq. `eq: perturbation`).

## Formalization Notes

* Minor prose typo at `main.tex:522` (`c_∞² ~ √μ` instead of `c_∞ ~ √μ`, while the displayed
  limit `c_∞² → 2 μ ∫_0^{p̄} G(p) dp` at `main.tex:520` is exact).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2609_09043

/-- Continuous clamp extension of `G : NetGrowthKinetics` from `[0, p̄]` to all of `ℝ`. -/
private def clampGrowth (G : NetGrowthKinetics) (q : ℝ) : ℝ :=
  G (max 0 (min G.homeostaticPressure q))

private theorem continuous_clampGrowth (G : NetGrowthKinetics) :
    Continuous (clampGrowth G) := by
  unfold clampGrowth
  refine G.continuousOn.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun q => ?_
  exact ⟨le_max_left _ _, max_le G.homeostaticPressure_pos.le (min_le_left _ _)⟩

private theorem clampGrowth_eq_of_mem (G : NetGrowthKinetics) {q : ℝ}
    (hq : q ∈ Icc 0 G.homeostaticPressure) : clampGrowth G q = G q := by
  unfold clampGrowth
  rw [min_eq_right hq.2, max_eq_right hq.1]

private theorem nonneg_of_mem_Icc (G : NetGrowthKinetics) {q : ℝ}
    (hq : q ∈ Icc 0 G.homeostaticPressure) : 0 ≤ G q := by
  rcases eq_or_lt_of_le hq.2 with rfl | hlt
  · simp
  · exact (G.pos_of_lt hq.1 hlt).le

private theorem integral_clampGrowth_eq (G : NetGrowthKinetics) {a b : ℝ}
    (ha : a ∈ Icc 0 G.homeostaticPressure) (hb : b ∈ Icc 0 G.homeostaticPressure) :
    (∫ q in a..b, clampGrowth G q) = ∫ q in a..b, G q := by
  refine intervalIntegral.integral_congr fun q hq => clampGrowth_eq_of_mem G ?_
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hq
    exact ⟨le_trans ha.1 hq.1, le_trans hq.2 hb.2⟩
  · rw [uIcc_of_ge hba] at hq
    exact ⟨le_trans hb.1 hq.1, le_trans hq.2 ha.2⟩

/-- First integral of the incompressible pressure ODE `μ p_∞''(z) + G(p_∞(z)) = 0` on `(-∞, 0)`
with asymptotic equilibrium `p_∞(z) → p̄` and `p_∞'(z) → 0` as `z → -∞` (`main.tex:500`):
`(μ / 2) (p_∞'(z))² + ∫_{p̄}^{p_∞(z)} G(q) dq = 0`. -/
theorem incompressible_first_integral (G : NetGrowthKinetics) {p dp : ℝ → ℝ} {mu : ℝ}
    (hmu : 0 < mu)
    (hp_range : ∀ z ≤ 0, p z ∈ Icc 0 G.homeostaticPressure)
    (hp_deriv : ∀ z < 0, HasDerivAt p (dp z) z)
    (hdp_deriv : ∀ z < 0, HasDerivAt dp (-G (p z) / mu) z)
    (hp_atBot : Tendsto p atBot (𝓝 G.homeostaticPressure))
    (hdp_atBot : Tendsto dp atBot (𝓝 0)) :
    ∀ z < 0, (mu / 2) * (dp z) ^ 2 + ∫ q in G.homeostaticPressure..(p z), G q = 0 := by
  have hGext_cont := continuous_clampGrowth G
  let E : ℝ → ℝ := fun z =>
    (mu / 2) * (dp z) ^ 2 + ∫ q in G.homeostaticPressure..(p z), clampGrowth G q
  have hE_deriv : ∀ z < 0, HasDerivAt E 0 z := by
    intro z hz
    have h1 : HasDerivAt (fun x => (mu / 2) * (dp x) ^ 2)
        ((mu / 2) * (2 * dp z * (-G (p z) / mu))) z := by
      have hsq : HasDerivAt (fun x => (dp x) ^ 2) (2 * dp z * (-G (p z) / mu)) z := by
        convert (hdp_deriv z hz).mul (hdp_deriv z hz) using 2
        · simp [Pi.mul_apply]; ring
        · ring
      exact hsq.const_mul (mu / 2)
    have hF : HasDerivAt (fun y => ∫ q in G.homeostaticPressure..y, clampGrowth G q)
        (clampGrowth G (p z)) (p z) :=
      intervalIntegral.integral_hasDerivAt_right
        (hGext_cont.intervalIntegrable _ _)
        (hGext_cont.stronglyMeasurableAtFilter volume (𝓝 (p z)))
        hGext_cont.continuousAt
    have h2 : HasDerivAt (fun x => ∫ q in G.homeostaticPressure..(p x), clampGrowth G q)
        (G (p z) * dp z) z := by
      rw [← clampGrowth_eq_of_mem G (hp_range z hz.le)]
      exact hF.comp z (hp_deriv z hz)
    convert h1.add h2 using 1
    field_simp [hmu.ne']
    ring
  have hE_const : ∀ z₁ < 0, ∀ z₂ < 0, E z₁ = E z₂ := by
    have hE_cont : ContinuousOn E (Iio 0) :=
      fun x hx => (hE_deriv x hx).continuousAt.continuousWithinAt
    have hmono : MonotoneOn E (Iio 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 0) hE_cont
        (fun x hx => by rw [isOpen_Iio.interior_eq] at hx; exact (hE_deriv x hx).hasDerivWithinAt)
        (fun _ _ => le_refl 0)
    have hanti : AntitoneOn E (Iio 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iio 0) hE_cont
        (fun x hx => by rw [isOpen_Iio.interior_eq] at hx; exact (hE_deriv x hx).hasDerivWithinAt)
        (fun _ _ => le_refl 0)
    intro z₁ hz₁ z₂ hz₂
    rcases le_total z₁ z₂ with hle | hge
    · exact le_antisymm (hmono hz₁ hz₂ hle) (hanti hz₁ hz₂ hle)
    · exact (le_antisymm (hmono hz₂ hz₁ hge) (hanti hz₂ hz₁ hge)).symm
  have hE_lim : Tendsto E atBot (𝓝 0) := by
    have h1 : Tendsto (fun z => (mu / 2) * (dp z) ^ 2) atBot (𝓝 0) := by
      simpa using (hdp_atBot.pow 2).const_mul (mu / 2)
    have hF_cont : Continuous (fun y => ∫ q in G.homeostaticPressure..y, clampGrowth G q) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      exact (intervalIntegral.integral_hasDerivAt_right
        (hGext_cont.intervalIntegrable _ _)
        (hGext_cont.stronglyMeasurableAtFilter volume (𝓝 y))
        hGext_cont.continuousAt).differentiableAt.continuousAt
    have h2 : Tendsto (fun z => ∫ q in G.homeostaticPressure..(p z), clampGrowth G q)
        atBot (𝓝 0) := by
      have hcomp := hF_cont.continuousAt.tendsto.comp hp_atBot
      simpa [Function.comp_def] using hcomp
    simpa [E] using h1.add h2
  intro z hz
  have hconst_fn : ∀ᶠ w in atBot, E w = E z := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with w hw
    exact hE_const w hw z hz
  have hEz : E z = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hE_lim.congr' hconst_fn)
  dsimp [E] at hEz
  rw [integral_clampGrowth_eq G (right_mem_Icc.mpr G.homeostaticPressure_pos.le)
    (hp_range z hz.le)] at hEz
  exact hEz

/-- Travel-coordinate integral `∫_{p₀}^p dq / √((2/μ) ∫_q^{p̄} G(s) ds)` representing `-z` in
the implicit profile formula (`main.tex:495-511`). -/
def incompressibleTravelIntegral (G : NetGrowthKinetics) (mu p₀ p : ℝ) : ℝ :=
  ∫ q in p₀..p, 1 / Real.sqrt ((2 / mu) * ∫ s in q..G.homeostaticPressure, G s)

theorem incompressibleTravelIntegral_def (G : NetGrowthKinetics) (mu p₀ p : ℝ) :
    incompressibleTravelIntegral G mu p₀ p =
      ∫ q in p₀..p, 1 / Real.sqrt ((2 / mu) * ∫ s in q..G.homeostaticPressure, G s) := by
  unfold incompressibleTravelIntegral; rfl

/-- Along a strictly decreasing incompressible pressure profile `p(z)` (`dp < 0`) satisfying the
first integral `(μ/2) dp² + ∫_{p̄}^{p(z)} G(s) ds = 0`, the travel-coordinate integral
`incompressibleTravelIntegral G mu p₀ (p z)` has derivative `-1` with respect to `z`
(`main.tex:510`). -/
theorem hasDerivAt_incompressibleTravelIntegral (G : NetGrowthKinetics) {mu p₀ dp z : ℝ}
    {p : ℝ → ℝ} (hmu : 0 < mu) (hp₀0 : 0 ≤ p₀) (hp₀_lt : p₀ < G.homeostaticPressure)
    (hp_range_nhds : ∀ᶠ x in 𝓝 z, p x ∈ Icc 0 G.homeostaticPressure)
    (hp_lt : p z < G.homeostaticPressure)
    (hp_deriv : HasDerivAt p dp z) (hdp_neg : dp < 0)
    (hfirst : (mu / 2) * dp ^ 2 + ∫ s in G.homeostaticPressure..(p z), G s = 0) :
    HasDerivAt (fun x => incompressibleTravelIntegral G mu p₀ (p x)) (-1) z := by
  have hp_nonneg : 0 ≤ p z := hp_range_nhds.self_of_nhds.1
  have hGext_cont := continuous_clampGrowth G
  let g : ℝ → ℝ := fun q => (2 / mu) * ∫ s in q..G.homeostaticPressure, clampGrowth G s
  have hg_cont : Continuous g := by
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun q => ?_)
    exact (intervalIntegral.integral_hasDerivAt_left
      (hGext_cont.intervalIntegrable _ _)
      (hGext_cont.stronglyMeasurableAtFilter volume (𝓝 q))
      hGext_cont.continuousAt).differentiableAt.continuousAt
  have hg_pz : g (p z) = dp ^ 2 := by
    dsimp [g]
    rw [integral_clampGrowth_eq G ⟨hp_nonneg, hp_lt.le⟩
      (right_mem_Icc.mpr G.homeostaticPressure_pos.le)]
    rw [intervalIntegral.integral_symm] at hfirst
    have h1 : (∫ s in (p z)..G.homeostaticPressure, G s) = (mu / 2) * dp ^ 2 := by linarith
    rw [h1]
    field_simp [hmu.ne']
  have hg_pos_pz : 0 < g (p z) := by rw [hg_pz]; exact sq_pos_of_ne_zero hdp_neg.ne
  let h : ℝ → ℝ := fun q => 1 / Real.sqrt (g q)
  have hh_cont : ContinuousAt h (p z) := by
    have hsqrt : ContinuousAt (fun q => Real.sqrt (g q)) (p z) :=
      Real.continuous_sqrt.continuousAt.comp hg_cont.continuousAt
    exact continuousAt_const.div hsqrt (Real.sqrt_ne_zero'.mpr hg_pos_pz)
  have hh_int : IntervalIntegrable h volume p₀ (p z) := by
    have hcont_on : ContinuousOn h (uIcc p₀ (p z)) := by
      refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hg_cont.continuousOn)
        fun q hq => Real.sqrt_ne_zero'.mpr ?_
      have hq_mem : q ∈ Icc 0 G.homeostaticPressure := by
        cases le_total p₀ (p z) with
        | inl hle =>
          rw [uIcc_of_le hle] at hq
          exact ⟨le_trans hp₀0 hq.1, le_trans hq.2 hp_lt.le⟩
        | inr hge =>
          rw [uIcc_of_ge hge] at hq
          exact ⟨le_trans hp_nonneg hq.1, le_trans hq.2 hp₀_lt.le⟩
      dsimp [g]
      rw [integral_clampGrowth_eq G hq_mem (right_mem_Icc.mpr G.homeostaticPressure_pos.le)]
      have hq_lt : q < G.homeostaticPressure := by
        cases le_total p₀ (p z) with
        | inl hle => rw [uIcc_of_le hle] at hq; exact lt_of_le_of_lt hq.2 hp_lt
        | inr hge => rw [uIcc_of_ge hge] at hq; exact lt_of_le_of_lt hq.2 hp₀_lt
      have hpos_int : 0 < ∫ s in q..G.homeostaticPressure, G s :=
        intervalIntegral.integral_pos hq_lt
          (G.continuousOn.mono (Icc_subset_Icc_left hq_mem.1))
          (fun s hs => nonneg_of_mem_Icc G ⟨le_trans hq_mem.1 hs.1.le, hs.2⟩)
          ⟨(q + G.homeostaticPressure) / 2, ⟨by linarith, by linarith⟩,
            G.pos_of_lt (by linarith [hq_mem.1]) (by linarith)⟩
      positivity
    exact hcont_on.intervalIntegrable
  have hh_on : ContinuousOn h {q : ℝ | 0 < g q} :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hg_cont.continuousOn)
      fun _ hq => Real.sqrt_ne_zero'.mpr hq
  have hF : HasDerivAt (fun y => ∫ q in p₀..y, h q) (h (p z)) (p z) :=
    intervalIntegral.integral_hasDerivAt_right hh_int
      (hh_on.stronglyMeasurableAtFilter (isOpen_lt continuous_const hg_cont) (p z) hg_pos_pz)
      hh_cont
  have hcomp := hF.comp z hp_deriv
  have hval : h (p z) * dp = -1 := by
    dsimp [h]
    rw [hg_pz, Real.sqrt_sq_eq_abs, abs_of_neg hdp_neg]
    field_simp [hdp_neg.ne]
  rw [hval] at hcomp
  have hfun_eq : (fun x => incompressibleTravelIntegral G mu p₀ (p x)) =ᶠ[𝓝 z]
      ((fun y => ∫ q in p₀..y, h q) ∘ p) := by
    filter_upwards [hp_range_nhds] with x hx
    unfold incompressibleTravelIntegral
    dsimp [Function.comp_def, h, g]
    refine intervalIntegral.integral_congr fun q hq => ?_
    have hq_mem : q ∈ Icc 0 G.homeostaticPressure := by
      cases le_total p₀ (p x) with
      | inl hle =>
        rw [uIcc_of_le hle] at hq
        exact ⟨le_trans hp₀0 hq.1, le_trans hq.2 hx.2⟩
      | inr hge =>
        rw [uIcc_of_ge hge] at hq
        exact ⟨le_trans hx.1 hq.1, le_trans hq.2 hp₀_lt.le⟩
    rw [integral_clampGrowth_eq G hq_mem (right_mem_Icc.mpr G.homeostaticPressure_pos.le)]
  exact hcomp.congr_of_eventuallyEq hfun_eq

/-- Exact implicit characterization of the travelling wave speed `c_∞` in the incompressible
limit (`eq:c_incompressible_general`):
`c_∞² = 2 μ ∫_{c_∞ ℓ_∞ / ν}^{p̄} G(p) dp`. -/
theorem incompressible_wave_speed_implicit (G : NetGrowthKinetics)
    {mu nu cInf ℓInf p₀ dp₀ : ℝ}
    (hmu : 0 < mu)
    (hp₀_val : p₀ = (cInf * ℓInf) / nu)
    (hdp₀_val : dp₀ = -cInf / mu)
    (hfirst : (mu / 2) * dp₀ ^ 2 + ∫ q in G.homeostaticPressure..p₀, G q = 0) :
    cInf ^ 2 = 2 * mu * ∫ p in ((cInf * ℓInf) / nu)..G.homeostaticPressure, G p := by
  rw [hp₀_val, hdp₀_val] at hfirst
  rw [intervalIntegral.integral_symm] at hfirst
  have h1 : (mu / 2) * (-cInf / mu) ^ 2 = cInf ^ 2 / (2 * mu) := by
    field_simp [hmu.ne']
  rw [h1] at hfirst
  field_simp [hmu.ne'] at hfirst ⊢
  linarith

/-- Existence and uniqueness of the positive incompressible travelling wave speed `c_∞` in
`(0, ν p̄ / ℓ_∞)` solving `c_∞² = 2 μ ∫_{c_∞ ℓ_∞ / ν}^{p̄} G(p) dp` (`main.tex:516`). -/
theorem incompressible_wave_speed_unique (G : NetGrowthKinetics) {mu nu ℓInf : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (hℓ : 0 < ℓInf) :
    ∃! cInf : ℝ, 0 < cInf ∧ cInf < nu * G.homeostaticPressure / ℓInf ∧
      cInf ^ 2 = 2 * mu * ∫ p in ((cInf * ℓInf) / nu)..G.homeostaticPressure, G p := by
  have hGext_cont := continuous_clampGrowth G
  set cMax := nu * G.homeostaticPressure / ℓInf
  have hcMax : 0 < cMax := div_pos (mul_pos hnu G.homeostaticPressure_pos) hℓ
  let Φ : ℝ → ℝ := fun c =>
    c ^ 2 - 2 * mu * ∫ p in ((c * ℓInf) / nu)..G.homeostaticPressure, clampGrowth G p
  have hintG : ∀ a b, a ∈ Icc 0 G.homeostaticPressure → b ∈ Icc 0 G.homeostaticPressure →
      IntervalIntegrable G volume a b := by
    intro a b ha hb
    refine G.continuousOn.mono ?_ |>.intervalIntegrable
    cases le_total a b with
    | inl hab => rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2
    | inr hba => rw [uIcc_of_ge hba]; exact Icc_subset_Icc hb.1 ha.2
  have hmap_mem : ∀ c ∈ Icc 0 cMax, (c * ℓInf) / nu ∈ Icc 0 G.homeostaticPressure := by
    intro c hc
    refine ⟨div_nonneg (mul_nonneg hc.1 hℓ.le) hnu.le, ?_⟩
    have h1 : c * ℓInf ≤ cMax * ℓInf := mul_le_mul_of_nonneg_right hc.2 hℓ.le
    have h2 : cMax * ℓInf = nu * G.homeostaticPressure := by
      dsimp [cMax]; field_simp [hℓ.ne']
    rw [div_le_iff₀ hnu]
    linarith
  have hΦ_eq : ∀ c ∈ Icc 0 cMax,
      Φ c = c ^ 2 - 2 * mu * ∫ p in ((c * ℓInf) / nu)..G.homeostaticPressure, G p := by
    intro c hc
    dsimp [Φ]
    rw [integral_clampGrowth_eq G (hmap_mem c hc) (right_mem_Icc.mpr G.homeostaticPressure_pos.le)]
  have hΦ_cont : ContinuousOn Φ (Icc 0 cMax) := by
    have hI_cont : Continuous (fun y => ∫ p in y..G.homeostaticPressure, clampGrowth G p) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      exact (intervalIntegral.integral_hasDerivAt_left
        (hGext_cont.intervalIntegrable _ _)
        (hGext_cont.stronglyMeasurableAtFilter volume (𝓝 y))
        hGext_cont.continuousAt).differentiableAt.continuousAt
    have hlin_cont : Continuous (fun c => (c * ℓInf) / nu) := by fun_prop
    exact ((continuous_pow 2).sub (continuous_const.mul (hI_cont.comp hlin_cont))).continuousOn
  have hΦ_strictMono : StrictMonoOn Φ (Icc 0 cMax) := by
    intro c₁ hc₁ c₂ hc₂ hlt
    rw [hΦ_eq c₁ hc₁, hΦ_eq c₂ hc₂]
    have hsq : c₁ ^ 2 < c₂ ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hc₁.1, abs_of_nonneg hc₂.1]; exact hlt)
    set y₁ := (c₁ * ℓInf) / nu
    set y₂ := (c₂ * ℓInf) / nu
    have hy : y₁ < y₂ := by dsimp [y₁, y₂]; gcongr
    have hy₁_mem := hmap_mem c₁ hc₁
    have hy₂_mem := hmap_mem c₂ hc₂
    have hsplit : (∫ p in y₁..G.homeostaticPressure, G p) =
        (∫ p in y₁..y₂, G p) + (∫ p in y₂..G.homeostaticPressure, G p) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hintG y₁ y₂ hy₁_mem hy₂_mem)
        (hintG y₂ G.homeostaticPressure hy₂_mem
          (right_mem_Icc.mpr G.homeostaticPressure_pos.le))).symm
    have hpos_int : 0 < ∫ p in y₁..y₂, G p := by
      refine intervalIntegral.integral_pos hy
        (G.continuousOn.mono (Icc_subset_Icc hy₁_mem.1 hy₂_mem.2))
        (fun p hp => nonneg_of_mem_Icc G ⟨le_trans hy₁_mem.1 hp.1.le, le_trans hp.2 hy₂_mem.2⟩)
        ⟨(y₁ + y₂) / 2, ⟨by linarith, by linarith⟩,
          G.pos_of_lt (by linarith [hy₁_mem.1]) (by linarith [hy₂_mem.2])⟩
    nlinarith
  have hΦ_zero : Φ 0 < 0 := by
    rw [hΦ_eq 0 (left_mem_Icc.mpr hcMax.le)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      zero_sub, Left.neg_neg_iff]
    have hpos_int : 0 < ∫ p in (0 : ℝ)..G.homeostaticPressure, G p :=
      intervalIntegral.integral_pos G.homeostaticPressure_pos G.continuousOn
        (fun p hp => nonneg_of_mem_Icc G ⟨hp.1.le, hp.2⟩)
        ⟨G.homeostaticPressure / 2,
          ⟨by linarith [G.homeostaticPressure_pos], by linarith [G.homeostaticPressure_pos]⟩,
          G.pos_of_lt (by linarith [G.homeostaticPressure_pos])
            (by linarith [G.homeostaticPressure_pos])⟩
    positivity
  have hΦ_max : 0 < Φ cMax := by
    rw [hΦ_eq cMax (right_mem_Icc.mpr hcMax.le)]
    have hmax_eq : (cMax * ℓInf) / nu = G.homeostaticPressure := by
      dsimp [cMax]; field_simp [hℓ.ne', hnu.ne']
    rw [hmax_eq, intervalIntegral.integral_same, mul_zero, sub_zero]
    positivity
  have hivt := intermediate_value_Icc hcMax.le hΦ_cont
  obtain ⟨c₀, hc₀_mem, hΦc₀⟩ := hivt ⟨hΦ_zero.le, hΦ_max.le⟩
  have hc₀_pos : 0 < c₀ := by
    rcases eq_or_lt_of_le hc₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hc₀_lt : c₀ < cMax := by
    rcases eq_or_lt_of_le hc₀_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hΦc₀' : c₀ ^ 2 - 2 * mu * ∫ p in ((c₀ * ℓInf) / nu)..G.homeostaticPressure, G p = 0 := by
    rw [← hΦ_eq c₀ hc₀_mem]; exact hΦc₀
  refine ⟨c₀, ⟨hc₀_pos, hc₀_lt, sub_eq_zero.mp hΦc₀'⟩, ?_⟩
  intro c' ⟨hc'_pos, hc'_lt, heq'⟩
  have hc'_mem : c' ∈ Icc 0 cMax := ⟨hc'_pos.le, hc'_lt.le⟩
  have hΦc' : Φ c' = 0 := by
    rw [hΦ_eq c' hc'_mem]
    exact sub_eq_zero.mpr heq'
  exact hΦ_strictMono.injOn hc'_mem hc₀_mem (hΦc'.trans hΦc₀.symm)

/-- Intrinsic upper bound `c_∞(ν)² < 2 μ ∫_0^{p̄} G(p) dp` for all `ν > 0` and large-mobility
limit `lim_{ν → ∞} c_∞(ν)² = 2 μ ∫_0^{p̄} G(p) dp` (`main.tex:520`). -/
theorem incompressible_wave_speed_large_mobility_limit (G : NetGrowthKinetics) {mu ℓInf : ℝ}
    (hmu : 0 < mu) (hℓ : 0 < ℓInf) (cInf : ℝ → ℝ)
    (hc_pos : ∀ {nu : ℝ}, 0 < nu → 0 < cInf nu)
    (hc_lt : ∀ {nu : ℝ}, 0 < nu → cInf nu < nu * G.homeostaticPressure / ℓInf)
    (hc_eq : ∀ {nu : ℝ}, 0 < nu →
      (cInf nu) ^ 2 = 2 * mu * ∫ p in ((cInf nu * ℓInf) / nu)..G.homeostaticPressure, G p) :
    (∀ {nu : ℝ}, 0 < nu → (cInf nu) ^ 2 < 2 * mu * ∫ p in (0 : ℝ)..G.homeostaticPressure, G p) ∧
    Tendsto (fun nu => (cInf nu) ^ 2) atTop
      (𝓝 (2 * mu * ∫ p in (0 : ℝ)..G.homeostaticPressure, G p)) := by
  have hGext_cont := continuous_clampGrowth G
  have hintG : ∀ a b, a ∈ Icc 0 G.homeostaticPressure → b ∈ Icc 0 G.homeostaticPressure →
      IntervalIntegrable G volume a b := by
    intro a b ha hb
    refine G.continuousOn.mono ?_ |>.intervalIntegrable
    cases le_total a b with
    | inl hab => rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2
    | inr hba => rw [uIcc_of_ge hba]; exact Icc_subset_Icc hb.1 ha.2
  have hupper : ∀ {nu : ℝ}, 0 < nu →
      (cInf nu) ^ 2 < 2 * mu * ∫ p in (0 : ℝ)..G.homeostaticPressure, G p := by
    intro nu hnu
    set y := (cInf nu * ℓInf) / nu
    have hy_pos : 0 < y := by dsimp [y]; have := hc_pos hnu; positivity
    have hy_lt : y < G.homeostaticPressure := by
      dsimp [y]
      rw [div_lt_iff₀ hnu]
      have h1 := (lt_div_iff₀ hℓ).mp (hc_lt hnu)
      linarith
    have hsplit : (∫ p in (0 : ℝ)..G.homeostaticPressure, G p) =
        (∫ p in (0 : ℝ)..y, G p) + (∫ p in y..G.homeostaticPressure, G p) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hintG 0 y (left_mem_Icc.mpr G.homeostaticPressure_pos.le) ⟨hy_pos.le, hy_lt.le⟩)
        (hintG y G.homeostaticPressure ⟨hy_pos.le, hy_lt.le⟩
          (right_mem_Icc.mpr G.homeostaticPressure_pos.le))).symm
    have hpos_front : 0 < ∫ p in (0 : ℝ)..y, G p :=
      intervalIntegral.integral_pos hy_pos (G.continuousOn.mono (Icc_subset_Icc_right hy_lt.le))
        (fun p hp => nonneg_of_mem_Icc G ⟨hp.1.le, le_trans hp.2 hy_lt.le⟩)
        ⟨y / 2, ⟨by linarith, by linarith⟩, G.pos_of_lt (by linarith) (by linarith)⟩
    rw [hc_eq hnu, hsplit]
    nlinarith
  refine ⟨hupper, ?_⟩
  set I0 := ∫ p in (0 : ℝ)..G.homeostaticPressure, G p
  have hI0_pos : 0 < I0 :=
    intervalIntegral.integral_pos G.homeostaticPressure_pos G.continuousOn
      (fun p hp => nonneg_of_mem_Icc G ⟨hp.1.le, hp.2⟩)
      ⟨G.homeostaticPressure / 2,
        ⟨by linarith [G.homeostaticPressure_pos], by linarith [G.homeostaticPressure_pos]⟩,
        G.pos_of_lt (by linarith [G.homeostaticPressure_pos])
          (by linarith [G.homeostaticPressure_pos])⟩
  set M := Real.sqrt (2 * mu * I0)
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hc_bdd : ∀ {nu : ℝ}, 0 < nu → cInf nu ≤ M := by
    intro nu hnu
    have hsq : (cInf nu) ^ 2 ≤ M ^ 2 := by
      rw [Real.sq_sqrt (mul_pos (by positivity) hI0_pos).le]
      exact (hupper hnu).le
    nlinarith [hc_pos hnu, hM_nonneg]
  have hy_tendsto : Tendsto (fun nu => (cInf nu * ℓInf) / nu) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun nu : ℝ => (M * ℓInf) / nu) atTop (𝓝 0))
      ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
      have := hc_pos hnu
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
      gcongr
      exact hc_bdd hnu
  have hI_cont : Continuous (fun y => ∫ p in y..G.homeostaticPressure, clampGrowth G p) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (intervalIntegral.integral_hasDerivAt_left
      (hGext_cont.intervalIntegrable _ _)
      (hGext_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hGext_cont.continuousAt).differentiableAt.continuousAt
  have hlim : Tendsto
      (fun nu => 2 * mu * ∫ p in ((cInf nu * ℓInf) / nu)..G.homeostaticPressure, clampGrowth G p)
      atTop (𝓝 (2 * mu * ∫ p in (0 : ℝ)..G.homeostaticPressure, clampGrowth G p)) :=
    (hI_cont.continuousAt.tendsto.comp hy_tendsto).const_mul (2 * mu)
  rw [integral_clampGrowth_eq G (left_mem_Icc.mpr G.homeostaticPressure_pos.le)
    (right_mem_Icc.mpr G.homeostaticPressure_pos.le)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
  have hy_mem : (cInf nu * ℓInf) / nu ∈ Icc 0 G.homeostaticPressure := by
    refine ⟨by have := hc_pos hnu; positivity, ?_⟩
    rw [div_le_iff₀ hnu]
    have h1 := (lt_div_iff₀ hℓ).mp (hc_lt hnu)
    linarith
  rw [hc_eq hnu, integral_clampGrowth_eq G hy_mem (right_mem_Icc.mpr G.homeostaticPressure_pos.le)]

/-- Closed-form travelling wave speed in the incompressible limit for logistic growth kinetics
`G(p) = α (1 - p / p̄)` (`eq:c_incompressible_logistic`):
`c_∞ = p̄ / (m_{v_∞} / ν + √(p̄ / (α μ)))`. -/
theorem incompressible_wave_speed_logistic_explicit {alpha pBar mu nu mV cInf : ℝ}
    (halpha : 0 < alpha) (hpBar : 0 < pBar) (hmu : 0 < mu) (hnu : 0 < nu) (hmV : 0 < mV)
    (hc_pos : 0 < cInf) (hc_lt : cInf < nu * pBar / mV)
    (hc_eq : cInf ^ 2 = 2 * mu *
      ∫ p in ((cInf * mV) / nu)..pBar, (logisticGrowthKinetics alpha pBar halpha hpBar) p) :
    (1 - (alpha * mu / pBar) * (mV ^ 2 / nu ^ 2)) * cInf ^ 2 +
      2 * alpha * mu * (mV / nu) * cInf - alpha * mu * pBar = 0 ∧
    cInf = pBar / (mV / nu + Real.sqrt (pBar / (alpha * mu))) := by
  set y := (cInf * mV) / nu
  have hy_lt : y < pBar := by
    dsimp [y]
    rw [div_lt_iff₀ hnu]
    have h1 := (lt_div_iff₀ hmV).mp hc_lt
    linarith
  have hint_eval : (∫ p in y..pBar, (logisticGrowthKinetics alpha pBar halpha hpBar) p) =
      (alpha * pBar / 2) * (1 - y / pBar) ^ 2 := by
    have hprim_cont : ContinuousOn (fun x => -(alpha * pBar / 2) * (1 - x / pBar) ^ 2)
        (Icc y pBar) := by fun_prop
    have hint_int : IntervalIntegrable (fun p => alpha * (1 - p / pBar)) volume y pBar :=
      (by fun_prop : Continuous fun p => alpha * (1 - p / pBar)).intervalIntegrable _ _
    have hderiv : ∀ p ∈ Ioo y pBar,
        HasDerivAt (fun x => -(alpha * pBar / 2) * (1 - x / pBar) ^ 2)
          (alpha * (1 - p / pBar)) p := by
      intro p _
      have hd1 : HasDerivAt (fun x => 1 - x / pBar) (-1 / pBar) p := by
        refine (((hasDerivAt_id' p).div_const pBar).const_sub 1).congr_deriv ?_
        ring
      have hd2 : HasDerivAt (fun x => (1 - x / pBar) ^ 2)
          (2 * (1 - p / pBar) * (-1 / pBar)) p := by
        convert hd1.mul hd1 using 2
        · simp [Pi.mul_apply]; ring
        · ring
      refine (hd2.const_mul (-(alpha * pBar / 2))).congr_deriv ?_
      field_simp [hpBar.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy_lt.le hprim_cont hderiv
      hint_int
    simp_rw [logisticGrowthKinetics_apply]
    rw [hftc]
    simp only [div_self hpBar.ne', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_sub, neg_mul, neg_neg]
  rw [hint_eval] at hc_eq
  have hsq_eq : cInf ^ 2 = alpha * mu * pBar * (1 - y / pBar) ^ 2 := by
    linarith
  have hquad : (1 - (alpha * mu / pBar) * (mV ^ 2 / nu ^ 2)) * cInf ^ 2 +
      2 * alpha * mu * (mV / nu) * cInf - alpha * mu * pBar = 0 := by
    dsimp [y] at hsq_eq
    have hexp : alpha * mu * pBar * (1 - cInf * mV / nu / pBar) ^ 2 =
        (alpha * mu / pBar) * (mV ^ 2 / nu ^ 2) * cInf ^ 2 -
          2 * alpha * mu * (mV / nu) * cInf + alpha * mu * pBar := by
      field_simp [hpBar.ne', hnu.ne']
      ring
    linarith
  refine ⟨hquad, ?_⟩
  have h1y_pos : 0 < 1 - y / pBar := sub_pos.mpr ((div_lt_one hpBar).mpr hy_lt)
  have hamp_pos : 0 < alpha * mu * pBar := by positivity
  have hsqrt_pos : 0 < Real.sqrt (alpha * mu * pBar) := Real.sqrt_pos.mpr hamp_pos
  have hlin : cInf = Real.sqrt (alpha * mu * pBar) * (1 - y / pBar) := by
    have hsq_both : cInf ^ 2 = (Real.sqrt (alpha * mu * pBar) * (1 - y / pBar)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hamp_pos.le, hsq_eq]
    nlinarith [mul_pos hsqrt_pos h1y_pos]
  dsimp [y] at hlin
  have hsqrt_rel : Real.sqrt (alpha * mu * pBar) / pBar = 1 / Real.sqrt (pBar / (alpha * mu)) := by
    have ham_pos : 0 < alpha * mu := mul_pos halpha hmu
    rw [Real.sqrt_div hpBar.le, one_div_div, div_eq_div_iff hpBar.ne' (Real.sqrt_pos.mpr hpBar).ne']
    calc
      Real.sqrt (alpha * mu * pBar) * Real.sqrt pBar
          = Real.sqrt ((alpha * mu * pBar) * pBar) := (Real.sqrt_mul hamp_pos.le pBar).symm
      _ = Real.sqrt (alpha * mu) * Real.sqrt (pBar ^ 2) := by
          rw [show alpha * mu * pBar * pBar = (alpha * mu) * pBar ^ 2 by ring,
            Real.sqrt_mul ham_pos.le]
      _ = Real.sqrt (alpha * mu) * pBar := by rw [Real.sqrt_sq hpBar.le]
  have hden_pos : 0 < mV / nu + Real.sqrt (pBar / (alpha * mu)) := by positivity
  have hsqrt_pa : 0 < Real.sqrt (pBar / (alpha * mu)) :=
    Real.sqrt_pos.mpr (div_pos hpBar (mul_pos halpha hmu))
  have hsolve : cInf * (1 + (mV / nu) / Real.sqrt (pBar / (alpha * mu))) =
      Real.sqrt (alpha * mu * pBar) := by
    calc
      cInf * (1 + (mV / nu) / Real.sqrt (pBar / (alpha * mu)))
          = cInf + Real.sqrt (alpha * mu * pBar) * (cInf * mV / nu / pBar) := by
            rw [mul_add, mul_one]
            congr 1
            have h1 : (mV / nu) / Real.sqrt (pBar / (alpha * mu)) =
                (Real.sqrt (alpha * mu * pBar) / pBar) * (mV / nu) := by
              rw [hsqrt_rel]; ring
            rw [h1]; ring
      _ = Real.sqrt (alpha * mu * pBar) := by linarith
  have hfac_pos : 0 < 1 + (mV / nu) / Real.sqrt (pBar / (alpha * mu)) := by positivity
  calc
    cInf = Real.sqrt (alpha * mu * pBar) / (1 + (mV / nu) / Real.sqrt (pBar / (alpha * mu))) :=
        eq_div_of_mul_eq hfac_pos.ne' hsolve
    _ = pBar / (mV / nu + Real.sqrt (pBar / (alpha * mu))) := by
        have hnum : Real.sqrt (alpha * mu * pBar) = pBar / Real.sqrt (pBar / (alpha * mu)) := by
          rw [eq_div_iff hsqrt_pa.ne', ← Real.sqrt_mul hamp_pos.le]
          have hcancel : alpha * mu * pBar * (pBar / (alpha * mu)) = pBar ^ 2 := by
            field_simp [(mul_pos halpha hmu).ne']
          rw [hcancel, Real.sqrt_sq hpBar.le]
        rw [hnum]
        field_simp [hsqrt_pa.ne', hden_pos.ne']
        ring

/-- One-dimensional linear stability dispersion relation (`eq: perturbation`): for a
short-wavelength non-proliferative perturbation `η̃(z) = e^{z / L}` (`L > 0`) on `(-∞, 0)` where
`p'(z) = -c / μ`, the linearized transport equation `λ η̃(z) = d/dz [η̃(z) (c + ν p'(z))]` holds
if and only if `λ = (c / L) (1 - ν / μ)`, which is positive (unstable) if and only if `ν < μ`. -/
theorem oned_linear_perturbation_dispersion {c mu nu L lam : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hL : 0 < L) :
    (∀ z : ℝ, lam * Real.exp (z / L) =
      deriv (fun w => Real.exp (w / L) * (c + nu * (-c / mu))) z) ↔
      lam = (c / L) * (1 - nu / mu) := by
  have hderiv : ∀ z : ℝ,
      deriv (fun w => Real.exp (w / L) * (c + nu * (-c / mu))) z =
        ((c / L) * (1 - nu / mu)) * Real.exp (z / L) := by
    intro z
    have hd : HasDerivAt (fun w => Real.exp (w / L) * (c + nu * (-c / mu)))
        ((Real.exp (z / L) * (1 / L)) * (c + nu * (-c / mu))) z :=
      (((hasDerivAt_id z).div_const L).exp).mul_const _
    rw [hd.deriv]
    field_simp [hL.ne', hmu.ne']
    ring
  simp_rw [hderiv]
  constructor
  · intro hall
    have h0 := hall 0
    simp only [zero_div, Real.exp_zero, mul_one] at h0
    exact h0
  · intro hlam z
    rw [hlam]

/-- Instability sign criterion in one spatial dimension (`main.tex:560`): for `c > 0`, `μ > 0`,
and `L > 0`, the linear growth rate `(c / L)(1 - ν / μ)` is strictly positive iff `ν < μ`. -/
theorem oned_instability_iff_nu_lt_mu {c mu nu L : ℝ} (hc : 0 < c) (hmu : 0 < mu) (hL : 0 < L) :
    0 < (c / L) * (1 - nu / mu) ↔ nu < mu := by
  have hpref : 0 < c / L := div_pos hc hL
  rw [mul_pos_iff_of_pos_left hpref, sub_pos, div_lt_one hmu]

end Papers.arxiv_2609_09043
