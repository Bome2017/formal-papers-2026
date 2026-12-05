module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2607_02779.WaveSpeedCurve

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Boundary Velocity Law, Parameter Regimes, Bifurcation, and Discussion

Formalizes the linear boundary velocity law `f(U) = α U + β` and its travelling-wave
classification from Section 3 (Figs. 5–6), Sections 4.2–4.4 (Figs. 7–9), Section 5 (Fig. 10),
and Section 6 Discussion of Georgia R. Weatherley, Adrianne L. Jenner, and Michael C. Dallaston,
*Invading and receding travelling waves of the Fisher-KPP equation with a mass-conserving, moving
boundary* (`arXiv:2607.02779`).

## Main declarations

* `linearBoundaryVelocity`, `linearVelocityResidual`, `exists_isMassConservingTW_linear_iff`,
  `continuousOn_linearVelocityResidual`, `tendsto_linearVelocityResidual_two_left`,
  `tendsto_linearVelocityResidual_atBot_atTop`, `tendsto_linearVelocityResidual_atBot_atBot`,
  `hasDerivAt_linearVelocityResidual_zero`
* `frontDensity_lt_one_sub_half`: sharp invading secant bound `U*(c) < 1 - c / 2` for `0 < c < 2`
* `not_exists_isMassConservingTW_linear_of_ge`, `strictAntiOn_linearVelocityResidual_of_nonneg`,
  `existsUnique_tw_speed_of_nonneg`, `tw_speed_sign_of_nonneg`,
  `exists_invading_tw_of_lt_two`, `exists_receding_tw_of_gt_neg_inv_sqrt_two`,
  `exists_receding_tw_of_lt_neg_inv_sqrt_two`, `exists_invading_tw_of_two_lt`
* `exists_receding_and_invading_tw`, `exists_two_receding_tw_of_mem_Ioo`,
  `exists_two_invading_tw_of_mem_Ioo`, and concrete parameter theorems (`fig5a_unique_invading_tw`,
  `fig5b_exists_receding_tw`, `fig5c_exists_receding_and_invading_tw`, `fig9a_exists_receding_tw`,
  `fig9c_exists_invading_tw`, `sec43_alpha_two_beta_one_point_six_unique_tw`)
* Complete bifurcation classification along `α = -β`:
  `tw_speed_eq_zero_of_steadyLine_ge_neg_inv_sqrt_two`, `tw_speed_eq_zero_of_steadyLine_neg_one`,
  `tw_speed_eq_zero_of_steadyLine_le_neg_two`, `not_exists_invading_tw_steadyLine_of_ge_neg_one`,
  `not_exists_receding_tw_steadyLine_of_le_neg_one`, `exists_receding_tw_steadyLine`,
  `exists_invading_tw_steadyLine`, `steadyLine_receding_approaches_zero`,
  `steadyLine_receding_diverges_at_neg_inv_sqrt_two`, `steadyLine_invading_approaches_zero`,
  `steadyLine_invading_approaches_two`
* Section 6 parameterization & limiting velocities: `alpha_mul_front_gt_of_beta_lt_two`,
  `exists_stable_linear_param_of_speed`, `exists_stable_linear_param_of_frontDensity`,
  `tendsto_linearBoundaryVelocity_zero`, `tendsto_linearBoundaryVelocity_atTop_atBot`

## Formalization Notes

* `sec43_alpha_two_beta_one_point_six_unique_tw` witnesses the sign typo in Section 4.3 prose
  (`α = 2, β = 1.6` instead of Fig. 8's `α = -2, β = 1.6`): `(2, 1.6)` admits a unique speed.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2607_02779

/-! ### 1. Linear Boundary Velocity Law and Residual -/

/-- The linear boundary velocity law `f(U) = α U + β` from Section 3. -/
def linearBoundaryVelocity (α β u : ℝ) : ℝ := α * u + β

theorem linearBoundaryVelocity_def (α β : ℝ) :
    linearBoundaryVelocity α β = fun u ↦ α * u + β := by rfl

@[simp]
theorem linearBoundaryVelocity_apply (α β u : ℝ) :
    linearBoundaryVelocity α β u = α * u + β := by rfl

/-- The wave-speed matching residual `R_{α,β}(c) = α U*(c) + β - c` whose roots in `(-∞, 2)`
correspond to mass-conserving travelling waves under `linearBoundaryVelocity α β`. -/
noncomputable def linearVelocityResidual (α β c : ℝ) : ℝ := α * frontDensity c + β - c

theorem linearVelocityResidual_def (α β : ℝ) :
    linearVelocityResidual α β = fun c ↦ α * frontDensity c + β - c := by rfl

@[simp]
theorem linearVelocityResidual_apply (α β c : ℝ) :
    linearVelocityResidual α β c = α * frontDensity c + β - c := by rfl

/-- Travelling-wave existence for the linear boundary velocity law `f(U) = α U + β`: a wave of
speed `c` exists if and only if `c < 2` and `linearVelocityResidual α β c = 0`. -/
theorem exists_isMassConservingTW_linear_iff (α β c : ℝ) :
    (∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U) ↔
      c < 2 ∧ linearVelocityResidual α β c = 0 := by
  rw [exists_isMassConservingTW_iff]
  simp only [linearBoundaryVelocity_apply, linearVelocityResidual_apply, sub_eq_zero]
  exact and_congr_right fun _ ↦ eq_comm

/-- The matching residual `linearVelocityResidual α β` is continuous on `(-∞, 2)`. -/
theorem continuousOn_linearVelocityResidual (α β : ℝ) :
    ContinuousOn (linearVelocityResidual α β) (Iio 2) := by
  rw [linearVelocityResidual_def]
  exact ((continuousOn_const.mul continuousOn_frontDensity).add continuousOn_const).sub
    continuousOn_id

/-- At zero wave speed, `linearVelocityResidual α β 0 = α + β`. -/
theorem linearVelocityResidual_zero (α β : ℝ) : linearVelocityResidual α β 0 = α + β := by
  simp [frontDensity_zero]

/-- A steady (`c = 0`) mass-conserving travelling wave under `f(U) = α U + β` exists if and only
if `α = -β`. -/
theorem exists_isMassConservingTW_linear_zero_iff (α β : ℝ) :
    (∃ U, IsMassConservingTW 0 (linearBoundaryVelocity α β) U) ↔ α = -β := by
  rw [exists_isMassConservingTW_linear_iff, linearVelocityResidual_zero]
  constructor
  · intro h; linarith
  · intro h; exact ⟨two_pos, by linarith⟩

/-- Endpoint limit at the invading speed barrier: `R_{α,β}(c) → β - 2` as `c → 2⁻`. -/
theorem tendsto_linearVelocityResidual_two_left (α β : ℝ) :
    Tendsto (linearVelocityResidual α β) (𝓝[<] 2) (𝓝 (β - 2)) := by
  have h1 : Tendsto (fun c : ℝ ↦ α * frontDensity c + β - c) (𝓝[<] 2) (𝓝 (α * 0 + β - 2)) :=
    ((tendsto_const_nhds.mul tendsto_frontDensity_two_left).add tendsto_const_nhds).sub
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [linearVelocityResidual_def] using h1

private lemma linearVelocityResidual_eq_factor (α β : ℝ) :
    ∀ᶠ c in atBot, linearVelocityResidual α β c = (-c) * (α * (frontDensity c / (-c)) + 1) + β :=
  (eventually_lt_atBot (0 : ℝ)).mono fun c hc ↦ by
    have hne : -c ≠ 0 := (neg_pos.mpr hc).ne'
    have hcancel : (-c) * (frontDensity c / (-c)) = frontDensity c := mul_div_cancel₀ _ hne
    rw [linearVelocityResidual_apply]
    linear_combination -α * hcancel

/-- For `α > -1 / √2`, `linearVelocityResidual α β c → +∞` as `c → -∞`. -/
theorem tendsto_linearVelocityResidual_atBot_atTop {α β : ℝ} (hα : -(1 / Real.sqrt 2) < α) :
    Tendsto (linearVelocityResidual α β) atBot atTop := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hslope : 0 < α * Real.sqrt 2 + 1 := by
    have hmul := mul_lt_mul_of_pos_right hα hsq
    rw [neg_mul, one_div_mul_cancel hsq.ne'] at hmul; linarith
  have hlim : Tendsto (fun c ↦ α * (frontDensity c / (-c)) + 1) atBot (𝓝 (α * Real.sqrt 2 + 1)) :=
    (tendsto_const_nhds.mul tendsto_frontDensity_div_neg_atBot).add tendsto_const_nhds
  exact ((tendsto_neg_atBot_atTop.atTop_mul_pos hslope hlim).atTop_add tendsto_const_nhds).congr'
    ((linearVelocityResidual_eq_factor α β).mono fun _ h ↦ h.symm)

/-- For `α < -1 / √2`, `linearVelocityResidual α β c → -∞` as `c → -∞`. -/
theorem tendsto_linearVelocityResidual_atBot_atBot {α β : ℝ} (hα : α < -(1 / Real.sqrt 2)) :
    Tendsto (linearVelocityResidual α β) atBot atBot := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hslope : α * Real.sqrt 2 + 1 < 0 := by
    have hmul := mul_lt_mul_of_pos_right hα hsq
    rw [neg_mul, one_div_mul_cancel hsq.ne'] at hmul; linarith
  have hlim : Tendsto (fun c ↦ α * (frontDensity c / (-c)) + 1) atBot (𝓝 (α * Real.sqrt 2 + 1)) :=
    (tendsto_const_nhds.mul tendsto_frontDensity_div_neg_atBot).add tendsto_const_nhds
  exact ((tendsto_neg_atBot_atTop.atTop_mul_neg hslope hlim).atBot_add tendsto_const_nhds).congr'
    ((linearVelocityResidual_eq_factor α β).mono fun _ h ↦ h.symm)

/-- Exact derivative of the matching residual at zero speed: `R_{α,β}'(0) = -(α + 1)`. -/
theorem hasDerivAt_linearVelocityResidual_zero (α β : ℝ) :
    HasDerivAt (linearVelocityResidual α β) (-(α + 1)) 0 := by
  rw [linearVelocityResidual_def]
  exact (((hasDerivAt_frontDensity_zero.const_mul α).add_const β).sub
    (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)

/-! ### 2. Sharp Invading Secant Bound `U*(c) < 1 - c / 2` (`0 < c < 2`) -/

private lemma frontDensity_lt_one_sub_half_of_lt_three_halves {c : ℝ} (hc0 : 0 < c)
    (hc32 : c < 3 / 2) : frontDensity c < 1 - c / 2 := by
  have hc2 : c < 2 := by linarith
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc2
  have hU0 : frontDensity c = U 0 := frontDensity_eq_of_profile hc2 hU
  have hUflux := ((isNormalizedMassConservingProfile_iff c U).mp hU).2.2.1
  obtain ⟨w, hw, hw_eq, hdw_eq, hw_dom⟩ := exists_invBranch_of_profile hc0 hU
  obtain ⟨s₁, hs₁_eq, hs₁_dom⟩ := invBranch_hits_one hc0 hc2 hw
  have hsub := ODE.Ioc_subset_image_saddleRisingDomain hw ⟨s₁, hs₁_dom, hs₁_eq⟩
  let V : ℝ → ℝ := ODE.phaseVelocityProfile w
  have hVx : V (1 - frontDensity c) = c * frontDensity c := by
    calc V (1 - frontDensity c) = V (w 0) := by rw [hU0, hw_eq 0 le_rfl]
      _ = deriv w 0 := ODE.phaseVelocityProfile_eq_deriv hw.sol.differentiable hw_dom
      _ = c * frontDensity c := by rw [hdw_eq 0 le_rfl, hUflux, hU0]; ring
  let lam : ℝ := (-c + Real.sqrt (c ^ 2 + 4)) / 2
  have hlam_pos : 0 < lam := by
    have : c < Real.sqrt (c ^ 2 + 4) := by rw [Real.lt_sqrt hc0.le]; nlinarith
    dsimp [lam]; linarith
  have hlam_sq : lam ^ 2 + c * lam = 1 := by
    dsimp [lam]
    have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
    nlinarith
  let E : ℝ → ℝ := fun t ↦ V t ^ 2 / 2 - lam ^ 2 * t ^ 2 / 2
  have hE_d : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt E (-c * (V t - lam * t) - t ^ 2) t := fun t ht ↦ by
    have hlam2 : HasDerivAt (fun s : ℝ ↦ lam ^ 2 * s ^ 2 / 2) (lam ^ 2 * t) t :=
      (((hasDerivAt_pow 2 t).const_mul (lam ^ 2)).div_const 2).congr_deriv
        (by norm_num; ring)
    refine ((ODE.hasDerivAt_half_sq_phaseVelocityProfile hw.sol (hsub ht)).sub hlam2).congr_deriv
      ?_
    rw [invCutoff_of_mem_Icc ⟨ht.1.le, ht.2⟩]
    linear_combination -t * hlam_sq
  have hE_lim : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [E] using ((ODE.tendsto_phaseVelocityProfile_zero hw).pow 2 |>.div_const 2).sub
      (((tendsto_const_nhds (x := lam ^ 2)).mul (hid0.pow 2)).div_const 2)
  have hE_neg : ∀ b ∈ Ioc (0 : ℝ) 1, E b < 0 := fun b hb ↦ by
    by_contra hnot; push Not at hnot
    by_cases hneg_ex : ∃ t₁ ∈ Ioo 0 b, E t₁ < 0
    · obtain ⟨t₁, ht₁, hEt₁⟩ := hneg_ex
      let T : Set ℝ := {t ∈ Icc t₁ b | 0 ≤ E t}
      have hE_cont : ContinuousOn E (Icc t₁ b) :=
        fun t ht ↦ (hE_d t ⟨ht₁.1.trans_le ht.1, ht.2.trans hb.2⟩).continuousAt.continuousWithinAt
      have hT_closed : IsClosed T := hE_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hT_bdd : BddBelow T := ⟨t₁, fun _ h ↦ h.1.1⟩
      let t₂ : ℝ := sInf T
      have ht₂_mem : t₂ ∈ T := hT_closed.csInf_mem ⟨b, right_mem_Icc.mpr ht₁.2.le, hnot⟩ hT_bdd
      have ht₁_lt : t₁ < t₂ :=
        lt_of_le_of_ne ht₂_mem.1.1 fun h ↦ by linarith [h ▸ ht₂_mem.2]
      have hE_lt : ∀ t ∈ Ioo t₁ t₂, E t < 0 := fun t ht ↦ by
        by_contra hge
        exact (csInf_le hT_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₂_mem.1.2⟩, not_lt.mp hge⟩).not_gt ht.2
      have hne : (𝓝[Ioo t₁ t₂] t₂).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₁_lt.ne]
        exact right_mem_Icc.mpr ht₁_lt.le
      have ht₂_ioc : t₂ ∈ Ioc (0 : ℝ) 1 := ⟨ht₁.1.trans ht₁_lt, ht₂_mem.1.2.trans hb.2⟩
      have hEt₂_eq : E t₂ = 0 := le_antisymm
        (le_of_tendsto ((hE_d t₂ ht₂_ioc).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioo t₁ t₂)))
          (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hE_lt t ht).le)) ht₂_mem.2
      have hVt₂_eq : V t₂ = lam * t₂ := by
        have hVp := ODE.phaseVelocityProfile_pos hw.sol.differentiable (hsub ht₂_ioc)
        dsimp [E] at hEt₂_eq; nlinarith [mul_pos hlam_pos ht₂_ioc.1]
      have hd_nn : 0 ≤ -c * (V t₂ - lam * t₂) - t₂ ^ 2 := ge_of_tendsto
        ((hasDerivAt_iff_tendsto_slope.mp (hE_d t₂ ht₂_ioc)).mono_left
          (nhdsWithin_mono t₂ fun _ (hx : _ ∈ Ioo t₁ t₂) ↦ ne_of_lt hx.2))
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
          rw [slope_def_field, hEt₂_eq, sub_zero]
          exact div_nonneg_of_nonpos (hE_lt t ht).le (sub_neg.mpr ht.2).le)
      rw [hVt₂_eq, sub_self, mul_zero, zero_sub] at hd_nn
      nlinarith [ht₂_ioc.1]
    · push Not at hneg_ex
      have hanti : AntitoneOn (fun t ↦ E t + t ^ 3 / 3) (Ioc 0 b) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 b)
          (fun t ht ↦ ((hE_d t ⟨ht.1, ht.2.trans hb.2⟩).continuousAt.add
            ((continuousAt_id.pow 3).div_const 3)).continuousWithinAt)
          (f' := fun t ↦ -c * (V t - lam * t))
          (fun t ht ↦ by
            have ht' : t ∈ Ioo 0 b := by simpa [interior_Ioc] using ht
            have hpow3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
              ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num)
            exact (((hE_d t ⟨ht'.1, ht'.2.le.trans hb.2⟩).add hpow3).congr_deriv
              (by ring)).hasDerivWithinAt)
          (fun t ht ↦ by
            have ht' : t ∈ Ioo 0 b := by simpa [interior_Ioc] using ht
            have hEt := hneg_ex t ht'
            have hVp := ODE.phaseVelocityProfile_pos hw.sol.differentiable
              (hsub ⟨ht'.1, ht'.2.le.trans hb.2⟩)
            dsimp [E] at hEt
            nlinarith [mul_pos hlam_pos ht'.1])
      have hlim3 : Tendsto (fun t ↦ E t + t ^ 3 / 3) (𝓝[>] 0) (𝓝 0) := by
        have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hE_lim.add ((hid0.pow 3).div_const 3)
      have hle : E b + b ^ 3 / 3 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim3
        (eventually_of_mem (Ioo_mem_nhdsGT hb.1) fun t ht ↦
          hanti ⟨ht.1, ht.2.le⟩ ⟨hb.1, le_rfl⟩ ht.2.le)
      have hb3 : 0 < b ^ 3 / 3 := div_pos (pow_pos hb.1 3) (by norm_num)
      linarith
  have hmem := frontDensity_mem_Ioo_of_pos hc0 hc2
  have hEb := hE_neg (1 - frontDensity c) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  dsimp [E] at hEb; rw [hVx] at hEb
  have hV_lt : c * frontDensity c < lam * (1 - frontDensity c) := by
    nlinarith [mul_pos hc0 hmem.1, mul_pos hlam_pos (sub_pos.mpr hmem.2)]
  have hsum_lt : c + lam < 2 := by
    have hsq : Real.sqrt (c ^ 2 + 4) < 4 - c := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    dsimp [lam]; linarith
  nlinarith

private lemma exists_half_barrier {c : ℝ} (hc0 : 0 < c) {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) :
    ∃ z₀ < 0, deriv U z₀ + (c / 2) * U z₀ = 0 ∧
      (∀ z ∈ Ioo z₀ 0, deriv U z + (c / 2) * U z < 0) ∧ U z₀ ≤ 1 - c ^ 2 / 4 := by
  obtain ⟨hode, hlim, hflux, hpos⟩ := (isNormalizedMassConservingProfile_iff c U).mp hU
  have htw : ∀ z ≤ 0, HasDerivAt U (deriv U z) z ∧
      HasDerivAt (deriv U) (-c * deriv U z - U z * (1 - U z)) z :=
    (isTravellingWaveODE_iff c U).mp hode
  let g : ℝ → ℝ := fun z ↦ deriv U z + (c / 2) * U z
  have hg0 : g 0 < 0 := by dsimp [g]; rw [hflux]; nlinarith [hpos 0 le_rfl]
  have hpos_ex : ∃ z₁ < 0, 0 < g z₁ := by
    by_contra hnot; push Not at hnot
    have hnp : ∀ z ≤ 0, g z ≤ 0 := fun z hz ↦
      (eq_or_lt_of_le hz).elim (fun h ↦ h ▸ hg0.le) (hnot z)
    have hanti : AntitoneOn (fun z ↦ Real.exp (c / 2 * z) * U z) (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (((continuous_const.mul continuous_id).rexp.continuousOn).mul
          (fun z hz ↦ (htw z hz).1.continuousAt.continuousWithinAt))
        (f' := fun z ↦ Real.exp (c / 2 * z) * g z)
        (fun z hz ↦ by
          have he : HasDerivAt (fun s : ℝ ↦ Real.exp (c / 2 * s))
              (Real.exp (c / 2 * z) * (c / 2)) z := by
            simpa [Function.comp_def] using
              (((hasDerivAt_id z).const_mul (c / 2)).congr_deriv (by ring)).exp
          exact ((he.mul (htw z (interior_subset hz)).1).congr_deriv
            (by dsimp [g]; ring)).hasDerivWithinAt)
        (fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hnp z (interior_subset hz)))
    have htop : Tendsto (fun z ↦ U 0 * Real.exp (-(c / 2) * z)) atBot atTop :=
      (Real.tendsto_exp_atTop.comp ((tendsto_neg_atBot_atTop.atTop_mul_const (half_pos hc0)).congr
        fun z ↦ by ring)).const_mul_atTop (hpos 0 le_rfl)
    obtain ⟨z, hz_le, hz_lt, hz_gt⟩ := ((eventually_le_atBot (0 : ℝ)).and
      ((hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
        (htop.eventually (Ioi_mem_atTop (2 : ℝ))))).exists
    have hineq := hanti hz_le le_rfl hz_le
    simp only [mul_zero, Real.exp_zero, one_mul] at hineq
    have h1 := mul_le_mul_of_nonneg_right hineq (Real.exp_pos (-(c / 2) * z)).le
    rw [mul_right_comm, ← Real.exp_add, show c / 2 * z + -(c / 2) * z = 0 by ring,
      Real.exp_zero, one_mul] at h1
    linarith
  obtain ⟨z₁, hz₁_neg, hgz₁⟩ := hpos_ex
  have hg_d : ∀ z ≤ 0, HasDerivAt g (-(c / 2) * deriv U z - U z * (1 - U z)) z := fun z hz ↦
    ((htw z hz).2.add ((htw z hz).1.const_mul (c / 2))).congr_deriv (by ring)
  let S : Set ℝ := {z ∈ Icc z₁ 0 | 0 ≤ g z}
  have hg_cont : ContinuousOn g (Icc z₁ 0) :=
    fun z hz ↦ (hg_d z hz.2).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S := ⟨0, fun _ h ↦ h.1.2⟩
  let z₀ : ℝ := sSup S
  have hz₀_mem : z₀ ∈ S := hS_closed.csSup_mem ⟨z₁, left_mem_Icc.mpr hz₁_neg.le, hgz₁.le⟩ hS_bdd
  have hz₀_lt : z₀ < 0 := lt_of_le_of_ne hz₀_mem.1.2 fun h ↦ not_le_of_gt hg0 (h ▸ hz₀_mem.2)
  have hneg : ∀ z ∈ Ioo z₀ 0, g z < 0 := fun z hz ↦ by
    by_contra hge
    exact (le_csSup hS_bdd ⟨⟨hz₀_mem.1.1.trans hz.1.le, hz.2.le⟩, not_lt.mp hge⟩).not_gt hz.1
  have hne : (𝓝[Ioo z₀ 0] z₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hz₀_lt.ne]
    exact left_mem_Icc.mpr hz₀_lt.le
  have hgz₀ : g z₀ = 0 := le_antisymm
    (le_of_tendsto ((hg_d z₀ hz₀_lt.le).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo z₀ 0)))
      (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (hneg z hz).le)) hz₀_mem.2
  have hdg₀ : -(c / 2) * deriv U z₀ - U z₀ * (1 - U z₀) ≤ 0 := le_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp (hg_d z₀ hz₀_lt.le)).mono_left
      (nhdsWithin_mono z₀ fun _ (hx : _ ∈ Ioo z₀ 0) ↦ ne_of_gt hx.1))
    (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
      rw [slope_def_field, hgz₀, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hneg z hz).le (sub_pos.mpr hz.1).le)
  have hdU₀ : deriv U z₀ = -(c / 2) * U z₀ := by dsimp [g] at hgz₀; linarith
  rw [hdU₀] at hdg₀
  exact ⟨z₀, hz₀_lt, hgz₀, hneg, by nlinarith [hpos z₀ hz₀_lt.le]⟩

private lemma frontDensity_lt_one_sub_half_of_sqrt_two_le {c : ℝ} (hc_ge : Real.sqrt 2 ≤ c)
    (hc2 : c < 2) : frontDensity c < 1 - c / 2 := by
  have hc0 : 0 < c := (Real.sqrt_pos.mpr two_pos).trans_le hc_ge
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc2
  rw [frontDensity_eq_of_profile hc2 hU]
  obtain ⟨hode, _, hflux, hpos⟩ := (isNormalizedMassConservingProfile_iff c U).mp hU
  have htw : ∀ z ≤ 0, HasDerivAt U (deriv U z) z ∧
      HasDerivAt (deriv U) (-c * deriv U z - U z * (1 - U z)) z :=
    (isTravellingWaveODE_iff c U).mp hode
  obtain ⟨z₀, hz₀_neg, hgz₀, hneg, hUz₀_le⟩ := exists_half_barrier hc0 hU
  let ω : ℝ := Real.sqrt (1 - c ^ 2 / 4)
  have hωsq : ω ^ 2 = 1 - c ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hω : 0 < ω := Real.sqrt_pos.mpr (by nlinarith)
  let r : ℝ → ℝ := fun z ↦ -deriv U z / U z
  have hr_d : ∀ z ≤ 0, HasDerivAt r ((r z - c / 2) ^ 2 + ω ^ 2 - U z) z := fun z hz ↦ by
    have hUz : 0 < U z := hpos z hz
    refine ((htw z hz).2.neg.div (htw z hz).1 hUz.ne').congr_deriv ?_
    dsimp [r]; rw [hωsq]; field_simp [hUz.ne']; ring
  let F : ℝ → ℝ := fun z ↦ Real.log (U z) + c / (2 * ω) * Real.arctan ((r z - c / 2) / ω)
  have hF_d : ∀ z ≤ 0, HasDerivAt F
      (-r z + c / 2 * (1 - U z / ((r z - c / 2) ^ 2 + ω ^ 2))) z := fun z hz ↦ by
    have hUz : 0 < U z := hpos z hz
    have hden : 0 < (r z - c / 2) ^ 2 + ω ^ 2 := by positivity
    have harg : HasDerivAt (fun s ↦ (r s - c / 2) / ω)
        (((r z - c / 2) ^ 2 + ω ^ 2 - U z) / ω) z :=
      ((hr_d z hz).sub_const (c / 2)).div_const ω
    have hlog : HasDerivAt (fun s ↦ Real.log (U s)) (deriv U z / U z) z :=
      (htw z hz).1.log hUz.ne'
    have harc := (Real.hasDerivAt_arctan ((r z - c / 2) / ω)).comp z harg
    refine (hlog.add (harc.const_mul (c / (2 * ω)))).congr_deriv ?_
    dsimp [r]; field_simp [hUz.ne', hω.ne', hden.ne']; ring
  have hF_anti : StrictAntiOn F (Icc z₀ 0) := strictAntiOn_of_deriv_neg (convex_Icc z₀ 0)
    (fun z hz ↦ (hF_d z hz.2).continuousAt.continuousWithinAt) fun z hz ↦ by
      rw [interior_Icc] at hz
      rw [(hF_d z hz.2.le).deriv]
      have hUz : 0 < U z := hpos z hz.2.le
      have hden : 0 < (r z - c / 2) ^ 2 + ω ^ 2 := by positivity
      have hr_gt : c / 2 < r z := by
        have := hneg z hz; dsimp [r]; rw [lt_div_iff₀ hUz]; linarith
      have hfrac : 0 < U z / ((r z - c / 2) ^ 2 + ω ^ 2) := div_pos hUz hden
      nlinarith
  have hF_lt := hF_anti (left_mem_Icc.mpr hz₀_neg.le) (right_mem_Icc.mpr hz₀_neg.le) hz₀_neg
  have hr₀ : r z₀ = c / 2 := by
    dsimp [r]; rw [div_eq_iff (hpos z₀ hz₀_neg.le).ne']; linarith
  have hr0 : r 0 = c := by
    dsimp [r]; rw [hflux, div_eq_iff (hpos 0 le_rfl).ne']; ring
  have hFz₀ : F z₀ = Real.log (U z₀) := by dsimp [F]; rw [hr₀]; simp
  have hF0 : F 0 = Real.log (U 0) + c / (2 * ω) * Real.arctan (c / (2 * ω)) := by
    dsimp [F]; rw [hr0]; congr 3; ring
  rw [hFz₀, hF0] at hF_lt
  have hratio_ge : 1 ≤ c / (2 * ω) := by
    rw [one_le_div (by positivity)]
    have hsq : (2 * ω) ^ 2 ≤ c ^ 2 := by
      have hc2_ge : 2 ≤ c ^ 2 := by
        have := mul_self_le_mul_self (Real.sqrt_nonneg 2) hc_ge
        rw [Real.mul_self_sqrt two_pos.le] at this; nlinarith
      nlinarith [hωsq]
    nlinarith
  have harg_gt : (3 : ℝ) / 4 < c / (2 * ω) * Real.arctan (c / (2 * ω)) := by
    have harc_ge : Real.pi / 4 ≤ Real.arctan (c / (2 * ω)) := by
      rw [← Real.arctan_one]; exact Real.arctan_mono hratio_ge
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [Real.pi_pos]
  have hexp_gt : (2 : ℝ) < Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have hexp_mul : 2 * U 0 < U z₀ := by
    have hlog_lt : Real.log (2 * U 0) < Real.log (U z₀) := by
      have hlog2 : Real.log 2 < c / (2 * ω) * Real.arctan (c / (2 * ω)) :=
        (Real.log_lt_iff_lt_exp two_pos).mpr (hexp_gt.trans (Real.exp_lt_exp.mpr harg_gt))
      rw [Real.log_mul two_pos.ne' (hpos 0 le_rfl).ne']; linarith
    exact (Real.log_lt_log_iff (by linarith [hpos 0 le_rfl]) (hpos z₀ hz₀_neg.le)).mp hlog_lt
  nlinarith

/-- **Sharp invading secant bound** (Section 3 & Section 5): for every invading wave speed
`0 < c < 2`, the front-density curve lies strictly below the secant line connecting `(0, 1)` to
`(2, 0)`: `U*(c) < 1 - c / 2`. -/
theorem frontDensity_lt_one_sub_half {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    frontDensity c < 1 - c / 2 := by
  by_cases h : c < 3 / 2
  · exact frontDensity_lt_one_sub_half_of_lt_three_halves hc0 h
  · push Not at h
    have hsq : Real.sqrt 2 ≤ c := by
      have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    exact frontDensity_lt_one_sub_half_of_sqrt_two_le hsq hc2

/-! ### 3. Analytical Region Boundaries and Single-Wave Regimes -/

private lemma frontDensity_pos {c : ℝ} (hc : c < 2) : 0 < frontDensity c :=
  bijOn_frontDensity.mapsTo hc

private lemma exists_root_Ioo_of_pos_neg {α β a b : ℝ} (hab : a < b) (hb : b < 2)
    (ha : 0 < linearVelocityResidual α β a) (hb_neg : linearVelocityResidual α β b < 0) :
    ∃ c ∈ Ioo a b, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hab.le
    ((continuousOn_linearVelocityResidual α β).mono fun _ ht ↦ ht.2.trans_lt hb)
    ⟨hb_neg.le, ha.le⟩
  have hca : a < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by rw [← h] at hc_eq; linarith
  have hcb : c < b := lt_of_le_of_ne hc_mem.2 fun h ↦ by rw [h] at hc_eq; linarith
  exact ⟨c, ⟨hca, hcb⟩, (exists_isMassConservingTW_linear_iff α β c).mpr ⟨hcb.trans hb, hc_eq⟩⟩

private lemma exists_root_Ioo_of_neg_pos {α β a b : ℝ} (hab : a < b) (hb : b < 2)
    (ha_neg : linearVelocityResidual α β a < 0) (hb_pos : 0 < linearVelocityResidual α β b) :
    ∃ c ∈ Ioo a b, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hab.le
    ((continuousOn_linearVelocityResidual α β).mono fun _ ht ↦ ht.2.trans_lt hb)
    ⟨ha_neg.le, hb_pos.le⟩
  have hca : a < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by rw [← h] at hc_eq; linarith
  have hcb : c < b := lt_of_le_of_ne hc_mem.2 fun h ↦ by rw [h] at hc_eq; linarith
  exact ⟨c, ⟨hca, hcb⟩, (exists_isMassConservingTW_linear_iff α β c).mpr ⟨hcb.trans hb, hc_eq⟩⟩

/-- **Non-existence region** (Section 3, Fig. 6): whenever `α ≥ -1 / √2` and `β ≥ 2`, no
mass-conserving travelling wave exists for any speed `c`. -/
theorem not_exists_isMassConservingTW_linear_of_ge {α β : ℝ} (hα : -(1 / Real.sqrt 2) ≤ α)
    (hβ : 2 ≤ β) (c : ℝ) : ¬ ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  intro h
  obtain ⟨hc, hres⟩ := (exists_isMassConservingTW_linear_iff α β c).mp h
  rw [linearVelocityResidual_apply] at hres
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hpos : 0 < frontDensity c := frontDensity_pos hc
  have hlt := frontDensity_lt_sqrt_two_mul_two_sub hc
  have h1 : -(1 / Real.sqrt 2) * frontDensity c ≤ α * frontDensity c :=
    mul_le_mul_of_nonneg_right hα hpos.le
  have h2 : c - 2 < -(1 / Real.sqrt 2) * frontDensity c := by
    have hmul := mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hsq)
    rw [← mul_assoc, one_div_mul_cancel hsq.ne', one_mul] at hmul; linarith
  linarith

/-- Contrapositive boundary bound: if `β ≥ 2` and a travelling wave exists, then `α < -1 / √2`. -/
theorem lt_neg_inv_sqrt_two_of_exists_tw_of_two_le {α β c : ℝ} (hβ : 2 ≤ β)
    (h : ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U) : α < -(1 / Real.sqrt 2) :=
  lt_of_not_ge fun hα ↦ not_exists_isMassConservingTW_linear_of_ge hα hβ c h

/-- For `α ≥ 0`, the matching residual `linearVelocityResidual α β` is strictly anti-monotone on
`(-∞, 2)`. -/
theorem strictAntiOn_linearVelocityResidual_of_nonneg {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    StrictAntiOn (linearVelocityResidual α β) (Iio 2) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  simp only [linearVelocityResidual_apply]
  have hfd := strictAntiOn_frontDensity hc₁ hc₂ hlt
  nlinarith

/-- **Unique travelling-wave speed for `α ≥ 0`, `β < 2`** (Sections 3 & 4.2, Fig. 6): there is a
unique wave speed `c` admitting a mass-conserving travelling wave. -/
theorem existsUnique_tw_speed_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : β < 2) :
    ∃! c, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  have hα_gt : -(1 / Real.sqrt 2) < α := lt_of_lt_of_le
    (neg_lt_zero.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr two_pos))) hα
  obtain ⟨c₂, hc₂_lt2, hRc₂⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((tendsto_linearVelocityResidual_two_left α β).eventually
      (Iio_mem_nhds (sub_neg.mpr hβ)))).exists
  obtain ⟨c₁, hc₁_lt, hRc₁⟩ := ((eventually_lt_atBot c₂).and
    ((tendsto_linearVelocityResidual_atBot_atTop hα_gt).eventually (Ioi_mem_atTop (0 : ℝ)))).exists
  obtain ⟨c, _, hc_ex⟩ := exists_root_Ioo_of_pos_neg hc₁_lt hc₂_lt2 hRc₁ hRc₂
  refine ⟨c, hc_ex, fun c' hc' ↦ ?_⟩
  obtain ⟨hc_lt2, hRc⟩ := (exists_isMassConservingTW_linear_iff α β c).mp hc_ex
  obtain ⟨hc'_lt2, hRc'⟩ := (exists_isMassConservingTW_linear_iff α β c').mp hc'
  exact (strictAntiOn_linearVelocityResidual_of_nonneg hα β).injOn hc'_lt2 hc_lt2
    (hRc'.trans hRc.symm)

/-- Sign classification of the unique wave speed for `α ≥ 0` (Section 3, Fig. 6). -/
theorem tw_speed_sign_of_nonneg {α β c : ℝ} (hα : 0 ≤ α)
    (h : ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U) :
    (0 < c ↔ 0 < α + β) ∧ (c = 0 ↔ α + β = 0) ∧ (c < 0 ↔ α + β < 0) := by
  obtain ⟨hc2, hRc⟩ := (exists_isMassConservingTW_linear_iff α β c).mp h
  have hanti := strictAntiOn_linearVelocityResidual_of_nonneg hα β
  have h0 : linearVelocityResidual α β 0 = α + β := linearVelocityResidual_zero α β
  refine ⟨⟨fun hc ↦ ?_, fun hsum ↦ ?_⟩, ⟨fun hc ↦ ?_, fun hsum ↦ ?_⟩,
    ⟨fun hc ↦ ?_, fun hsum ↦ ?_⟩⟩
  · linarith [hanti (show (0 : ℝ) ∈ Iio 2 from two_pos) hc2 hc]
  · exact lt_of_not_ge fun hle ↦ by
      have := hanti.antitoneOn hc2 (show (0 : ℝ) ∈ Iio 2 from two_pos) hle; linarith
  · rw [hc, h0] at hRc; exact hRc
  · exact hanti.injOn hc2 (show (0 : ℝ) ∈ Iio 2 from two_pos) (by rw [hRc, h0, hsum])
  · linarith [hanti hc2 (show (0 : ℝ) ∈ Iio 2 from two_pos) hc]
  · exact lt_of_not_ge fun hge ↦ by
      have := hanti.antitoneOn (show (0 : ℝ) ∈ Iio 2 from two_pos) hc2 hge; linarith

/-- Existence of an invading travelling wave (`0 < c < 2`) whenever `β < 2` and `α + β > 0`. -/
theorem exists_invading_tw_of_lt_two {α β : ℝ} (hβ : β < 2) (hsum : 0 < α + β) :
    ∃ c ∈ Ioo (0 : ℝ) 2, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  obtain ⟨c₂, hc₂_mem, hRc₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT two_pos)).and
    ((tendsto_linearVelocityResidual_two_left α β).eventually
      (Iio_mem_nhds (sub_neg.mpr hβ)))).exists
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_pos_neg hc₂_mem.1 hc₂_mem.2
    (by rw [linearVelocityResidual_zero]; exact hsum) hRc₂
  exact ⟨c, ⟨hc_mem.1, hc_mem.2.trans hc₂_mem.2⟩, hU⟩

/-- Existence of a receding travelling wave (`c < 0`) whenever `α > -1 / √2` and `α + β < 0`. -/
theorem exists_receding_tw_of_gt_neg_inv_sqrt_two {α β : ℝ} (hα : -(1 / Real.sqrt 2) < α)
    (hsum : α + β < 0) :
    ∃ c < 0, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  obtain ⟨c₁, hc₁_neg, hRc₁⟩ := ((eventually_lt_atBot (0 : ℝ)).and
    ((tendsto_linearVelocityResidual_atBot_atTop hα).eventually (Ioi_mem_atTop (0 : ℝ)))).exists
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_pos_neg hc₁_neg two_pos hRc₁
    (by rw [linearVelocityResidual_zero]; exact hsum)
  exact ⟨c, hc_mem.2, hU⟩

/-- Existence of a receding travelling wave (`c < 0`) whenever `α < -1 / √2` and `α + β > 0`. -/
theorem exists_receding_tw_of_lt_neg_inv_sqrt_two {α β : ℝ} (hα : α < -(1 / Real.sqrt 2))
    (hsum : 0 < α + β) :
    ∃ c < 0, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  obtain ⟨c₁, hc₁_neg, hRc₁⟩ := ((eventually_lt_atBot (0 : ℝ)).and
    ((tendsto_linearVelocityResidual_atBot_atBot hα).eventually (Iio_mem_atBot (0 : ℝ)))).exists
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_neg_pos hc₁_neg two_pos hRc₁
    (by rw [linearVelocityResidual_zero]; exact hsum)
  exact ⟨c, hc_mem.2, hU⟩

/-- Existence of an invading travelling wave (`0 < c < 2`) whenever `β > 2` and `α + β < 0`. -/
theorem exists_invading_tw_of_two_lt {α β : ℝ} (hβ : 2 < β) (hsum : α + β < 0) :
    ∃ c ∈ Ioo (0 : ℝ) 2, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U := by
  obtain ⟨c₂, hc₂_mem, hRc₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT two_pos)).and
    ((tendsto_linearVelocityResidual_two_left α β).eventually
      (Ioi_mem_nhds (sub_pos.mpr hβ)))).exists
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_neg_pos hc₂_mem.1 hc₂_mem.2
    (by rw [linearVelocityResidual_zero]; exact hsum) hRc₂
  exact ⟨c, ⟨hc_mem.1, hc_mem.2.trans hc₂_mem.2⟩, hU⟩

/-! ### 4. Multi-Wave Coexistence and Concrete Paper Parameter Sets -/

private lemma exists_neg_pos_of_hasDerivAt_neg {f : ℝ → ℝ} {d a : ℝ} (hf0 : f 0 = 0)
    (hd : HasDerivAt f d 0) (hd_neg : d < 0) (ha : a < 0) : ∃ c ∈ Ioo a 0, 0 < f c := by
  have hslope := ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Iio 0) ↦ ne_of_lt hx)).eventually (Iio_mem_nhds hd_neg)
  obtain ⟨c, hc_mem, hc_sl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and hslope).exists
  rw [zero_add, hf0, sub_zero, smul_eq_mul, inv_mul_eq_div, div_neg_iff] at hc_sl
  exact ⟨c, hc_mem, (hc_sl.resolve_right fun h ↦ hc_mem.2.not_gt h.2).1⟩

private lemma exists_pos_pos_of_hasDerivAt_pos {f : ℝ → ℝ} {d b : ℝ} (hf0 : f 0 = 0)
    (hd : HasDerivAt f d 0) (hd_pos : 0 < d) (hb : 0 < b) : ∃ c ∈ Ioo 0 b, 0 < f c := by
  have hslope := ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi 0) ↦ ne_of_gt hx)).eventually (Ioi_mem_nhds hd_pos)
  obtain ⟨c, hc_mem, hc_sl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and hslope).exists
  rw [zero_add, hf0, sub_zero, smul_eq_mul, inv_mul_eq_div, div_pos_iff] at hc_sl
  exact ⟨c, hc_mem, (hc_sl.resolve_right fun h ↦ hc_mem.1.not_gt h.2).1⟩

/-- **Coexistence of one receding and one invading wave** (Section 3, Fig. 5c, Section 4.3):
whenever `α < -1 / √2`, `β < 2`, and `α + β > 0`, both a receding wave (`c₁ < 0`) and an
invading wave (`0 < c₂ < 2`) exist. -/
theorem exists_receding_and_invading_tw {α β : ℝ} (hα : α < -(1 / Real.sqrt 2)) (hβ : β < 2)
    (hsum : 0 < α + β) :
    (∃ c₁ < 0, ∃ U, IsMassConservingTW c₁ (linearBoundaryVelocity α β) U) ∧
      (∃ c₂ ∈ Ioo (0 : ℝ) 2, ∃ U, IsMassConservingTW c₂ (linearBoundaryVelocity α β) U) :=
  ⟨exists_receding_tw_of_lt_neg_inv_sqrt_two hα hsum, exists_invading_tw_of_lt_two hβ hsum⟩

/-- **Coexistence of two distinct receding waves** (Section 3, Fig. 6 & Section 4.4): for every
`-1 < α < -1 / √2`, there is `δ > 0` such that every `β ∈ (-α - δ, -α)` admits two distinct
receding travelling waves `c₁ < c₂ < 0`. -/
theorem exists_two_receding_tw_of_mem_Ioo {α : ℝ} (hα1 : -1 < α) (hα2 : α < -(1 / Real.sqrt 2)) :
    ∃ δ > 0, ∀ β ∈ Ioo (-α - δ) (-α),
      ∃ c₁ < 0, ∃ c₂ < 0, c₁ < c₂ ∧
        (∃ U, IsMassConservingTW c₁ (linearBoundaryVelocity α β) U) ∧
        (∃ U, IsMassConservingTW c₂ (linearBoundaryVelocity α β) U) := by
  obtain ⟨c₀, hc₀_mem, hRc₀⟩ := exists_neg_pos_of_hasDerivAt_neg
    (by simp) (hasDerivAt_linearVelocityResidual_zero α (-α))
    (by linarith) (by norm_num : (-1 : ℝ) < 0)
  refine ⟨linearVelocityResidual α (-α) c₀, hRc₀, fun β hβ ↦ ?_⟩
  have hRc₀_β : 0 < linearVelocityResidual α β c₀ := by
    have h1 := hβ.1
    simp only [linearVelocityResidual_apply] at h1 ⊢; linarith
  have hR0_β : linearVelocityResidual α β 0 < 0 := by
    rw [linearVelocityResidual_zero]; linarith [hβ.2]
  obtain ⟨cL, hcL_lt, hRcL⟩ := ((eventually_lt_atBot c₀).and
    ((tendsto_linearVelocityResidual_atBot_atBot hα2).eventually (Iio_mem_atBot (0 : ℝ)))).exists
  obtain ⟨c₁, hc₁_mem, hU₁⟩ := exists_root_Ioo_of_neg_pos hcL_lt (hc₀_mem.2.trans two_pos)
    hRcL hRc₀_β
  obtain ⟨c₂, hc₂_mem, hU₂⟩ := exists_root_Ioo_of_pos_neg hc₀_mem.2 two_pos hRc₀_β hR0_β
  exact ⟨c₁, hc₁_mem.2.trans hc₀_mem.2, c₂, hc₂_mem.2, hc₁_mem.2.trans hc₂_mem.1, hU₁, hU₂⟩

/-- **Coexistence of two distinct invading waves** (Section 3, Fig. 6 & Section 4.3): for every
`-2 < α < -1`, there is `δ > 0` such that every `β ∈ (-α - δ, -α)` admits two distinct invading
travelling waves `0 < c₁ < c₂ < 2`. -/
theorem exists_two_invading_tw_of_mem_Ioo {α : ℝ} (hα2 : -2 < α) (hα1 : α < -1) :
    ∃ δ > 0, ∀ β ∈ Ioo (-α - δ) (-α),
      ∃ c₁ ∈ Ioo (0 : ℝ) 2, ∃ c₂ ∈ Ioo (0 : ℝ) 2, c₁ < c₂ ∧
        (∃ U, IsMassConservingTW c₁ (linearBoundaryVelocity α β) U) ∧
        (∃ U, IsMassConservingTW c₂ (linearBoundaryVelocity α β) U) := by
  obtain ⟨c₀, hc₀_mem, hRc₀⟩ := exists_pos_pos_of_hasDerivAt_pos
    (by simp) (hasDerivAt_linearVelocityResidual_zero α (-α))
    (by linarith) two_pos
  refine ⟨linearVelocityResidual α (-α) c₀, hRc₀, fun β hβ ↦ ?_⟩
  have hRc₀_β : 0 < linearVelocityResidual α β c₀ := by
    have h1 := hβ.1
    simp only [linearVelocityResidual_apply] at h1 ⊢; linarith
  have hR0_β : linearVelocityResidual α β 0 < 0 := by
    rw [linearVelocityResidual_zero]; linarith [hβ.2]
  have hβ2 : β < 2 := by linarith [hβ.2]
  obtain ⟨cR, hcR_mem, hRcR⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hc₀_mem.2)).and
    ((tendsto_linearVelocityResidual_two_left α β).eventually
      (Iio_mem_nhds (sub_neg.mpr hβ2)))).exists
  obtain ⟨c₁, hc₁_mem, hU₁⟩ := exists_root_Ioo_of_neg_pos hc₀_mem.1 hc₀_mem.2 hR0_β hRc₀_β
  obtain ⟨c₂, hc₂_mem, hU₂⟩ := exists_root_Ioo_of_pos_neg hcR_mem.1 hcR_mem.2 hRc₀_β hRcR
  exact ⟨c₁, ⟨hc₁_mem.1, hc₁_mem.2.trans hc₀_mem.2⟩,
    c₂, ⟨hc₀_mem.1.trans hc₂_mem.1, hc₂_mem.2.trans hcR_mem.2⟩,
    hc₁_mem.2.trans hc₂_mem.1, hU₁, hU₂⟩

/-- Concrete parameter set from Section 3 (Fig. 5a): `(α, β) = (0.5, 1)` admits a unique
travelling-wave speed, which is invading (`0 < c < 2`). -/
theorem fig5a_unique_invading_tw :
    (∃! c, ∃ U, IsMassConservingTW c (linearBoundaryVelocity 0.5 1) U) ∧
      ∀ c, (∃ U, IsMassConservingTW c (linearBoundaryVelocity 0.5 1) U) → c ∈ Ioo (0 : ℝ) 2 := by
  refine ⟨existsUnique_tw_speed_of_nonneg (by norm_num) (by norm_num), fun c hc ↦ ?_⟩
  exact ⟨(tw_speed_sign_of_nonneg (by norm_num) hc).1.mpr (by norm_num),
    ((exists_isMassConservingTW_linear_iff _ _ c).mp hc).1⟩

/-- Concrete parameter set from Section 3 (Fig. 5b): `(α, β) = (-0.3, -0.2)` admits a receding
travelling wave (`c < 0`). -/
theorem fig5b_exists_receding_tw :
    ∃ c < 0, ∃ U, IsMassConservingTW c (linearBoundaryVelocity (-0.3) (-0.2)) U := by
  refine exists_receding_tw_of_gt_neg_inv_sqrt_two ?_ (by norm_num)
  rw [neg_lt_neg_iff, lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)]
  have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  linarith

/-- Concrete parameter set from Section 3 (Fig. 5c): `(α, β) = (-1.4, 1.5)` admits both a
receding travelling wave (`c₁ < 0`) and an invading travelling wave (`0 < c₂ < 2`). -/
theorem fig5c_exists_receding_and_invading_tw :
    (∃ c₁ < 0, ∃ U, IsMassConservingTW c₁ (linearBoundaryVelocity (-1.4) 1.5) U) ∧
      (∃ c₂ ∈ Ioo (0 : ℝ) 2, ∃ U, IsMassConservingTW c₂ (linearBoundaryVelocity (-1.4) 1.5) U) := by
  refine exists_receding_and_invading_tw ?_ (by norm_num) (by norm_num)
  rw [neg_lt_neg_iff, div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)]
  have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

/-- Concrete parameter set from Section 4.4 (Fig. 9a): `(α, β) = (-1, 2.5)` admits a receding
travelling wave (`c < 0`). -/
theorem fig9a_exists_receding_tw :
    ∃ c < 0, ∃ U, IsMassConservingTW c (linearBoundaryVelocity (-1) 2.5) U := by
  refine exists_receding_tw_of_lt_neg_inv_sqrt_two ?_ (by norm_num)
  rw [neg_lt_neg_iff, div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)]
  have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

/-- Concrete parameter set from Section 4.4 (Fig. 9c): `(α, β) = (-2.1, 2.05)` admits an invading
travelling wave (`0 < c < 2`). -/
theorem fig9c_exists_invading_tw :
    ∃ c ∈ Ioo (0 : ℝ) 2, ∃ U, IsMassConservingTW c (linearBoundaryVelocity (-2.1) 2.05) U :=
  exists_invading_tw_of_two_lt (by norm_num) (by norm_num)

/-- Erratum witness for Section 4.3 prose (`α = 2, β = 1.6` instead of Fig. 8's
`α = -2, β = 1.6`): `(α, β) = (2, 1.6)` admits a unique travelling-wave speed, so two distinct
travelling waves cannot coexist at `(2, 1.6)`. -/
theorem sec43_alpha_two_beta_one_point_six_unique_tw :
    ∃! c, ∃ U, IsMassConservingTW c (linearBoundaryVelocity 2 1.6) U :=
  existsUnique_tw_speed_of_nonneg (by norm_num) (by norm_num)

/-! ### 5. Complete Bifurcation Classification Along `α = -β` (Section 5, Fig. 10) -/

/-- Along `β = -α`, no invading travelling wave (`c > 0`) exists when `α ≥ -1`. -/
theorem not_exists_invading_tw_steadyLine_of_ge_neg_one {α : ℝ} (hα : -1 ≤ α) {c : ℝ}
    (hc : 0 < c) : ¬ ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U := by
  intro h
  obtain ⟨hc2, hres⟩ := (exists_isMassConservingTW_linear_iff α (-α) c).mp h
  rw [linearVelocityResidual_apply] at hres
  have hlt1 := (frontDensity_mem_Ioo_of_pos hc hc2).2
  have htan := one_sub_lt_frontDensity hc2 hc.ne'
  nlinarith

/-- Along `β = -α`, no receding travelling wave (`c < 0`) exists when `α ≤ -1`. -/
theorem not_exists_receding_tw_steadyLine_of_le_neg_one {α : ℝ} (hα : α ≤ -1) {c : ℝ}
    (hc : c < 0) : ¬ ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U := by
  intro h
  obtain ⟨hc2, hres⟩ := (exists_isMassConservingTW_linear_iff α (-α) c).mp h
  rw [linearVelocityResidual_apply] at hres
  have hgt1 := one_lt_frontDensity_of_neg hc
  have htan := one_sub_lt_frontDensity hc2 hc.ne
  nlinarith

/-- Along `β = -α`, when `α ≥ -1 / √2`, `c = 0` is the unique travelling-wave speed. -/
theorem tw_speed_eq_zero_of_steadyLine_ge_neg_inv_sqrt_two {α : ℝ} (hα : -(1 / Real.sqrt 2) ≤ α)
    {c : ℝ} (h : ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U) : c = 0 := by
  have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hα_ge : -1 ≤ α := by
    have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one (Real.sqrt_pos.mpr two_pos)]; exact hsq
    linarith
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · exfalso
    obtain ⟨_, hres⟩ := (exists_isMassConservingTW_linear_iff α (-α) c).mp h
    rw [linearVelocityResidual_apply] at hres
    have hgt1 := one_lt_frontDensity_of_neg hc_neg
    have hhi := frontDensity_lt_one_add_sqrt_two_mul_neg hc_neg
    have h1 : -(1 / Real.sqrt 2) * (frontDensity c - 1) ≤ α * (frontDensity c - 1) :=
      mul_le_mul_of_nonneg_right hα (sub_pos.mpr hgt1).le
    have h2 : c < -(1 / Real.sqrt 2) * (frontDensity c - 1) := by
      have hmul := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr hhi)
        (one_div_pos.mpr (Real.sqrt_pos.mpr two_pos))
      rw [← mul_assoc, one_div_mul_cancel (Real.sqrt_pos.mpr two_pos).ne', one_mul] at hmul
      linarith
    linarith
  · rfl
  · exact absurd h (not_exists_invading_tw_steadyLine_of_ge_neg_one hα_ge hc_pos)

/-- Along `β = -α`, at the transcritical bifurcation point `α = -1`, `c = 0` is the unique
travelling-wave speed. -/
theorem tw_speed_eq_zero_of_steadyLine_neg_one {c : ℝ}
    (h : ∃ U, IsMassConservingTW c (linearBoundaryVelocity (-1) 1) U) : c = 0 := by
  have h' : ∃ U, IsMassConservingTW c (linearBoundaryVelocity (-1) (-(-1 : ℝ))) U := by
    simpa using h
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · exact absurd h' (not_exists_receding_tw_steadyLine_of_le_neg_one le_rfl hc_neg)
  · rfl
  · exact absurd h' (not_exists_invading_tw_steadyLine_of_ge_neg_one le_rfl hc_pos)

/-- Along `β = -α`, when `α ≤ -2`, `c = 0` is the unique travelling-wave speed. -/
theorem tw_speed_eq_zero_of_steadyLine_le_neg_two {α : ℝ} (hα : α ≤ -2) {c : ℝ}
    (h : ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U) : c = 0 := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · exact absurd h (not_exists_receding_tw_steadyLine_of_le_neg_one (by linarith) hc_neg)
  · rfl
  · exfalso
    obtain ⟨hc2, hres⟩ := (exists_isMassConservingTW_linear_iff α (-α) c).mp h
    rw [linearVelocityResidual_apply] at hres
    have hhalf := frontDensity_lt_one_sub_half hc_pos hc2
    nlinarith

/-- Along `β = -α`, for every `-1 < α < -1 / √2`, a receding travelling wave (`c < 0`) exists. -/
theorem exists_receding_tw_steadyLine {α : ℝ} (hα1 : -1 < α) (hα2 : α < -(1 / Real.sqrt 2)) :
    ∃ c < 0, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U := by
  obtain ⟨c₀, hc₀_mem, hRc₀⟩ := exists_neg_pos_of_hasDerivAt_neg
    (by simp) (hasDerivAt_linearVelocityResidual_zero α (-α))
    (by linarith) (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨cL, hcL_lt, hRcL⟩ := ((eventually_lt_atBot c₀).and
    ((tendsto_linearVelocityResidual_atBot_atBot hα2).eventually (Iio_mem_atBot (0 : ℝ)))).exists
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_neg_pos hcL_lt (hc₀_mem.2.trans two_pos) hRcL hRc₀
  exact ⟨c, hc_mem.2.trans hc₀_mem.2, hU⟩

/-- Along `β = -α`, for every `-2 < α < -1`, an invading travelling wave (`0 < c < 2`) exists. -/
theorem exists_invading_tw_steadyLine {α : ℝ} (hα2 : -2 < α) (hα1 : α < -1) :
    ∃ c ∈ Ioo (0 : ℝ) 2, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U := by
  obtain ⟨c₀, hc₀_mem, hRc₀⟩ := exists_pos_pos_of_hasDerivAt_pos
    (by simp) (hasDerivAt_linearVelocityResidual_zero α (-α))
    (by linarith) two_pos
  obtain ⟨cR, hcR_mem, hRcR⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hc₀_mem.2)).and
    ((tendsto_linearVelocityResidual_two_left α (-α)).eventually
      (Iio_mem_nhds (by linarith : -α - 2 < 0)))).exists
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_pos_neg hcR_mem.1 hcR_mem.2 hRc₀ hRcR
  exact ⟨c, ⟨hc₀_mem.1.trans hc_mem.1, hc_mem.2.trans hcR_mem.2⟩, hU⟩

/-- Along `β = -α`, the non-trivial receding branch collides with `c = 0` as `α → (-1)⁺`. -/
theorem steadyLine_receding_approaches_zero :
    ∀ ε > 0, ∃ δ > 0, ∀ α ∈ Ioo (-1 : ℝ) (-1 + δ),
      ∃ c ∈ Ioo (-ε) 0, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U := by
  intro ε hε
  have hneg : -ε < 0 := neg_lt_zero.mpr hε
  have hu : 0 < frontDensity (-ε) - 1 := sub_pos.mpr (one_lt_frontDensity_of_neg hneg)
  have hd : 0 < frontDensity (-ε) - 1 + (-ε) := by
    linarith [one_sub_lt_frontDensity (hneg.trans two_pos) hneg.ne]
  refine ⟨(frontDensity (-ε) - 1 + (-ε)) / (frontDensity (-ε) - 1), div_pos hd hu, fun α hα ↦ ?_⟩
  have hRε : linearVelocityResidual α (-α) (-ε) < 0 := by
    rw [linearVelocityResidual_apply]
    have hα_lt : α + 1 < (frontDensity (-ε) - 1 + (-ε)) / (frontDensity (-ε) - 1) := by
      linarith [hα.2]
    have hmul : (α + 1) * (frontDensity (-ε) - 1) < frontDensity (-ε) - 1 + (-ε) := by
      have := mul_lt_mul_of_pos_right hα_lt hu
      rwa [div_mul_cancel₀ _ hu.ne'] at this
    linarith
  obtain ⟨c₀, hc₀_mem, hRc₀⟩ := exists_neg_pos_of_hasDerivAt_neg
    (by simp) (hasDerivAt_linearVelocityResidual_zero α (-α))
    (by linarith [hα.1]) hneg
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_neg_pos hc₀_mem.1 (hc₀_mem.2.trans two_pos) hRε hRc₀
  exact ⟨c, ⟨hc_mem.1, hc_mem.2.trans hc₀_mem.2⟩, hU⟩

/-- Along `β = -α`, every receding wave speed diverges to `-∞` as `α → (-1 / √2)⁻`. -/
theorem steadyLine_receding_diverges_at_neg_inv_sqrt_two :
    ∀ M > 0, ∃ δ > 0, ∀ α ∈ Ioo (-(1 / Real.sqrt 2) - δ) (-(1 / Real.sqrt 2)),
      ∀ c < 0, (∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U) → c < -M := by
  intro M hM
  have hslope := ((hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_frontDensity_zero).mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Iio 0) ↦ ne_of_lt hx)).eventually
    (Ioi_mem_nhds (by norm_num : -(5 / 4 : ℝ) < -1))
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  let η : ℝ := min M (η₀ / 2)
  have hη_pos : 0 < η := lt_min hM (half_pos hη₀_pos)
  have hη_leM : η ≤ M := min_le_left _ _
  have hnear : ∀ c ∈ Ico (-η) 0, (frontDensity c - 1) ≤ (5 / 4) * (-c) := fun c hc ↦ by
    have hdist : c ∈ Metric.ball (0 : ℝ) η₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hc.2]
      linarith [hc.1, min_le_right M (η₀ / 2)]
    have h : -(5 / 4 : ℝ) < c⁻¹ • (frontDensity (0 + c) - frontDensity 0) :=
      hη₀ ⟨hdist, hc.2⟩
    rw [zero_add, frontDensity_zero, smul_eq_mul, inv_mul_eq_div, lt_div_iff_of_neg hc.2] at h
    linarith
  let g : ℝ → ℝ := fun c ↦ -(1 / Real.sqrt 2) * (frontDensity c - 1) - c
  have hg_cont : ContinuousOn g (Icc (-M) (-η)) := by
    have hsub : Icc (-M) (-η) ⊆ Iio (2 : ℝ) := fun _ ht ↦ by
      change _ < (2 : ℝ); linarith [ht.2, hη_pos]
    exact (continuousOn_const.mul ((continuousOn_frontDensity.mono hsub).sub
      continuousOn_const)).sub continuousOn_id
  obtain ⟨cₘ, hcₘ_mem, hcₘ_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨-M, left_mem_Icc.mpr (by linarith)⟩ hg_cont
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hm_pos : 0 < g cₘ := by
    have hcₘ_neg : cₘ < 0 := by linarith [hcₘ_mem.2]
    have hhi := frontDensity_lt_one_add_sqrt_two_mul_neg hcₘ_neg
    have hmul := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr hhi) (one_div_pos.mpr hsq)
    rw [← mul_assoc, one_div_mul_cancel hsq.ne', one_mul] at hmul
    dsimp [g]; linarith
  have hUmax_pos : 0 < frontDensity (-M) - 1 :=
    sub_pos.mpr (one_lt_frontDensity_of_neg (neg_lt_zero.mpr hM))
  have hgap : 0 < 4 / 5 - 1 / Real.sqrt 2 := by
    have : 5 / 4 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [sub_pos, div_lt_iff₀ hsq]; linarith
  refine ⟨min (4 / 5 - 1 / Real.sqrt 2) (g cₘ / (frontDensity (-M) - 1)),
    lt_min hgap (div_pos hm_pos hUmax_pos), fun α hα c hc_neg htw ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨_, hres⟩ := (exists_isMassConservingTW_linear_iff α (-α) c).mp htw
  rw [linearVelocityResidual_apply] at hres
  by_cases hcη : -η ≤ c
  · have hα_gt : -(4 / 5 : ℝ) < α := by
      have hmin := min_le_left (4 / 5 - 1 / Real.sqrt 2) (g cₘ / (frontDensity (-M) - 1))
      linarith [hα.1]
    have hfd_pos : 0 < frontDensity c - 1 := sub_pos.mpr (one_lt_frontDensity_of_neg hc_neg)
    have hfd_le := hnear c ⟨hcη, hc_neg⟩
    nlinarith
  · push Not at hcη
    have hcmem : c ∈ Icc (-M) (-η) := ⟨hnot, hcη.le⟩
    have hg_ge : g cₘ ≤ g c := hcₘ_min hcmem
    have hfd_le : frontDensity c - 1 ≤ frontDensity (-M) - 1 := sub_le_sub_right
      (strictAntiOn_frontDensity.antitoneOn (show (-M : ℝ) < 2 by linarith)
        (hc_neg.trans two_pos) hnot) 1
    have hfd_pos : 0 < frontDensity c - 1 := sub_pos.mpr (one_lt_frontDensity_of_neg hc_neg)
    have hδ_le : -(1 / Real.sqrt 2) - g cₘ / (frontDensity (-M) - 1) < α :=
      lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) hα.1
    have hmul : -(g cₘ / (frontDensity (-M) - 1)) * (frontDensity (-M) - 1) <
        (α + 1 / Real.sqrt 2) * (frontDensity c - 1) := by
      have h1 : -(g cₘ / (frontDensity (-M) - 1)) < α + 1 / Real.sqrt 2 := by linarith
      have h2 : α + 1 / Real.sqrt 2 < 0 := by linarith [hα.2]
      nlinarith
    rw [neg_mul, div_mul_cancel₀ _ hUmax_pos.ne'] at hmul
    dsimp [g] at hg_ge; linarith

/-- Along `β = -α`, the non-trivial invading branch collides with `c = 0` as `α → (-1)⁻`. -/
theorem steadyLine_invading_approaches_zero :
    ∀ ε > 0, ∃ δ > 0, ∀ α ∈ Ioo (-1 - δ) (-1 : ℝ),
      ∃ c ∈ Ioo 0 ε, ∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U := by
  intro ε hε
  let c₁ : ℝ := min ε 1
  have hc₁_pos : 0 < c₁ := lt_min hε one_pos
  have hc₁_lt2 : c₁ < 2 := (min_le_right ε 1).trans_lt one_lt_two
  have hu : 0 < 1 - frontDensity c₁ := sub_pos.mpr (frontDensity_mem_Ioo_of_pos hc₁_pos hc₁_lt2).2
  have hd : 0 < c₁ - (1 - frontDensity c₁) := by
    linarith [one_sub_lt_frontDensity hc₁_lt2 hc₁_pos.ne']
  refine ⟨(c₁ - (1 - frontDensity c₁)) / (1 - frontDensity c₁), div_pos hd hu, fun α hα ↦ ?_⟩
  have hRc₁ : linearVelocityResidual α (-α) c₁ < 0 := by
    rw [linearVelocityResidual_apply]
    have hα_lt : -1 - α < (c₁ - (1 - frontDensity c₁)) / (1 - frontDensity c₁) := by
      linarith [hα.1]
    have hmul : (-1 - α) * (1 - frontDensity c₁) < c₁ - (1 - frontDensity c₁) := by
      have := mul_lt_mul_of_pos_right hα_lt hu
      rwa [div_mul_cancel₀ _ hu.ne'] at this
    linarith
  obtain ⟨c₀, hc₀_mem, hRc₀⟩ := exists_pos_pos_of_hasDerivAt_pos
    (by simp) (hasDerivAt_linearVelocityResidual_zero α (-α))
    (by linarith [hα.2]) hc₁_pos
  obtain ⟨c, hc_mem, hU⟩ := exists_root_Ioo_of_pos_neg hc₀_mem.2 hc₁_lt2 hRc₀ hRc₁
  exact ⟨c, ⟨hc₀_mem.1.trans hc_mem.1, hc_mem.2.trans_le (min_le_left ε 1)⟩, hU⟩

/-- Along `β = -α`, every invading wave speed approaches `2⁻` as `α → (-2)⁺`. -/
theorem steadyLine_invading_approaches_two :
    ∀ δ ∈ Ioo (0 : ℝ) 2, ∃ η > 0, ∀ α ∈ Ioo (-2 : ℝ) (-2 + η),
      ∀ c > 0, (∃ U, IsMassConservingTW c (linearBoundaryVelocity α (-α)) U) → 2 - δ < c := by
  intro δ hδ
  have hslope := ((hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_frontDensity_zero).mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi 0) ↦ ne_of_gt hx)).eventually
    (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -(3 / 4)))
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  let ε₀ : ℝ := min (2 - δ) (ε₁ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (sub_pos.mpr hδ.2) (half_pos hε₁_pos)
  have hnear : ∀ c ∈ Ioc 0 ε₀, (3 / 4) * c ≤ 1 - frontDensity c := fun c hc ↦ by
    have hdist : c ∈ Metric.ball (0 : ℝ) ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
      linarith [hc.2, min_le_right (2 - δ) (ε₁ / 2)]
    have h : c⁻¹ • (frontDensity (0 + c) - frontDensity 0) < -(3 / 4 : ℝ) :=
      hε₁ ⟨hdist, hc.1⟩
    rw [zero_add, frontDensity_zero, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ hc.1] at h
    linarith
  let g : ℝ → ℝ := fun c ↦ 2 * (1 - frontDensity c) - c
  have hg_cont : ContinuousOn g (Icc ε₀ (2 - δ)) := by
    have hsub : Icc ε₀ (2 - δ) ⊆ Iio (2 : ℝ) := fun _ ht ↦ by
      change _ < (2 : ℝ); linarith [ht.2, hδ.1]
    exact (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_frontDensity.mono hsub))).sub continuousOn_id
  obtain ⟨cₘ, hcₘ_mem, hcₘ_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨ε₀, left_mem_Icc.mpr (min_le_left _ _)⟩ hg_cont
  have hm_pos : 0 < g cₘ := by
    have hcₘ_pos : 0 < cₘ := hε₀_pos.trans_le hcₘ_mem.1
    have hcₘ_lt2 : cₘ < 2 := by linarith [hcₘ_mem.2, hδ.1]
    have hhalf := frontDensity_lt_one_sub_half hcₘ_pos hcₘ_lt2
    dsimp [g]; linarith
  refine ⟨min (2 / 3 : ℝ) (g cₘ), lt_min (by norm_num) hm_pos, fun α hα c hc_pos htw ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨hc2, hres⟩ := (exists_isMassConservingTW_linear_iff α (-α) c).mp htw
  rw [linearVelocityResidual_apply] at hres
  by_cases hcε : c ≤ ε₀
  · have hα_lt : α < -(4 / 3 : ℝ) := by linarith [hα.2, min_le_left (2 / 3 : ℝ) (g cₘ)]
    have hfd := hnear c ⟨hc_pos, hcε⟩
    nlinarith
  · push Not at hcε
    have hg_ge : g cₘ ≤ g c := hcₘ_min ⟨hcε.le, hnot⟩
    have hfd_pos : 0 < frontDensity c := (frontDensity_mem_Ioo_of_pos hc_pos hc2).1
    have hfd_lt1 : frontDensity c < 1 := (frontDensity_mem_Ioo_of_pos hc_pos hc2).2
    have hα_lt : α + 2 < g cₘ := by linarith [hα.2, min_le_right (2 / 3 : ℝ) (g cₘ)]
    dsimp [g] at hg_ge; nlinarith [hα.1]

/-! ### 6. Section 6 Discussion: Stable Parameterization and Limiting Velocities -/

/-- For any travelling wave with `β < 2`, `α U*(c) > c - 2`. -/
theorem alpha_mul_front_gt_of_beta_lt_two {α β c : ℝ} (hβ : β < 2)
    (h : ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U) :
    c - 2 < α * frontDensity c := by
  obtain ⟨_, hres⟩ := (exists_isMassConservingTW_linear_iff α β c).mp h
  rw [linearVelocityResidual_apply] at hres; linarith

/-- **Stable linear parameterization of any admissible speed** (Section 6 Discussion): for any
`c < 2` and any slope `α > 0`, there exists `β < 2` such that `f(U) = α U + β` admits `c` as its
unique travelling-wave speed. -/
theorem exists_stable_linear_param_of_speed {c : ℝ} (hc : c < 2) {α : ℝ} (hα : 0 < α) :
    ∃ β < 2, (∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U) ∧
      ∀ c', (∃ U, IsMassConservingTW c' (linearBoundaryVelocity α β) U) → c' = c := by
  let β : ℝ := c - α * frontDensity c
  have hβ : β < 2 := by dsimp [β]; nlinarith [frontDensity_pos hc]
  have hex : ∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U :=
    (exists_isMassConservingTW_linear_iff α β c).mpr ⟨hc, by dsimp [β]; simp⟩
  obtain ⟨c₀, _, huniq⟩ := existsUnique_tw_speed_of_nonneg hα.le hβ
  exact ⟨β, hβ, hex, fun c' hc' ↦ (huniq c' hc').trans (huniq c hex).symm⟩

/-- **Stable linear parameterization of any positive front density** (Section 6 Discussion): for
any `u* > 0` and `α > 0`, there exist `c < 2` and `β < 2` such that `U*(c) = u*` and
`f(U) = α U + β` admits `c` as its unique travelling-wave speed. -/
theorem exists_stable_linear_param_of_frontDensity {uStar : ℝ} (hu : 0 < uStar) {α : ℝ}
    (hα : 0 < α) :
    ∃ c < 2, ∃ β < 2, frontDensity c = uStar ∧
      (∃ U, IsMassConservingTW c (linearBoundaryVelocity α β) U) ∧
      ∀ c', (∃ U, IsMassConservingTW c' (linearBoundaryVelocity α β) U) → c' = c := by
  obtain ⟨c, hc, hfc⟩ := bijOn_frontDensity.surjOn hu
  obtain ⟨β, hβ, hex, huniq⟩ := exists_stable_linear_param_of_speed hc hα
  exact ⟨c, hc, β, hβ, hfc, hex, huniq⟩

/-- Limiting boundary velocity at vanishing front density: `f(U) → β` as `U → 0`. -/
theorem tendsto_linearBoundaryVelocity_zero (α β : ℝ) :
    Tendsto (linearBoundaryVelocity α β) (𝓝 0) (𝓝 β) := by
  have h : Continuous (linearBoundaryVelocity α β) := by
    rw [linearBoundaryVelocity_def]; exact (continuous_const.mul continuous_id).add continuous_const
  simpa using h.continuousAt (x := (0 : ℝ)) |>.tendsto

/-- For negative slope `α < 0`, the boundary velocity diverges to `-∞` as `U → +∞`. -/
theorem tendsto_linearBoundaryVelocity_atTop_atBot {α : ℝ} (hα : α < 0) (β : ℝ) :
    Tendsto (linearBoundaryVelocity α β) atTop atBot := by
  rw [linearBoundaryVelocity_def]
  exact (tendsto_id.const_mul_atTop_of_neg hα).atBot_add tendsto_const_nhds

end Papers.arxiv_2607_02779
