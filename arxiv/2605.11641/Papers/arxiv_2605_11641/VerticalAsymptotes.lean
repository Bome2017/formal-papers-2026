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

public import Papers.arxiv_2605_11641.PhasePlane
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equilibrium Lines and Vertical Asymptotes at `θ = π / 2`

This module formalizes the vertical-asymptote phenomenon from the final remark of Section 2 (line
244) of Rafael López, *"The Newton's problem assuming non-constant density of the fluid"*
(`arXiv:2605.11641`), in Lean with standard axioms.

Although the horizontal lines `θ = π / 2 + k π` (`x ≠ 0`) consist of equilibria of the
phase-plane vector field `phasePlaneVec` (`eq_const_of_isPhasePlaneSolOn_pi_div_two`), the flow
approaches these lines with constant slope `dθ / dx = -1 / 2`. Consequently, trajectories
approaching `(x₀, π / 2)` as `s → -∞` give rise to radial profiles `u(r)` defined for `r > x₀`
that approach `-∞` with vertical tangent `u'(r) → +∞` as `r → x₀⁺`.

## Main declarations

* `Papers.«arxiv-2605.11641».eq_const_of_isPhasePlaneSolOn_pi_div_two_add_int_mul_pi`,
  `Papers.«arxiv-2605.11641».eq_const_of_isPhasePlaneSolOn_pi_div_two`:
  every connected trajectory meeting `(x₀, π / 2 + k π)` (`x₀ ≠ 0`) at a finite arc-length is
  constant, so nonconstant orbits approach `θ = π / 2` asymptotically as `s → -∞`.
* `Papers.«arxiv-2605.11641».tendsto_atBot_of_isPhasePlaneSolOn_tendsto_pi_div_two`:
  every phase-plane trajectory converging to `(x₀, π / 2)` as `s → -∞` (`x₀ > 0`, with
  `θ(s) ∈ (-π / 2, π / 2)`) satisfies `y(s) → -∞` and parametrizes a classical `C²` radial
  solution `u` on `(x₀, x₁)` with `u(r) → -∞` and `u'(r) → +∞` as `r → x₀⁺`.
* `Papers.«arxiv-2605.11641».exists_isPhasePlaneSolOn_tendsto_pi_div_two_asymptote`:
  existence of such vertical-asymptote phase-plane trajectories and radial profiles for every
  `x₀ > 0`.

## Source correspondence

* Section 2 (lines 223–224 and final remark at line 244 of `arXiv:2605.11641v1`): equilibrium
  lines `θ = π / 2 + k π` and vertical asymptotes of `u(r)` when `α_γ` meets `θ = π / 2`.
-/

public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal
open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

/-! ### Section 1: Equilibrium Constancy Along `θ = π / 2 + k π` -/

/-- Any phase-plane trajectory on `(a, b)` passing through `(x₀, π / 2 + k π)` (`x₀ ≠ 0`) is
identically constant. In particular, nonconstant trajectories cannot reach `θ = π / 2` in finite
arc-length parameter `s`. -/
theorem eq_const_of_isPhasePlaneSolOn_pi_div_two_add_int_mul_pi
    {a b s₀ x₀ : ℝ} {k : ℤ} {α : ℝ → ℝ × ℝ}
    (hs₀ : s₀ ∈ Ioo a b) (hx₀ : x₀ ≠ 0) (hα : IsPhasePlaneSolOn (Ioo a b) α)
    (hval : α s₀ = (x₀, Real.pi / 2 + k * Real.pi)) :
    ∀ s ∈ Ioo a b, α s = (x₀, Real.pi / 2 + k * Real.pi) := by
  let β : ℝ → ℝ × ℝ := fun _ ↦ (x₀, Real.pi / 2 + k * Real.pi)
  have hβ : IsPhasePlaneSolOn (Ioo a b) β := by
    refine ⟨contDiffOn_const, fun s hs ↦ ⟨mem_phasePlaneDomain_pi_div_two_add_int_mul_pi hx₀ k, ?_⟩⟩
    rw [(hasDerivWithinAt_const s (Ioo a b) (x₀, Real.pi / 2 + k * Real.pi)).derivWithin
      (isOpen_Ioo.uniqueDiffOn s hs), eq_comm]
    exact ((phasePlaneVec_eq_zero_iff_exists_int hx₀).2 ⟨k, rfl⟩).2
  exact isPhasePlaneSolOn_eqOn_Ioo hs₀ hα hβ hval

/-- Specialization of `eq_const_of_isPhasePlaneSolOn_pi_div_two_add_int_mul_pi` to `θ = π / 2`. -/
theorem eq_const_of_isPhasePlaneSolOn_pi_div_two
    {a b s₀ x₀ : ℝ} {α : ℝ → ℝ × ℝ}
    (hs₀ : s₀ ∈ Ioo a b) (hx₀ : x₀ ≠ 0) (hα : IsPhasePlaneSolOn (Ioo a b) α)
    (hval : α s₀ = (x₀, Real.pi / 2)) :
    ∀ s ∈ Ioo a b, α s = (x₀, Real.pi / 2) := by
  simpa using eq_const_of_isPhasePlaneSolOn_pi_div_two_add_int_mul_pi hs₀ hx₀ hα (k := 0)
    (by simpa using hval)

/-! ### Section 2: Vertical Asymptotes from Convergence to `(x₀, π / 2)` -/

private lemma tendsto_y_atBot_of_tendsto_theta_pi_div_two {s₀ y₀ : ℝ} {α : ℝ → ℝ × ℝ}
    (hθ_cont : ContinuousOn (fun s ↦ (α s).2) (Iic s₀))
    (hθ_lim : Tendsto (fun s ↦ (α s).2) atBot (𝓝 (Real.pi / 2))) :
    Tendsto (fun s ↦ y₀ + ∫ t in s₀..s, Real.sin (α t).2) atBot atBot := by
  have hsin_lim : Tendsto (fun s ↦ Real.sin (α s).2) atBot (𝓝 1) := by
    have h1 : Tendsto Real.sin (𝓝 (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto
    exact h1.comp hθ_lim
  obtain ⟨M, hM⟩ := eventually_atBot.1
    (hsin_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set s₁ := min M s₀
  have hs₁_le : s₁ ≤ s₀ := min_le_right M s₀
  have hsin_ge : ∀ t ≤ s₁, (1 / 2 : ℝ) ≤ Real.sin (α t).2 := fun t ht ↦
    (hM t (ht.trans (min_le_left M s₀))).le
  have hcont_sin : ContinuousOn (fun t ↦ Real.sin (α t).2) (Iic s₀) :=
    Real.continuous_sin.continuousOn.comp hθ_cont (mapsTo_univ _ _)
  have hmono : ∀ s ≤ s₁, y₀ + ∫ t in s₀..s, Real.sin (α t).2 ≤
      (y₀ + ∫ t in s₀..s₁, Real.sin (α t).2) - s₁ / 2 + s / 2 := fun s hs ↦ by
    have hsub1 : uIcc s₀ s₁ ⊆ Iic s₀ := fun _ ht ↦ ht.2.trans (max_le le_rfl hs₁_le)
    have hsub2 : uIcc s₁ s ⊆ Iic s₀ := fun _ ht ↦
      ht.2.trans (max_le hs₁_le (hs.trans hs₁_le))
    have hsub3 : Icc s s₁ ⊆ Iic s₀ := fun _ ht ↦ ht.2.trans hs₁_le
    have hsplit : (∫ t in s₀..s₁, Real.sin (α t).2) + ∫ t in s₁..s, Real.sin (α t).2 =
        ∫ t in s₀..s, Real.sin (α t).2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_sin.mono hsub1).intervalIntegrable
        (hcont_sin.mono hsub2).intervalIntegrable
    have hint_rev : ∫ t in s₁..s, Real.sin (α t).2 = -∫ t in s..s₁, Real.sin (α t).2 :=
      intervalIntegral.integral_symm s s₁
    have hint_lb : (1 / 2 : ℝ) * (s₁ - s) ≤ ∫ t in s..s₁, Real.sin (α t).2 := by
      have hconst : ∫ _ in s..s₁, (1 / 2 : ℝ) = (1 / 2 : ℝ) * (s₁ - s) := by
        rw [intervalIntegral.integral_const]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hs
        (continuous_const.intervalIntegrable s s₁)
        ((hcont_sin.mono hsub3).intervalIntegrable_of_Icc hs)
        fun t ht ↦ hsin_ge t ht.2
    linarith only [hsplit, hint_rev, hint_lb]
  have hlin : Tendsto (fun s : ℝ ↦ (y₀ + ∫ t in s₀..s₁, Real.sin (α t).2) - s₁ / 2 + s / 2)
      atBot atBot := by
    have h1 : Tendsto (fun s : ℝ ↦ s * (1 / 2 : ℝ)) atBot atBot :=
      tendsto_id.atBot_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
    exact (Filter.tendsto_atBot_add_const_left atBot
      ((y₀ + ∫ t in s₀..s₁, Real.sin (α t).2) - s₁ / 2) h1).congr fun s ↦ by ring
  exact tendsto_atBot_mono' atBot (eventually_atBot.2 ⟨s₁, hmono⟩) hlin

private lemma tendsto_tan_nhdsLT_pi_div_two :
    Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
  have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    have h1 : Tendsto Real.sin (𝓝 (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto
    exact h1.mono_left nhdsWithin_le_nhds
  have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto Real.cos (𝓝 (Real.pi / 2)) (𝓝 0) := by
        simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with θ hθ
      exact Real.cos_pos_of_mem_Ioo
        ⟨by linarith only [hθ.1, Real.pi_pos], hθ.2⟩
  refine (Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos)).congr
    fun θ ↦ by simp [Real.tan_eq_sin_div_cos, div_eq_mul_inv]

/-- Any phase-plane trajectory `α` on `(-∞, s₀]` with `θ(s) ∈ (-π / 2, π / 2)`, `x(s) → x₀`, and
`θ(s) → π / 2` as `s → -∞` satisfies `y(s) → -∞` and parametrizes a classical `C²` radial solution
`u` on `(x₀, x(s₀))` exhibiting a vertical asymptote `u(r) → -∞` and vertical tangent `u'(r) → +∞`
as `r → x₀⁺`. -/
theorem tendsto_atBot_of_isPhasePlaneSolOn_tendsto_pi_div_two
    {s₀ x₀ y₀ : ℝ} {α : ℝ → ℝ × ℝ}
    (hα : IsPhasePlaneSolOn (Iic s₀) α)
    (hx_lim : Tendsto (fun s ↦ (α s).1) atBot (𝓝 x₀))
    (hθ_lim : Tendsto (fun s ↦ (α s).2) atBot (𝓝 (Real.pi / 2)))
    (hθ_mem : ∀ s ≤ s₀, (α s).2 ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    x₀ < (α s₀).1 ∧
      Tendsto (fun s ↦ y₀ + ∫ t in s₀..s, Real.sin (α t).2) atBot atBot ∧
      ∃ u : ℝ → ℝ, IsRadialODESolOn (Ioo x₀ (α s₀).1) u ∧
        (∀ s < s₀, (α s).1 ∈ Ioo x₀ (α s₀).1 ∧
          u (α s).1 = y₀ + ∫ t in s₀..s, Real.sin (α t).2 ∧
          deriv u (α s).1 = Real.tan (α s).2) ∧
        Tendsto u (𝓝[>] x₀) atBot ∧
        Tendsto (deriv u) (𝓝[>] x₀) atTop := by
  let x : ℝ → ℝ := fun s ↦ (α s).1
  let θ : ℝ → ℝ := fun s ↦ (α s).2
  let y : ℝ → ℝ := fun s ↦ y₀ + ∫ t in s₀..s, Real.sin (θ t)
  have hx_c1 : ContDiffOn ℝ 1 x (Iic s₀) := contDiff_fst.comp_contDiffOn hα.1
  have hθ_c1 : ContDiffOn ℝ 1 θ (Iic s₀) := contDiff_snd.comp_contDiffOn hα.1
  have hy_lim : Tendsto y atBot atBot :=
    tendsto_y_atBot_of_tendsto_theta_pi_div_two hθ_c1.continuousOn hθ_lim
  have hθ_mem' : ∀ s ≤ s₀, θ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun s hs ↦
    ⟨by linarith only [(hθ_mem s hs).1], (hθ_mem s hs).2⟩
  have hx_deriv_Iio : ∀ s < s₀, HasDerivAt x (Real.cos (θ s)) s := fun s hs ↦ by
    have hs_m : s ∈ Iic s₀ := hs.le
    have hdiff := (hα.1.differentiableOn one_ne_zero s hs_m).differentiableAt (Iic_mem_nhds hs)
    have hp := hdiff.hasDerivAt
    have hdw : derivWithin α (Iic s₀) s = deriv α s :=
      hp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic s₀ s hs_m)
    have hvec := (hα.2 s hs_m).2
    rw [hdw] at hvec
    have hd_α : HasDerivAt α (phasePlaneVec (α s)) s := hvec ▸ hp
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd_α).congr_deriv rfl
  have hx_strictMono : StrictMonoOn x (Iic s₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic s₀) hx_c1.continuousOn fun s hs ↦ ?_
    rw [interior_Iic] at hs
    rw [(hx_deriv_Iio s hs).deriv]
    exact Real.cos_pos_of_mem_Ioo (hθ_mem' s hs.le)
  have hx₀_lt_all : ∀ s ≤ s₀, x₀ < x s := fun s hs ↦ by
    have hs1 : s - 1 ≤ s₀ := (sub_le_self s zero_le_one).trans hs
    have hle : x₀ ≤ x (s - 1) := le_of_tendsto hx_lim <| eventually_atBot.2
      ⟨s - 1, fun t ht ↦ hx_strictMono.monotoneOn (ht.trans hs1) hs1 ht⟩
    exact hle.trans_lt (hx_strictMono hs1 hs (sub_lt_self s zero_lt_one))
  set x₁ : ℝ := x s₀
  have hx₀_lt_x₁ : x₀ < x₁ := hx₀_lt_all s₀ le_rfl
  have hx_maps : MapsTo x (Iio s₀) (Ioo x₀ x₁) := fun s hs ↦
    ⟨hx₀_lt_all s hs.le, hx_strictMono hs.le le_rfl hs⟩
  have hx_surj : SurjOn x (Iio s₀) (Ioo x₀ x₁) := fun r hr ↦ by
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hx_lim.eventually (gt_mem_nhds hr.1))
    set s_lo := min M (s₀ - 1)
    have hs_lo_lt : s_lo < s₀ := (min_le_right M (s₀ - 1)).trans_lt (by linarith only)
    have hx_lo : x s_lo < r := hM s_lo (min_le_left M (s₀ - 1))
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hs_lo_lt.le
      (hx_c1.continuousOn.mono fun _ ht ↦ ht.2) ⟨hx_lo.le, hr.2.le⟩
    have hs_lt : s < s₀ := lt_of_le_of_ne hs_mem.2 fun h ↦ by
      rw [h] at hs_eq; linarith only [hr.2, hs_eq]
    exact ⟨s, hs_lt, hs_eq⟩
  let τ : ℝ → ℝ := Function.invFunOn x (Iio s₀)
  have hτ_mem : ∀ {r}, r ∈ Ioo x₀ x₁ → τ r ∈ Iio s₀ := fun {r} hr ↦
    Function.invFunOn_mem (hx_surj hr)
  have hx_τ : ∀ {r}, r ∈ Ioo x₀ x₁ → x (τ r) = r := fun {r} hr ↦
    Function.invFunOn_eq (hx_surj hr)
  have hτ_x : ∀ {s}, s ∈ Iio s₀ → τ (x s) = s := fun {s} hs ↦
    hx_strictMono.injOn (Iio_subset_Iic_self (hτ_mem (hx_maps hs))) (Iio_subset_Iic_self hs)
      (hx_τ (hx_maps hs))
  have hτ_strictMono : StrictMonoOn τ (Ioo x₀ x₁) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    by_contra! hle
    have := hx_strictMono.monotoneOn (Iio_subset_Iic_self (hτ_mem hr₂))
      (Iio_subset_Iic_self (hτ_mem hr₁)) hle
    rw [hx_τ hr₁, hx_τ hr₂] at this
    linarith only [hlt, this]
  have hτ_cont_at : ∀ {r₀}, r₀ ∈ Ioo x₀ x₁ → ContinuousAt τ r₀ := fun {r₀} hr₀ ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    set t₀ := τ r₀
    have ht₀ : t₀ < s₀ := hτ_mem hr₀
    set δ₀ := min ε ((s₀ - t₀) / 2)
    have hδ₀ : 0 < δ₀ := lt_min hε (half_pos (sub_pos.2 ht₀))
    have ht₁_lt : t₀ - δ₀ < s₀ := by linarith only [ht₀, hδ₀]
    have ht₂_lt : t₀ + δ₀ < s₀ := by linarith only [ht₀, min_le_right ε ((s₀ - t₀) / 2)]
    set r₁ := x (t₀ - δ₀); set r₂ := x (t₀ + δ₀)
    have hr₁_lt : r₁ < r₀ := by rw [← hx_τ hr₀]; exact hx_strictMono ht₁_lt.le ht₀.le (by linarith)
    have hr₀_lt : r₀ < r₂ := by rw [← hx_τ hr₀]; exact hx_strictMono ht₀.le ht₂_lt.le (by linarith)
    have hr₁_mem : r₁ ∈ Ioo x₀ x₁ := hx_maps ht₁_lt
    have hr₂_mem : r₂ ∈ Ioo x₀ x₁ := hx_maps ht₂_lt
    refine ⟨min (r₀ - r₁) (r₂ - r₀), lt_min (sub_pos.2 hr₁_lt) (sub_pos.2 hr₀_lt), fun r hr ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hr ⊢
    have hr_gt : r₁ < r := by linarith only [hr.1, min_le_left (r₀ - r₁) (r₂ - r₀)]
    have hr_lt : r < r₂ := by linarith only [hr.2, min_le_right (r₀ - r₁) (r₂ - r₀)]
    have hr_mem : r ∈ Ioo x₀ x₁ := ⟨hr₁_mem.1.trans hr_gt, hr_lt.trans hr₂_mem.2⟩
    have h1 := hτ_strictMono hr₁_mem hr_mem hr_gt
    have h2 := hτ_strictMono hr_mem hr₂_mem hr_lt
    rw [hτ_x ht₁_lt] at h1; rw [hτ_x ht₂_lt] at h2
    exact ⟨by linarith only [h1, min_le_left ε ((s₀ - t₀) / 2)],
      by linarith only [h2, min_le_left ε ((s₀ - t₀) / 2)]⟩
  have hτ_deriv : ∀ r ∈ Ioo x₀ x₁, HasDerivAt τ ((Real.cos (θ (τ r)))⁻¹) r := fun r hr ↦ by
    have hcos_ne : Real.cos (θ (τ r)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo (hθ_mem' (τ r) (hτ_mem hr).le)).ne'
    have hev : ∀ᶠ y in 𝓝 r, x (τ y) = y := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy using hx_τ hy
    exact (hx_deriv_Iio (τ r) (hτ_mem hr)).of_local_left_inverse
      (hτ_cont_at hr) hcos_ne hev
  let θ_ext : ℝ → ℝ := fun t ↦ θ (min t s₀)
  have hθ_ext_cont : Continuous θ_ext :=
    hθ_c1.continuousOn.comp_continuous (continuous_id.min continuous_const)
      fun t ↦ min_le_right t s₀
  let y_ext : ℝ → ℝ := fun s ↦ y₀ + ∫ t in s₀..s, Real.sin (θ_ext t)
  have hy_eq_ext : ∀ s ≤ s₀, y s = y_ext s := fun s hs ↦ by
    dsimp only [y, y_ext]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_le : t ≤ s₀ := ht.2.trans (max_le le_rfl hs)
    simp [θ_ext, min_eq_left ht_le]
  have hy_deriv : ∀ s < s₀, HasDerivAt y (Real.sin (θ s)) s := fun s hs ↦ by
    have hs_sin := Real.continuous_sin.comp hθ_ext_cont
    have hd_int := intervalIntegral.integral_hasDerivAt_right
      (hs_sin.intervalIntegrable s₀ s) hs_sin.aestronglyMeasurable.stronglyMeasurableAtFilter
      hs_sin.continuousAt
    have hd_yext : HasDerivAt y_ext (Real.sin (θ s)) s := by
      have hd_sum : HasDerivAt y_ext (Real.sin (θ_ext s)) s :=
        ((hasDerivAt_const s y₀).fun_add hd_int).congr_deriv (zero_add _)
      have hmin : θ_ext s = θ s := by simp [θ_ext, min_eq_left hs.le]
      rwa [hmin] at hd_sum
    have hev : y =ᶠ[𝓝 s] y_ext := by
      filter_upwards [Iio_mem_nhds hs] with t (ht : t < s₀) using hy_eq_ext t ht.le
    exact hd_yext.congr_of_eventuallyEq hev
  let u : ℝ → ℝ := fun r ↦ y (τ r)
  have hu_deriv : ∀ r ∈ Ioo x₀ x₁, HasDerivAt u (Real.tan (θ (τ r))) r := fun r hr ↦ by
    have hc := (hy_deriv (τ r) (hτ_mem hr)).comp r (hτ_deriv r hr)
    rwa [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have hτ_c1 : ContDiffOn ℝ 1 τ (Ioo x₀ x₁) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun r hr ↦ (hτ_deriv r hr).differentiableAt.differentiableWithinAt, ?_⟩
    have hcont : ContinuousOn (fun r ↦ (Real.cos (θ (τ r)))⁻¹) (Ioo x₀ x₁) :=
      (Real.continuous_cos.continuousOn.comp
        (hθ_c1.continuousOn.comp (fun r hr ↦ (hτ_cont_at hr).continuousWithinAt)
          fun r hr ↦ (hτ_mem hr).le)
        (mapsTo_univ _ _)).inv₀ fun r hr ↦
          (Real.cos_pos_of_mem_Ioo (hθ_mem' (τ r) (hτ_mem hr).le)).ne'
    exact hcont.congr fun r hr ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioo hr, (hτ_deriv r hr).deriv]
  have hθ_comp_c1 : ContDiffOn ℝ 1 (fun r ↦ θ (τ r)) (Ioo x₀ x₁) :=
    (hθ_c1.mono Iio_subset_Iic_self).comp hτ_c1 fun _ hr ↦ hτ_mem hr
  have hdu_c1 : ContDiffOn ℝ 1 (derivWithin u (Ioo x₀ x₁)) (Ioo x₀ x₁) := by
    have htan_c1 : ContDiffOn ℝ 1 (fun r ↦ Real.tan (θ (τ r))) (Ioo x₀ x₁) := by
      have hdiv : ContDiffOn ℝ 1 (fun r ↦ Real.sin (θ (τ r)) / Real.cos (θ (τ r)))
          (Ioo x₀ x₁) :=
        (Real.contDiff_sin.contDiffOn.comp hθ_comp_c1 (mapsTo_univ _ _)).div
          (Real.contDiff_cos.contDiffOn.comp hθ_comp_c1 (mapsTo_univ _ _))
          fun r hr ↦ (Real.cos_pos_of_mem_Ioo (hθ_mem' (τ r) (hτ_mem hr).le)).ne'
      refine hdiv.congr fun r _ ↦ Real.tan_eq_sin_div_cos (θ (τ r))
    exact htan_c1.congr fun r hr ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioo hr, (hu_deriv r hr).deriv]
  have hu_c2 : ContDiffOn ℝ 2 u (Ioo x₀ x₁) :=
    (contDiffOn_succ_iff_derivWithin (n := (1 : WithTop ℕ∞)) isOpen_Ioo.uniqueDiffOn).2
      ⟨fun r hr ↦ (hu_deriv r hr).differentiableAt.differentiableWithinAt,
        ⟨fun h ↦ absurd h (by decide), hdu_c1⟩⟩
  have hy_c1_Iio : ContDiffOn ℝ 1 y (Iio s₀) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Iio.uniqueDiffOn]
    refine ⟨fun s hs ↦ (hy_deriv s hs).differentiableAt.differentiableWithinAt, ?_⟩
    exact (Real.continuous_sin.continuousOn.comp (hθ_c1.continuousOn.mono Iio_subset_Iic_self)
      (mapsTo_univ _ _)).congr fun s hs ↦ by
        rw [derivWithin_of_isOpen isOpen_Iio hs, (hy_deriv s hs).deriv]; rfl
  have harc : IsArcLengthSolOn (Iio s₀) x y θ := by
    refine ⟨hx_c1.mono Iio_subset_Iic_self, hy_c1_Iio, hθ_c1.mono Iio_subset_Iic_self,
      fun s hs ↦ ?_⟩
    have hmem := (hα.2 s hs.le).1
    have hdiff_α := (hα.1.differentiableOn one_ne_zero s hs.le).differentiableAt (Iic_mem_nhds hs)
    have hdw_α : derivWithin α (Iic s₀) s = deriv α s :=
      hdiff_α.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic s₀ s hs.le)
    have hvec := (hα.2 s hs.le).2
    rw [hdw_α] at hvec
    have hd_α : HasDerivAt α (phasePlaneVec (α s)) s := hvec ▸ hdiff_α.hasDerivAt
    have hd_θ : HasDerivAt θ (phaseCurvatureRate (x s) (θ s)) s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd_α).congr_deriv
        (by simp [x, θ])
    exact ⟨hmem.1, hmem.2,
      by rw [derivWithin_of_isOpen isOpen_Iio hs, (hx_deriv_Iio s hs).deriv],
      by rw [derivWithin_of_isOpen isOpen_Iio hs, (hy_deriv s hs).deriv],
      by rw [derivWithin_of_isOpen isOpen_Iio hs, hd_θ.deriv]⟩
  have hode : IsRadialODESolOn (Ioo x₀ x₁) u :=
    isRadialODESolOn_of_isArcLengthSolOn isOpen_Iio hu_c2 harc hx_maps hx_surj
      (fun s hs ↦ Real.cos_pos_of_mem_Ioo (hθ_mem' s hs.le))
      fun s hs ↦ by simp [u, hτ_x hs]
  have hτ_atBot : Tendsto τ (𝓝[>] x₀) atBot := by
    rw [Filter.tendsto_atBot]; intro M
    set s_M := min M (s₀ - 1)
    have hs_M_lt : s_M < s₀ := (min_le_right M (s₀ - 1)).trans_lt (by linarith only)
    have hr_M_mem : x s_M ∈ Ioo x₀ x₁ := hx_maps hs_M_lt
    filter_upwards [Ioo_mem_nhdsGT hr_M_mem.1] with r hr
    have hr_mem : r ∈ Ioo x₀ x₁ := ⟨hr.1, hr.2.trans hr_M_mem.2⟩
    have hlt := hτ_strictMono hr_mem hr_M_mem hr.2
    rw [hτ_x hs_M_lt] at hlt
    exact hlt.le.trans (min_le_left M (s₀ - 1))
  have hu_atBot : Tendsto u (𝓝[>] x₀) atBot := hy_lim.comp hτ_atBot
  have hθ_nhdsLT : Tendsto (fun r ↦ θ (τ r)) (𝓝[>] x₀) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hθ_lim.comp hτ_atBot, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hx₀_lt_x₁] with r hr
    exact (hθ_mem (τ r) (hτ_mem hr).le).2
  have hdu_atTop : Tendsto (deriv u) (𝓝[>] x₀) atTop := by
    refine (tendsto_tan_nhdsLT_pi_div_two.comp hθ_nhdsLT).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx₀_lt_x₁] with r hr
    exact (hu_deriv r hr).deriv.symm
  refine ⟨hx₀_lt_x₁, hy_lim, u, hode, fun s hs ↦ ?_, hu_atBot, hdu_atTop⟩
  have hmem_s := hx_maps hs
  have hdu := (hu_deriv (x s) hmem_s).deriv
  simp only [x, θ, hτ_x hs] at hdu
  exact ⟨hmem_s, by simp only [u, y, x, θ, hτ_x hs], hdu⟩

/-! ### Section 3: Existence of Vertical-Asymptote Trajectories for Every `x₀ > 0` -/

private def phasePlaneSlope (r θ : ℝ) : ℝ :=
  (r * (2 - Real.cos (2 * θ)) - Real.sin (2 * θ)) / (2 * r * (2 * Real.cos (2 * θ) - 1))

private lemma phasePlaneSlope_pi_div_two {r : ℝ} (hr : r ≠ 0) :
    phasePlaneSlope r (Real.pi / 2) = -1 / 2 := by
  rw [phasePlaneSlope, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
    Real.cos_pi, Real.sin_pi]
  field_simp [hr]; ring

private lemma phaseCurvatureRate_eq_cos_mul_slope (r θ : ℝ) :
    phaseCurvatureRate r θ = Real.cos θ * phasePlaneSlope r θ := by
  rw [phaseCurvatureRate_def, phasePlaneSlope, mul_div_assoc']

/-- For every `x₀ > 0` and vertical offset `y₀ : ℝ`, there exists a phase-plane trajectory `α` on
`(-∞, s_top)` (`s_top > 0`) staying in `θ ∈ (π / 3, π / 2)` with `x(s) > x₀` that converges to
`(x₀, π / 2)` as `s → -∞`, generating a classical `C²` radial profile `u` on `(x₀, (α 0).1)` with
`u(r) → -∞` and `u'(r) → +∞` as `r → x₀⁺`. -/
theorem exists_isPhasePlaneSolOn_tendsto_pi_div_two_asymptote
    {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ : ℝ) :
    ∃ s_top > 0, ∃ α : ℝ → ℝ × ℝ, ∃ x₁ > x₀,
      IsPhasePlaneSolOn (Iio s_top) α ∧
      (∀ s ∈ Iio s_top, (α s).2 ∈ Ioo (Real.pi / 3) (Real.pi / 2) ∧ x₀ < (α s).1) ∧
      (α 0).1 = x₁ ∧
      Tendsto α atBot (𝓝 (x₀, Real.pi / 2)) ∧
      ∃ u : ℝ → ℝ, IsRadialODESolOn (Ioo x₀ x₁) u ∧
        (∀ s < 0, (α s).1 ∈ Ioo x₀ x₁ ∧
          u (α s).1 = y₀ + ∫ t in (0 : ℝ)..s, Real.sin (α t).2 ∧
          deriv u (α s).1 = Real.tan (α s).2) ∧
        Tendsto u (𝓝[>] x₀) atBot ∧
        Tendsto (deriv u) (𝓝[>] x₀) atTop := by
  let U₀ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 ∈ Ioo (Real.pi / 4) (3 * Real.pi / 4)}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
  have hcos2_neg : ∀ p ∈ U₀, 2 * Real.cos (2 * p.2) - 1 ≤ -1 := fun p hp ↦ by
    have hc : Real.cos (2 * p.2) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith only [hp.2.1]) (by linarith only [hp.2.2])
    linarith only [hc]
  have hden_ne : ∀ p ∈ U₀, 2 * p.1 * (2 * Real.cos (2 * p.2) - 1) ≠ 0 := fun p hp ↦
    mul_ne_zero (mul_ne_zero two_ne_zero hp.1.ne') (by linarith only [hcos2_neg p hp])
  let slopeVec : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, phasePlaneSlope p.1 p.2)
  have hslope_cd : ContDiffOn ℝ (⊤ : ℕ∞) slopeVec U₀ := by
    refine ContDiffOn.prodMk contDiffOn_const ?_
    refine ContDiffOn.div ?_ ?_ hden_ne
    · exact (contDiff_fst.contDiffOn.mul (contDiffOn_const.sub
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffOn)).sub
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).contDiffOn
    · exact (contDiffOn_const.mul contDiff_fst.contDiffOn).mul
        ((contDiffOn_const.mul
          (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffOn).sub
          contDiffOn_const)
  let U₁ : Set (ℝ × ℝ) :=
    {p | x₀ / 2 < p.1 ∧ p.2 ∈ Ioo (Real.pi / 4) (3 * Real.pi / 4) ∧
      phasePlaneSlope p.1 p.2 ∈ Ioo (-1) (-1 / 4)}
  have hU₁_sub : U₁ ⊆ U₀ := fun _ hp ↦ ⟨(half_pos hx₀).trans hp.1, hp.2.1⟩
  have hslope_cont_U₀ : ContinuousOn (fun p : ℝ × ℝ ↦ phasePlaneSlope p.1 p.2) U₀ :=
    continuous_snd.comp_continuousOn hslope_cd.continuousOn
  have hU₁_open : IsOpen U₁ := by
    have hpre : IsOpen {p ∈ U₀ | phasePlaneSlope p.1 p.2 ∈ Ioo (-1) (-1 / 4)} :=
      hslope_cont_U₀.isOpen_inter_preimage hU₀_open isOpen_Ioo
    have heq : U₁ = (fun p : ℝ × ℝ ↦ p.1) ⁻¹' Ioi (x₀ / 2) ∩
        {p ∈ U₀ | phasePlaneSlope p.1 p.2 ∈ Ioo (-1) (-1 / 4)} := by
      ext p; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨(half_pos hx₀).trans h1, h2⟩, h3⟩
      · rintro ⟨h1, ⟨_, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    rw [heq]
    exact (isOpen_Ioi.preimage continuous_fst).inter hpre
  have hp₀_U₁ : (x₀, Real.pi / 2) ∈ U₁ := by
    refine ⟨half_lt_self hx₀, ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩, ?_⟩
    rw [phasePlaneSlope_pi_div_two hx₀.ne']
    norm_num
  have hcd1 : ContDiffAt ℝ 1 slopeVec (x₀, Real.pi / 2) :=
    (hslope_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (hU₀_open.mem_nhds (hU₁_sub hp₀_U₁))
  obtain ⟨η, hη0, ε₀, hε₀, hη_deriv⟩ :=
    hcd1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ x₀
  have hη_cont : ContinuousAt η x₀ := (hη_deriv x₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1 <|
    hη_cont.preimage_mem_nhds (hU₁_open.mem_nhds (hη0.symm ▸ hp₀_U₁))
  set ε := min (min (ε₀ / 2) (ε₁ / 2)) (1 / 2)
  have hε : 0 < ε := lt_min (lt_min (half_pos hε₀) (half_pos hε₁)) (by norm_num)
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  set a := x₀ - ε; set b := x₀ + ε
  have ha_lt_x₀ : a < x₀ := by linarith only [hε]
  have hx₀_lt_b : x₀ < b := by linarith only [hε]
  have hε_ε₀ : ε ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_ε₁ : ε ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hmem_ε₀ : ∀ r ∈ Ioo a b, r ∈ Ioo (x₀ - ε₀) (x₀ + ε₀) := fun r hr ↦
    ⟨by linarith only [hr.1, hε_ε₀, hε₀], by linarith only [hr.2, hε_ε₀, hε₀]⟩
  have hmem_U₁ : ∀ r ∈ Ioo a b, η r ∈ U₁ := fun r hr ↦ hball <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hr.1, hε_ε₁, hε₁], by linarith only [hr.2, hε_ε₁, hε₁]⟩
  have hη_fst : ∀ r ∈ Ioo a b, (η r).1 = r := fun r hr ↦ by
    have hcont : ContinuousOn (fun t ↦ (η t).1 - t) (Ioo a b) :=
      fun t ht ↦ ((hη_deriv t (hmem_ε₀ t ht)).continuousAt.fst.sub
        continuousAt_id).continuousWithinAt
    have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (η s).1 - s) 0 t := fun t ht ↦
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hη_deriv t (hmem_ε₀ t ht))).sub (hasDerivAt_id t)).congr_deriv (by simp [slopeVec]))
    have hmono : MonotoneOn (fun t ↦ (η t).1 - t) (Ioo a b) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv])
    have hanti : AntitoneOn (fun t ↦ (η t).1 - t) (Ioo a b) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo a b) hcont
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv])
    have h0 : (η x₀).1 - x₀ = 0 := by simp [hη0]
    rcases le_total r x₀ with hle | hle
    · have h1 := hmono hr ⟨ha_lt_x₀, hx₀_lt_b⟩ hle
      have h2 := hanti hr ⟨ha_lt_x₀, hx₀_lt_b⟩ hle
      linarith only [h0, h1, h2]
    · have h1 := hmono ⟨ha_lt_x₀, hx₀_lt_b⟩ hr hle
      have h2 := hanti ⟨ha_lt_x₀, hx₀_lt_b⟩ hr hle
      linarith only [h0, h1, h2]
  let ϑ : ℝ → ℝ := fun r ↦ (η r).2
  have hϑ0 : ϑ x₀ = Real.pi / 2 := by simp [ϑ, hη0]
  have hϑ_deriv : ∀ r ∈ Ioo a b, HasDerivAt ϑ (phasePlaneSlope r (ϑ r)) r := fun r hr ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
      (hη_deriv r (hmem_ε₀ r hr))).congr_deriv (by simp [slopeVec, hη_fst r hr, ϑ])
  have hϑ_bounds : ∀ r ∈ Ioo a b,
      ϑ r ∈ Ioo (Real.pi / 4) (3 * Real.pi / 4) ∧ phasePlaneSlope r (ϑ r) ∈ Ioo (-1) (-1 / 4) :=
    fun r hr ↦ by
      have hm : x₀ / 2 < (η r).1 ∧ (η r).2 ∈ Ioo (Real.pi / 4) (3 * Real.pi / 4) ∧
          phasePlaneSlope (η r).1 (η r).2 ∈ Ioo (-1) (-1 / 4) := hmem_U₁ r hr
      rw [hη_fst r hr] at hm
      exact ⟨hm.2.1, hm.2.2⟩
  have hϑ_strictAnti : StrictAntiOn ϑ (Ioo a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo a b)
      (fun r hr ↦ (hϑ_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ioo] at hr
    rw [(hϑ_deriv r hr).deriv]
    linarith only [(hϑ_bounds r hr).2.2]
  have hϑ_mvt : ∀ r ∈ Ico x₀ b, Real.pi / 2 - ϑ r ≤ r - x₀ := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · simp [hϑ0]
    · have hsub : Icc x₀ r ⊆ Ioo a b := fun t ht ↦
        ⟨ha_lt_x₀.trans_le ht.1, ht.2.trans_lt hr.2⟩
      have hmvt := (convex_Icc x₀ r).mul_sub_le_image_sub_of_le_deriv
        (fun t ht ↦ (hϑ_deriv t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦
          (hϑ_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (C := -1)
        (fun t ht ↦ by
          have ht_m := hsub (interior_subset ht)
          rw [(hϑ_deriv t ht_m).deriv]
          exact (hϑ_bounds t ht_m).2.1.le)
        x₀ ⟨le_rfl, hlt.le⟩ r ⟨hlt.le, le_rfl⟩ hlt.le
      rw [hϑ0] at hmvt
      linarith only [hmvt]
  have hϑ_cont_x₀ : ContinuousAt ϑ x₀ := (hϑ_deriv x₀ ⟨ha_lt_x₀, hx₀_lt_b⟩).continuousAt
  obtain ⟨δ₂, hδ₂, hball_pi3⟩ := Metric.mem_nhds_iff.1 <|
    hϑ_cont_x₀.preimage_mem_nhds
      (Ioi_mem_nhds (by rw [hϑ0]; linarith only [Real.pi_pos] : Real.pi / 3 < ϑ x₀))
  set Δ := min (δ₂ / 2) ((b - x₀) / 2)
  have hΔ : 0 < Δ := lt_min (half_pos hδ₂) (half_pos (sub_pos.2 hx₀_lt_b))
  set r₂ : ℝ := x₀ + Δ
  set r₃ : ℝ := x₀ + 3 * Δ / 2
  have hr₂_gt : x₀ < r₂ := by dsimp only [r₂]; linarith only [hΔ]
  have hr₂_lt_r₃ : r₂ < r₃ := by dsimp only [r₂, r₃]; linarith only [hΔ]
  have hr₃_lt_b : r₃ < b := by
    have : Δ ≤ (b - x₀) / 2 := min_le_right _ _
    dsimp only [r₃]; linarith only [this, hΔ]
  have hr₃_mem_δ₂ : ∀ r ∈ Ioo x₀ r₃, r ∈ ball x₀ δ₂ := fun r hr ↦ by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hr.1)]
    have : Δ ≤ δ₂ / 2 := min_le_left _ _
    dsimp only [r₃] at hr; linarith only [hr.2, this, hδ₂]
  have hr₃_sub : Ioo x₀ r₃ ⊆ Ioo a b := fun r hr ↦ ⟨ha_lt_x₀.trans hr.1, hr.2.trans hr₃_lt_b⟩
  have hϑ_Ioo : ∀ r ∈ Ioo x₀ r₃, ϑ r ∈ Ioo (Real.pi / 3) (Real.pi / 2) := fun r hr ↦ by
    refine ⟨hball_pi3 (hr₃_mem_δ₂ r hr), ?_⟩
    rw [← hϑ0]
    exact hϑ_strictAnti ⟨ha_lt_x₀, hx₀_lt_b⟩ (hr₃_sub hr) hr.1
  have hcos_pos : ∀ r ∈ Ioo x₀ r₃, 0 < Real.cos (ϑ r) := fun r hr ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [(hϑ_Ioo r hr).1, Real.pi_pos], (hϑ_Ioo r hr).2⟩
  set r₁ : ℝ := (x₀ + r₂) / 2
  have hr₁_gt : x₀ < r₁ := by dsimp only [r₁]; linarith only [hr₂_gt]
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp only [r₁]; linarith only [hr₂_gt]
  have hr₁_mem : r₁ ∈ Ioo x₀ r₃ := ⟨hr₁_gt, hr₁_lt_r₂.trans hr₂_lt_r₃⟩
  have hr₂_mem : r₂ ∈ Ioo x₀ r₃ := ⟨hr₂_gt, hr₂_lt_r₃⟩
  have hsub_uIcc : ∀ {u v : ℝ}, u ∈ Ioo x₀ r₃ → v ∈ Ioo x₀ r₃ → uIcc u v ⊆ Ioo x₀ r₃ :=
    fun hu hv _ ht ↦ ⟨(lt_min hu.1 hv.1).trans_le ht.1, ht.2.trans_lt (max_lt hu.2 hv.2)⟩
  let g : ℝ → ℝ := fun t ↦ (Real.cos (ϑ t))⁻¹
  have hg_cont : ContinuousOn g (Ioo x₀ r₃) := by
    have hϑ_cont : ContinuousOn ϑ (Ioo x₀ r₃) := fun t ht ↦
      (hϑ_deriv t (hr₃_sub ht)).continuousAt.continuousWithinAt
    exact (Real.continuous_cos.continuousOn.comp hϑ_cont (mapsTo_univ _ _)).inv₀
      fun t ht ↦ (hcos_pos t ht).ne'
  have hg_int : ∀ r ∈ Ioo x₀ r₃, IntervalIntegrable g volume r₁ r := fun r hr ↦
    (hg_cont.mono (hsub_uIcc hr₁_mem hr)).intervalIntegrable
  let s_of_r : ℝ → ℝ := fun r ↦ ∫ t in r₁..r, g t
  have hs_r1 : s_of_r r₁ = 0 := intervalIntegral.integral_same
  have hs_deriv : ∀ r ∈ Ioo x₀ r₃, HasDerivAt s_of_r (g r) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right (hg_int r hr)
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      ((hg_cont r hr).continuousAt (Ioo_mem_nhds hr.1 hr.2))
  have hs_strictMono : StrictMonoOn s_of_r (Ioo x₀ r₃) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo x₀ r₃)
      (fun r hr ↦ (hs_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ioo] at hr
    rw [(hs_deriv r hr).deriv]
    exact inv_pos.2 (hcos_pos r hr)
  set s_top : ℝ := s_of_r r₂
  have hs_top_pos : 0 < s_top := by
    rw [← hs_r1]
    exact hs_strictMono hr₁_mem hr₂_mem hr₁_lt_r₂
  have hs_tendsto_top : Tendsto s_of_r (𝓝[<] r₂) (𝓝 s_top) :=
    (hs_deriv r₂ hr₂_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs_upper_log : ∀ r ∈ Ioo x₀ r₁, s_of_r r ≤ Real.log (r - x₀) - Real.log (r₁ - x₀) :=
    fun r hr ↦ by
      have hr_r3 : r ∈ Ioo x₀ r₃ := ⟨hr.1, hr.2.trans hr₁_mem.2⟩
      have hsub_r3 : Icc r r₁ ⊆ Ioo x₀ r₃ := fun t ht ↦
        ⟨hr.1.trans_le ht.1, ht.2.trans_lt hr₁_mem.2⟩
      have hlog_int : IntervalIntegrable (fun t ↦ (t - x₀)⁻¹) volume r r₁ := by
        refine (ContinuousOn.inv₀ (continuous_sub_right x₀).continuousOn
          fun t ht ↦ ?_).intervalIntegrable
        rw [uIcc_of_le hr.2.le] at ht
        linarith only [hr.1, ht.1]
      have hlog_val : ∫ t in r..r₁, (t - x₀)⁻¹ = Real.log (r₁ - x₀) - Real.log (r - x₀) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ Real.log (t - x₀)) (fun t ht ↦ ?_) hlog_int
        rw [uIcc_of_le hr.2.le] at ht
        have hpos : 0 < t - x₀ := by linarith only [hr.1, ht.1]
        exact ((Real.hasDerivAt_log hpos.ne').comp t
          ((hasDerivAt_id t).sub_const x₀)).congr_deriv (mul_one _)
      have h_le : ∫ t in r..r₁, (t - x₀)⁻¹ ≤ ∫ t in r..r₁, g t := by
        refine intervalIntegral.integral_mono_on hr.2.le hlog_int
          (hg_cont.mono (hsub_uIcc hr_r3 hr₁_mem)).intervalIntegrable fun t ht ↦ ?_
        have ht_r3 : t ∈ Ioo x₀ r₃ := hsub_r3 ht
        have hcos_p := hcos_pos t ht_r3
        have hdiff_nn : 0 ≤ Real.pi / 2 - ϑ t := by linarith only [(hϑ_Ioo t ht_r3).2]
        have hcos_le : Real.cos (ϑ t) ≤ t - x₀ := by
          calc Real.cos (ϑ t) = Real.sin (Real.pi / 2 - ϑ t) :=
                (Real.sin_pi_div_two_sub (ϑ t)).symm
            _ ≤ Real.pi / 2 - ϑ t := Real.sin_le hdiff_nn
            _ ≤ t - x₀ := hϑ_mvt t ⟨ht_r3.1.le, ht_r3.2.trans hr₃_lt_b⟩
        exact inv_anti₀ hcos_p hcos_le
      have hsymm : s_of_r r = -∫ t in r..r₁, g t := intervalIntegral.integral_symm r r₁
      linarith only [hsymm, h_le, hlog_val]
  have hs_tendsto_bot : Tendsto s_of_r (𝓝[>] x₀) atBot := by
    have hsub_gt : Tendsto (fun r ↦ r - x₀) (𝓝[>] x₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Tendsto (fun r ↦ r - x₀) (𝓝 x₀) (𝓝 0) := by
          simpa using ((continuous_sub_right x₀).continuousAt (x := x₀)).tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : x₀ < r)
        exact sub_pos.2 hr
    have hlog_bot : Tendsto (fun r ↦ Real.log (r - x₀) - Real.log (r₁ - x₀)) (𝓝[>] x₀) atBot :=
      (Filter.tendsto_atBot_add_const_right (𝓝[>] x₀) (-Real.log (r₁ - x₀))
        (Real.tendsto_log_nhdsGT_zero.comp hsub_gt)).congr (fun _ ↦ (sub_eq_add_neg _ _).symm)
    refine tendsto_atBot_mono' (𝓝[>] x₀) ?_ hlog_bot
    filter_upwards [Ioo_mem_nhdsGT hr₁_gt] with r hr
    exact hs_upper_log r hr
  have hr₂_sub_r₃ : Ioo x₀ r₂ ⊆ Ioo x₀ r₃ := Ioo_subset_Ioo_right hr₂_lt_r₃.le
  have hs_surj : SurjOn s_of_r (Ioo x₀ r₂) (Iio s_top) := fun s (hs : s < s_top) ↦ by
    obtain ⟨r_lo, hr_lo_Ioo, hlo⟩ := Filter.nonempty_of_mem
      (inter_mem (Ioo_mem_nhdsGT hr₁_gt) (hs_tendsto_bot.eventually (Filter.eventually_lt_atBot s)))
    obtain ⟨r_hi, hr_hi_Ioo, hhi⟩ := Filter.nonempty_of_mem
      (inter_mem (Ioo_mem_nhdsLT (hr_lo_Ioo.2.trans hr₁_lt_r₂))
        (hs_tendsto_top.eventually (Ioi_mem_nhds hs)))
    have hr_lo_r3 : r_lo ∈ Ioo x₀ r₃ := ⟨hr_lo_Ioo.1, hr_lo_Ioo.2.trans hr₁_mem.2⟩
    have hr_hi_r3 : r_hi ∈ Ioo x₀ r₃ := ⟨hr_lo_Ioo.1.trans hr_hi_Ioo.1, hr_hi_Ioo.2.trans hr₂_lt_r₃⟩
    have hle_lo_hi : r_lo ≤ r_hi := hr_hi_Ioo.1.le
    have hcont_seg : ContinuousOn s_of_r (Icc r_lo r_hi) := fun t ht ↦
      (hs_deriv t
        ⟨hr_lo_r3.1.trans_le ht.1, ht.2.trans_lt hr_hi_r3.2⟩).continuousAt.continuousWithinAt
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hle_lo_hi hcont_seg ⟨hlo.le, hhi.le⟩
    exact ⟨r, ⟨hr_lo_Ioo.1.trans_le hr_mem.1, hr_mem.2.trans_lt hr_hi_Ioo.2⟩, hr_eq⟩
  let r_of_s : ℝ → ℝ := Function.invFunOn s_of_r (Ioo x₀ r₂)
  have hr_mem : ∀ {s}, s < s_top → r_of_s s ∈ Ioo x₀ r₂ := fun {s} hs ↦
    Function.invFunOn_mem (hs_surj hs)
  have hs_r : ∀ {s}, s < s_top → s_of_r (r_of_s s) = s := fun {s} hs ↦
    Function.invFunOn_eq (hs_surj hs)
  have hs_maps : MapsTo s_of_r (Ioo x₀ r₂) (Iio s_top) := fun r hr ↦
    hs_strictMono (hr₂_sub_r₃ hr) hr₂_mem hr.2
  have hr_s : ∀ {r}, r ∈ Ioo x₀ r₂ → r_of_s (s_of_r r) = r := fun {r} hr ↦
    (hs_strictMono.mono hr₂_sub_r₃).injOn (hr_mem (hs_maps hr)) hr (hs_r (hs_maps hr))
  have hr_strictMono : StrictMonoOn r_of_s (Iio s_top) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    by_contra! hle
    have h := (hs_strictMono.mono hr₂_sub_r₃).monotoneOn (hr_mem hs₂) (hr_mem hs₁) hle
    rw [hs_r hs₁, hs_r hs₂] at h
    linarith only [hlt, h]
  have hr_cont_at : ∀ {s₀}, s₀ < s_top → ContinuousAt r_of_s s₀ := fun {s₀} hs₀ ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    set u₀ := r_of_s s₀
    have hu₀ : u₀ ∈ Ioo x₀ r₂ := hr_mem hs₀
    set δ₀ := min ε (min ((u₀ - x₀) / 2) ((r₂ - u₀) / 2))
    have hδ₀ : 0 < δ₀ :=
      lt_min hε (lt_min (half_pos (sub_pos.2 hu₀.1)) (half_pos (sub_pos.2 hu₀.2)))
    have hu₁_mem : u₀ - δ₀ ∈ Ioo x₀ r₂ :=
      ⟨by linarith only [hu₀.1, min_le_right ε (min ((u₀ - x₀) / 2) ((r₂ - u₀) / 2)),
          min_le_left ((u₀ - x₀) / 2) ((r₂ - u₀) / 2)],
        by linarith only [hu₀.2, hδ₀]⟩
    have hu₂_mem : u₀ + δ₀ ∈ Ioo x₀ r₂ :=
      ⟨by linarith only [hu₀.1, hδ₀],
        by linarith only [hu₀.2, min_le_right ε (min ((u₀ - x₀) / 2) ((r₂ - u₀) / 2)),
          min_le_right ((u₀ - x₀) / 2) ((r₂ - u₀) / 2)]⟩
    set s₁ := s_of_r (u₀ - δ₀); set s₂ := s_of_r (u₀ + δ₀)
    have hs₁_lt : s₁ < s₀ := by
      rw [← hs_r hs₀]
      exact hs_strictMono (hr₂_sub_r₃ hu₁_mem) (hr₂_sub_r₃ hu₀) (by linarith)
    have hs₀_lt : s₀ < s₂ := by
      rw [← hs_r hs₀]
      exact hs_strictMono (hr₂_sub_r₃ hu₀) (hr₂_sub_r₃ hu₂_mem) (by linarith)
    have hs₁_mem : s₁ ∈ Iio s_top := hs_maps hu₁_mem
    have hs₂_mem : s₂ ∈ Iio s_top := hs_maps hu₂_mem
    refine ⟨min (s₀ - s₁) (s₂ - s₀), lt_min (sub_pos.2 hs₁_lt) (sub_pos.2 hs₀_lt), fun s hs ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hs ⊢
    have hs_gt : s₁ < s := by linarith only [hs.1, min_le_left (s₀ - s₁) (s₂ - s₀)]
    have hs_lt : s < s₂ := by linarith only [hs.2, min_le_right (s₀ - s₁) (s₂ - s₀)]
    have hs_mem : s ∈ Iio s_top := hs_lt.trans hs₂_mem
    have h1 := hr_strictMono hs₁_mem hs_mem hs_gt
    have h2 := hr_strictMono hs_mem hs₂_mem hs_lt
    rw [hr_s hu₁_mem] at h1; rw [hr_s hu₂_mem] at h2
    exact ⟨by linarith only [h1, min_le_left ε (min ((u₀ - x₀) / 2) ((r₂ - u₀) / 2))],
      by linarith only [h2, min_le_left ε (min ((u₀ - x₀) / 2) ((r₂ - u₀) / 2))]⟩
  have hr_deriv : ∀ s < s_top, HasDerivAt r_of_s (Real.cos (ϑ (r_of_s s))) s := fun s hs ↦ by
    have hr := hr_mem hs
    have hg_ne : g (r_of_s s) ≠ 0 := (inv_pos.2 (hcos_pos (r_of_s s) (hr₂_sub_r₃ hr))).ne'
    have hev : ∀ᶠ τ in 𝓝 s, s_of_r (r_of_s τ) = τ := by
      filter_upwards [Iio_mem_nhds hs] with τ hτ using hs_r hτ
    have hd := (hs_deriv (r_of_s s) (hr₂_sub_r₃ hr)).of_local_left_inverse
      (hr_cont_at hs) hg_ne hev
    simpa [g] using hd
  let α : ℝ → ℝ × ℝ := fun s ↦ (r_of_s s, ϑ (r_of_s s))
  have hα_dom : ∀ s ∈ Iio s_top, α s ∈ phasePlaneDomain := fun s hs ↦ by
    have hr := hr_mem hs
    have hθ := hϑ_Ioo _ (hr₂_sub_r₃ hr)
    refine ⟨(hx₀.trans hr.1).ne', ?_⟩
    have hcos2 : Real.cos (2 * ϑ (r_of_s s)) < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
        ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2]⟩
        (by linarith only [hθ.1, Real.pi_pos])
    linarith only [hcos2]
  have hα_deriv : ∀ s ∈ Iio s_top, HasDerivAt α (phasePlaneVec (α s)) s := fun s hs ↦ by
    have hr := hr_mem hs
    have hd1 : HasDerivAt r_of_s (Real.cos (ϑ (r_of_s s))) s := hr_deriv s hs
    have hd2 : HasDerivAt (fun τ ↦ ϑ (r_of_s τ))
        (phasePlaneSlope (r_of_s s) (ϑ (r_of_s s)) * Real.cos (ϑ (r_of_s s))) s :=
      (hϑ_deriv (r_of_s s) (hr₃_sub (hr₂_sub_r₃ hr))).comp s hd1
    have hd2' : HasDerivAt (fun τ ↦ ϑ (r_of_s τ))
        (phaseCurvatureRate (r_of_s s) (ϑ (r_of_s s))) s := by
      refine hd2.congr_deriv ?_
      rw [phaseCurvatureRate_eq_cos_mul_slope, mul_comm]
    exact hd1.prodMk hd2'
  have hα_cont : ContinuousOn α (Iio s_top) := fun s hs ↦
    (hα_deriv s hs).continuousAt.continuousWithinAt
  have hα_c1 : ContDiffOn ℝ 1 α (Iio s_top) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Iio.uniqueDiffOn]
    refine ⟨fun s hs ↦ (hα_deriv s hs).differentiableAt.differentiableWithinAt, ?_⟩
    exact (contDiffOn_phasePlaneVec.continuousOn.comp hα_cont hα_dom).congr fun s hs ↦ by
      rw [derivWithin_of_isOpen isOpen_Iio hs, (hα_deriv s hs).deriv]; rfl
  have hα_sol : IsPhasePlaneSolOn (Iio s_top) α :=
    ⟨hα_c1, fun s hs ↦ ⟨hα_dom s hs,
      by rw [derivWithin_of_isOpen isOpen_Iio hs, (hα_deriv s hs).deriv]⟩⟩
  have hα0_fst : (α 0).1 = r₁ := by
    dsimp only [α]
    rw [← hs_r1]
    exact hr_s ⟨hr₁_gt, hr₁_lt_r₂⟩
  have hr_atBot : Tendsto r_of_s atBot (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set r_δ : ℝ := min (x₀ + δ / 2) ((x₀ + r₂) / 2)
    have hr_δ_mem : r_δ ∈ Ioo x₀ r₂ :=
      ⟨lt_min (by linarith only [hδ]) (by linarith only [hr₂_gt]),
        (min_le_right _ _).trans_lt (by linarith only [hr₂_gt])⟩
    set s_δ : ℝ := s_of_r r_δ
    have hs_δ_lt : s_δ < s_top := hs_maps hr_δ_mem
    refine eventually_atBot.2 ⟨s_δ, fun s hs ↦ ?_⟩
    have hs_lt : s < s_top := hs.trans_lt hs_δ_lt
    have hr_gt : x₀ < r_of_s s := (hr_mem hs_lt).1
    have hr_le : r_of_s s ≤ r_δ := by
      rw [← hr_s hr_δ_mem]
      exact hr_strictMono.monotoneOn hs_lt hs_δ_lt hs
    have hr_δ_le : r_δ ≤ x₀ + δ / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr_gt)]
    linarith only [hr_le, hr_δ_le, hδ]
  have hθ_atBot : Tendsto (fun s ↦ (α s).2) atBot (𝓝 (Real.pi / 2)) := by
    change Tendsto (fun s ↦ ϑ (r_of_s s)) atBot (𝓝 (Real.pi / 2))
    rw [← hϑ0]
    exact hϑ_cont_x₀.tendsto.comp hr_atBot
  have hα_atBot : Tendsto α atBot (𝓝 (x₀, Real.pi / 2)) := hr_atBot.prodMk_nhds hθ_atBot
  have hα_sol_Iic : IsPhasePlaneSolOn (Iic 0) α := by
    refine ⟨hα_c1.mono (Iic_subset_Iio.2 hs_top_pos), fun s hs ↦ ?_⟩
    have hs_top : s < s_top := (mem_Iic.1 hs).trans_lt hs_top_pos
    exact ⟨hα_dom s hs_top,
      (hα_deriv s hs_top).hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 s hs)⟩
  have hθ_mem_Iic : ∀ s ≤ (0 : ℝ), (α s).2 ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := fun s hs ↦ by
    have hθ := hϑ_Ioo _ (hr₂_sub_r₃ (hr_mem (hs.trans_lt hs_top_pos)))
    exact ⟨by linarith only [hθ.1, Real.pi_pos], hθ.2⟩
  obtain ⟨_, _, u, hode, hu_pt, hu_bot, hdu_top⟩ :=
    tendsto_atBot_of_isPhasePlaneSolOn_tendsto_pi_div_two hα_sol_Iic hr_atBot hθ_atBot
      hθ_mem_Iic
  rw [hα0_fst] at hode hu_pt
  refine ⟨s_top, hs_top_pos, α, r₁, hr₁_gt, hα_sol, fun s hs ↦ ?_, hα0_fst, hα_atBot,
    u, hode, hu_pt, hu_bot, hdu_top⟩
  have hr := hr_mem hs
  exact ⟨hϑ_Ioo _ (hr₂_sub_r₃ hr), hr.1⟩

end Papers.arxiv_2605_11641

