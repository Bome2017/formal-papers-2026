/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerang Li, Zipeng Wang, "On the converse of
   the Shimorin--Peláez--Rättyä--Wick theorem", arXiv:2604.10464,
   https://arxiv.org/abs/2604.10464, DOI: https://doi.org/10.4153/s0008439526102562. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_10464/README.md.
-/

public import PaperLib.Analysis.Complex.SubharmonicPotential.RemovableSingularity

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Potential-Theoretic Lemmas and Radial Logarithmic Convexity

Formalizes the three potential-theoretic lemmas from Section 3 of Yuerang Li and Zipeng Wang,
*On the converse of the Shimorin–Peláez–Rättyä–Wick theorem* (`arXiv:2604.10464`,
`2026-Shimorin_kernel-v7.tex`), proved under standard Lean axioms:

1. **Circle integrability and finiteness of negative part (Ransford Corollary 2.5.2)**: if
   `u : ℂ → EReal` is subharmonic (`Complex.IsPlurisubharmonicOn u D`) on a connected open set
   `D ⊆ ℂ`, not identically `⊥`, and `Metric.closedBall w ρ ⊆ D` (`0 < ρ`), then
   `θ ↦ u (w + circleMap 0 ρ θ)` is strictly above `⊥` almost everywhere on `Ioc 0 (2 * Real.pi)`,
   its `toReal` trace is Lebesgue integrable there, its extended-real negative part
   `θ ↦ (- min (u (w + circleMap 0 ρ θ)) 0).toENNReal` has finite `lintegral`, and for any upper
   bound `M` on `closedBall w ρ` its deficit `lintegral` is finite.
2. **Radial log-subharmonicity implies positivity on `(0, 1)` and logarithmic convexity**: if
   `φ : ℂ → ℝ` is radial and logarithmically subharmonic on `Metric.ball (0 : ℂ) 1` and not
   identically zero there, then `0 < φ (r : ℂ)` for every `r ∈ Ioo 0 1`, `Real.log (φ (e^{-t/2}))`
   agrees with `ENNReal.log (ENNReal.ofReal (φ (e^{-t/2})))` for `t > 0`, and
   `t ↦ Real.log (φ ((Real.exp (-t / 2) : ℝ) : ℂ))` is convex on `Ioi (0 : ℝ)`.
3. **Logarithmic convexity implies radial log-subharmonicity and extension across `0`**: if
   `h : ℝ → ℝ` is positive on `Ioi (0 : ℝ)` with `t ↦ Real.log (h t)` convex on `Ioi (0 : ℝ)`,
   then `radialLogConvexWeight h z = h (-2 * Real.log ‖z‖) / ‖z‖ ^ 2` is logarithmically
   subharmonic on `Metric.ball (0 : ℂ) 1 \ {0}`, and extends via `radialLogConvexWeightExt h` to a
   radial logarithmically subharmonic function on `Metric.ball (0 : ℂ) 1` when bounded above near
   `0` (in particular when `t ↦ Real.exp t * h t` is bounded above on `Ici T` for some `T > 0`).
   Conversely, every logarithmically subharmonic function on `Metric.ball (0 : ℂ) 1` is locally
   bounded above near `0`.

## Main declarations

* `Papers.arxiv_2604_10464.ae_bot_lt_circle_of_isPlurisubharmonicOn`,
  `Papers.arxiv_2604_10464.circle_integrableOn_toReal_of_isPlurisubharmonicOn`,
  `Papers.arxiv_2604_10464.circle_negPart_lintegral_lt_top_of_isPlurisubharmonicOn`,
  `Papers.arxiv_2604_10464.circle_erealAverage_gt_bot_of_isPlurisubharmonicOn`:
  Ransford Corollary 2.5.2 circle integrability and extended-real circle average above `⊥`.
* `Papers.arxiv_2604_10464.pos_of_radial_isLogSubharmonicOn`,
  `Papers.arxiv_2604_10464.bot_lt_log_of_radial_isLogSubharmonicOn`,
  `Papers.arxiv_2604_10464.coe_log_radial_eq_ennreal_log`,
  `Papers.arxiv_2604_10464.convexOn_log_radial_of_isLogSubharmonicOn`:
  strict radial positivity on `(0, 1)` and logarithmic convexity on `Ioi (0 : ℝ)`.
* `Papers.arxiv_2604_10464.radialLogConvexWeight`,
  `Papers.arxiv_2604_10464.radialLogConvexWeight_def`,
  `Papers.arxiv_2604_10464.radialLogConvexWeight_apply`,
  `Papers.arxiv_2604_10464.radialLogConvexWeight_radial`,
  `Papers.arxiv_2604_10464.radialLogConvexWeight_pos`,
  `Papers.arxiv_2604_10464.isLogSubharmonicOn_radialLogConvexWeight_punctured`,
  `Papers.arxiv_2604_10464.radialLogConvexWeightExt`,
  `Papers.arxiv_2604_10464.radialLogConvexWeightExt_def`,
  `Papers.arxiv_2604_10464.radialLogConvexWeightExt_apply`,
  `Papers.arxiv_2604_10464.radialLogConvexWeightExt_of_ne`,
  `Papers.arxiv_2604_10464.radialLogConvexWeightExt_zero`,
  `Papers.arxiv_2604_10464.radialLogConvexWeightExt_radial`,
  `Papers.arxiv_2604_10464.radialLogConvexWeightExt_pos_of_mem_Ioo`,
  `Papers.arxiv_2604_10464.isLogSubharmonicOn_radialLogConvexWeightExt_of_bddAbove`,
  `Papers.arxiv_2604_10464.isLogSubharmonicOn_radialLogConvexWeightExt`,
  `Papers.arxiv_2604_10464.exists_bddAbove_near_zero_of_isLogSubharmonicOn`:
  radial log-convex weights, removable-singularity extension across `0`, and local upper bounds
  near `0`.

## Source correspondence

`2026-Shimorin_kernel-v7.tex` (`arXiv:2604.10464`):

* Section 3, Lemma `\label{prop of subharmonic function}` (Ransford Corollary 2.5.2, ll. 582–591):
  `ae_bot_lt_circle_of_isPlurisubharmonicOn`,
  `circle_integrableOn_toReal_of_isPlurisubharmonicOn`,
  `circle_negPart_lintegral_lt_top_of_isPlurisubharmonicOn`,
  `circle_erealAverage_gt_bot_of_isPlurisubharmonicOn`.
* Section 3, Lemma `\label{lem:radial-logsubharmonic-implies-convex}` (ll. 593–734):
  `pos_of_radial_isLogSubharmonicOn`, `bot_lt_log_of_radial_isLogSubharmonicOn`,
  `coe_log_radial_eq_ennreal_log`, `convexOn_log_radial_of_isLogSubharmonicOn`.
* Section 3, Lemma `\label{lem:convex-implies-radial-logsubharmonic}` (ll. 736–860) and Section 3
  necessity growth step (ll. 901–910): `radialLogConvexWeight`,
  `isLogSubharmonicOn_radialLogConvexWeight_punctured`, `radialLogConvexWeightExt`,
  `isLogSubharmonicOn_radialLogConvexWeightExt_of_bddAbove`,
  `isLogSubharmonicOn_radialLogConvexWeightExt`,
  `exists_bddAbove_near_zero_of_isLogSubharmonicOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_10464

/-! ### 1. Circle integrability and extended-real average of subharmonic functions -/

section SubharmonicCircleAverage

private lemma exists_real_upper_bound_of_usc_compact {K : Set ℂ} (hK : IsCompact K)
    {u : ℂ → EReal} (hu_top : ∀ z ∈ K, u z < ⊤) (hu_usc : UpperSemicontinuousOn u K) :
    ∃ M : ℝ, ∀ z ∈ K, u z ≤ (M : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hu_usc.exists_isMaxOn hne hK
    have hmax_le : ∀ z ∈ K, u z ≤ u x₀ := isMaxOn_iff.1 hmax
    rcases eq_bot_or_bot_lt (u x₀) with hbot | hbot
    · exact ⟨0, fun z hz ↦ (hmax_le z hz).trans (hbot.trans_le (by simp))⟩
    · lift u x₀ to ℝ using ⟨(hu_top x₀ hx₀).ne, hbot.ne'⟩ with r
      exact ⟨r, hmax_le⟩

/-- **Almost-everywhere finiteness on circles (Ransford Corollary 2.5.2).** If `u : ℂ → EReal` is
subharmonic on a connected open set `D ⊆ ℂ` and not identically `⊥`, then
`⊥ < u (w + circleMap 0 ρ θ)` almost everywhere on `Ioc 0 (2 * Real.pi)` for every closed disc
`Metric.closedBall w ρ ⊆ D` of positive radius `0 < ρ`. -/
theorem ae_bot_lt_circle_of_isPlurisubharmonicOn {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D) :
    ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)), ⊥ < u (w + circleMap 0 ρ θ) :=
  hu.ae_bot_lt_circle hD_open hD_conn hne hρ hball

/-- **Circle `toReal` integrability (Ransford Corollary 2.5.2).** Under the hypotheses of
`ae_bot_lt_circle_of_isPlurisubharmonicOn`, the real boundary trace
`θ ↦ (u (w + circleMap 0 ρ θ)).toReal` is Lebesgue integrable on `Ioc 0 (2 * Real.pi)`. -/
theorem circle_integrableOn_toReal_of_isPlurisubharmonicOn {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D) :
    IntegrableOn (fun θ : ℝ ↦ (u (w + circleMap 0 ρ θ)).toReal)
      (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
  hu.circle_integrableOn_toReal hD_open hD_conn hne hρ hball

/-- **Finite negative-part integral on circles (Ransford Corollary 2.5.2).** For a subharmonic
function `u : ℂ → EReal` on a connected open set `D ⊆ ℂ` with `u ≢ ⊥` and any closed disc
`Metric.closedBall w ρ ⊆ D` (`0 < ρ`), the extended-real negative part
`(- min (u (w + circleMap 0 ρ θ)) 0).toENNReal` has finite Lebesgue integral on
`Ioc 0 (2 * Real.pi)`. This preserves the `-∞` (`⊥`) values faithfully without totalizing
`EReal.toReal ⊥ = 0`. -/
theorem circle_negPart_lintegral_lt_top_of_isPlurisubharmonicOn {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      (-min (u (w + circleMap 0 ρ θ)) 0).toENNReal) < ⊤ := by
  obtain ⟨M₀, hM₀⟩ := exists_real_upper_bound_of_usc_compact (isCompact_closedBall w ρ)
    (fun z hz ↦ hu.lt_top (hball hz)) (hu.upperSemicontinuousOn.mono hball)
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ z ∈ closedBall w ρ, u z ≤ (M : EReal) := fun z hz ↦
    (hM₀ z hz).trans (EReal.coe_le_coe_iff.2 (le_max_left M₀ 0))
  have hdef := hu.circle_deficit_lt_top hD_open hD_conn hne hρ hball hM
  refine lt_of_le_of_lt (lintegral_mono fun θ ↦ ?_) hdef
  have hmem : w + circleMap 0 ρ θ ∈ closedBall w ρ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hρ]
  have hle : u (w + circleMap 0 ρ θ) ≤ (M : EReal) := hM _ hmem
  refine EReal.toENNReal_le_toENNReal ?_
  rcases le_total (u (w + circleMap 0 ρ θ)) 0 with ha | ha
  · rw [min_eq_left ha]
    have h0 : (0 : EReal) ≤ (M : EReal) := by exact_mod_cast hM_nonneg
    simpa only [zero_sub] using EReal.sub_le_sub h0 le_rfl
  · rw [min_eq_right ha, neg_zero]
    have htop : u (w + circleMap 0 ρ θ) < ⊤ := hu.lt_top (hball hmem)
    have hbot : ⊥ < u (w + circleMap 0 ρ θ) := lt_of_lt_of_le (by simp) ha
    lift u (w + circleMap 0 ρ θ) to ℝ using ⟨htop.ne, hbot.ne'⟩ with r
    rw [← EReal.coe_sub, EReal.coe_nonneg]
    exact sub_nonneg.2 (EReal.coe_le_coe_iff.1 hle)

/-- **Extended-real circle average is strictly greater than `⊥` (Ransford Corollary 2.5.2).**
Representing the extended-real circle integral of `u (w + ρ e^{iθ})` as the positive-part minus
negative-part `lintegral`, the average over `Ioc 0 (2 * Real.pi)` is strictly greater than `⊥`
(and strictly less than `⊤`). -/
theorem circle_erealAverage_gt_bot_of_isPlurisubharmonicOn {u : ℂ → EReal} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hu : IsPlurisubharmonicOn u D)
    (hne : ∃ z₀ ∈ D, ⊥ < u z₀) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall w ρ ⊆ D) :
    ⊥ < (((2 * Real.pi)⁻¹ : ℝ) : EReal) *
      (((∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (u (w + circleMap 0 ρ θ)).toENNReal : ℝ≥0∞) : EReal) -
        ((∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (-min (u (w + circleMap 0 ρ θ)) 0).toENNReal : ℝ≥0∞) : EReal)) := by
  have hneg_lt : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      (-min (u (w + circleMap 0 ρ θ)) 0).toENNReal) < ⊤ :=
    circle_negPart_lintegral_lt_top_of_isPlurisubharmonicOn hD_open hD_conn hu hne hρ hball
  obtain ⟨M₀, hM₀⟩ := exists_real_upper_bound_of_usc_compact (isCompact_closedBall w ρ)
    (fun z hz ↦ hu.lt_top (hball hz)) (hu.upperSemicontinuousOn.mono hball)
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ z ∈ closedBall w ρ, u z ≤ (M : EReal) := fun z hz ↦
    (hM₀ z hz).trans (EReal.coe_le_coe_iff.2 (le_max_left M₀ 0))
  have hM_toENN : (M : EReal).toENNReal = ENNReal.ofReal M := by
    have hmax : (M : EReal) = ((max M 0 : ℝ) : EReal) := by rw [max_eq_left hM_nonneg]
    rw [hmax, ← EReal.coe_ennreal_ofReal, EReal.toENNReal_coe]
  have hpos_lt : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      (u (w + circleMap 0 ρ θ)).toENNReal) < ⊤ := by
    calc
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (u (w + circleMap 0 ρ θ)).toENNReal
          ≤ ∫⁻ _θ in Ioc (0 : ℝ) (2 * Real.pi), (M : EReal).toENNReal := by
          refine lintegral_mono fun θ ↦ EReal.toENNReal_le_toENNReal (hM _ ?_)
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hρ]
      _ = (M : EReal).toENNReal * volume (Ioc (0 : ℝ) (2 * Real.pi)) := setLIntegral_const _ _
      _ < ⊤ := by
          rw [hM_toENN, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  generalize hIpos :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (u (w + circleMap 0 ρ θ)).toENNReal) = Ipos at hpos_lt ⊢
  generalize hIneg :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (-min (u (w + circleMap 0 ρ θ)) 0).toENNReal) = Ineg
      at hneg_lt ⊢
  lift Ipos to ℝ≥0 using hpos_lt.ne
  lift Ineg to ℝ≥0 using hneg_lt.ne
  have hcoe : (((2 * Real.pi)⁻¹ : ℝ) : EReal) *
      ((((Ipos : ℝ≥0∞) : EReal) - ((Ineg : ℝ≥0∞) : EReal))) =
      (((2 * Real.pi)⁻¹ * ((Ipos : ℝ) - (Ineg : ℝ)) : ℝ) : EReal) := by
    have h1 : ((Ipos : ℝ≥0∞) : EReal) = ((Ipos : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left Ipos.coe_nonneg]
    have h2 : ((Ineg : ℝ≥0∞) : EReal) = ((Ineg : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left Ineg.coe_nonneg]
    rw [h1, h2, ← EReal.coe_sub, ← EReal.coe_mul]
  rw [hcoe]
  exact EReal.bot_lt_coe _

end SubharmonicCircleAverage

/-! ### 2. Radial log-subharmonic implies positivity on `(0, 1)` and logarithmic convexity -/

section RadialToConvex

private lemma neZero_volume_restrict_two_pi :
    NeZero (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  ⟨fun h ↦ by
    have h0 := Measure.ext_iff.1 h (Ioc 0 (2 * Real.pi)) measurableSet_Ioc
    simp only [Measure.restrict_apply_self, Real.volume_Ioc, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h0
    linarith [Real.pi_pos]⟩

/-- **Strict radial positivity on `(0, 1)`.** If `φ : ℂ → ℝ` is radial and logarithmically
subharmonic on `Metric.ball (0 : ℂ) 1` and does not vanish identically there, then `0 < φ (r : ℂ)`
for every `r ∈ Ioo 0 1`. -/
theorem pos_of_radial_isLogSubharmonicOn {φ : ℂ → ℝ}
    (hφ : IsLogSubharmonicOn φ (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, φ z = φ (‖z‖ : ℂ))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, φ z₀ ≠ 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, 0 < φ (r : ℂ) := by
  intro r hr
  let u : ℂ → EReal := fun z ↦ ENNReal.log (ENNReal.ofReal (φ z))
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := hne
  have hz₀_pos : 0 < φ z₀ := lt_of_le_of_ne (hφ.nonneg hz₀) hz₀_ne.symm
  have hz₀_bot : ⊥ < u z₀ := by
    simp only [u, ENNReal.bot_lt_log_iff, ENNReal.ofReal_pos]
    exact hz₀_pos
  have hD_conn : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hae := ae_bot_lt_circle_of_isPlurisubharmonicOn isOpen_ball hD_conn
    hφ.isPlurisubharmonicOn_log ⟨z₀, hz₀, hz₀_bot⟩ hr.1 (closedBall_subset_ball hr.2)
  have : NeZero (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := neZero_volume_restrict_two_pi
  obtain ⟨θ, hθ_bot⟩ := hae.exists
  have hmem_ball : (0 : ℂ) + circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [zero_add, mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hpos_circle : 0 < φ ((0 : ℂ) + circleMap 0 r θ) := by
    simpa only [u, ENNReal.bot_lt_log_iff, ENNReal.ofReal_pos] using hθ_bot
  have hnorm_eq : ‖(0 : ℂ) + circleMap 0 r θ‖ = r := by
    rw [zero_add, norm_circleMap_zero, abs_of_pos hr.1]
  rwa [hrad _ hmem_ball, hnorm_eq] at hpos_circle

/-- **Extended-real radial log is strictly above `⊥` on `(0, 1)`.** Under the hypotheses of
`pos_of_radial_isLogSubharmonicOn`, `⊥ < ENNReal.log (ENNReal.ofReal (φ (r : ℂ)))` for every
`r ∈ Ioo 0 1`. -/
theorem bot_lt_log_of_radial_isLogSubharmonicOn {φ : ℂ → ℝ}
    (hφ : IsLogSubharmonicOn φ (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, φ z = φ (‖z‖ : ℂ))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, φ z₀ ≠ 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, ⊥ < ENNReal.log (ENNReal.ofReal (φ (r : ℂ))) := by
  intro r hr
  rw [ENNReal.bot_lt_log_iff, ENNReal.ofReal_pos]
  exact pos_of_radial_isLogSubharmonicOn hφ hrad hne r hr

/-- **Agreement of real and extended-real radial logarithms.** Under the hypotheses of
`pos_of_radial_isLogSubharmonicOn`, for every `t > 0` the real logarithm
`Real.log (φ ((Real.exp (-t / 2) : ℝ) : ℂ))` agrees with the extended-real logarithm
`ENNReal.log (ENNReal.ofReal (φ ((Real.exp (-t / 2) : ℝ) : ℂ)))` (with zero totalization at `0`).
-/
theorem coe_log_radial_eq_ennreal_log {φ : ℂ → ℝ}
    (hφ : IsLogSubharmonicOn φ (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, φ z = φ (‖z‖ : ℂ))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, φ z₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    (Real.log (φ ((Real.exp (-t / 2) : ℝ) : ℂ)) : EReal) =
      ENNReal.log (ENNReal.ofReal (φ ((Real.exp (-t / 2) : ℝ) : ℂ))) := by
  have hmem : Real.exp (-t / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  exact (ENNReal.log_ofReal_of_pos (pos_of_radial_isLogSubharmonicOn hφ hrad hne _ hmem)).symm

/-- **Logarithmic convexity of radial log-subharmonic functions.** If `φ : ℂ → ℝ` is radial and
logarithmically subharmonic on `Metric.ball (0 : ℂ) 1` and does not vanish identically there, then
`t ↦ Real.log (φ ((Real.exp (-t / 2) : ℝ) : ℂ))` is convex on `Ioi (0 : ℝ)`. -/
theorem convexOn_log_radial_of_isLogSubharmonicOn {φ : ℂ → ℝ}
    (hφ : IsLogSubharmonicOn φ (ball (0 : ℂ) 1))
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, φ z = φ (‖z‖ : ℂ))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, φ z₀ ≠ 0) :
    ConvexOn ℝ (Ioi (0 : ℝ)) fun t : ℝ ↦ Real.log (φ ((Real.exp (-t / 2) : ℝ) : ℂ)) := by
  set g : ℝ → ℝ := fun t ↦ Real.log (φ ((Real.exp (-t / 2) : ℝ) : ℂ))
  refine ⟨convex_Ioi 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  change g (a * t₁ + b * t₂) ≤ a * g t₁ + b * g t₂
  rcases eq_or_ne t₁ t₂ with rfl | ht_ne
  · have ht_eq : a * t₁ + b * t₁ = t₁ := by linear_combination t₁ * hab
    rw [ht_eq]
    exact le_of_eq (by linear_combination -g t₁ * hab)
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  wlog ht₁₂ : t₁ < t₂ generalizing t₁ t₂ a b
  · have ht₂₁ : t₂ < t₁ := lt_of_le_of_ne (not_lt.1 ht₁₂) ht_ne.symm
    have hswap := this t₂ ht₂ t₁ ht₁ b a hb ha (by linarith) ht_ne.symm hb_pos ha_pos ht₂₁
    rwa [add_comm (b * t₂), add_comm (b * g t₂)] at hswap
  set t : ℝ := a * t₁ + b * t₂
  have ht₁_lt_t : t₁ < t := by
    have hpos : 0 < b * (t₂ - t₁) := mul_pos hb_pos (sub_pos.2 ht₁₂)
    have hdiff : t - t₁ = b * (t₂ - t₁) := by dsimp [t]; linear_combination t₁ * hab
    linarith
  have ht_lt_t₂ : t < t₂ := by
    have hpos : 0 < a * (t₂ - t₁) := mul_pos ha_pos (sub_pos.2 ht₁₂)
    have hdiff : t₂ - t = a * (t₂ - t₁) := by dsimp [t]; linear_combination -t₂ * hab
    linarith
  let r₁ : ℝ := Real.exp (-t₁ / 2)
  let r₂ : ℝ := Real.exp (-t₂ / 2)
  let r : ℝ := Real.exp (-t / 2)
  have hr₂_pos : 0 < r₂ := Real.exp_pos _
  have hr₂_lt_r : r₂ < r := Real.exp_lt_exp.2 (by linarith)
  have hr_lt_r₁ : r < r₁ := Real.exp_lt_exp.2 (by linarith)
  have hr₁_lt_one : r₁ < 1 := Real.exp_lt_one_iff.2 (by linarith [mem_Ioi.1 ht₁])
  have hr_pos : 0 < r := hr₂_pos.trans hr₂_lt_r
  have hr₁_pos : 0 < r₁ := hr_pos.trans hr_lt_r₁
  have hpos_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < φ (s : ℂ) :=
    pos_of_radial_isLogSubharmonicOn hφ hrad hne
  have hφ_r₁ : 0 < φ (r₁ : ℂ) := hpos_Ioo r₁ ⟨hr₁_pos, hr₁_lt_one⟩
  have hφ_r₂ : 0 < φ (r₂ : ℂ) :=
    hpos_Ioo r₂ ⟨hr₂_pos, hr₂_lt_r.trans (hr_lt_r₁.trans hr₁_lt_one)⟩
  have hφ_r : 0 < φ (r : ℂ) := hpos_Ioo r ⟨hr_pos, hr_lt_r₁.trans hr₁_lt_one⟩
  have hlog_div_pos : 0 < Real.log (r₁ / r₂) :=
    Real.log_pos ((one_lt_div hr₂_pos).2 (hr₂_lt_r.trans hr_lt_r₁))
  let c₁ : ℝ := (g t₁ - g t₂) / Real.log (r₁ / r₂)
  let c₀ : ℝ := (Real.log r₁ * g t₂ - Real.log r₂ * g t₁) / Real.log (r₁ / r₂)
  let H : ℂ → ℝ := fun z ↦ c₀ + c₁ * Real.log ‖z‖
  have hH_harm : HarmonicOnNhd H ({0} : Set ℂ)ᶜ := fun z hz ↦
    (harmonicAt_const c₀).add
      ((analyticAt_id.harmonicAt_log_norm (by simpa using hz)).const_smul)
  have hH_at_r₁ : ∀ {z : ℂ}, ‖z‖ = r₁ → H z = g t₁ := fun {z} hz ↦ by
    dsimp only [H, c₀, c₁]
    rw [hz, Real.log_div hr₁_pos.ne' hr₂_pos.ne']
    have hsub_ne : Real.log r₁ - Real.log r₂ ≠ 0 :=
      (Real.log_div hr₁_pos.ne' hr₂_pos.ne') ▸ hlog_div_pos.ne'
    field_simp [hsub_ne]
    ring
  have hH_at_r₂ : ∀ {z : ℂ}, ‖z‖ = r₂ → H z = g t₂ := fun {z} hz ↦ by
    dsimp only [H, c₀, c₁]
    rw [hz, Real.log_div hr₁_pos.ne' hr₂_pos.ne']
    have hsub_ne : Real.log r₁ - Real.log r₂ ≠ 0 :=
      (Real.log_div hr₁_pos.ne' hr₂_pos.ne') ▸ hlog_div_pos.ne'
    field_simp [hsub_ne]
    ring
  have hH_at_r : H (r : ℂ) = a * g t₁ + b * g t₂ := by
    dsimp only [H, c₀, c₁]
    rw [Complex.norm_of_nonneg hr_pos.le, Real.log_div hr₁_pos.ne' hr₂_pos.ne']
    have hlog₁ : Real.log r₁ = -t₁ / 2 := Real.log_exp _
    have hlog₂ : Real.log r₂ = -t₂ / 2 := Real.log_exp _
    have hlogr : Real.log r = -t / 2 := Real.log_exp _
    rw [hlog₁, hlog₂, hlogr]
    have ha_eq : a = 1 - b := by linarith
    dsimp only [t]
    rw [ha_eq]
    have hsub_ne' : -t₁ / 2 - -t₂ / 2 ≠ 0 := by linarith
    rw [div_mul_eq_mul_div (g t₁ - g t₂) (-t₁ / 2 - -t₂ / 2), ← add_div, div_eq_iff hsub_ne']
    ring
  let A : Set ℂ := ball (0 : ℂ) r₁ \ closedBall (0 : ℂ) r₂
  have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hA_bdd : Bornology.IsBounded A := isBounded_ball.subset sdiff_subset
  have hA_ball1 : A ⊆ ball (0 : ℂ) 1 := fun z hz ↦
    mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz.1).trans hr₁_lt_one)
  have hA_ne0 : A ⊆ ({0} : Set ℂ)ᶜ := fun z hz h0 ↦ by
    subst h0
    exact hz.2 (mem_closedBall_self hr₂_pos.le)
  let u : ℂ → EReal := fun z ↦ ENNReal.log (ENNReal.ofReal (φ z))
  have hdiff_psh : IsPlurisubharmonicOn (fun z ↦ u z - (H z : EReal)) A :=
    (hφ.isPlurisubharmonicOn_log.mono hA_ball1).sub_harmonicOnNhd (hH_harm.mono hA_ne0)
  have hfr : ∀ ζ ∈ frontier A,
      Filter.limsup (fun z ↦ u z - (H z : EReal)) (𝓝[A] ζ) ≤ 0 := by
    intro ζ hζ
    have hζ_cl : ζ ∈ closedBall (0 : ℂ) r₁ \ ball (0 : ℂ) r₂ :=
      (closure_minimal (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
        (isClosed_closedBall.sdiff isOpen_ball)) hζ.1
    have hζ_notA : ζ ∉ A := by
      have hfrA := hζ.2; rwa [hA_open.interior_eq] at hfrA
    have hζ_ball1 : ζ ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hζ_cl.1).trans_lt hr₁_lt_one)
    have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ by
      subst h0; exact hζ_cl.2 (mem_ball_self hr₂_pos)
    have hnorm_cases : ‖ζ‖ = r₁ ∨ ‖ζ‖ = r₂ := by
      have hle₁ : ‖ζ‖ ≤ r₁ := mem_closedBall_zero_iff.1 hζ_cl.1
      have hge₂ : r₂ ≤ ‖ζ‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hζ_cl.2)
      by_cases h1 : ‖ζ‖ = r₁
      · exact Or.inl h1
      · refine Or.inr (le_antisymm ?_ hge₂)
        by_contra! hgt
        exact hζ_notA ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne hle₁ h1),
          fun hb ↦ hgt.not_ge (mem_closedBall_zero_iff.1 hb)⟩
    have hφ_ζ_pos : 0 < φ ζ := by
      rw [hrad ζ hζ_ball1]
      rcases hnorm_cases with h1 | h2
      · rwa [h1]
      · rwa [h2]
    have hu_ζ : u ζ = (H ζ : EReal) := by
      have hu_eq : u ζ = (Real.log (φ ζ) : EReal) := ENNReal.log_ofReal_of_pos hφ_ζ_pos
      have hlog_eq : Real.log (φ ζ) = H ζ := by
        rw [hrad ζ hζ_ball1]
        rcases hnorm_cases with h1 | h2
        · rw [hH_at_r₁ h1, h1]
        · rw [hH_at_r₂ h2, h2]
      rw [hu_eq, hlog_eq]
    have : (𝓝[A] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
    have hH_cont : ContinuousAt H ζ := (hH_harm ζ (by simpa using hζ_ne0)).1.continuousAt
    have hlim_negH : Filter.limsup (fun z ↦ (-(H z) : EReal)) (𝓝[A] ζ) = (-(H ζ) : EReal) := by
      have ht_negH : ContinuousAt (fun z ↦ (-(H z) : EReal)) ζ :=
        (continuous_coe_real_ereal.comp continuous_neg).continuousAt.comp hH_cont
      have ht : Tendsto (fun z ↦ (-(H z) : EReal)) (𝓝[A] ζ) (𝓝 ((-(H ζ) : ℝ) : EReal)) :=
        ht_negH.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht.limsup_eq
    have hlim_u : Filter.limsup u (𝓝[A] ζ) ≤ (H ζ : EReal) := by
      have husc := hφ.isPlurisubharmonicOn_log.upperSemicontinuousOn.limsup_le ζ hζ_ball1
      exact ((limsup_le_limsup_of_le (nhdsWithin_mono ζ hA_ball1)).trans husc).trans_eq hu_ζ
    have hsum_eq : (fun z ↦ u z - (H z : EReal)) = u + fun z ↦ (-(H z) : EReal) :=
      funext fun z ↦ by simp only [Pi.add_apply, sub_eq_add_neg]
    rw [hsum_eq]
    have hadd_le := EReal.limsup_add_le (u := u) (v := fun z ↦ (-(H z) : EReal))
      (.inr (by rw [hlim_negH]; exact EReal.coe_ne_top _))
      (.inr (by rw [hlim_negH]; exact EReal.coe_ne_bot _))
    refine hadd_le.trans ?_
    rw [hlim_negH]
    have hzero : (H ζ : EReal) + -(H ζ : EReal) = 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    exact (add_le_add_left hlim_u _).trans_eq hzero
  have hr_mem_A : (r : ℂ) ∈ A := by
    refine ⟨mem_ball_zero_iff.2 ?_, fun hb ↦ ?_⟩
    · rwa [Complex.norm_of_nonneg hr_pos.le]
    · rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg hr_pos.le] at hb
      exact hr₂_lt_r.not_ge hb
  have hle0 := hdiff_psh.le_of_forall_frontier_limsup_le hA_open hA_bdd hfr (r : ℂ) hr_mem_A
  have hu_r : u (r : ℂ) = (g t : EReal) := ENNReal.log_ofReal_of_pos hφ_r
  rw [hu_r, hH_at_r, ← EReal.coe_sub, EReal.coe_nonpos] at hle0
  linarith

end RadialToConvex

/-! ### 3. Logarithmic convexity implies radial log-subharmonicity and extension across `0` -/

section ConvexToRadial

/-- The radial weight `z ↦ h (-2 * Real.log ‖z‖) / ‖z‖ ^ 2` associated to a profile
`h : ℝ → ℝ` on the logarithmic coordinate `t = -2 * Real.log ‖z‖`. -/
def radialLogConvexWeight (h : ℝ → ℝ) (z : ℂ) : ℝ :=
  h (-2 * Real.log ‖z‖) / ‖z‖ ^ 2

/-- Function-level unfolding of `radialLogConvexWeight`. -/
theorem radialLogConvexWeight_def (h : ℝ → ℝ) :
    radialLogConvexWeight h = fun z ↦ h (-2 * Real.log ‖z‖) / ‖z‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `radialLogConvexWeight`. -/
@[simp, grind =]
theorem radialLogConvexWeight_apply (h : ℝ → ℝ) (z : ℂ) :
    radialLogConvexWeight h z = h (-2 * Real.log ‖z‖) / ‖z‖ ^ 2 := by
  rfl

/-- `radialLogConvexWeight h` is radial on `ℂ`. -/
theorem radialLogConvexWeight_radial (h : ℝ → ℝ) (z : ℂ) :
    radialLogConvexWeight h z = radialLogConvexWeight h (‖z‖ : ℂ) := by
  simp [radialLogConvexWeight_apply]

/-- `radialLogConvexWeight h` is strictly positive on `Metric.ball (0 : ℂ) 1 \ {0}` whenever
`h` is strictly positive on `Ioi (0 : ℝ)`. -/
theorem radialLogConvexWeight_pos {h : ℝ → ℝ} (hh_pos : ∀ t > 0, 0 < h t)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    0 < radialLogConvexWeight h z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz.2)
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  have ht_pos : 0 < -2 * Real.log ‖z‖ := by
    have hlog_neg : Real.log ‖z‖ < 0 := Real.log_neg hz_pos hz_lt
    linarith
  exact div_pos (hh_pos _ ht_pos) (sq_pos_of_pos hz_pos)

/-- **Punctured-disc log-subharmonicity from logarithmic convexity.** If `h : ℝ → ℝ` is strictly
positive on `Ioi (0 : ℝ)` and `t ↦ Real.log (h t)` is convex on `Ioi (0 : ℝ)`, then
`radialLogConvexWeight h` is logarithmically subharmonic on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem isLogSubharmonicOn_radialLogConvexWeight_punctured {h : ℝ → ℝ}
    (hh_pos : ∀ t > 0, 0 < h t) (hh_conv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ Real.log (h t))) :
    IsLogSubharmonicOn (radialLogConvexWeight h) (ball (0 : ℂ) 1 \ {0}) := by
  let U : Set ℂ := ball (0 : ℂ) 1 \ {0}
  have hnonneg : ∀ z ∈ U, 0 ≤ radialLogConvexWeight h z := fun z hz ↦
    (radialLogConvexWeight_pos hh_pos hz).le
  let hHarm : ℂ → ℝ := fun z ↦ -2 * Real.log ‖z‖
  have hhHarm_harm : HarmonicOnNhd hHarm U := fun z hz ↦
    (analyticAt_id.harmonicAt_log_norm (by simpa using hz.2)).const_smul
  have hmap : MapsTo hHarm U (Ioi (0 : ℝ)) := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz.2)
    have hlog_neg : Real.log ‖z‖ < 0 := Real.log_neg hz_pos (mem_ball_zero_iff.1 hz.1)
    change 0 < -2 * Real.log ‖z‖
    linarith
  let F : ℝ → ℝ := fun t ↦ Real.log (h t) + t
  have hF_conv : ConvexOn ℝ (Ioi (0 : ℝ)) F :=
    hh_conv.add (convexOn_id (convex_Ioi (0 : ℝ)))
  have hpsh :=
    IsPlurisubharmonicOn.comp_convexOn_harmonicOnNhd hhHarm_harm isOpen_Ioi hmap hF_conv
  refine isLogSubharmonicOn_iff.2 ⟨hnonneg, hpsh.congr fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz.2)
  have hw_pos : 0 < radialLogConvexWeight h z := radialLogConvexWeight_pos hh_pos hz
  dsimp only [F, hHarm]
  rw [ENNReal.log_ofReal_of_pos hw_pos, EReal.coe_eq_coe_iff, radialLogConvexWeight_apply,
    Real.log_div (hh_pos _ (hmap hz)).ne' (sq_pos_of_pos hz_pos).ne', Real.log_pow]
  push_cast
  ring

/-- The canonical extension of `radialLogConvexWeight h` across the origin `0 : ℂ` via its deleted
`limsup` at `0`. -/
def radialLogConvexWeightExt (h : ℝ → ℝ) : ℂ → ℝ :=
  Function.update (radialLogConvexWeight h) 0 (Filter.limsup (radialLogConvexWeight h) (𝓝[≠] 0))

/-- Function-level unfolding of `radialLogConvexWeightExt`. -/
theorem radialLogConvexWeightExt_def (h : ℝ → ℝ) :
    radialLogConvexWeightExt h =
      Function.update (radialLogConvexWeight h) 0
        (Filter.limsup (radialLogConvexWeight h) (𝓝[≠] 0)) := by
  rfl

/-- Pointwise evaluation of `radialLogConvexWeightExt`. -/
@[simp low, grind =]
theorem radialLogConvexWeightExt_apply (h : ℝ → ℝ) (z : ℂ) :
    radialLogConvexWeightExt h z =
      Function.update (radialLogConvexWeight h) 0
        (Filter.limsup (radialLogConvexWeight h) (𝓝[≠] 0)) z := by
  rfl

/-- Away from `0`, `radialLogConvexWeightExt h` agrees with `radialLogConvexWeight h`. -/
@[simp, grind =]
theorem radialLogConvexWeightExt_of_ne (h : ℝ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    radialLogConvexWeightExt h z = radialLogConvexWeight h z := by
  exact Function.update_of_ne hz _ _

/-- At `0`, `radialLogConvexWeightExt h` equals the deleted `limsup` of
`radialLogConvexWeight h`. -/
@[simp, grind =]
theorem radialLogConvexWeightExt_zero (h : ℝ → ℝ) :
    radialLogConvexWeightExt h 0 = Filter.limsup (radialLogConvexWeight h) (𝓝[≠] 0) := by
  exact Function.update_self 0 _ _

/-- `radialLogConvexWeightExt h` is radial on all of `ℂ` (and in particular on
`Metric.ball (0 : ℂ) 1`). -/
theorem radialLogConvexWeightExt_radial (h : ℝ → ℝ) (z : ℂ) :
    radialLogConvexWeightExt h z = radialLogConvexWeightExt h (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    rw [radialLogConvexWeightExt_of_ne h hz, radialLogConvexWeightExt_of_ne h hnorm_ne]
    exact radialLogConvexWeight_radial h z

/-- `radialLogConvexWeightExt h` is strictly positive at every radius `r ∈ Ioo 0 1` whenever
`h` is strictly positive on `Ioi (0 : ℝ)`. -/
theorem radialLogConvexWeightExt_pos_of_mem_Ioo {h : ℝ → ℝ} (hh_pos : ∀ t > 0, 0 < h t)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < radialLogConvexWeightExt h (r : ℂ) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  rw [radialLogConvexWeightExt_of_ne h hr_ne]
  refine radialLogConvexWeight_pos hh_pos ⟨?_, hr_ne⟩
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]
  exact hr.2

/-- **Unit-disc log-subharmonicity from logarithmic convexity (general bounded-near-`0` form).**
If `h : ℝ → ℝ` is positive on `Ioi (0 : ℝ)` with `t ↦ Real.log (h t)` convex on `Ioi (0 : ℝ)`, and
`radialLogConvexWeight h` is bounded above near `0`, then `radialLogConvexWeightExt h` is
logarithmically subharmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem isLogSubharmonicOn_radialLogConvexWeightExt_of_bddAbove {h : ℝ → ℝ}
    (hh_pos : ∀ t > 0, 0 < h t) (hh_conv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ Real.log (h t)))
    (hbdd : ∃ r > 0, ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) r \ {0}, radialLogConvexWeight h z ≤ B) :
    IsLogSubharmonicOn (radialLogConvexWeightExt h) (ball (0 : ℂ) 1) := by
  rw [radialLogConvexWeightExt_def]
  have hpunc := isLogSubharmonicOn_radialLogConvexWeight_punctured hh_pos hh_conv
  exact hpunc.update_limsup_punctured isOpen_ball (mem_ball_self zero_lt_one) hbdd

/-- **Unit-disc log-subharmonicity from logarithmic convexity (`e^t h(t)` bounded at `+∞`).**
If `h : ℝ → ℝ` is positive on `Ioi (0 : ℝ)`, `t ↦ Real.log (h t)` is convex on `Ioi (0 : ℝ)`, and
`t ↦ Real.exp t * h t` is bounded above on `Ici T` for some `T > 0`, then
`radialLogConvexWeightExt h` is logarithmically subharmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem isLogSubharmonicOn_radialLogConvexWeightExt {h : ℝ → ℝ}
    (hh_pos : ∀ t > 0, 0 < h t) (hh_conv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ Real.log (h t)))
    (hbdd : ∃ T > 0, BddAbove ((fun t : ℝ ↦ Real.exp t * h t) '' Ici T)) :
    IsLogSubharmonicOn (radialLogConvexWeightExt h) (ball (0 : ℂ) 1) := by
  obtain ⟨T, _, B, hB⟩ := hbdd
  refine isLogSubharmonicOn_radialLogConvexWeightExt_of_bddAbove hh_pos hh_conv ?_
  refine ⟨Real.exp (-T / 2), Real.exp_pos _, B, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz.2)
  have hz_lt : ‖z‖ < Real.exp (-T / 2) := mem_ball_zero_iff.1 hz.1
  have hlog_lt : Real.log ‖z‖ < -T / 2 :=
    (Real.log_lt_log hz_pos hz_lt).trans_eq (Real.log_exp _)
  have ht_mem : -2 * Real.log ‖z‖ ∈ Ici T := by rw [mem_Ici]; linarith
  have hnorm_sq_eq : ‖z‖ ^ 2 = (Real.exp (-2 * Real.log ‖z‖))⁻¹ := by
    rw [← Real.exp_neg, show -(-2 * Real.log ‖z‖) = Real.log (‖z‖ ^ 2) by
      rw [Real.log_pow]; push_cast; ring]
    exact (Real.exp_log (sq_pos_of_pos hz_pos)).symm
  rw [radialLogConvexWeight_apply, hnorm_sq_eq, div_inv_eq_mul, mul_comm]
  exact hB ⟨-2 * Real.log ‖z‖, ht_mem, rfl⟩

/-- **Local upper boundedness near `0` of log-subharmonic functions.** Every logarithmically
subharmonic function `ω : ℂ → ℝ` on `Metric.ball (0 : ℂ) 1` is bounded above on some open disc
`Metric.ball (0 : ℂ) r` with `r ∈ Ioo 0 1` (since `ω` is upper semicontinuous on the compact
subdisc `Metric.closedBall (0 : ℂ) (1 / 2)`). -/
theorem exists_bddAbove_near_zero_of_isLogSubharmonicOn {ω : ℂ → ℝ}
    (hω : IsLogSubharmonicOn ω (ball (0 : ℂ) 1)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) r, ω z ≤ B := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have husc : UpperSemicontinuousOn ω (closedBall (0 : ℂ) (1 / 2)) :=
    hω.upperSemicontinuousOn.mono (closedBall_subset_ball hhalf_lt)
  obtain ⟨z₀, _, hmax⟩ := husc.exists_isMaxOn
    ⟨0, mem_closedBall_self hhalf_pos.le⟩ (isCompact_closedBall (0 : ℂ) (1 / 2))
  exact ⟨1 / 2, ⟨hhalf_pos, hhalf_lt⟩, ω z₀, fun z hz ↦
    isMaxOn_iff.1 hmax z (ball_subset_closedBall hz)⟩

end ConvexToRadial

end Papers.arxiv_2604_10464
