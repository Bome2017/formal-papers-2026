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

public import Papers.arxiv_2605_11641.MaximalDomain
public import Papers.arxiv_2605_11641.PhasePlane
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Maximal Phase-Plane Trajectory Bridge and Off-Axis Radial Solutions

This module completes the correspondence between the maximal radial solution `maximalRadialSol`
from Theorem `\ref{t2}` and the unit-speed arc-length and phase-plane systems `\eqref{p1}` and
`\eqref{sys}`, and formalizes the off-axis existence and non-intersection remarks from Section 2
of Rafael López, *"The Newton's problem assuming non-constant density of the fluid"*
(`arXiv:2605.11641`).

## Main declarations

* `Papers.«arxiv-2605.11641».maximalArcLength`,
  `Papers.«arxiv-2605.11641».maximalArcLengthTotal`,
  `Papers.«arxiv-2605.11641».maximalArcX`, `Papers.«arxiv-2605.11641».maximalArcY`,
  `Papers.«arxiv-2605.11641».maximalArcTheta`:
  the exact unit-speed arc-length reparametrization of `maximalRadialSol` over `[0, maximalRadius)`
  with finite total arc-length `maximalArcLengthTotal`.
* `Papers.«arxiv-2605.11641».isArcLengthSolOn_maximalArc`,
  `Papers.«arxiv-2605.11641».isPhasePlaneSolOn_maximalArc`,
  `Papers.«arxiv-2605.11641».deriv_maximalArcTheta_pos`,
  `Papers.«arxiv-2605.11641».tendsto_maximalArc_zero`,
  `Papers.«arxiv-2605.11641».tendsto_maximalArc_total`:
  full `IsArcLengthSolOn` and `IsPhasePlaneSolOn` embedding, strictly positive curvature `θ' > 0`,
  and exact terminal limits `(x, y, θ) → (0, 0, 0)` at `s → 0⁺` and
  `(r_M, u(r_M), π / 6)` at `s → maximalArcLengthTotal⁻`.
* `Papers.«arxiv-2605.11641».exists_isRadialODESolOn_offAxis`,
  `Papers.«arxiv-2605.11641».derivWithin_pos_of_isRadialODESolOn_Ioc`,
  `Papers.«arxiv-2605.11641».not_exists_isRadialODESolOn_Ioc_zero_of_deriv_nonpos`,
  `Papers.«arxiv-2605.11641».exists_offAxis_isRadialODESolOn_not_extendable_to_zero`,
  `Papers.«arxiv-2605.11641».orthogonal_extension_slope_bounds`:
  local existence of classical `C²` off-axis solutions with `u(r₀) = 0` (`r₀ > 0`,
  `3 p₀² - 1 ≠ 0`), strict slope positivity for any radial solution reaching `(0, r₀]`,
  non-extendability to `(0, r₀]` when `p₀ ≤ 0`, and slope bounds `(0, 1 / √3)` for orthogonal
  extensions to `(0, r₀]`.

## Source correspondence

* Section 2 (lines 232–235 of `arXiv:2605.11641v1`): arc-length bridge, positive curvature
  `θ'(s) > 0`, and terminal limit `θ → π / 6`, `x → r_M < ∞`.
* Section 2 (line 244 of `arXiv:2605.11641v1`, sentence 1): off-axis radial solutions with
  `u(r₀) = 0`, `r₀ > 0`.
-/

public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal
open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

/-! ### Section 1: Arc-Length Parametrization and Phase-Plane Trajectory of `maximalRadialSol` -/

private def maximalSlopeClamped (r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if r < maximalRadius then derivWithin maximalRadialSol (Ico 0 maximalRadius) r
  else criticalSlope

private lemma continuous_maximalSlopeClamped : Continuous maximalSlopeClamped := by
  have hw_c1 : ContDiffOn ℝ 1 (derivWithin maximalRadialSol (Ico 0 maximalRadius))
      (Ico 0 maximalRadius) :=
    isRadialODESolOn_maximalRadialSol.1.derivWithin (uniqueDiffOn_Ico 0 maximalRadius)
      (by norm_num)
  have hw_cont : ContinuousOn (derivWithin maximalRadialSol (Ico 0 maximalRadius))
      (Ico 0 maximalRadius) := hw_c1.continuousOn
  have hrm := maximalRadius_pos
  rw [continuous_iff_continuousAt]; intro s
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hs0] with t (ht : t < 0)
    simp only [maximalSlopeClamped]; split_ifs <;> linarith
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨(continuousWithinAt_const (x := (0 : ℝ)) (s := Iic 0) (b := (0 : ℝ))).congr
      (fun t ht ↦ by simp only [maximalSlopeClamped]; split_ifs <;> linarith [mem_Iic.1 ht])
      (by simp only [maximalSlopeClamped]; split_ifs <;> linarith), ?_⟩
    have hleft : Tendsto (derivWithin maximalRadialSol (Ico 0 maximalRadius)) (𝓝[≥] (0 : ℝ))
        (𝓝 (derivWithin maximalRadialSol (Ico 0 maximalRadius) 0)) :=
      (hw_cont 0 ⟨le_rfl, hrm⟩).tendsto.mono_left
        (nhdsWithin_le_iff.2 (Ico_mem_nhdsGE hrm))
    have hev : maximalSlopeClamped =ᶠ[𝓝[≥] (0 : ℝ)]
        derivWithin maximalRadialSol (Ico 0 maximalRadius) := by
      filter_upwards [self_mem_nhdsWithin, Ico_mem_nhdsGE hrm] with t ht1 ht2
      rcases eq_or_lt_of_le (mem_Ici.1 ht1) with rfl | ht_pos
      · simp only [maximalSlopeClamped, le_rfl, ↓reduceIte, derivWithin_maximalRadialSol_zero]
      · simp only [maximalSlopeClamped]; split_ifs <;> linarith [ht2.2]
    exact (hleft.congr' hev.symm).trans
      (by simp [maximalSlopeClamped, derivWithin_maximalRadialSol_zero])
  · rcases lt_trichotomy s maximalRadius with hsb | hs_eq | hsb
    · refine ((hw_cont s ⟨hs0.le, hsb⟩).continuousAt
        (mem_nhds_iff.2 ⟨Ioo 0 maximalRadius, Ioo_subset_Ico_self, isOpen_Ioo, hs0, hsb⟩)).congr
        ?_
      filter_upwards [Ioo_mem_nhds hs0 hsb] with t ht
      simp only [maximalSlopeClamped]; split_ifs <;> linarith [ht.1, ht.2]
    · rw [hs_eq, continuousAt_iff_continuous_left_right]
      have hfb : maximalSlopeClamped maximalRadius = criticalSlope := by
        simp only [maximalSlopeClamped]; split_ifs <;> linarith
      refine ⟨?_, (continuousWithinAt_const (x := maximalRadius)
        (s := Ici maximalRadius) (b := criticalSlope)).congr
        (fun t ht ↦ by simp only [maximalSlopeClamped]; split_ifs <;> linarith [mem_Ici.1 ht])
        (by simp only [maximalSlopeClamped]; split_ifs <;> linarith)⟩
      rw [ContinuousWithinAt, hfb, show (Iic maximalRadius : Set ℝ) = Iio maximalRadius ∪
        {maximalRadius} by ext x; simp [le_iff_lt_or_eq], nhdsWithin_union, tendsto_sup]
      refine ⟨tendsto_deriv_maximalRadialSol_maximalRadius.congr' ?_,
        by simpa [hfb] using tendsto_pure_nhds maximalSlopeClamped maximalRadius⟩
      filter_upwards [Ioo_mem_nhdsLT hrm] with t ht
      simp only [maximalSlopeClamped]; split_ifs <;> linarith [ht.1, ht.2]
    · refine (continuousAt_const (y := criticalSlope)).congr ?_
      filter_upwards [Ioi_mem_nhds hsb] with t (ht : maximalRadius < t)
      simp only [maximalSlopeClamped]; split_ifs <;> linarith

private lemma maximalSlopeClamped_mem {r : ℝ} :
    maximalSlopeClamped r ∈ Icc 0 criticalSlope := by
  simp only [maximalSlopeClamped]; split_ifs with h1 h2
  · exact ⟨le_rfl, criticalSlope_pos.le⟩
  · have hpos := derivWithin_pos_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol
      ⟨not_le.1 h1, h2⟩
    have hlt := derivWithin_lt_criticalSlope_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol
      derivWithin_maximalRadialSol_zero (Ioo_subset_Ico_self ⟨not_le.1 h1, h2⟩)
    exact ⟨hpos.le, hlt.le⟩
  · exact ⟨criticalSlope_pos.le, le_rfl⟩

private lemma maximalRadialSol_deriv_eq_derivWithin {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    deriv maximalRadialSol r = derivWithin maximalRadialSol (Ico 0 maximalRadius) r := by
  have hsub : Ioo 0 maximalRadius ⊆ Ico 0 maximalRadius := Ioo_subset_Ico_self
  rw [← derivWithin_of_isOpen isOpen_Ioo hr,
    derivWithin_subset hsub (uniqueDiffOn_Ioo 0 maximalRadius r hr)
      ((isRadialODESolOn_maximalRadialSol.1.differentiableOn (by norm_num)) r (hsub hr))]

private lemma maximalSlopeClamped_eq_deriv {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    maximalSlopeClamped r = deriv maximalRadialSol r := by
  rw [maximalSlopeClamped, ite_eq_right (not_le.2 hr.1), ite_eq_left hr.2,
    maximalRadialSol_deriv_eq_derivWithin hr]

private lemma contDiffOn_deriv_maximalRadialSol :
    ContDiffOn ℝ 1 (deriv maximalRadialSol) (Ioo 0 maximalRadius) :=
  isRadialODESolOn_maximalRadialSol.Ioo_of_Ico.1.deriv_of_isOpen isOpen_Ioo (by norm_num)

private lemma tan_pi_div_six_eq_criticalSlope : Real.tan (Real.pi / 6) = criticalSlope := by
  rw [Real.tan_pi_div_six, criticalSlope_def]

/-- Unit-speed arc-length function `s(r) = ∫₀^r √(1 + u'(t)²) dt` extending `maximalRadialSol`
monotonically across `ℝ`. -/
def maximalArcLength (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, Real.sqrt (1 + maximalSlopeClamped t ^ 2)

/-- Integral formula `maximalArcLength r = ∫₀^r √(1 + u'(t)²) dt` for `r ∈ [0, r_M]`. -/
theorem maximalArcLength_eq_integral {r : ℝ} (hr : r ∈ Icc 0 maximalRadius) :
    maximalArcLength r =
      ∫ t in (0 : ℝ)..r,
        Real.sqrt (1 + derivWithin maximalRadialSol (Ico 0 maximalRadius) t ^ 2) := by
  rw [maximalArcLength]
  refine intervalIntegral.integral_congr_ae ?_
  have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.2 (by simp)
  have hneR : ∀ᵐ t ∂volume, t ≠ maximalRadius := ae_iff.2 (by simp)
  filter_upwards [hne0, hneR] with t ht0 htR hmem
  rw [uIoc_of_le hr.1] at hmem
  have h0_lt : 0 < t := lt_of_le_of_ne hmem.1.le (Ne.symm ht0)
  have ht_lt : t < maximalRadius := lt_of_le_of_ne (hmem.2.trans hr.2) htR
  rw [maximalSlopeClamped, ite_eq_right (not_le.2 h0_lt), ite_eq_left ht_lt]

@[simp, grind =]
theorem maximalArcLength_zero : maximalArcLength 0 = 0 := by
  rw [maximalArcLength, intervalIntegral.integral_same]

/-- Total finite arc-length `L_M = s(r_M) < ∞` of the maximal radial profile on `[0, r_M)`. -/
def maximalArcLengthTotal : ℝ := maximalArcLength maximalRadius

theorem maximalArcLengthTotal_def :
    maximalArcLengthTotal = maximalArcLength maximalRadius := by
  rfl

private lemma continuous_arcIntegrand :
    Continuous fun t ↦ Real.sqrt (1 + maximalSlopeClamped t ^ 2) :=
  (continuous_const.add (continuous_maximalSlopeClamped.pow 2)).sqrt

private lemma one_le_arcIntegrand (t : ℝ) :
    1 ≤ Real.sqrt (1 + maximalSlopeClamped t ^ 2) := by
  nth_rw 1 [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (maximalSlopeClamped t)])

private lemma arcIntegrand_le_two_div_sqrt_three (t : ℝ) :
    Real.sqrt (1 + maximalSlopeClamped t ^ 2) ≤ 2 / Real.sqrt 3 := by
  have hmem := maximalSlopeClamped_mem (r := t)
  have hsq : maximalSlopeClamped t ^ 2 ≤ 1 / 3 := by
    rw [← criticalSlope_sq]
    exact sq_le_sq' (by linarith [criticalSlope_pos, hmem.1]) hmem.2
  have h43 : Real.sqrt (1 + maximalSlopeClamped t ^ 2) ≤ Real.sqrt (4 / 3) :=
    Real.sqrt_le_sqrt (by linarith)
  have h_eq : Real.sqrt (4 / 3) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact h_eq ▸ h43

private lemma hasDerivAt_maximalArcLength_clamped (r : ℝ) :
    HasDerivAt maximalArcLength (Real.sqrt (1 + maximalSlopeClamped r ^ 2)) r := by
  change HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, Real.sqrt (1 + maximalSlopeClamped t ^ 2)) _ r
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_arcIntegrand.intervalIntegrable 0 r)
    continuous_arcIntegrand.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_arcIntegrand.continuousAt

theorem hasDerivAt_maximalArcLength {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    HasDerivAt maximalArcLength (Real.sqrt (1 + deriv maximalRadialSol r ^ 2)) r := by
  simpa [maximalSlopeClamped_eq_deriv hr] using hasDerivAt_maximalArcLength_clamped r

theorem strictMono_maximalArcLength : StrictMono maximalArcLength :=
  strictMono_of_deriv_pos fun r ↦ by
    rw [(hasDerivAt_maximalArcLength_clamped r).deriv]
    exact lt_of_lt_of_le zero_lt_one (one_le_arcIntegrand r)

theorem continuous_maximalArcLength : Continuous maximalArcLength :=
  continuous_iff_continuousAt.2 fun r ↦ (hasDerivAt_maximalArcLength_clamped r).continuousAt

theorem maximalArcLength_ge_self {r : ℝ} (hr : 0 ≤ r) : r ≤ maximalArcLength r := by
  have h1 : r = ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by simp
  rw [maximalArcLength]; nth_rw 1 [h1]
  exact intervalIntegral.integral_mono_on hr (continuous_const.intervalIntegrable 0 r)
    (continuous_arcIntegrand.intervalIntegrable 0 r) fun t _ ↦ one_le_arcIntegrand t

theorem maximalArcLength_le_self {r : ℝ} (hr : r ≤ 0) : maximalArcLength r ≤ r := by
  have h1 : ∫ _ in r..(0 : ℝ), (1 : ℝ) ≤ ∫ t in r..(0 : ℝ),
      Real.sqrt (1 + maximalSlopeClamped t ^ 2) :=
    intervalIntegral.integral_mono_on hr (continuous_const.intervalIntegrable r 0)
      (continuous_arcIntegrand.intervalIntegrable r 0) fun t _ ↦ one_le_arcIntegrand t
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, zero_sub,
    intervalIntegral.integral_symm 0 r] at h1
  change -r ≤ -maximalArcLength r at h1; linarith

theorem surjective_maximalArcLength : Function.Surjective maximalArcLength := fun s ↦ by
  have hle : maximalArcLength (-|s| - 1) ≤ s :=
    (maximalArcLength_le_self (by linarith [abs_nonneg s])).trans (by linarith [neg_abs_le s])
  have hge : s ≤ maximalArcLength (|s| + 1) :=
    (by linarith [le_abs_self s] : s ≤ |s| + 1).trans
      (maximalArcLength_ge_self (by positivity))
  exact intermediate_value_Icc (by linarith [abs_nonneg s])
    continuous_maximalArcLength.continuousOn ⟨hle, hge⟩ |>.imp fun _ h ↦ h.2

theorem maximalArcLengthTotal_pos : 0 < maximalArcLengthTotal := by
  rw [maximalArcLengthTotal_def, ← maximalArcLength_zero]
  exact strictMono_maximalArcLength maximalRadius_pos

theorem maximalArcLengthTotal_le :
    maximalArcLengthTotal ≤ (2 / Real.sqrt 3) * maximalRadius := by
  rw [maximalArcLengthTotal_def, maximalArcLength]
  have h := intervalIntegral.integral_mono_on maximalRadius_pos.le
    (continuous_arcIntegrand.intervalIntegrable 0 maximalRadius)
    (continuous_const.intervalIntegrable (μ := volume) 0 maximalRadius)
    fun t _ ↦ arcIntegrand_le_two_div_sqrt_three t
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h
  exact h

/-- Unit-speed radial coordinate `x(s) = s⁻¹` inverting `maximalArcLength`. -/
def maximalArcX (s : ℝ) : ℝ := Function.invFun maximalArcLength s

/-- Vertical profile coordinate `y(s) = maximalRadialSol (x(s))` in the arc-length system. -/
def maximalArcY (s : ℝ) : ℝ := maximalRadialSol (maximalArcX s)

/-- Slope angle `θ(s) = arctan(u'(x(s)))` in the arc-length and phase-plane systems. -/
def maximalArcTheta (s : ℝ) : ℝ := Real.arctan (deriv maximalRadialSol (maximalArcX s))

theorem maximalArcY_eq (s : ℝ) : maximalArcY s = maximalRadialSol (maximalArcX s) := by rfl
theorem maximalArcTheta_eq (s : ℝ) :
    maximalArcTheta s = Real.arctan (deriv maximalRadialSol (maximalArcX s)) := by rfl

@[simp, grind =]
theorem maximalArcLength_maximalArcX (s : ℝ) : maximalArcLength (maximalArcX s) = s :=
  Function.invFun_eq (surjective_maximalArcLength s)

@[simp, grind =]
theorem maximalArcX_maximalArcLength (r : ℝ) : maximalArcX (maximalArcLength r) = r :=
  strictMono_maximalArcLength.injective (maximalArcLength_maximalArcX _)

@[simp, grind =]
theorem maximalArcX_zero : maximalArcX 0 = 0 := by
  nth_rw 1 [← maximalArcLength_zero]
  exact maximalArcX_maximalArcLength 0

@[simp, grind =]
theorem maximalArcX_total : maximalArcX maximalArcLengthTotal = maximalRadius := by
  rw [maximalArcLengthTotal_def, maximalArcX_maximalArcLength]

theorem strictMono_maximalArcX : StrictMono maximalArcX := fun s₁ s₂ hlt ↦ by
  by_contra! hle
  linarith [strictMono_maximalArcLength.monotone hle, maximalArcLength_maximalArcX s₁,
    maximalArcLength_maximalArcX s₂]

theorem continuous_maximalArcX : Continuous maximalArcX := by
  rw [Metric.continuous_iff]; intro s₀ ε hε
  set s₁ := maximalArcLength (maximalArcX s₀ - ε)
  set s₂ := maximalArcLength (maximalArcX s₀ + ε)
  have hs₁ : s₁ < s₀ := by
    calc s₁ < maximalArcLength (maximalArcX s₀) := strictMono_maximalArcLength (by linarith)
      _ = s₀ := maximalArcLength_maximalArcX s₀
  have hs₂ : s₀ < s₂ := by
    calc s₀ = maximalArcLength (maximalArcX s₀) := (maximalArcLength_maximalArcX s₀).symm
      _ < s₂ := strictMono_maximalArcLength (by linarith)
  refine ⟨min (s₀ - s₁) (s₂ - s₀), lt_min (by linarith) (by linarith), fun s hs ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hs ⊢
  have hlt1 : s₁ < s := by linarith [min_le_left (s₀ - s₁) (s₂ - s₀)]
  have hlt2 : s < s₂ := by linarith [min_le_right (s₀ - s₁) (s₂ - s₀)]
  have hx1 := strictMono_maximalArcX hlt1; rw [maximalArcX_maximalArcLength] at hx1
  have hx2 := strictMono_maximalArcX hlt2; rw [maximalArcX_maximalArcLength] at hx2
  exact ⟨by linarith, by linarith⟩

theorem maximalArcX_mapsTo_Ioo :
    MapsTo maximalArcX (Ioo 0 maximalArcLengthTotal) (Ioo 0 maximalRadius) := fun s hs ↦
  ⟨by rw [← maximalArcX_zero]; exact strictMono_maximalArcX hs.1,
    by rw [← maximalArcX_total]; exact strictMono_maximalArcX hs.2⟩

theorem maximalArcX_surjOn_Ioo :
    SurjOn maximalArcX (Ioo 0 maximalArcLengthTotal) (Ioo 0 maximalRadius) := fun r hr ↦
  ⟨maximalArcLength r,
    ⟨by rw [← maximalArcLength_zero]; exact strictMono_maximalArcLength hr.1,
      by rw [maximalArcLengthTotal_def]; exact strictMono_maximalArcLength hr.2⟩,
    maximalArcX_maximalArcLength r⟩

theorem hasDerivAt_maximalArcX {s : ℝ} (hs : s ∈ Ioo 0 maximalArcLengthTotal) :
    HasDerivAt maximalArcX
      (1 / Real.sqrt (1 + deriv maximalRadialSol (maximalArcX s) ^ 2)) s := by
  have hx := maximalArcX_mapsTo_Ioo hs
  have hpos : 0 < Real.sqrt (1 + maximalSlopeClamped (maximalArcX s) ^ 2) :=
    lt_of_lt_of_le zero_lt_one (one_le_arcIntegrand _)
  have hinv := (hasDerivAt_maximalArcLength_clamped (maximalArcX s)).of_local_left_inverse
    continuous_maximalArcX.continuousAt hpos.ne'
    (Eventually.of_forall maximalArcLength_maximalArcX)
  rwa [maximalSlopeClamped_eq_deriv hx, ← one_div] at hinv

theorem contDiffOn_maximalArcX :
    ContDiffOn ℝ 1 maximalArcX (Ioo 0 maximalArcLengthTotal) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun s hs ↦ (hasDerivAt_maximalArcX hs).differentiableAt.differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn
      (fun s ↦ 1 / Real.sqrt (1 + deriv maximalRadialSol (maximalArcX s) ^ 2))
      (Ioo 0 maximalArcLengthTotal) :=
    ContinuousOn.div continuousOn_const
      ((continuousOn_const.add
        ((contDiffOn_deriv_maximalRadialSol.continuousOn.comp continuous_maximalArcX.continuousOn
          maximalArcX_mapsTo_Ioo).pow 2)).sqrt)
      fun _ _ ↦ by positivity
  exact hcont.congr fun s hs ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioo hs, (hasDerivAt_maximalArcX hs).deriv]

private lemma maximalRadialSol_subcritical_deriv {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    3 * deriv maximalRadialSol r ^ 2 - 1 ≠ 0 := by
  have hdw := maximalRadialSol_deriv_eq_derivWithin hr
  have hpos := derivWithin_pos_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol hr
  have hlt := derivWithin_lt_criticalSlope_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol
    derivWithin_maximalRadialSol_zero (Ioo_subset_Ico_self hr)
  rw [← hdw] at hpos hlt
  have hsq : deriv maximalRadialSol r ^ 2 < 1 / 3 := by
    rw [← criticalSlope_sq]; nlinarith [criticalSlope_pos]
  linarith

private lemma isRadialODESolOn_Ioo_subinterval {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hb₀ : b₀ ≤ maximalRadius) :
    IsRadialODESolOn (Ioo a₀ b₀) maximalRadialSol := by
  have hsub : Ioo a₀ b₀ ⊆ Ico 0 maximalRadius := fun r hr ↦ ⟨ha₀.trans hr.1.le, hr.2.trans_le hb₀⟩
  have hnhds : ∀ r ∈ Ioo a₀ b₀, Ioo a₀ b₀ =ᶠ[𝓝 r] Ico 0 maximalRadius := fun r hr ↦ by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using
      ⟨fun h ↦ hsub h, fun _ ↦ ht⟩
  refine ⟨isRadialODESolOn_maximalRadialSol.1.mono hsub, fun r hr ↦ ?_⟩
  have heq : derivWithin maximalRadialSol (Ioo a₀ b₀) =ᶠ[𝓝 r]
      derivWithin maximalRadialSol (Ico 0 maximalRadius) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using derivWithin_congr_set (hnhds t ht)
  have hd2 : iteratedDerivWithin 2 maximalRadialSol (Ioo a₀ b₀) r =
      iteratedDerivWithin 2 maximalRadialSol (Ico 0 maximalRadius) r := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_of_isOpen isOpen_Ioo hr, heq.deriv_eq,
      ← derivWithin_congr_set (hnhds r hr), derivWithin_of_isOpen isOpen_Ioo hr]
  rw [derivWithin_congr_set (hnhds r hr), hd2]
  exact isRadialODESolOn_maximalRadialSol.2 r (hsub hr)

/-- The maximal radial solution `maximalRadialSol` parametrized by unit arc-length solves the
arc-length ODE system `\eqref{p1}` on `(0, maximalArcLengthTotal)`. -/
theorem isArcLengthSolOn_maximalArc :
    IsArcLengthSolOn (Ioo 0 maximalArcLengthTotal) maximalArcX maximalArcY maximalArcTheta := by
  have hy_c1 : ContDiffOn ℝ 1 maximalArcY (Ioo 0 maximalArcLengthTotal) := by
    rw [show maximalArcY = fun t ↦ maximalRadialSol (maximalArcX t) from funext maximalArcY_eq]
    exact (isRadialODESolOn_maximalRadialSol.Ioo_of_Ico.1.of_le (by norm_num)).comp
      contDiffOn_maximalArcX maximalArcX_mapsTo_Ioo
  have hθ_c1 : ContDiffOn ℝ 1 maximalArcTheta (Ioo 0 maximalArcLengthTotal) := by
    rw [show maximalArcTheta = fun t ↦ Real.arctan (deriv maximalRadialSol (maximalArcX t)) from
      funext maximalArcTheta_eq]
    exact (Real.contDiff_arctan.contDiffOn (s := univ)).comp
      (contDiffOn_deriv_maximalRadialSol.comp contDiffOn_maximalArcX maximalArcX_mapsTo_Ioo)
      (mapsTo_univ _ _)
  refine ⟨contDiffOn_maximalArcX, hy_c1, hθ_c1, fun s hs ↦ ?_⟩
  set s₀ := s / 2
  set a₀ := maximalArcX s₀
  have hs₀_pos : 0 < s₀ := half_pos hs.1
  have ha₀_pos : 0 < a₀ := by
    rw [← maximalArcX_zero]; exact strictMono_maximalArcX hs₀_pos
  have hs₀_lt : s₀ < maximalArcLengthTotal := by
    dsimp only [s₀]; linarith [hs.1, hs.2]
  have hmaps : MapsTo maximalArcX (Ioo s₀ maximalArcLengthTotal) (Ioo a₀ maximalRadius) :=
    fun t ht ↦
      ⟨strictMono_maximalArcX ht.1, by rw [← maximalArcX_total]; exact strictMono_maximalArcX ht.2⟩
  have hsub_arc := isArcLengthSolOn_of_isRadialODESolOn isOpen_Ioo ha₀_pos
    (isRadialODESolOn_Ioo_subinterval ha₀_pos.le le_rfl)
    (fun r hr ↦ maximalRadialSol_subcritical_deriv ⟨ha₀_pos.trans hr.1, hr.2⟩)
    (contDiffOn_maximalArcX.mono fun t ht ↦ ⟨hs₀_pos.trans ht.1, ht.2⟩)
    hmaps
    fun t ht ↦ (hasDerivAt_maximalArcX ⟨hs₀_pos.trans ht.1, ht.2⟩).deriv
  have hs_sub : s ∈ Ioo s₀ maximalArcLengthTotal := ⟨by dsimp only [s₀]; linarith [hs.1], hs.2⟩
  obtain ⟨hx0, hden, hdx, hdy, hdθ⟩ := hsub_arc.2.2.2 s hs_sub
  rw [derivWithin_of_isOpen isOpen_Ioo hs_sub] at hdx hdy hdθ
  refine ⟨hx0, ?_, ?_, ?_, ?_⟩
  · simpa [maximalArcTheta_eq] using hden
  · rw [derivWithin_of_isOpen isOpen_Ioo hs]; simpa [maximalArcTheta_eq] using hdx
  · rw [derivWithin_of_isOpen isOpen_Ioo hs,
      show maximalArcY = fun t ↦ maximalRadialSol (maximalArcX t) from funext maximalArcY_eq]
    simpa [maximalArcTheta_eq] using hdy
  · rw [derivWithin_of_isOpen isOpen_Ioo hs,
      show maximalArcTheta = fun t ↦ Real.arctan (deriv maximalRadialSol (maximalArcX t)) from
        funext maximalArcTheta_eq]
    simpa [maximalArcTheta_eq] using hdθ

/-- The projection `(maximalArcX, maximalArcTheta)` is a classical phase-plane trajectory of
`\eqref{sys}` on `(0, maximalArcLengthTotal)`. -/
theorem isPhasePlaneSolOn_maximalArc :
    IsPhasePlaneSolOn (Ioo 0 maximalArcLengthTotal)
      (fun s ↦ (maximalArcX s, maximalArcTheta s)) :=
  isArcLengthSolOn_maximalArc.isPhasePlaneSolOn isOpen_Ioo.uniqueDiffOn

/-- Angular range `0 < θ(s) < π / 6` along the maximal radial phase-plane orbit. -/
theorem maximalArcTheta_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 maximalArcLengthTotal) :
    maximalArcTheta s ∈ Ioo 0 (Real.pi / 6) := by
  have hx := maximalArcX_mapsTo_Ioo hs
  have hdw := maximalRadialSol_deriv_eq_derivWithin hx
  have hpos := hdw ▸ derivWithin_pos_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol hx
  have hlt := hdw ▸
    derivWithin_lt_criticalSlope_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol
      derivWithin_maximalRadialSol_zero (Ioo_subset_Ico_self hx)
  rw [maximalArcTheta_eq]
  refine ⟨Real.arctan_pos.2 hpos, ?_⟩
  rw [← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 6)
    (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 2)]
  exact Real.arctan_strictMono (tan_pi_div_six_eq_criticalSlope ▸ hlt)

/-- Strictly positive curvature `θ'(s) > 0` along the maximal radial orbit for all
`s ∈ (0, maximalArcLengthTotal)`. -/
theorem deriv_maximalArcTheta_pos {s : ℝ} (hs : s ∈ Ioo 0 maximalArcLengthTotal) :
    0 < deriv maximalArcTheta s := by
  have hx := maximalArcX_mapsTo_Ioo hs
  have hθ_mem := maximalArcTheta_mem_Ioo hs
  have hcos : 0 < Real.cos (maximalArcTheta s) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ_mem.1, Real.pi_pos], by linarith [hθ_mem.2, Real.pi_pos]⟩
  have heq : deriv maximalArcTheta s =
      phaseCurvatureRate (maximalArcX s) (maximalArcTheta s) := by
    rw [← derivWithin_of_isOpen isOpen_Ioo hs]
    exact (isArcLengthSolOn_maximalArc.2.2.2 s hs).2.2.2.2
  rw [heq]
  have hu_oo : IsRadialODESolOn (Ioo 0 maximalRadius) maximalRadialSol :=
    isRadialODESolOn_maximalRadialSol.Ioo_of_Ico
  have htan : Real.tan (maximalArcTheta s) =
      derivWithin maximalRadialSol (Ioo 0 maximalRadius) (maximalArcX s) := by
    rw [maximalArcTheta_eq, Real.tan_arctan, derivWithin_of_isOpen isOpen_Ioo hx]
  have hcrit : 3 * Real.tan (maximalArcTheta s) ^ 2 - 1 ≠ 0 := by
    rw [maximalArcTheta_eq, Real.tan_arctan]; exact maximalRadialSol_subcritical_deriv hx
  rw [phaseCurvatureRate_eq_cos_cube_mul_iteratedDerivWithin hu_oo hx hx.1.ne' hcos.ne' htan hcrit]
  have hge := iteratedDerivWithin_two_ge_of_isRadialODESolOn maximalRadius_pos
    isRadialODESolOn_maximalRadialSol derivWithin_maximalRadialSol_zero (Ioo_subset_Ico_self hx)
  have hd2_eq : iteratedDerivWithin 2 maximalRadialSol (Ioo 0 maximalRadius) (maximalArcX s) =
      iteratedDerivWithin 2 maximalRadialSol (Ico 0 maximalRadius) (maximalArcX s) := by
    have hnhds : Ioo 0 maximalRadius =ᶠ[𝓝 (maximalArcX s)] Ico 0 maximalRadius := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using
        ⟨fun h ↦ Ioo_subset_Ico_self h, fun _ ↦ ht⟩
    have heq_d : derivWithin maximalRadialSol (Ioo 0 maximalRadius) =ᶠ[𝓝 (maximalArcX s)]
        derivWithin maximalRadialSol (Ico 0 maximalRadius) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using derivWithin_congr_set <| by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ using
          ⟨fun h ↦ Ioo_subset_Ico_self h, fun _ ↦ hτ⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr_set hnhds]
    exact (heq_d.filter_mono nhdsWithin_le_nhds).derivWithin_eq heq_d.eq_of_nhds
  rw [hd2_eq]
  exact mul_pos (pow_pos hcos 3) (by linarith)

theorem strictMonoOn_maximalArcTheta :
    StrictMonoOn maximalArcTheta (Ioo 0 maximalArcLengthTotal) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 maximalArcLengthTotal)
    (isArcLengthSolOn_maximalArc.2.2.1.continuousOn)
    fun _ hs ↦ (deriv_maximalArcTheta_pos (interior_subset hs))

/-- Initial limit `(x(s), y(s), θ(s)) → (0, 0, 0)` as `s → 0⁺`. -/
theorem tendsto_maximalArc_zero :
    Tendsto maximalArcX (𝓝[>] 0) (𝓝 0) ∧
      Tendsto maximalArcY (𝓝[>] 0) (𝓝 0) ∧
      Tendsto maximalArcTheta (𝓝[>] 0) (𝓝 0) := by
  have hx0 : Tendsto maximalArcX (𝓝[>] 0) (𝓝 0) := by
    have hc := (continuous_maximalArcX.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [maximalArcX_zero] at hc
  have hx_nhds : Tendsto maximalArcX (𝓝[>] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hx0, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT maximalArcLengthTotal_pos] with s hs
    exact (maximalArcX_mapsTo_Ioo hs).1.le
  have hy0 : Tendsto maximalArcY (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt maximalRadialSol (Ico 0 maximalRadius) 0 :=
      isRadialODESolOn_maximalRadialSol.1.continuousOn 0 ⟨le_rfl, maximalRadius_pos⟩
    have h1 := (hcont.tendsto.mono_left (nhdsWithin_le_iff.2
      (Ico_mem_nhdsGE maximalRadius_pos))).comp hx_nhds
    rw [maximalRadialSol_zero] at h1
    exact h1.congr fun s ↦ (maximalArcY_eq s).symm
  have hθ0 : Tendsto maximalArcTheta (𝓝[>] 0) (𝓝 0) := by
    have hdw_c1 : ContDiffOn ℝ 1 (derivWithin maximalRadialSol (Ico 0 maximalRadius))
        (Ico 0 maximalRadius) :=
      isRadialODESolOn_maximalRadialSol.1.derivWithin (uniqueDiffOn_Ico 0 maximalRadius)
        (by norm_num)
    have hdw_cont : ContinuousWithinAt
        (derivWithin maximalRadialSol (Ico 0 maximalRadius)) (Ico 0 maximalRadius) 0 :=
      hdw_c1.continuousOn 0 ⟨le_rfl, maximalRadius_pos⟩
    have hdw_lim := (hdw_cont.tendsto.mono_left (nhdsWithin_le_iff.2
      (Ico_mem_nhdsGE maximalRadius_pos))).comp hx_nhds
    rw [derivWithin_maximalRadialSol_zero] at hdw_lim
    have harctan : Tendsto (Real.arctan ∘ derivWithin maximalRadialSol (Ico 0 maximalRadius) ∘
        maximalArcX) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_arctan.continuousAt (x := (0 : ℝ))).tendsto.comp hdw_lim
      rwa [Real.arctan_zero] at hc
    refine harctan.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT maximalArcLengthTotal_pos] with s hs
    simp only [Function.comp_apply, maximalArcTheta_eq,
      maximalRadialSol_deriv_eq_derivWithin (maximalArcX_mapsTo_Ioo hs)]
  exact ⟨hx0, hy0, hθ0⟩

/-- Terminal limit `(x(s), y(s), θ(s)) → (r_M, u(r_M), π / 6)` as `s → maximalArcLengthTotal⁻`. -/
theorem tendsto_maximalArc_total :
    Tendsto maximalArcX (𝓝[<] maximalArcLengthTotal) (𝓝 maximalRadius) ∧
      Tendsto maximalArcY (𝓝[<] maximalArcLengthTotal) (𝓝 maximalTerminalHeight) ∧
      Tendsto maximalArcTheta (𝓝[<] maximalArcLengthTotal) (𝓝 (Real.pi / 6)) := by
  have hx_lim : Tendsto maximalArcX (𝓝[<] maximalArcLengthTotal) (𝓝 maximalRadius) := by
    rw [← maximalArcX_total]
    exact (continuous_maximalArcX.continuousAt (x := maximalArcLengthTotal)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hx_lt : Tendsto maximalArcX (𝓝[<] maximalArcLengthTotal) (𝓝[<] maximalRadius) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hx_lim, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT maximalArcLengthTotal_pos] with s hs
    exact (maximalArcX_mapsTo_Ioo hs).2
  have hy_lim : Tendsto maximalArcY (𝓝[<] maximalArcLengthTotal) (𝓝 maximalTerminalHeight) :=
    (tendsto_maximalRadialSol_maximalRadius.comp hx_lt).congr fun s ↦ (maximalArcY_eq s).symm
  have htan_eq : Real.arctan criticalSlope = Real.pi / 6 := by
    rw [← tan_pi_div_six_eq_criticalSlope,
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hθ_lim : Tendsto maximalArcTheta (𝓝[<] maximalArcLengthTotal) (𝓝 (Real.pi / 6)) := by
    have h1 := (Real.continuous_arctan.continuousAt.tendsto.comp
      tendsto_deriv_maximalRadialSol_maximalRadius).comp hx_lt
    rw [htan_eq] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT maximalArcLengthTotal_pos] with s hs
    simp only [maximalArcTheta_eq, Function.comp_apply,
      maximalRadialSol_deriv_eq_derivWithin (maximalArcX_mapsTo_Ioo hs)]
  exact ⟨hx_lim, hy_lim, hθ_lim⟩

/-! ### Section 2: Off-Axis Radial Solutions (`u(r₀) = 0`, `r₀ > 0`) -/

private def offAxisAcc (r p : ℝ) : ℝ :=
  -(1 + 4 * p ^ 2 + 3 * p ^ 4) / (2 * (3 * p ^ 2 - 1)) +
    p * (1 + p ^ 2) / (r * (3 * p ^ 2 - 1))

private def offAxisODEVec (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1, z.2.2, offAxisAcc z.1 z.2.2)

private lemma eq_of_hasDerivAt_zero_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {g : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) (hg0 : g t₀ = 0) :
    ∀ t ∈ Ioo a b, g t = 0 := by
  have hcont : ContinuousOn g (Ioo a b) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Ioo a b) := monotoneOn_of_deriv_nonneg (convex_Ioo a b) hcont
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv])
  have hanti : AntitoneOn g (Ioo a b) := antitoneOn_of_deriv_nonpos (convex_Ioo a b) hcont
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv])
  intro t ht
  rcases le_total t t₀ with hle | hle
  · exact le_antisymm (hg0 ▸ hmono ht ht₀ hle) (hg0 ▸ hanti ht ht₀ hle)
  · exact le_antisymm (hg0 ▸ hanti ht₀ ht hle) (hg0 ▸ hmono ht₀ ht hle)

/-- Local existence of off-axis classical `C²` solutions of `\eqref{ur2}` and `\eqref{ur}`
passing through `(r₀, 0)` with `r₀ > 0` and any noncritical initial slope `3 p₀² - 1 ≠ 0`. -/
theorem exists_isRadialODESolOn_offAxis {r₀ p₀ : ℝ} (hr₀ : 0 < r₀)
    (hcrit : 3 * p₀ ^ 2 - 1 ≠ 0) :
    ∃ a b, 0 < a ∧ a < r₀ ∧ r₀ < b ∧ ∃ u : ℝ → ℝ,
      IsRadialODESolOn (Ioo a b) u ∧ IsRadialDivergenceSolOn a b u ∧
        u r₀ = 0 ∧ deriv u r₀ = p₀ := by
  let U : Set (ℝ × ℝ × ℝ) := {z | z.1 ≠ 0 ∧ 3 * z.2.2 ^ 2 - 1 ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage continuous_fst).inter <| isOpen_ne.preimage <|
      ((continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2)).sub continuous_const)
  have hz₀ : ((r₀, 0, p₀) : ℝ × ℝ × ℝ) ∈ U := ⟨hr₀.ne', hcrit⟩
  have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ ↦ z.2.2) U :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hr_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ ↦ z.1) U := contDiff_fst.contDiffOn
  have h3_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ ↦ offAxisAcc z.1 z.2.2) U := by
    rw [show (fun z : ℝ × ℝ × ℝ ↦ offAxisAcc z.1 z.2.2) = fun z : ℝ × ℝ × ℝ ↦
      -(1 + 4 * z.2.2 ^ 2 + 3 * z.2.2 ^ 4) / (2 * (3 * z.2.2 ^ 2 - 1)) +
        z.2.2 * (1 + z.2.2 ^ 2) / (z.1 * (3 * z.2.2 ^ 2 - 1)) from rfl]
    refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.div ?_ (contDiffOn_const.mul ((contDiffOn_const.mul (hp_cd.pow 2)).sub
        contDiffOn_const)) fun z hz ↦ mul_ne_zero two_ne_zero hz.2
      exact ((contDiffOn_const.add (contDiffOn_const.mul (hp_cd.pow 2))).add
        (contDiffOn_const.mul (hp_cd.pow 4))).neg
    · refine ContDiffOn.div (hp_cd.mul (contDiffOn_const.add (hp_cd.pow 2)))
        (hr_cd.mul ((contDiffOn_const.mul (hp_cd.pow 2)).sub contDiffOn_const))
        fun z hz ↦ mul_ne_zero hz.1 hz.2
  have hcd_top : ContDiffOn ℝ (⊤ : ℕ∞) offAxisODEVec U :=
    ContDiffOn.prodMk contDiffOn_const (ContDiffOn.prodMk hp_cd h3_cd)
  have hcd_one : ContDiffOn ℝ 1 offAxisODEVec U := hcd_top.of_le (by simp)
  obtain ⟨γ, hγ0, ε₀, hε₀, hγ_deriv⟩ :=
    (hcd_one.contDiffAt
      (hU_open.mem_nhds hz₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ r₀
  have hγ_cont : ContinuousAt γ r₀ := (hγ_deriv r₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1 <|
    hγ_cont.preimage_mem_nhds (hU_open.mem_nhds (hγ0.symm ▸ hz₀))
  set ε := min (min ε₀ ε₁) (r₀ / 2)
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (half_pos hr₀)
  set a := r₀ - ε; set b := r₀ + ε
  have ha_pos : 0 < a := by dsimp only [a]; linarith [min_le_right (min ε₀ ε₁) (r₀ / 2)]
  have ha_lt : a < r₀ := by dsimp only [a]; linarith
  have hr₀_lt : r₀ < b := by dsimp only [b]; linarith
  have hε₀_le : ε ≤ ε₀ := (min_le_left (min ε₀ ε₁) (r₀ / 2)).trans (min_le_left ε₀ ε₁)
  have hε₁_le : ε ≤ ε₁ := (min_le_left (min ε₀ ε₁) (r₀ / 2)).trans (min_le_right ε₀ ε₁)
  have hmem_ε₀ : ∀ t ∈ Ioo a b, t ∈ Ioo (r₀ - ε₀) (r₀ + ε₀) := fun t ht ↦
    ⟨by dsimp only [a] at ht; linarith [ht.1, hε₀_le],
      by dsimp only [b] at ht; linarith [ht.2, hε₀_le]⟩
  have hmem_U : ∀ t ∈ Ioo a b, γ t ∈ U := fun t ht ↦ hball <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp only [a] at ht; linarith [ht.1, hε₁_le],
      by dsimp only [b] at ht; linarith [ht.2, hε₁_le]⟩
  let u : ℝ → ℝ := fun t ↦ (γ t).2.1
  let p : ℝ → ℝ := fun t ↦ (γ t).2.2
  have hx_eq : ∀ t ∈ Ioo a b, (γ t).1 = t := fun t ht ↦ by
    have h0 := eq_of_hasDerivAt_zero_Ioo ⟨ha_lt, hr₀_lt⟩
      (g := fun s ↦ (γ s).1 - s)
      (fun τ hτ ↦ ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ
        (hγ_deriv τ (hmem_ε₀ τ hτ))).sub (hasDerivAt_id τ)).congr_deriv (by
          simp [offAxisODEVec])))
      (by simp [hγ0]) t ht
    linarith
  have hu_hd : ∀ t ∈ Ioo a b, HasDerivAt u (p t) t := fun t ht ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t (hmem_ε₀ t ht))).congr_deriv (by simp [offAxisODEVec, p])
  have hp_hd : ∀ t ∈ Ioo a b, HasDerivAt p (offAxisAcc t (p t)) t := fun t ht ↦ by
    have h : HasDerivAt p (offAxisAcc (γ t).1 (γ t).2.2) t :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
        (hγ_deriv t (hmem_ε₀ t ht))).congr_deriv (by simp [offAxisODEVec])
    rwa [hx_eq t ht] at h
  have hp_c1 : ContDiffOn ℝ 1 p (Ioo a b) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun t ht ↦ (hp_hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
    have hacc_cont : ContinuousOn (fun t ↦ offAxisAcc t (p t)) (Ioo a b) := by
      have hc : ContinuousOn (fun t ↦ offAxisAcc (γ t).1 (γ t).2.2) (Ioo a b) :=
        h3_cd.continuousOn.comp
          (fun t ht ↦ (hγ_deriv t (hmem_ε₀ t ht)).continuousAt.continuousWithinAt) hmem_U
      exact hc.congr fun t ht ↦ by simp only [p, hx_eq t ht]
    exact hacc_cont.congr fun t ht ↦ by rw [derivWithin_of_isOpen isOpen_Ioo ht, (hp_hd t ht).deriv]
  have hdu_c1 : ContDiffOn ℝ 1 (derivWithin u (Ioo a b)) (Ioo a b) :=
    hp_c1.congr fun t ht ↦ by rw [derivWithin_of_isOpen isOpen_Ioo ht, (hu_hd t ht).deriv]
  have hu_c2 : ContDiffOn ℝ 2 u (Ioo a b) :=
    (contDiffOn_succ_iff_derivWithin (n := (1 : WithTop ℕ∞)) isOpen_Ioo.uniqueDiffOn).2
      ⟨fun t ht ↦ (hu_hd t ht).differentiableAt.differentiableWithinAt,
        ⟨fun h ↦ absurd h (by decide), hdu_c1⟩⟩
  have hode : IsRadialODESolOn (Ioo a b) u := by
    refine ⟨hu_c2, fun r hr ↦ ?_⟩
    have hd1 : derivWithin u (Ioo a b) r = p r := by
      rw [derivWithin_of_isOpen isOpen_Ioo hr, (hu_hd r hr).deriv]
    have hd2 : iteratedDerivWithin 2 u (Ioo a b) r = offAxisAcc r (p r) := by
      have heq : derivWithin u (Ioo a b) =ᶠ[𝓝 r] p := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
        rw [derivWithin_of_isOpen isOpen_Ioo ht, (hu_hd t ht).deriv]
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_of_isOpen isOpen_Ioo hr, heq.deriv_eq, (hp_hd r hr).deriv]
    have hr_ne : r ≠ 0 := (ha_pos.trans hr.1).ne'
    have hcrit_r : 3 * p r ^ 2 - 1 ≠ 0 := (hmem_U r hr).2
    rw [radialODEResidual_def, hd1, hd2, offAxisAcc]
    have h1 := mul_div_cancel₀ (-(1 + 4 * p r ^ 2 + 3 * p r ^ 4)) (mul_ne_zero two_ne_zero hcrit_r)
    have h2 := mul_div_cancel₀ (p r * (1 + p r ^ 2)) (mul_ne_zero hr_ne hcrit_r)
    linear_combination r * h1 + 2 * h2
  exact ⟨a, b, ha_pos, ha_lt, hr₀_lt, u, hode, isRadialDivergenceSolOn_iff_isRadialODESolOn.2 hode,
    by simp [u, hγ0], by rw [(hu_hd r₀ ⟨ha_lt, hr₀_lt⟩).deriv]; simp [p, hγ0]⟩

private lemma isRadialODESolOn_Ioo_of_Ioc {r₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ioc 0 r₀) u) : IsRadialODESolOn (Ioo 0 r₀) u := by
  have hsub : Ioo 0 r₀ ⊆ Ioc 0 r₀ := Ioo_subset_Ioc_self
  have hnhds : ∀ t ∈ Ioo 0 r₀, Ioo 0 r₀ =ᶠ[𝓝 t] Ioc 0 r₀ := fun t ht ↦ by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ using
      ⟨fun h ↦ hsub h, fun _ ↦ hτ⟩
  refine ⟨hu.1.mono hsub, fun t ht ↦ ?_⟩
  have heq : derivWithin u (Ioo 0 r₀) =ᶠ[𝓝 t] derivWithin u (Ioc 0 r₀) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ using derivWithin_congr_set (hnhds τ hτ)
  have hd2 : iteratedDerivWithin 2 u (Ioo 0 r₀) t = iteratedDerivWithin 2 u (Ioc 0 r₀) t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_of_isOpen isOpen_Ioo ht, heq.deriv_eq,
      ← derivWithin_congr_set (hnhds t ht), derivWithin_of_isOpen isOpen_Ioo ht]
  rw [derivWithin_congr_set (hnhds t ht), hd2]
  exact hu.2 t (hsub ht)

private lemma flux_integral_sub_eq_of_Ioc {r₀ a b : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ioc 0 r₀) u) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ r₀) :
    ∫ t in a..b, t * densitySource (derivWithin u (Ioc 0 r₀) t) =
      b * slopeFlux (derivWithin u (Ioc 0 r₀) b) -
        a * slopeFlux (derivWithin u (Ioc 0 r₀) a) := by
  set w := derivWithin u (Ioc 0 r₀)
  have hw_c1 : ContDiffOn ℝ 1 w (Ioc 0 r₀) :=
    hu.1.derivWithin (uniqueDiffOn_Ioc 0 r₀) (by norm_num)
  have hw_cont : ContinuousOn w (Icc a b) :=
    hw_c1.continuousOn.mono fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have hdiv_oo := (isRadialDivergenceSolOn_iff_isRadialODESolOn.2
    (isRadialODESolOn_Ioo_of_Ioc hu)).2
  have hw_eq_deriv : EqOn (deriv u) w (Ioo 0 r₀) := fun t ht ↦ by
    rw [← derivWithin_of_isOpen isOpen_Ioo ht]
    exact (derivWithin_subset Ioo_subset_Ioc_self (uniqueDiffOn_Ioo 0 r₀ t ht)
      ((hu.1.differentiableOn (by norm_num)) t (Ioo_subset_Ioc_self ht)))
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun τ ↦ τ * slopeFlux (w τ)) (t * densitySource (w t)) t := fun t ht ↦ by
    have ht_oo : t ∈ Ioo 0 r₀ := ⟨ha.trans ht.1, ht.2.trans_le hb⟩
    have hw_diff : DifferentiableAt ℝ w t :=
      ((hw_c1.mono Ioo_subset_Ioc_self).differentiableOn one_ne_zero t ht_oo).differentiableAt
        (Ioo_mem_nhds ht_oo.1 ht_oo.2)
    have hda := (hasDerivAt_id t).fun_mul ((hasDerivAt_slopeFlux (w t)).comp t hw_diff.hasDerivAt)
    have h0 := hdiv_oo t ht_oo
    have hev : (fun τ ↦ τ * slopeFlux (deriv u τ)) =ᶠ[𝓝 t] fun τ ↦ τ * slopeFlux (w τ) := by
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with τ hτ; rw [hw_eq_deriv hτ]
    rw [hw_eq_deriv ht_oo, hev.deriv_eq] at h0
    exact hda.congr_deriv (hda.deriv.symm.trans h0)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_id.mul (contDiff_slopeFlux.continuous.comp_continuousOn hw_cont))
    hderiv ((continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
      hw_cont)).intervalIntegrable_of_Icc hab)

/-- Strict slope positivity on `(0, r₀]`: any classical `C²` solution of `\eqref{ur2}` on `(0, r₀]`
satisfies `0 < u'(r)` for every `r ∈ (0, r₀]` (with no boundary condition imposed at `r = 0`). -/
theorem derivWithin_pos_of_isRadialODESolOn_Ioc {r₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ioc 0 r₀) u) :
    ∀ r ∈ Ioc 0 r₀, 0 < derivWithin u (Ioc 0 r₀) r := by
  set w := derivWithin u (Ioc 0 r₀)
  have hw_cont_all : ContinuousOn w (Ioc 0 r₀) :=
    (hu.1.derivWithin (uniqueDiffOn_Ioc 0 r₀) (by norm_num) :
      ContDiffOn ℝ 1 w (Ioc 0 r₀)).continuousOn
  intro r hr
  set a₁ := r / 2
  have ha₁_pos : 0 < a₁ := half_pos hr.1
  have ha₁_lt : a₁ < r := half_lt_self hr.1
  have hw_cont_a₁r : ContinuousOn w (Icc a₁ r) :=
    hw_cont_all.mono fun t ht ↦ ⟨ha₁_pos.trans_le ht.1, ht.2.trans hr.2⟩
  set c := ∫ t in a₁..r, t * densitySource (w t)
  have hc_pos : 0 < c :=
    intervalIntegral.integral_pos ha₁_lt
      (continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn hw_cont_a₁r))
      (fun t ht ↦ mul_nonneg (ha₁_pos.le.trans ht.1.le) (densitySource_pos _).le)
      ⟨(a₁ + r) / 2, ⟨by linarith, by linarith⟩,
        mul_pos (by linarith) (densitySource_pos _)⟩
  set a := min (a₁ / 2) (c / (2 * criticalFlux))
  have ha_pos : 0 < a :=
    lt_min (half_pos ha₁_pos) (div_pos hc_pos (mul_pos two_pos criticalFlux_pos))
  have ha_lt_a₁ : a < a₁ := (min_le_left _ _).trans_lt (half_lt_self ha₁_pos)
  have ha_lt_r : a < r := ha_lt_a₁.trans ha₁_lt
  have ha_flux : a * criticalFlux ≤ c / 2 := by
    calc a * criticalFlux ≤ (c / (2 * criticalFlux)) * criticalFlux :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) criticalFlux_pos.le
      _ = c / 2 := by field_simp [criticalFlux_pos.ne']
  have hw_cont_aa₁ : ContinuousOn w (Icc a a₁) :=
    hw_cont_all.mono fun t ht ↦ ⟨ha_pos.trans_le ht.1, ht.2.trans (ha₁_lt.le.trans hr.2)⟩
  have hftc := flux_integral_sub_eq_of_Ioc hu ha_pos ha_lt_r.le hr.2
  have hint_a_a₁ : 0 ≤ ∫ t in a..a₁, t * densitySource (w t) :=
    intervalIntegral.integral_nonneg ha_lt_a₁.le fun t ht ↦
      mul_nonneg (ha_pos.le.trans ht.1) (densitySource_pos _).le
  have hint_aa₁ : IntervalIntegrable (fun t ↦ t * densitySource (w t)) volume a a₁ :=
    (continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
      hw_cont_aa₁)).intervalIntegrable_of_Icc ha_lt_a₁.le
  have hint_a₁r : IntervalIntegrable (fun t ↦ t * densitySource (w t)) volume a₁ r :=
    (continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
      hw_cont_a₁r)).intervalIntegrable_of_Icc ha₁_lt.le
  have hint_split : ∫ t in a..r, t * densitySource (w t) =
      (∫ t in a..a₁, t * densitySource (w t)) + c :=
    (intervalIntegral.integral_add_adjacent_intervals hint_aa₁ hint_a₁r).symm
  have ha_bd : -(c / 2) ≤ a * slopeFlux (w a) := by
    have h1 := abs_le.1 (show |a * slopeFlux (w a)| ≤ c / 2 by
      rw [abs_mul, abs_of_pos ha_pos]
      exact (mul_le_mul_of_nonneg_left (abs_slopeFlux_le _) ha_pos.le).trans ha_flux)
    exact h1.1
  have hflux_pos : 0 < r * slopeFlux (w r) := by linarith
  have hsf_pos : 0 < slopeFlux (w r) := (mul_pos_iff_of_pos_left hr.1).1 hflux_pos
  rw [slopeFlux_def] at hsf_pos
  exact (div_pos_iff_of_pos_right (by positivity : 0 < (1 + w r ^ 2) ^ 2)).1 hsf_pos

/-- No solution of `\eqref{ur2}` with `u'(r₀) ≤ 0` (`r₀ > 0`) can extend backward across `(0, r₀]`.
In particular, off-axis solutions constructed with `p₀ ≤ 0` cannot reach the rotation axis `r = 0`.
-/
theorem not_exists_isRadialODESolOn_Ioc_zero_of_deriv_nonpos {r₀ p₀ : ℝ} (hr₀ : 0 < r₀)
    (hp₀ : p₀ ≤ 0) :
    ¬ ∃ u : ℝ → ℝ, IsRadialODESolOn (Ioc 0 r₀) u ∧ derivWithin u (Ioc 0 r₀) r₀ = p₀ := by
  rintro ⟨u, hu, hdu⟩
  have hpos := derivWithin_pos_of_isRadialODESolOn_Ioc hu r₀ ⟨hr₀, le_rfl⟩
  linarith

/-- Any solution of `\eqref{ur2}` on `(0, r₀]` whose slope approaches `0` orthogonally
as `r → 0⁺` satisfies strict slope bounds `0 < u'(r) < 1 / √3` on `(0, r₀]`. -/
theorem orthogonal_extension_slope_bounds {r₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESolOn (Ioc 0 r₀) u)
    (hlim : Tendsto (derivWithin u (Ioc 0 r₀)) (𝓝[>] 0) (𝓝 0)) :
    ∀ r ∈ Ioc 0 r₀, 0 < derivWithin u (Ioc 0 r₀) r ∧
      derivWithin u (Ioc 0 r₀) r < criticalSlope := by
  set w := derivWithin u (Ioc 0 r₀)
  have hw_cont_all : ContinuousOn w (Ioc 0 r₀) :=
    (hu.1.derivWithin (uniqueDiffOn_Ioc 0 r₀) (by norm_num) :
      ContDiffOn ℝ 1 w (Ioc 0 r₀)).continuousOn
  intro r hr
  refine ⟨derivWithin_pos_of_isRadialODESolOn_Ioc hu r hr, ?_⟩
  by_contra! hle
  obtain ⟨δ, hδ_lt, hδ_mem⟩ := Filter.nonempty_of_mem
    (inter_mem (hlim.eventually (gt_mem_nhds criticalSlope_pos))
      (Ioo_mem_nhdsGT hr.1))
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_lt_r : δ < r := hδ_mem.2
  have hw_cont_δr : ContinuousOn w (Icc δ r) :=
    hw_cont_all.mono fun t ht ↦ ⟨hδ_pos.trans_le ht.1, ht.2.trans hr.2⟩
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hδ_lt_r.le hw_cont_δr
    ⟨hδ_lt.le, hle⟩
  have hr₁_pos : 0 < r₁ := hδ_pos.trans_le hr₁_mem.1
  have hr₁_Ioc : r₁ ∈ Ioc 0 r₀ := ⟨hr₁_pos, hr₁_mem.2.trans hr.2⟩
  have hres := hu.2 r₁ hr₁_Ioc
  rw [radialODEResidual_def] at hres
  change r₁ * (1 + 4 * w r₁ ^ 2 + 3 * w r₁ ^ 4) - 2 * w r₁ * (1 + w r₁ ^ 2) +
    2 * r₁ * iteratedDerivWithin 2 u (Ioc 0 r₀) r₁ * (3 * w r₁ ^ 2 - 1) = 0 at hres
  rw [hr₁_eq] at hres
  have hpoly : r₁ * (1 + 4 * criticalSlope ^ 2 + 3 * criticalSlope ^ 4) -
      2 * criticalSlope * (1 + criticalSlope ^ 2) +
      2 * r₁ * iteratedDerivWithin 2 u (Ioc 0 r₀) r₁ * (3 * criticalSlope ^ 2 - 1) =
      r₁ * (8 / 3) - 2 * criticalSlope * (4 / 3) := by
    have h4 : criticalSlope ^ 4 = (criticalSlope ^ 2) ^ 2 := by ring
    rw [h4, criticalSlope_sq]; ring
  have hr₁_eq_crit : r₁ = criticalSlope := by linarith
  have hflux_lhs : r₁ * slopeFlux (w r₁) = 3 / 16 := by
    rw [hr₁_eq, hr₁_eq_crit, slopeFlux_criticalSlope, criticalSlope_def, criticalFlux_def]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs3]
  set a := min (r₁ / 2) (1 / (32 * criticalFlux))
  have ha_pos : 0 < a := lt_min (half_pos hr₁_pos) (div_pos one_pos (mul_pos (by norm_num)
    criticalFlux_pos))
  have ha_lt_r₁ : a < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have ha_flux : a * criticalFlux ≤ 1 / 32 := by
    calc a * criticalFlux ≤ (1 / (32 * criticalFlux)) * criticalFlux :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) criticalFlux_pos.le
      _ = 1 / 32 := by field_simp [criticalFlux_pos.ne']
  have hw_cont_ar₁ : ContinuousOn w (Icc a r₁) :=
    hw_cont_all.mono fun t ht ↦ ⟨ha_pos.trans_le ht.1, ht.2.trans hr₁_Ioc.2⟩
  have hint_src : IntervalIntegrable (fun t ↦ t * densitySource (w t)) volume a r₁ :=
    (continuousOn_id.mul (contDiff_densitySource.continuous.comp_continuousOn
      hw_cont_ar₁)).intervalIntegrable_of_Icc ha_lt_r₁.le
  have hftc := flux_integral_sub_eq_of_Ioc hu ha_pos ha_lt_r₁.le hr₁_Ioc.2
  have hint_le : ∫ t in a..r₁, t * densitySource (w t) ≤ 3 / 32 := by
    calc ∫ t in a..r₁, t * densitySource (w t)
        ≤ ∫ t in a..r₁, (9 / 16 : ℝ) * t :=
          intervalIntegral.integral_mono_on ha_lt_r₁.le hint_src
            ((continuous_const.mul continuous_id).intervalIntegrable a r₁) fun t ht ↦ by
              rw [mul_comm (9 / 16 : ℝ) t]
              exact mul_le_mul_of_nonneg_left (densitySource_le_nine_sixteenths (w t))
                (ha_pos.le.trans ht.1)
      _ = (9 / 32 : ℝ) * (r₁ ^ 2 - a ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
      _ ≤ (9 / 32 : ℝ) * r₁ ^ 2 := by nlinarith [sq_nonneg a]
      _ = 3 / 32 := by rw [hr₁_eq_crit, criticalSlope_sq]; ring
  have ha_le : a * slopeFlux (w a) ≤ 1 / 32 :=
    (abs_le.1 (show |a * slopeFlux (w a)| ≤ 1 / 32 by
      rw [abs_mul, abs_of_pos ha_pos]
      exact (mul_le_mul_of_nonneg_left (abs_slopeFlux_le _) ha_pos.le).trans ha_flux)).2
  linarith

/-- Existence of a classical `C²` off-axis radial solution on `(a, b)` (`0 < a < r₀ < b`) with
`u(r₀) = 0` and nonpositive slope `u'(r₀) = p₀ ≤ 0` that cannot be extended backward to `(0, r₀]`.
-/
theorem exists_offAxis_isRadialODESolOn_not_extendable_to_zero {r₀ p₀ : ℝ} (hr₀ : 0 < r₀)
    (hp₀ : p₀ ≤ 0) (hcrit : 3 * p₀ ^ 2 - 1 ≠ 0) :
    ∃ a b, 0 < a ∧ a < r₀ ∧ r₀ < b ∧ ∃ u : ℝ → ℝ,
      IsRadialODESolOn (Ioo a b) u ∧ IsRadialDivergenceSolOn a b u ∧
        u r₀ = 0 ∧ deriv u r₀ = p₀ ∧
        ¬ ∃ u_ext : ℝ → ℝ,
          IsRadialODESolOn (Ioc 0 r₀) u_ext ∧ derivWithin u_ext (Ioc 0 r₀) r₀ = p₀ := by
  obtain ⟨a, b, ha, har, hrb, u, hode, hdiv, hu0, hdu⟩ :=
    exists_isRadialODESolOn_offAxis hr₀ hcrit
  exact ⟨a, b, ha, har, hrb, u, hode, hdiv, hu0, hdu,
    not_exists_isRadialODESolOn_Ioc_zero_of_deriv_nonpos hr₀ hp₀⟩

end Papers.arxiv_2605_11641
