module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bergman Metric and Intrinsic Scale on Generalized Fock Spaces

Formalization of the smooth strictly subharmonic radial Fock weight `φ_α`, its complex Laplacian
`∂\bar∂ φ_α`, the intrinsic scale `τ_α`, piecewise `C¹` curve lengths, and the path-length infimum
Bergman distance `d_α` on `ℂ` for radial Fock weights `α * ‖z‖ ^ m` (`m > 2`, `α > 0`).

## Main declarations

* `Papers.arxiv_2610_33937.smoothedFockWeight`,
  `Papers.arxiv_2610_33937.complexLaplacian`,
  `Papers.arxiv_2610_33937.contDiff_smoothedFockWeight`,
  `Papers.arxiv_2610_33937.complexLaplacian_smoothedFockWeight_pos`,
  `Papers.arxiv_2610_33937.intrinsicScale`,
  `Papers.arxiv_2610_33937.intrinsicScale_eq_inv_sqrt_complexLaplacian`,
  `Papers.arxiv_2610_33937.intrinsicScale_le`,
  `Papers.arxiv_2610_33937.intrinsicScale_asymp_of_norm_asymp`,
  `Papers.arxiv_2610_33937.intrinsicScale_param_eq`
* `Papers.arxiv_2610_33937.IsPiecewiseC1Curve`,
  `Papers.arxiv_2610_33937.bergmanCurveLength`,
  `Papers.arxiv_2610_33937.bergmanDist`,
  `Papers.arxiv_2610_33937.bergmanDist_nonneg`,
  `Papers.arxiv_2610_33937.bergmanDist_self`,
  `Papers.arxiv_2610_33937.bergmanDist_symm`,
  `Papers.arxiv_2610_33937.bergmanDist_triangle`,
  `Papers.arxiv_2610_33937.bergmanDist_param_eq`,
  `Papers.arxiv_2610_33937.bergmanDist_continuous`,
  `Papers.arxiv_2610_33937.bergmanDist_measurable`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

* Section 2 (lines 266–312): `smoothedFockWeight`, `complexLaplacian`, `intrinsicScale`,
  `IsPiecewiseC1Curve`, `bergmanCurveLength`, `bergmanDist`.
* Section 3 parameter comparability (lines 545–554): `intrinsicScale_param_eq`,
  `bergmanDist_param_eq`.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology
open MeasureTheory Set Filter

/-! ### Smooth Radial Fock Weight and Intrinsic Scale -/

/-- Second radial derivative of the smoothed profile `s ↦ s ^ (m / 2)`. -/
@[expose] public def profileSecondDeriv (m s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1) * ((m / 2) * (m / 2 - 1) * s ^ (m / 2 - 2))

/-- First radial derivative of the smoothed profile `s ↦ s ^ (m / 2)`. -/
@[expose] public def profileFirstDeriv (m s : ℝ) : ℝ :=
  m / 2 + ∫ u in (1 : ℝ)..s, profileSecondDeriv m u

/-- Smoothed radial profile agreeing with `s ^ (m / 2)` for `1 ≤ s` and affine on `s ≤ 1 / 2`. -/
@[expose] public def smoothedRadialProfile (m s : ℝ) : ℝ :=
  1 + ∫ u in (1 : ℝ)..s, profileFirstDeriv m u

private lemma profileSecondDeriv_eq_zero_of_le_half (m : ℝ) {s : ℝ} (hs : s ≤ 1 / 2) :
    profileSecondDeriv m s = 0 := by
  have h0 : Real.smoothTransition (2 * s - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [profileSecondDeriv, h0]

private lemma profileSecondDeriv_eq_of_one_le (m : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    profileSecondDeriv m s = (m / 2) * (m / 2 - 1) * s ^ (m / 2 - 2) := by
  have h1 : Real.smoothTransition (2 * s - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [profileSecondDeriv, h1]

private lemma profileSecondDeriv_nonneg {m : ℝ} (hm : 2 < m) (s : ℝ) :
    0 ≤ profileSecondDeriv m s := by
  by_cases hs : s ≤ 1 / 2
  · rw [profileSecondDeriv_eq_zero_of_le_half m hs]
  · push Not at hs
    refine mul_nonneg (Real.smoothTransition.nonneg _) ?_
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) ?_
    exact Real.rpow_nonneg (by linarith) _

private lemma contDiff_profileSecondDeriv (m : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (profileSecondDeriv m) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hs₀ : s₀ < 1 / 2
  · have hev : profileSecondDeriv m =ᶠ[𝓝 s₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs₀] with s hs
      exact profileSecondDeriv_eq_zero_of_le_half m (le_of_lt hs)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · push Not at hs₀
    have hspos : 0 < s₀ := by linarith
    have htr : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.smoothTransition (2 * s - 1)) s₀ :=
      Real.smoothTransition.contDiff.contDiffAt.comp s₀ (by fun_prop)
    have hrp : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s ^ (m / 2 - 2)) s₀ :=
      ContDiffAt.rpow_const_of_ne contDiffAt_id hspos.ne'
    exact htr.mul (contDiffAt_const.mul hrp)

private lemma hasDerivAt_profileFirstDeriv (m s : ℝ) :
    HasDerivAt (profileFirstDeriv m) (profileSecondDeriv m s) s := by
  have hcont : Continuous (profileSecondDeriv m) := (contDiff_profileSecondDeriv m).continuous
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 1 s) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  change HasDerivAt (fun x ↦ m / 2 + ∫ u in (1 : ℝ)..x, profileSecondDeriv m u) _ s
  exact hd.const_add (m / 2)

private lemma contDiff_profileFirstDeriv (m : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (profileFirstDeriv m) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_profileFirstDeriv m s).differentiableAt, ?_⟩
  have heq : deriv (profileFirstDeriv m) = profileSecondDeriv m := by
    ext s
    exact (hasDerivAt_profileFirstDeriv m s).deriv
  rw [heq]
  exact contDiff_profileSecondDeriv m

private lemma hasDerivAt_smoothedRadialProfile (m s : ℝ) :
    HasDerivAt (smoothedRadialProfile m) (profileFirstDeriv m s) s := by
  have hcont : Continuous (profileFirstDeriv m) := (contDiff_profileFirstDeriv m).continuous
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 1 s) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  change HasDerivAt (fun x ↦ 1 + ∫ u in (1 : ℝ)..x, profileFirstDeriv m u) _ s
  exact hd.const_add 1

private lemma contDiff_smoothedRadialProfile (m : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedRadialProfile m) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_smoothedRadialProfile m s).differentiableAt, ?_⟩
  have heq : deriv (smoothedRadialProfile m) = profileFirstDeriv m := by
    ext s
    exact (hasDerivAt_smoothedRadialProfile m s).deriv
  rw [heq]
  exact contDiff_profileFirstDeriv m

private lemma profileFirstDeriv_eq_of_one_le (m : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    profileFirstDeriv m s = (m / 2) * s ^ (m / 2 - 1) := by
  have hcongr : ∫ u in (1 : ℝ)..s, profileSecondDeriv m u =
      ∫ u in (1 : ℝ)..s, (m / 2) * (m / 2 - 1) * u ^ (m / 2 - 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs] at hu
    exact profileSecondDeriv_eq_of_one_le m hu.1
  have hftc : ∫ u in (1 : ℝ)..s, (m / 2) * (m / 2 - 1) * u ^ (m / 2 - 2) =
      (m / 2) * s ^ (m / 2 - 1) - (m / 2) * (1 : ℝ) ^ (m / 2 - 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ (m / 2) * u ^ (m / 2 - 1)) (fun u hu ↦ ?_) ?_
    · rw [uIcc_of_le hs] at hu
      have hupos : 0 < u := by linarith [hu.1]
      have hd := (Real.hasDerivAt_rpow_const (p := m / 2 - 1) (Or.inl hupos.ne')).const_mul (m / 2)
      convert hd using 1
      ring_nf
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs]
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_)
      left
      linarith [hu.1]
  simp only [profileFirstDeriv, hcongr, hftc, Real.one_rpow]
  ring

private lemma smoothedRadialProfile_eq_of_one_le (m : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    smoothedRadialProfile m s = s ^ (m / 2) := by
  have hcongr : ∫ u in (1 : ℝ)..s, profileFirstDeriv m u =
      ∫ u in (1 : ℝ)..s, (m / 2) * u ^ (m / 2 - 1) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs] at hu
    exact profileFirstDeriv_eq_of_one_le m hu.1
  have hftc : ∫ u in (1 : ℝ)..s, (m / 2) * u ^ (m / 2 - 1) =
      s ^ (m / 2) - (1 : ℝ) ^ (m / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ u ^ (m / 2)) (fun u hu ↦ ?_) ?_
    · rw [uIcc_of_le hs] at hu
      have hupos : 0 < u := by linarith [hu.1]
      exact Real.hasDerivAt_rpow_const (p := m / 2) (Or.inl hupos.ne')
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs]
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_)
      left
      linarith [hu.1]
  simp only [smoothedRadialProfile, hcongr, hftc, Real.one_rpow]
  ring

private lemma profileFirstDeriv_pos {m : ℝ} (hm : 2 < m) (s : ℝ) :
    0 < profileFirstDeriv m s := by
  by_cases hs : 1 ≤ s
  · rw [profileFirstDeriv_eq_of_one_le m hs]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  · push Not at hs
    have hcont : Continuous (profileSecondDeriv m) := (contDiff_profileSecondDeriv m).continuous
    have hrew : profileFirstDeriv m s = m / 2 - ∫ u in s..1, profileSecondDeriv m u := by
      simp only [profileFirstDeriv, intervalIntegral.integral_symm 1 s]
      ring
    rw [hrew]
    let a := min s (1 / 2)
    have ha_le_s : a ≤ s := min_le_left _ _
    have ha_le_half : a ≤ 1 / 2 := min_le_right _ _
    have hsplit1 : ∫ u in a..1, profileSecondDeriv m u =
        (∫ u in a..s, profileSecondDeriv m u) + ∫ u in s..1, profileSecondDeriv m u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a s) (hcont.intervalIntegrable s 1)).symm
    have hnonneg_as : 0 ≤ ∫ u in a..s, profileSecondDeriv m u :=
      intervalIntegral.integral_nonneg ha_le_s fun u _ ↦ profileSecondDeriv_nonneg hm u
    have hsplit2 : ∫ u in a..1, profileSecondDeriv m u =
        (∫ u in a..(1 / 2 : ℝ), profileSecondDeriv m u) +
          ∫ u in (1 / 2 : ℝ)..1, profileSecondDeriv m u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
    have hzero_ahalf : ∫ u in a..(1 / 2 : ℝ), profileSecondDeriv m u = 0 := by
      rw [intervalIntegral.integral_of_le ha_le_half]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero
        (Filter.Eventually.of_forall fun u hu ↦ ?_)
      exact profileSecondDeriv_eq_zero_of_le_half m hu.2
    have hupper_half1 : ∫ u in (1 / 2 : ℝ)..1, profileSecondDeriv m u ≤
        ∫ u in (1 / 2 : ℝ)..1, (m / 2) * (m / 2 - 1) * u ^ (m / 2 - 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable (1 / 2) 1) ?_ fun u hu ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by norm_num)]
        refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_)
        left
        linarith [hu.1]
      · simp only [profileSecondDeriv]
        have hpos : 0 ≤ (m / 2) * (m / 2 - 1) * u ^ (m / 2 - 2) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (Real.rpow_nonneg (by linarith [hu.1]) _)
        exact mul_le_of_le_one_left hpos (Real.smoothTransition.le_one _)
    have hftc_half1 : ∫ u in (1 / 2 : ℝ)..1, (m / 2) * (m / 2 - 1) * u ^ (m / 2 - 2) =
        (m / 2) * (1 - (1 / 2 : ℝ) ^ (m / 2 - 1)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (1 / 2 : ℝ)) (b := 1)
        (f := fun u ↦ (m / 2) * u ^ (m / 2 - 1))
        (f' := fun u ↦ (m / 2) * (m / 2 - 1) * u ^ (m / 2 - 2))
        (fun u hu ↦ by
          rw [uIcc_of_le (by norm_num)] at hu
          have hupos : 0 < u := by linarith [hu.1]
          convert (Real.hasDerivAt_rpow_const (p := m / 2 - 1) (Or.inl hupos.ne')).const_mul
            (m / 2) using 1
          ring_nf)
        (by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (by norm_num)]
          refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_)
          left
          linarith [hu.1])
      simp only [Real.one_rpow] at hftc
      linarith
    have hpos_rem : 0 < (m / 2) * (1 / 2 : ℝ) ^ (m / 2 - 1) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
    linarith

@[expose] public section

/-- Smooth strictly subharmonic radial Fock weight `φ_α(z)` agreeing with `α * ‖z‖ ^ m` for
`1 ≤ ‖z‖` and smoothed on the unit disk. -/
def smoothedFockWeight (m α : ℝ) (z : ℂ) : ℝ :=
  α * smoothedRadialProfile m (‖z‖ ^ 2)

/-- Complex Laplacian `∂\bar∂ f(z) = (1 / 4) (∂_x^2 f(z) + ∂_y^2 f(z))` of a real-valued
function `f : ℂ → ℝ`. -/
def complexLaplacian (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / 4 : ℝ) *
    (iteratedDeriv 2 (fun x : ℝ ↦ f (⟨x, z.im⟩ : ℂ)) z.re +
      iteratedDeriv 2 (fun y : ℝ ↦ f (⟨z.re, y⟩ : ℂ)) z.im)

/-- The smoothed radial Fock weight `smoothedFockWeight m α` is `C^∞` on `ℂ`. -/
theorem contDiff_smoothedFockWeight (m α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedFockWeight m α) := by
  have hnormsq : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 := by
      ext z
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      ring
    rw [heq]
    have hre : ContDiff ℝ (⊤ : ℕ∞) Complex.reCLM := Complex.reCLM.contDiff
    have him : ContDiff ℝ (⊤ : ℕ∞) Complex.imCLM := Complex.imCLM.contDiff
    exact (hre.pow 2).add (him.pow 2)
  exact contDiff_const.mul ((contDiff_smoothedRadialProfile m).comp hnormsq)

/-- Outside the open unit disk (`1 ≤ ‖z‖`), `smoothedFockWeight m α z` equals `α * ‖z‖ ^ m`. -/
theorem smoothedFockWeight_of_one_le_norm (m α : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    smoothedFockWeight m α z = α * ‖z‖ ^ m := by
  have hz2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
  rw [smoothedFockWeight, smoothedRadialProfile_eq_of_one_le m hz2, ← Real.rpow_natCast ‖z‖ 2,
    ← Real.rpow_mul (norm_nonneg z)]
  congr 2
  ring

private lemma complexLaplacian_smoothedFockWeight_eq (m α : ℝ) (z : ℂ) :
    complexLaplacian (smoothedFockWeight m α) z =
      α * (profileFirstDeriv m (‖z‖ ^ 2) + ‖z‖ ^ 2 * profileSecondDeriv m (‖z‖ ^ 2)) := by
  have hx_fn : (fun x : ℝ ↦ smoothedFockWeight m α ⟨x, z.im⟩) =
      fun x : ℝ ↦ α * smoothedRadialProfile m (x ^ 2 + z.im ^ 2) := by
    ext x
    dsimp only [smoothedFockWeight]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  have hy_fn : (fun y : ℝ ↦ smoothedFockWeight m α ⟨z.re, y⟩) =
      fun y : ℝ ↦ α * smoothedRadialProfile m (z.re ^ 2 + y ^ 2) := by
    ext y
    dsimp only [smoothedFockWeight]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  have hderiv_axis : ∀ (c t : ℝ),
      iteratedDeriv 2 (fun u : ℝ ↦ α * smoothedRadialProfile m (u ^ 2 + c ^ 2)) t =
        α * (2 * profileFirstDeriv m (t ^ 2 + c ^ 2) +
          4 * t ^ 2 * profileSecondDeriv m (t ^ 2 + c ^ 2)) := by
    intro c t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun u : ℝ ↦ α * smoothedRadialProfile m (u ^ 2 + c ^ 2)) =
        fun u : ℝ ↦ α * (profileFirstDeriv m (u ^ 2 + c ^ 2) * (2 * u)) := by
      ext u
      have hquad : HasDerivAt (fun v : ℝ ↦ v ^ 2 + c ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (c ^ 2)
      exact (((hasDerivAt_smoothedRadialProfile m (u ^ 2 + c ^ 2)).comp u hquad).const_mul α).deriv
    rw [hd1]
    have hquad_t : HasDerivAt (fun v : ℝ ↦ v ^ 2 + c ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (c ^ 2)
    have hd2 : HasDerivAt (fun u : ℝ ↦ α * (profileFirstDeriv m (u ^ 2 + c ^ 2) * (2 * u)))
        (α * ((profileSecondDeriv m (t ^ 2 + c ^ 2) * (2 * t)) * (2 * t) +
          profileFirstDeriv m (t ^ 2 + c ^ 2) * 2)) t := by
      have hmul := (((hasDerivAt_profileFirstDeriv m (t ^ 2 + c ^ 2)).comp t hquad_t).mul
        ((hasDerivAt_id t).const_mul 2)).const_mul α
      simp only [Function.comp_apply, id_eq, mul_one] at hmul
      exact hmul
    rw [hd2.deriv]
    ring
  have hy_comm : (fun y : ℝ ↦ α * smoothedRadialProfile m (z.re ^ 2 + y ^ 2)) =
      fun y : ℝ ↦ α * smoothedRadialProfile m (y ^ 2 + z.re ^ 2) := by
    ext y
    ring_nf
  have hnormsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  dsimp only [complexLaplacian]
  rw [hx_fn, hy_fn, hy_comm, hderiv_axis, hderiv_axis]
  have hcomm : z.im ^ 2 + z.re ^ 2 = z.re ^ 2 + z.im ^ 2 := add_comm _ _
  rw [hcomm]
  calc
    (1 / 4 : ℝ) *
        (α * (2 * profileFirstDeriv m (z.re ^ 2 + z.im ^ 2) +
            4 * z.re ^ 2 * profileSecondDeriv m (z.re ^ 2 + z.im ^ 2)) +
          α * (2 * profileFirstDeriv m (z.re ^ 2 + z.im ^ 2) +
            4 * z.im ^ 2 * profileSecondDeriv m (z.re ^ 2 + z.im ^ 2)))
        = α * (profileFirstDeriv m (z.re ^ 2 + z.im ^ 2) +
            (z.re ^ 2 + z.im ^ 2) * profileSecondDeriv m (z.re ^ 2 + z.im ^ 2)) := by ring
    _ = α * (profileFirstDeriv m (‖z‖ ^ 2) + ‖z‖ ^ 2 * profileSecondDeriv m (‖z‖ ^ 2)) := by
      rw [← hnormsq]

/-- The complex Laplacian `∂\bar∂ φ_α` of `smoothedFockWeight m α` is strictly positive everywhere
on `ℂ` when `2 < m` and `0 < α`. -/
theorem complexLaplacian_smoothedFockWeight_pos {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) :
    0 < complexLaplacian (smoothedFockWeight m α) z := by
  rw [complexLaplacian_smoothedFockWeight_eq]
  refine mul_pos hα ?_
  have h1 := profileFirstDeriv_pos hm (‖z‖ ^ 2)
  have h2 := mul_nonneg (sq_nonneg ‖z‖) (profileSecondDeriv_nonneg hm (‖z‖ ^ 2))
  linarith

/-- For `1 ≤ ‖z‖`, the complex Laplacian `∂\bar∂ φ_α(z)` equals
`(m ^ 2 * α / 4) * ‖z‖ ^ (m - 2)`. -/
theorem complexLaplacian_smoothedFockWeight_of_one_le_norm (m α : ℝ)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    complexLaplacian (smoothedFockWeight m α) z = (m ^ 2 * α / 4) * ‖z‖ ^ (m - 2) := by
  have hz2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
  rw [complexLaplacian_smoothedFockWeight_eq, profileFirstDeriv_eq_of_one_le m hz2,
    profileSecondDeriv_eq_of_one_le m hz2]
  have hrp1 : (‖z‖ ^ 2) ^ (m / 2 - 1) = ‖z‖ ^ (m - 2) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    ring_nf
  have hrp2 : (‖z‖ ^ 2) ^ (m / 2 - 2) = ‖z‖ ^ (m - 4) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    ring_nf
  have hzpos : 0 < ‖z‖ := by linarith
  have hrp3 : ‖z‖ ^ 2 * ‖z‖ ^ (m - 4) = ‖z‖ ^ (m - 2) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hzpos]
    ring_nf
  rw [hrp1, hrp2, ← mul_assoc, mul_comm (‖z‖ ^ 2), mul_assoc ((m / 2) * (m / 2 - 1)), hrp3]
  ring

/-- The intrinsic scale `τ_α(z) = (2 / (m * √α)) * (max 1 ‖z‖) ^ (1 - m / 2)` associated with the
radial Fock weight `α * ‖z‖ ^ m`. -/
def intrinsicScale (m α : ℝ) (z : ℂ) : ℝ :=
  (2 / (m * Real.sqrt α)) * (max 1 ‖z‖) ^ (1 - m / 2)

/-- Unfolding lemma for `intrinsicScale`. -/
theorem intrinsicScale_def (m α : ℝ) (z : ℂ) :
    intrinsicScale m α z = (2 / (m * Real.sqrt α)) * (max 1 ‖z‖) ^ (1 - m / 2) :=
  rfl

/-- `intrinsicScale m α z` is strictly positive for `0 < m` and `0 < α`. -/
theorem intrinsicScale_pos {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    0 < intrinsicScale m α z := by
  rw [intrinsicScale_def]
  refine mul_pos (div_pos two_pos (mul_pos hm (Real.sqrt_pos.2 hα))) ?_
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)) _

/-- For `1 ≤ ‖z‖`, `intrinsicScale m α z` simplifies to `(2 / (m * √α)) * ‖z‖ ^ (1 - m / 2)`. -/
@[simp]
theorem intrinsicScale_of_one_le_norm (m α : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    intrinsicScale m α z = (2 / (m * Real.sqrt α)) * ‖z‖ ^ (1 - m / 2) := by
  rw [intrinsicScale_def, max_eq_right hz]

/-- For `1 ≤ ‖z‖`, `intrinsicScale m α z` equals `(∂\bar∂ φ_α(z)) ^ (-1 / 2)`. -/
theorem intrinsicScale_eq_inv_sqrt_complexLaplacian {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    intrinsicScale m α z = (complexLaplacian (smoothedFockWeight m α) z) ^ (-(1 / 2 : ℝ)) := by
  rw [intrinsicScale_of_one_le_norm m α hz,
    complexLaplacian_smoothedFockWeight_of_one_le_norm m α hz]
  have hzpos : 0 < ‖z‖ := by linarith
  have hcpos : 0 ≤ m ^ 2 * α / 4 := by positivity
  rw [Real.mul_rpow hcpos (Real.rpow_nonneg hzpos.le _), ← Real.rpow_mul hzpos.le]
  have h1 : (m ^ 2 * α / 4) ^ (-(1 / 2 : ℝ)) = 2 / (m * Real.sqrt α) := by
    have hsq : m ^ 2 * α / 4 = (m * Real.sqrt α / 2) ^ (2 : ℝ) := by
      rw [Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt hα.le]
      ring
    rw [hsq, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  have h2 : (m - 2) * -(1 / 2 : ℝ) = 1 - m / 2 := by ring
  rw [h1, h2]

/-- Global upper bound `τ_α(z) ≤ 2 / (m * √α)` for `2 ≤ m` and `0 < α`. -/
theorem intrinsicScale_le {m α : ℝ} (hm : 2 ≤ m) (hα : 0 < α) (z : ℂ) :
    intrinsicScale m α z ≤ 2 / (m * Real.sqrt α) := by
  rw [intrinsicScale_def]
  have hc : 0 ≤ 2 / (m * Real.sqrt α) := by positivity
  have hrp : (max 1 ‖z‖) ^ (1 - m / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 ‖z‖) (by linarith)
  nlinarith

/-- Comparability of `intrinsicScale` when norms are comparable (`c₁ * ‖z‖ ≤ ‖w‖ ≤ c₂ * ‖z‖`). -/
theorem intrinsicScale_asymp_of_norm_asymp {m α c₁ c₂ : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hc₁ : 0 < c₁) {z w : ℂ} (hzw₁ : c₁ * ‖z‖ ≤ ‖w‖) (hzw₂ : ‖w‖ ≤ c₂ * ‖z‖) :
    (max 1 c₂) ^ (1 - m / 2) * intrinsicScale m α z ≤ intrinsicScale m α w ∧
      intrinsicScale m α w ≤ (max 1 c₁⁻¹) ^ (m / 2 - 1) * intrinsicScale m α z := by
  have hexp : 1 - m / 2 ≤ 0 := by linarith
  have hpref : 0 < 2 / (m * Real.sqrt α) :=
    div_pos two_pos (mul_pos (by linarith) (Real.sqrt_pos.2 hα))
  have hw_le : max 1 ‖w‖ ≤ max 1 c₂ * max 1 ‖z‖ := by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (le_max_left 1 c₂) (le_max_left 1 ‖z‖)
    · calc
        ‖w‖ ≤ c₂ * ‖z‖ := hzw₂
        _ ≤ max 1 c₂ * max 1 ‖z‖ :=
          mul_le_mul (le_max_right 1 c₂) (le_max_right 1 ‖z‖) (norm_nonneg z)
            (le_trans zero_le_one (le_max_left 1 c₂))
  have hz_le : max 1 ‖z‖ ≤ max 1 c₁⁻¹ * max 1 ‖w‖ := by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (le_max_left 1 c₁⁻¹) (le_max_left 1 ‖w‖)
    · have hz_bound : ‖z‖ ≤ c₁⁻¹ * ‖w‖ := by
        rw [inv_mul_eq_div, le_div_iff₀' hc₁]
        exact hzw₁
      calc
        ‖z‖ ≤ c₁⁻¹ * ‖w‖ := hz_bound
        _ ≤ max 1 c₁⁻¹ * max 1 ‖w‖ :=
          mul_le_mul (le_max_right 1 c₁⁻¹) (le_max_right 1 ‖w‖) (norm_nonneg w)
            (le_trans zero_le_one (le_max_left 1 c₁⁻¹))
  constructor
  · rw [intrinsicScale_def, intrinsicScale_def]
    have h1 : (max 1 c₂ * max 1 ‖z‖) ^ (1 - m / 2) ≤ (max 1 ‖w‖) ^ (1 - m / 2) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)) hw_le hexp
    rw [Real.mul_rpow (le_trans zero_le_one (le_max_left 1 c₂))
      (le_trans zero_le_one (le_max_left 1 ‖z‖))] at h1
    nlinarith
  · rw [intrinsicScale_def, intrinsicScale_def]
    have h2 : (max 1 c₁⁻¹ * max 1 ‖w‖) ^ (1 - m / 2) ≤ (max 1 ‖z‖) ^ (1 - m / 2) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)) hz_le hexp
    rw [Real.mul_rpow (le_trans zero_le_one (le_max_left 1 c₁⁻¹))
      (le_trans zero_le_one (le_max_left 1 ‖w‖))] at h2
    have hpos_c1 : 0 < (max 1 c₁⁻¹) ^ (m / 2 - 1) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 c₁⁻¹)) _
    have hinv : (max 1 c₁⁻¹) ^ (m / 2 - 1) * (max 1 c₁⁻¹) ^ (1 - m / 2) = 1 := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (le_max_left 1 c₁⁻¹))]
      ring_nf
      exact Real.rpow_zero _
    have h3 : (max 1 ‖w‖) ^ (1 - m / 2) ≤
        (max 1 c₁⁻¹) ^ (m / 2 - 1) * (max 1 ‖z‖) ^ (1 - m / 2) := by
      calc
        (max 1 ‖w‖) ^ (1 - m / 2) =
            (max 1 c₁⁻¹) ^ (m / 2 - 1) *
              ((max 1 c₁⁻¹) ^ (1 - m / 2) * (max 1 ‖w‖) ^ (1 - m / 2)) := by
          rw [← mul_assoc, hinv, one_mul]
        _ ≤ (max 1 c₁⁻¹) ^ (m / 2 - 1) * (max 1 ‖z‖) ^ (1 - m / 2) :=
          mul_le_mul_of_nonneg_left h2 hpos_c1.le
    nlinarith

/-- Scaling of `intrinsicScale` under changing the weight parameter from `α` to `β`. -/
theorem intrinsicScale_param_eq (m : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℂ) :
    intrinsicScale m β z = Real.sqrt (α / β) * intrinsicScale m α z := by
  rw [intrinsicScale_def, intrinsicScale_def, Real.sqrt_div hα.le]
  have hαs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  have hβs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  field_simp [hαs, hβs]

/-! ### Piecewise `C¹` Curves and Path-Length Infimum Bergman Distance -/

/-- A curve `γ : ℝ → ℂ` is piecewise `C¹` on `[0, 1]` if it is continuous on `Set.Icc 0 1` and
there exists a strictly increasing partition `0 = t₀ < t₁ < ⋯ < t_{n+1} = 1` such that `γ` is
`C¹` (`ContDiffOn ℝ 1`) on each closed subinterval `[t_i, t_{i+1}]`. -/
def IsPiecewiseC1Curve (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ),
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧
        ∀ i : Fin (n + 1), ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ))

/-- Bergman length `∫_0^1 ‖γ'(t)‖ / τ_α(γ(t)) dt` of a curve `γ : ℝ → ℂ`. -/
def bergmanCurveLength (m α : ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ / intrinsicScale m α (γ t)

/-- Definitional unfolding of `bergmanCurveLength`. -/
theorem bergmanCurveLength_def (m α : ℝ) (γ : ℝ → ℂ) :
    bergmanCurveLength m α γ = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ / intrinsicScale m α (γ t) :=
  rfl

/-- Path-length infimum Bergman distance `d_α(z, w)` between `z, w ∈ ℂ`. -/
def bergmanDist (m α : ℝ) (z w : ℂ) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → ℂ,
    IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧ bergmanCurveLength m α γ = L}

end

private lemma continuous_intrinsicScale (m α : ℝ) : Continuous (intrinsicScale m α) := by
  unfold intrinsicScale
  refine continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inl ?_)
  · exact continuous_const.max continuous_norm
  · exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'

private lemma isPiecewiseC1Curve_reverse {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ) :
    IsPiecewiseC1Curve (fun s : ℝ ↦ γ (1 - s)) := by
  rcases hγ with ⟨hcont, n, t, hmono, ht0, ht1, hpieces⟩
  refine ⟨hcont.comp (by fun_prop) (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩),
    n, fun j ↦ 1 - t j.rev, ?_, ?_, ?_, fun i ↦ ?_⟩
  · intro j₁ j₂ hj
    have hrev : j₂.rev < j₁.rev := Fin.rev_lt_rev.2 hj
    linarith [hmono hrev]
  · simp [ht1]
  · simp [ht0]
  · dsimp only
    have hsub : Set.MapsTo (fun s : ℝ ↦ 1 - s)
        (Set.Icc (1 - t i.castSucc.rev) (1 - t i.succ.rev))
        (Set.Icc (t i.succ.rev) (t i.castSucc.rev)) := by
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcast : i.castSucc.rev = i.rev.succ := Fin.rev_castSucc i
    have hsucc : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
    rw [hcast, hsucc] at hsub ⊢
    exact (hpieces i.rev).comp (by fun_prop) hsub

private lemma dite_of_true {P : Prop} [Decidable P] {α : Sort*} (h : P)
    (t : P → α) (e : ¬P → α) : (if h' : P then t h' else e h') = t h := by
  cases ‹Decidable P› with
  | isTrue hp => rfl
  | isFalse hnp => exact False.elim (hnp h)

private lemma dite_of_false {P : Prop} [Decidable P] {α : Sort*} (h : ¬P)
    (t : P → α) (e : ¬P → α) : (if h' : P then t h' else e h') = e h := by
  cases ‹Decidable P› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse hnp => rfl

private lemma isPiecewiseC1Curve_concat {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁ : IsPiecewiseC1Curve γ₁) (hγ₂ : IsPiecewiseC1Curve γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    IsPiecewiseC1Curve (fun s : ℝ ↦ if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) := by
  let γ := fun s : ℝ ↦ if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)
  rcases hγ₁ with ⟨hcont₁, n₁, t₁, hmono₁, ht₁0, ht₁1, hp₁⟩
  rcases hγ₂ with ⟨hcont₂, n₂, t₂, hmono₂, ht₂0, ht₂1, hp₂⟩
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    have hc1 : Continuous (fun s : ℝ ↦ 2 * s) := continuous_const.mul continuous_id
    have hc2 : Continuous (fun s : ℝ ↦ 2 * s - 1) := hc1.sub continuous_const
    have h1 : ContinuousOn γ (Set.Icc 0 (1 / 2)) := by
      refine (hcont₁.comp hc1.continuousOn
        (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr fun s hs ↦ ?_
      change (if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) = γ₁ (2 * s)
      exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hs.2)
    have h2 : ContinuousOn γ (Set.Icc (1 / 2) 1) := by
      refine (hcont₂.comp hc2.continuousOn
        (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr fun s hs ↦ ?_
      change (if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) = γ₂ (2 * s - 1)
      refine ite_eq_right_iff.mpr fun h' ↦ ?_
      have hseq : s = 1 / 2 := le_antisymm h' hs.1
      subst hseq
      norm_num [hjoin]
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  let N := n₁ + n₂ + 1
  let t : Fin (N + 2) → ℝ := fun k ↦
    if hk : k.val ≤ n₁ + 1 then
      (1 / 2 : ℝ) * t₁ ⟨k.val, Nat.lt_succ_of_le hk⟩
    else
      1 / 2 + (1 / 2 : ℝ) * t₂ ⟨k.val - (n₁ + 1), by omega⟩
  refine ⟨hcont, N, t, ?_, ?_, ?_, fun i ↦ ?_⟩
  · intro a b hab
    dsimp only [t]
    split_ifs with ha hb hb
    · exact mul_lt_mul_of_pos_left (hmono₁ hab) (by norm_num)
    · have hle : t₁ ⟨a.val, Nat.lt_succ_of_le ha⟩ ≤ 1 := by
        rw [← ht₁1]
        exact hmono₁.monotone (Fin.le_last _)
      have hpos : 0 < t₂ ⟨b.val - (n₁ + 1), by omega⟩ := by
        rw [← ht₂0]
        refine hmono₂ (Fin.pos_iff_ne_zero.2 fun h0 ↦ ?_)
        have := congr_arg Fin.val h0
        dsimp at this
        omega
      linarith
    · omega
    · have hlt : (⟨a.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 2)) <
          ⟨b.val - (n₁ + 1), by omega⟩ := by
        rw [Fin.mk_lt_mk]
        omega
      linarith [hmono₂ hlt]
  · have h0 : (0 : Fin (N + 2)).val ≤ n₁ + 1 := Nat.zero_le _
    change (if hk : (0 : Fin (N + 2)).val ≤ n₁ + 1 then
      (1 / 2 : ℝ) * t₁ ⟨(0 : Fin (N + 2)).val, Nat.lt_succ_of_le hk⟩ else
      1 / 2 + (1 / 2 : ℝ) * t₂ ⟨(0 : Fin (N + 2)).val - (n₁ + 1), by omega⟩) = 0
    rw [dite_of_true h0]
    simp [ht₁0]
  · have hnot : ¬ ((Fin.last (N + 1)).val ≤ n₁ + 1) := by
      rw [Fin.val_last]; dsimp [N]; omega
    change (if hk : (Fin.last (N + 1)).val ≤ n₁ + 1 then
      (1 / 2 : ℝ) * t₁ ⟨(Fin.last (N + 1)).val, Nat.lt_succ_of_le hk⟩ else
      1 / 2 + (1 / 2 : ℝ) * t₂ ⟨(Fin.last (N + 1)).val - (n₁ + 1), by omega⟩) = 1
    rw [dite_of_false hnot]
    have hidx : (⟨(Fin.last (N + 1)).val - (n₁ + 1), by omega⟩ : Fin (n₂ + 2)) =
        Fin.last (n₂ + 1) := by
      apply Fin.ext
      change (N + 1) - (n₁ + 1) = n₂ + 1
      dsimp [N]
      omega
    rw [hidx, ht₂1]
    norm_num
  · by_cases hi : i.val ≤ n₁
    · have h1 : i.castSucc.val ≤ n₁ + 1 := by simp; omega
      have h2 : i.succ.val ≤ n₁ + 1 := by simp; omega
      have ht_cast : t i.castSucc = (1 / 2 : ℝ) * t₁ ⟨i.val, Nat.lt_succ_of_le (by omega)⟩ := by
        change (if hk : i.castSucc.val ≤ n₁ + 1 then
          (1 / 2 : ℝ) * t₁ ⟨i.castSucc.val, Nat.lt_succ_of_le hk⟩ else
          1 / 2 + (1 / 2 : ℝ) * t₂ ⟨i.castSucc.val - (n₁ + 1), by omega⟩) = _
        rw [dite_of_true h1]
        rfl
      have ht_succ : t i.succ =
          (1 / 2 : ℝ) * t₁ ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (by omega))⟩ := by
        change (if hk : i.succ.val ≤ n₁ + 1 then
          (1 / 2 : ℝ) * t₁ ⟨i.succ.val, Nat.lt_succ_of_le hk⟩ else
          1 / 2 + (1 / 2 : ℝ) * t₂ ⟨i.succ.val - (n₁ + 1), by omega⟩) = _
        rw [dite_of_true h2]
        rfl
      have hsub : Set.MapsTo (fun s : ℝ ↦ 2 * s)
          (Set.Icc (t i.castSucc) (t i.succ))
          (Set.Icc (t₁ ⟨i.val, Nat.lt_succ_of_le (by omega)⟩)
            (t₁ ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (by omega))⟩)) := by
        intro s hs
        rw [ht_cast, ht_succ] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsub_half : ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), s ≤ 1 / 2 := by
        intro s hs
        rw [ht_succ] at hs
        have hle : t₁ ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (by omega))⟩ ≤ 1 := by
          rw [← ht₁1]
          exact hmono₁.monotone (Fin.le_last _)
        linarith [hs.2]
      have hcd : ContDiffOn ℝ 1 (fun s : ℝ ↦ γ₁ (2 * s)) (Set.Icc (t i.castSucc) (t i.succ)) := by
        have hp' : ContDiffOn ℝ 1 γ₁
            (Set.Icc (t₁ ⟨i.val, Nat.lt_succ_of_le (by omega)⟩)
              (t₁ ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (by omega))⟩)) :=
          hp₁ ⟨i.val, Nat.lt_succ_of_le hi⟩
        exact hp'.comp (contDiff_const.mul contDiff_id).contDiffOn hsub
      refine hcd.congr fun s hs ↦ ?_
      exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (hsub_half s hs))
    · push Not at hi
      have hilt : i.val < (n₁ + n₂ + 1) + 1 := i.isLt
      have hisucc : i.succ.val = i.val + 1 := Fin.val_succ i
      have h2 : ¬ (i.succ.val ≤ n₁ + 1) := by omega
      let j : Fin (n₂ + 1) := ⟨i.val - (n₁ + 1), by omega⟩
      have ht_cast : t i.castSucc = 1 / 2 + (1 / 2 : ℝ) * t₂ j.castSucc := by
        by_cases hi_eq : i.val = n₁ + 1
        · have h1 : i.castSucc.val ≤ n₁ + 1 := by change i.val ≤ n₁ + 1; omega
          have hleft : t i.castSucc = 1 / 2 := by
            change (if hk : i.castSucc.val ≤ n₁ + 1 then
              (1 / 2 : ℝ) * t₁ ⟨i.castSucc.val, Nat.lt_succ_of_le hk⟩ else
              1 / 2 + (1 / 2 : ℝ) * t₂ ⟨i.castSucc.val - (n₁ + 1), by omega⟩) = _
            rw [dite_of_true h1]
            have hidx : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (n₁ + 2)) =
                Fin.last (n₁ + 1) := by
              apply Fin.ext
              change i.val = n₁ + 1
              exact hi_eq
            rw [hidx, ht₁1]
            norm_num
          have hj0 : j.castSucc = 0 := by
            apply Fin.ext
            change i.val - (n₁ + 1) = (0 : Fin (n₂ + 2)).val
            rw [hi_eq, Nat.sub_self]
            rfl
          rw [hleft, hj0, ht₂0]
          norm_num
        · have h1 : ¬ (i.castSucc.val ≤ n₁ + 1) := by change ¬ (i.val ≤ n₁ + 1); omega
          change (if hk : i.castSucc.val ≤ n₁ + 1 then
            (1 / 2 : ℝ) * t₁ ⟨i.castSucc.val, Nat.lt_succ_of_le hk⟩ else
            1 / 2 + (1 / 2 : ℝ) * t₂ ⟨i.castSucc.val - (n₁ + 1), by omega⟩) = _
          rw [dite_of_false h1]
          rfl
      have ht_succ : t i.succ = 1 / 2 + (1 / 2 : ℝ) * t₂ j.succ := by
        change (if hk : i.succ.val ≤ n₁ + 1 then
          (1 / 2 : ℝ) * t₁ ⟨i.succ.val, Nat.lt_succ_of_le hk⟩ else
          1 / 2 + (1 / 2 : ℝ) * t₂ ⟨i.succ.val - (n₁ + 1), by omega⟩) = _
        rw [dite_of_false h2]
        have hj_succ : (⟨i.succ.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 2)) = j.succ := by
          apply Fin.ext
          dsimp [j]
          omega
        rw [hj_succ]
      have hsub : Set.MapsTo (fun s : ℝ ↦ 2 * s - 1)
          (Set.Icc (t i.castSucc) (t i.succ))
          (Set.Icc (t₂ j.castSucc) (t₂ j.succ)) := by
        intro s hs
        rw [ht_cast, ht_succ] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hge_half : ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), 1 / 2 ≤ s := by
        intro s hs
        rw [ht_cast] at hs
        have hge : 0 ≤ t₂ j.castSucc := by
          rw [← ht₂0]
          exact hmono₂.monotone (Fin.zero_le _)
        linarith [hs.1]
      have hcd : ContDiffOn ℝ 1 (fun s : ℝ ↦ γ₂ (2 * s - 1))
          (Set.Icc (t i.castSucc) (t i.succ)) :=
        (hp₂ j).comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn hsub
      refine hcd.congr fun s hs ↦ ?_
      refine ite_eq_right_iff.mpr fun h' ↦ ?_
      have hseq : s = 1 / 2 := le_antisymm h' (hge_half s hs)
      subst hseq
      norm_num [hjoin]

private lemma exists_finite_differentiableAt_of_isPiecewiseC1Curve {γ : ℝ → ℂ}
    (hγ : IsPiecewiseC1Curve γ) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∉ S → DifferentiableAt ℝ γ u := by
  rcases hγ with ⟨_, n, t, _, ht0, ht1, hpieces⟩
  refine ⟨Set.range t, Set.finite_range t, fun u hu hnot ↦ ?_⟩
  by_contra hnot_diff
  have hlt : ∀ k : ℕ, (hk : k ≤ n + 1) → t ⟨k, Nat.lt_succ_of_le hk⟩ < u := by
    intro k hk
    induction k with
    | zero =>
      have hz : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 2)) = 0 := rfl
      rw [hz, ht0]
      exact hu.1
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      by_contra hle
      push Not at hle
      have hne : u ≠ t ⟨k + 1, Nat.lt_succ_of_le hk⟩ := fun heq ↦ hnot ⟨_, heq.symm⟩
      have hlt_succ : u < t ⟨k + 1, Nat.lt_succ_of_le hk⟩ := lt_of_le_of_ne hle hne
      let i : Fin (n + 1) := ⟨k, Nat.lt_of_succ_le hk⟩
      have hmem : u ∈ Set.Ioo (t i.castSucc) (t i.succ) := ⟨ih', hlt_succ⟩
      exact hnot_diff
        (((hpieces i).contDiffAt (Icc_mem_nhds hmem.1 hmem.2)).differentiableAt one_ne_zero)
  have hlast := hlt (n + 1) le_rfl
  have hlast_eq : (⟨n + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
  rw [hlast_eq, ht1] at hlast
  linarith [hu.2]

private lemma ae_derivWithin_eq_deriv {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    (fun t ↦ derivWithin γ (Set.Icc a b) t) =ᶠ[ae (volume.restrict (Set.uIoc a b))] deriv γ := by
  rw [uIoc_of_le hab, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  have h : ∀ᵐ t ∂volume, t ∈ Set.Ioc a b ↔ t ∈ Set.Ioo a b := by
    filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).symm] with t ht
    exact ht
  filter_upwards [h] with t ht hmem
  have hioo : t ∈ Set.Ioo a b := ht.mp hmem
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hioo.1 hioo.2)

private lemma bergmanCurveLength_reverse (m α : ℝ) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ) :
    bergmanCurveLength m α (fun s : ℝ ↦ γ (1 - s)) = bergmanCurveLength m α γ := by
  rcases exists_finite_differentiableAt_of_isPiecewiseC1Curve hγ with ⟨S, hSfin, hSdiff⟩
  have hae : (fun s : ℝ ↦ ‖deriv (fun u ↦ γ (1 - u)) s‖ / intrinsicScale m α (γ (1 - s))) =ᶠ[
      ae (volume.restrict (Set.uIoc 0 1))]
      fun s : ℝ ↦ ‖deriv γ (1 - s)‖ / intrinsicScale m α (γ (1 - s)) := by
    rw [uIoc_of_le zero_le_one, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hnull : ∀ᵐ s : ℝ ∂volume, (1 - s) ∉ S := by
      rw [ae_iff]
      simp only [not_not]
      exact (hSfin.preimage sub_right_injective.injOn).countable.measure_zero volume
    have h1null : ∀ᵐ s : ℝ ∂volume, s ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact (Set.finite_singleton (1 : ℝ)).countable.measure_zero volume
    filter_upwards [hnull, h1null] with s hs hs1 hmem
    have hs_lt1 : s < 1 := lt_of_le_of_ne hmem.2 hs1
    have h1s : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hmem.1]⟩
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
    have hd2 : HasDerivAt (fun u : ℝ ↦ γ (1 - u)) ((-1 : ℝ) • deriv γ (1 - s)) s :=
      (hSdiff (1 - s) h1s hs).hasDerivAt.scomp s hd1
    simp [hd2.deriv]
  calc
    bergmanCurveLength m α (fun s : ℝ ↦ γ (1 - s))
        = ∫ s in (0 : ℝ)..1, ‖deriv γ (1 - s)‖ / intrinsicScale m α (γ (1 - s)) :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hae)
    _ = ∫ s in (1 - (1 : ℝ))..(1 - 0), ‖deriv γ s‖ / intrinsicScale m α (γ s) :=
      intervalIntegral.integral_comp_sub_left
        (fun s ↦ ‖deriv γ s‖ / intrinsicScale m α (γ s)) 1
    _ = bergmanCurveLength m α γ := by
      norm_num [bergmanCurveLength]

@[expose] public section

/-- Any `C¹` curve on `Set.Icc 0 1` is piecewise `C¹`. -/
theorem isPiecewiseC1Curve_of_contDiffOn {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    IsPiecewiseC1Curve γ := by
  refine ⟨hγ.continuousOn, 0, ![0, 1], ?_, rfl, rfl, fun i ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    exact hγ

/-- The straight-line segment `t ↦ (1 - t) • z + t • w` is piecewise `C¹`. -/
theorem isPiecewiseC1Curve_line (z w : ℂ) :
    IsPiecewiseC1Curve (fun t : ℝ ↦ (1 - t) • z + t • w) := by
  refine isPiecewiseC1Curve_of_contDiffOn (ContDiff.contDiffOn ?_)
  fun_prop

/-- Integrability of the Bergman length integrand along any piecewise `C¹` curve. -/
theorem intervalIntegrable_bergmanIntegrand {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ) :
    IntervalIntegrable (fun t ↦ ‖deriv γ t‖ / intrinsicScale m α (γ t)) volume 0 1 := by
  rcases hγ with ⟨_, n, t, hmono, ht0, ht1, hpieces⟩
  have hsub : ∀ i : Fin (n + 1),
      IntervalIntegrable (fun s ↦ ‖deriv γ s‖ / intrinsicScale m α (γ s)) volume
        (t i.castSucc) (t i.succ) := by
    intro i
    have hab : t i.castSucc < t i.succ := hmono (Fin.castSucc_lt_succ (i := i))
    have hcd := hpieces i
    have hcont_d : ContinuousOn (fun s ↦ ‖derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s‖)
        (Set.Icc (t i.castSucc) (t i.succ)) :=
      (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
    have hcont_s : ContinuousOn (fun s ↦ intrinsicScale m α (γ s))
        (Set.Icc (t i.castSucc) (t i.succ)) :=
      (continuous_intrinsicScale m α).comp_continuousOn hcd.continuousOn
    have hcont : ContinuousOn
        (fun s ↦ ‖derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s‖ / intrinsicScale m α (γ s))
        (Set.Icc (t i.castSucc) (t i.succ)) :=
      hcont_d.div hcont_s fun s _ ↦ (intrinsicScale_pos hm hα (γ s)).ne'
    have hint : IntervalIntegrable
        (fun s ↦ ‖derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s‖ / intrinsicScale m α (γ s))
        volume (t i.castSucc) (t i.succ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hab.le]
    refine hint.congr_ae ?_
    filter_upwards [ae_derivWithin_eq_deriv hab.le] with s hs
    rw [hs]
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ n + 1 then t ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  have ha0 : a 0 = 0 := by simp [a, ht0]
  have han : a (n + 1) = 1 := by
    simp only [a, le_rfl, ↓reduceDIte]
    exact ht1
  have hsum := IntervalIntegrable.trans_iterate (a := a) (n := n + 1)
    (f := fun s ↦ ‖deriv γ s‖ / intrinsicScale m α (γ s)) fun k hk ↦ by
      have hk1 : k ≤ n + 1 := Nat.le_of_lt hk
      have hk2 : k + 1 ≤ n + 1 := Nat.succ_le_of_lt hk
      simp only [a, hk1, hk2, ↓reduceDIte]
      exact hsub ⟨k, hk⟩
  rw [ha0, han] at hsum
  exact hsum

/-- Non-negativity of `bergmanCurveLength m α γ` for `0 < m` and `0 < α`. -/
theorem bergmanCurveLength_nonneg {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (γ : ℝ → ℂ) :
    0 ≤ bergmanCurveLength m α γ := by
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  exact div_nonneg (norm_nonneg _) (intrinsicScale_pos hm hα (γ t)).le

end

private lemma bergmanCurveLength_concat {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {γ₁ γ₂ : ℝ → ℂ} (hγ₁ : IsPiecewiseC1Curve γ₁) (hγ₂ : IsPiecewiseC1Curve γ₂)
    (hjoin : γ₁ 1 = γ₂ 0) :
    bergmanCurveLength m α (fun s : ℝ ↦ if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) =
      bergmanCurveLength m α γ₁ + bergmanCurveLength m α γ₂ := by
  let γ := fun s : ℝ ↦ if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)
  have hγ : IsPiecewiseC1Curve γ := isPiecewiseC1Curve_concat hγ₁ hγ₂ hjoin
  have hint := intervalIntegrable_bergmanIntegrand hm hα hγ
  have hint1 :
      IntervalIntegrable (fun s ↦ ‖deriv γ s‖ / intrinsicScale m α (γ s)) volume 0 (1 / 2) :=
    hint.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right (by norm_num))
  have hint2 :
      IntervalIntegrable (fun s ↦ ‖deriv γ s‖ / intrinsicScale m α (γ s)) volume (1 / 2) 1 :=
    hint.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left (by norm_num))
  have hsplit : bergmanCurveLength m α γ =
      (∫ s in (0 : ℝ)..(1 / 2 : ℝ), ‖deriv γ s‖ / intrinsicScale m α (γ s)) +
        ∫ s in (1 / 2 : ℝ)..1, ‖deriv γ s‖ / intrinsicScale m α (γ s) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rcases exists_finite_differentiableAt_of_isPiecewiseC1Curve hγ₁ with ⟨S₁, hS₁fin, hS₁diff⟩
  rcases exists_finite_differentiableAt_of_isPiecewiseC1Curve hγ₂ with ⟨S₂, hS₂fin, hS₂diff⟩
  let f₁ := fun u : ℝ ↦ ‖deriv γ₁ u‖ / intrinsicScale m α (γ₁ u)
  let f₂ := fun u : ℝ ↦ ‖deriv γ₂ u‖ / intrinsicScale m α (γ₂ u)
  have hleft_ae : (fun s ↦ ‖deriv γ s‖ / intrinsicScale m α (γ s)) =ᶠ[
      ae (volume.restrict (Set.uIoc 0 (1 / 2)))] fun s ↦ 2 * f₁ (2 * s) := by
    rw [uIoc_of_le (by norm_num), EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hnull : ∀ᵐ s : ℝ ∂volume, 2 * s ∉ S₁ := by
      rw [ae_iff]
      simp only [not_not]
      have hinj : Function.Injective (fun x : ℝ ↦ 2 * x) :=
        mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0)
      exact (hS₁fin.preimage hinj.injOn).countable.measure_zero volume
    have hhalf : ∀ᵐ s : ℝ ∂volume, s ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact (Set.finite_singleton (1 / 2 : ℝ)).countable.measure_zero volume
    filter_upwards [hnull, hhalf] with s hs hshalf hmem
    have hslt : s < 1 / 2 := lt_of_le_of_ne hmem.2 hshalf
    have h2s : 2 * s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith⟩
    have hev : γ =ᶠ[𝓝 s] fun u ↦ γ₁ (2 * u) := by
      filter_upwards [Iio_mem_nhds hslt] with u hu
      change (if u ≤ 1 / 2 then γ₁ (2 * u) else γ₂ (2 * u - 1)) = γ₁ (2 * u)
      exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hu.le)
    have hd0 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 2
    have hd : HasDerivAt γ ((2 : ℝ) • deriv γ₁ (2 * s)) s :=
      ((hS₁diff (2 * s) h2s hs).hasDerivAt.scomp s hd0).congr_of_eventuallyEq hev
    have hval : γ s = γ₁ (2 * s) := by
      change (if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) = γ₁ (2 * s)
      exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hslt.le)
    simp only [hd.deriv, hval, f₁, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hright_ae : (fun s ↦ ‖deriv γ s‖ / intrinsicScale m α (γ s)) =ᶠ[
      ae (volume.restrict (Set.uIoc (1 / 2) 1))] fun s ↦ 2 * f₂ (2 * s - 1) := by
    rw [uIoc_of_le (by norm_num), EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hnull : ∀ᵐ s : ℝ ∂volume, 2 * s - 1 ∉ S₂ := by
      rw [ae_iff]
      simp only [not_not]
      have hinj : Function.Injective (fun x : ℝ ↦ 2 * x - 1) := fun a b hab ↦ by linarith
      exact (hS₂fin.preimage hinj.injOn).countable.measure_zero volume
    have hone : ∀ᵐ s : ℝ ∂volume, s ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact (Set.finite_singleton (1 : ℝ)).countable.measure_zero volume
    filter_upwards [hnull, hone] with s hs hs1 hmem
    have hslt : s < 1 := lt_of_le_of_ne hmem.2 hs1
    have h2s : 2 * s - 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith⟩
    have hev : γ =ᶠ[𝓝 s] fun u ↦ γ₂ (2 * u - 1) := by
      filter_upwards [Ioi_mem_nhds hmem.1] with u hu
      change (if u ≤ 1 / 2 then γ₁ (2 * u) else γ₂ (2 * u - 1)) = γ₂ (2 * u - 1)
      exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_le.2 hu h')
    have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 s := by
      simpa only [id_eq, mul_one, sub_zero] using
        ((hasDerivAt_id s).const_mul 2).sub_const (1 : ℝ)
    have hd : HasDerivAt γ ((2 : ℝ) • deriv γ₂ (2 * s - 1)) s :=
      ((hS₂diff (2 * s - 1) h2s hs).hasDerivAt.scomp s hd1).congr_of_eventuallyEq hev
    have hval : γ s = γ₂ (2 * s - 1) := by
      change (if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) = γ₂ (2 * s - 1)
      exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_le.2 hmem.1 h')
    simp only [hd.deriv, hval, f₂, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hI1 : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), ‖deriv γ s‖ / intrinsicScale m α (γ s) =
      bergmanCurveLength m α γ₁ := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hleft_ae),
      intervalIntegral.integral_const_mul]
    have hcomp :=
      intervalIntegral.smul_integral_comp_mul_left (f := f₁) (a := 0) (b := 1 / 2) (2 : ℝ)
    rw [smul_eq_mul] at hcomp
    dsimp only [bergmanCurveLength, f₁]
    convert hcomp using 2 <;> norm_num
  have hI2 : ∫ s in (1 / 2 : ℝ)..1, ‖deriv γ s‖ / intrinsicScale m α (γ s) =
      bergmanCurveLength m α γ₂ := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hright_ae),
      intervalIntegral.integral_const_mul]
    have hcomp :=
      intervalIntegral.smul_integral_comp_mul_sub (f := f₂) (a := 1 / 2) (b := 1) (2 : ℝ) (1 : ℝ)
    rw [smul_eq_mul] at hcomp
    dsimp only [bergmanCurveLength, f₂]
    convert hcomp using 2 <;> norm_num
  rw [hsplit, hI1, hI2]

@[expose] public section

/-- Non-negativity of `bergmanDist m α z w` for `0 < m` and `0 < α`. -/
theorem bergmanDist_nonneg {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    0 ≤ bergmanDist m α z w := by
  refine Real.sInf_nonneg ?_
  rintro L ⟨γ, _, _, _, rfl⟩
  exact bergmanCurveLength_nonneg hm hα γ

/-- `bergmanDist m α z z = 0` for `0 < m` and `0 < α`. -/
@[simp]
theorem bergmanDist_self {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    bergmanDist m α z z = 0 := by
  refine le_antisymm ?_ (bergmanDist_nonneg hm hα z z)
  have hmem : (0 : ℝ) ∈ {L : ℝ | ∃ γ : ℝ → ℂ,
      IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = z ∧ bergmanCurveLength m α γ = L} := by
    refine ⟨fun _ ↦ z, isPiecewiseC1Curve_of_contDiffOn contDiffOn_const, rfl, rfl, ?_⟩
    simp [bergmanCurveLength]
  have hbdd : BddBelow {L : ℝ | ∃ γ : ℝ → ℂ,
      IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = z ∧ bergmanCurveLength m α γ = L} := by
    refine ⟨0, ?_⟩
    rintro L ⟨γ, _, _, _, rfl⟩
    exact bergmanCurveLength_nonneg hm hα γ
  exact csInf_le hbdd hmem

/-- Symmetry `bergmanDist m α z w = bergmanDist m α w z`. -/
theorem bergmanDist_symm (m α : ℝ) (z w : ℂ) :
    bergmanDist m α z w = bergmanDist m α w z := by
  unfold bergmanDist
  congr 1
  ext L
  constructor
  · rintro ⟨γ, hγ, h0, h1, rfl⟩
    refine ⟨fun s ↦ γ (1 - s), isPiecewiseC1Curve_reverse hγ, ?_, ?_,
      bergmanCurveLength_reverse m α hγ⟩
    · simp [h1]
    · simp [h0]
  · rintro ⟨γ, hγ, h0, h1, rfl⟩
    refine ⟨fun s ↦ γ (1 - s), isPiecewiseC1Curve_reverse hγ, ?_, ?_,
      bergmanCurveLength_reverse m α hγ⟩
    · simp [h1]
    · simp [h0]

/-- Triangle inequality `bergmanDist m α z w ≤ bergmanDist m α z u + bergmanDist m α u w`. -/
theorem bergmanDist_triangle {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z u w : ℂ) :
    bergmanDist m α z w ≤ bergmanDist m α z u + bergmanDist m α u w := by
  let S_zu := {L : ℝ | ∃ γ : ℝ → ℂ,
    IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = u ∧ bergmanCurveLength m α γ = L}
  let S_uw := {L : ℝ | ∃ γ : ℝ → ℂ,
    IsPiecewiseC1Curve γ ∧ γ 0 = u ∧ γ 1 = w ∧ bergmanCurveLength m α γ = L}
  let S_zw := {L : ℝ | ∃ γ : ℝ → ℂ,
    IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧ bergmanCurveLength m α γ = L}
  have hbdd_zw : BddBelow S_zw :=
    ⟨0, by rintro L ⟨γ, _, _, _, rfl⟩; exact bergmanCurveLength_nonneg hm hα γ⟩
  have hbdd_zu : BddBelow S_zu :=
    ⟨0, by rintro L ⟨γ, _, _, _, rfl⟩; exact bergmanCurveLength_nonneg hm hα γ⟩
  have hbdd_uw : BddBelow S_uw :=
    ⟨0, by rintro L ⟨γ, _, _, _, rfl⟩; exact bergmanCurveLength_nonneg hm hα γ⟩
  have hne_zu : S_zu.Nonempty :=
    ⟨_, fun t : ℝ ↦ (1 - t) • z + t • u, isPiecewiseC1Curve_line z u, by simp, by simp, rfl⟩
  have hne_uw : S_uw.Nonempty :=
    ⟨_, fun t : ℝ ↦ (1 - t) • u + t • w, isPiecewiseC1Curve_line u w, by simp, by simp, rfl⟩
  have hpair : ∀ L₁ ∈ S_zu, ∀ L₂ ∈ S_uw, bergmanDist m α z w ≤ L₁ + L₂ := by
    rintro L₁ ⟨γ₁, hγ₁, h10, h11, rfl⟩ L₂ ⟨γ₂, hγ₂, h20, h21, rfl⟩
    let γ := fun s : ℝ ↦ if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)
    have hmem : bergmanCurveLength m α γ₁ + bergmanCurveLength m α γ₂ ∈ S_zw := by
      refine ⟨γ, isPiecewiseC1Curve_concat hγ₁ hγ₂ (h11.trans h20.symm), ?_, ?_,
        bergmanCurveLength_concat hm hα hγ₁ hγ₂ (h11.trans h20.symm)⟩
      · simp [γ, h10]
      · change (if (1 : ℝ) ≤ 1 / 2 then γ₁ (2 * 1) else γ₂ (2 * 1 - 1)) = w
        rw [ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]
        norm_num [h21]
    exact csInf_le hbdd_zw hmem
  have h1 : ∀ L₁ ∈ S_zu, bergmanDist m α z w - L₁ ≤ bergmanDist m α u w := by
    intro L₁ hL₁
    refine le_csInf hne_uw fun L₂ hL₂ ↦ ?_
    linarith [hpair L₁ hL₁ L₂ hL₂]
  have h2 : bergmanDist m α z w - bergmanDist m α u w ≤ bergmanDist m α z u := by
    refine le_csInf hne_zu fun L₁ hL₁ ↦ ?_
    linarith [h1 L₁ hL₁]
  linarith

/-- Parameter scaling `d_β(z, w) = √(β / α) * d_α(z, w)` for `0 < m`, `0 < α`, and `0 < β`. -/
theorem bergmanDist_param_eq {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) (z w : ℂ) :
    bergmanDist m β z w = Real.sqrt (β / α) * bergmanDist m α z w := by
  let c := Real.sqrt (β / α)
  have hcpos : 0 < c := Real.sqrt_pos.2 (div_pos hβ hα)
  have hlen : ∀ γ : ℝ → ℂ, bergmanCurveLength m β γ = c * bergmanCurveLength m α γ := by
    intro γ
    unfold bergmanCurveLength
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [intrinsicScale_param_eq m hα hβ (γ t)]
    have h1 : Real.sqrt (α / β) * Real.sqrt (β / α) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hα.le hβ.le), div_mul_div_cancel₀ hβ.ne',
        div_self hα.ne', Real.sqrt_one]
    have h2 : Real.sqrt (α / β) ≠ 0 := (Real.sqrt_pos.2 (div_pos hα hβ)).ne'
    dsimp only [c]
    field_simp [h2]
    rw [mul_assoc (‖deriv γ t‖), h1, mul_one]
  let S_α := {L : ℝ | ∃ γ : ℝ → ℂ,
    IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧ bergmanCurveLength m α γ = L}
  let S_β := {L : ℝ | ∃ γ : ℝ → ℂ,
    IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧ bergmanCurveLength m β γ = L}
  have hbdd_α : BddBelow S_α :=
    ⟨0, by rintro L ⟨γ, _, _, _, rfl⟩; exact bergmanCurveLength_nonneg hm hα γ⟩
  have hbdd_β : BddBelow S_β :=
    ⟨0, by rintro L ⟨γ, _, _, _, rfl⟩; exact bergmanCurveLength_nonneg hm hβ γ⟩
  have hset : S_β = (fun L ↦ c * L) '' S_α := by
    ext L
    constructor
    · rintro ⟨γ, hγ, h0, h1, rfl⟩
      exact ⟨bergmanCurveLength m α γ, ⟨γ, hγ, h0, h1, rfl⟩, (hlen γ).symm⟩
    · rintro ⟨L₀, ⟨γ, hγ, h0, h1, rfl⟩, rfl⟩
      exact ⟨γ, hγ, h0, h1, hlen γ⟩
  have hne : S_α.Nonempty :=
    ⟨_, fun t : ℝ ↦ (1 - t) • z + t • w, isPiecewiseC1Curve_line z w, by simp, by simp, rfl⟩
  change sInf S_β = c * sInf S_α
  rw [hset]
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hcpos]
    refine le_csInf hne fun L hL ↦ ?_
    rw [div_le_iff₀' hcpos]
    have hbdd_im : BddBelow ((fun L' ↦ c * L') '' S_α) := hset ▸ hbdd_β
    exact csInf_le hbdd_im (Set.mem_image_of_mem _ hL)
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨L, hL, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd_α hL) hcpos.le

/-- Upper bound `bergmanDist m α (γ 0) (γ 1) ≤ bergmanCurveLength m α γ` for any piecewise `C¹`
curve `γ`. -/
theorem bergmanDist_le_curveLength {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ) :
    bergmanDist m α (γ 0) (γ 1) ≤ bergmanCurveLength m α γ := by
  have hbdd : BddBelow {L : ℝ | ∃ η : ℝ → ℂ,
      IsPiecewiseC1Curve η ∧ η 0 = γ 0 ∧ η 1 = γ 1 ∧ bergmanCurveLength m α η = L} :=
    ⟨0, by rintro L ⟨η, _, _, _, rfl⟩; exact bergmanCurveLength_nonneg hm hα η⟩
  exact csInf_le hbdd ⟨γ, hγ, rfl, rfl, rfl⟩

/-- Straight-line upper bound on `bergmanDist m α z w` inside the disk of radius `R ≥ 1`. -/
theorem bergmanDist_line_le {m α R : ℝ} (hm : 2 < m) (hα : 0 < α) (hR : 1 ≤ R)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    bergmanDist m α z w ≤ ((m * Real.sqrt α) / 2) * R ^ (m / 2 - 1) * ‖w - z‖ := by
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • z + t • w
  have hγ : IsPiecewiseC1Curve γ := isPiecewiseC1Curve_line z w
  have h0 : γ 0 = z := by simp [γ]
  have h1 : γ 1 = w := by simp [γ]
  have hdist : bergmanDist m α z w ≤ bergmanCurveLength m α γ := by
    rw [← h0, ← h1]
    exact bergmanDist_le_curveLength (by linarith) hα hγ
  have hderiv : ∀ t : ℝ, deriv γ t = w - z := by
    intro t
    have hd : HasDerivAt γ ((-1 : ℝ) • z + (1 : ℝ) • w) t := by
      have h1' : HasDerivAt (fun s : ℝ ↦ (1 - s) • z) ((-1 : ℝ) • z) t :=
        ((hasDerivAt_id t).const_sub 1).smul_const z
      have h2' : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) t :=
        (hasDerivAt_id t).smul_const w
      exact h1'.add h2'
    rw [hd.deriv]
    simp [sub_eq_add_neg, add_comm]
  have hscale : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv γ t‖ / intrinsicScale m α (γ t) ≤
        ((m * Real.sqrt α) / 2) * R ^ (m / 2 - 1) * ‖w - z‖ := by
    intro t ht
    have hnorm_t : max 1 ‖γ t‖ ≤ R := by
      refine max_le hR ?_
      calc
        ‖(1 - t) • z + t • w‖ ≤ ‖(1 - t) • z‖ + ‖t • w‖ := norm_add_le _ _
        _ = (1 - t) * ‖z‖ + t * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * R + t * R := add_le_add
          (mul_le_mul_of_nonneg_left hz (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left hw ht.1)
        _ = R := by ring
    have hsc_ge : (2 / (m * Real.sqrt α)) * R ^ (1 - m / 2) ≤ intrinsicScale m α (γ t) := by
      rw [intrinsicScale_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hnorm_t
        (by linarith)
    have hsc_pos : 0 < (2 / (m * Real.sqrt α)) * R ^ (1 - m / 2) := by positivity
    have hdiv : ‖deriv γ t‖ / intrinsicScale m α (γ t) ≤
        ‖w - z‖ / ((2 / (m * Real.sqrt α)) * R ^ (1 - m / 2)) := by
      rw [hderiv t]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hsc_pos hsc_ge
    have hrew : ‖w - z‖ / ((2 / (m * Real.sqrt α)) * R ^ (1 - m / 2)) =
        ((m * Real.sqrt α) / 2) * R ^ (m / 2 - 1) * ‖w - z‖ := by
      have hRpos : 0 < R := by linarith
      have hrp : (R ^ (1 - m / 2))⁻¹ = R ^ (m / 2 - 1) := by
        rw [← Real.rpow_neg hRpos.le]
        congr 1
        ring
      calc
        ‖w - z‖ / ((2 / (m * Real.sqrt α)) * R ^ (1 - m / 2))
            = ‖w - z‖ * ((m * Real.sqrt α) / 2) * (R ^ (1 - m / 2))⁻¹ := by
              rw [div_eq_mul_inv, mul_inv, inv_div]
              ring
        _ = ((m * Real.sqrt α) / 2) * R ^ (m / 2 - 1) * ‖w - z‖ := by
              rw [hrp]
              ring
    linarith
  have hint : bergmanCurveLength m α γ ≤
      ∫ _ in (0 : ℝ)..1, ((m * Real.sqrt α) / 2) * R ^ (m / 2 - 1) * ‖w - z‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_bergmanIntegrand (by linarith) hα hγ) (intervalIntegrable_const) hscale
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
  linarith

/-- Continuity of `bergmanDist m α` on `ℂ × ℂ` for `2 < m` and `0 < α`. -/
theorem bergmanDist_continuous {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    Continuous (Function.uncurry (bergmanDist m α)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, w₀⟩
  let R := max ‖z₀‖ ‖w₀‖ + 2
  have hR : 1 ≤ R := by
    have : 0 ≤ max ‖z₀‖ ‖w₀‖ := le_max_of_le_left (norm_nonneg z₀)
    dsimp [R]; linarith
  let C := ((m * Real.sqrt α) / 2) * R ^ (m / 2 - 1)
  have hC : 0 ≤ C := by positivity
  have hm0 : 0 < m := by linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (2 * (C + 1))), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨z, w⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hz_lt1 : dist z z₀ < 1 := lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have hw_lt1 : dist w w₀ < 1 := lt_of_lt_of_le hdist.2 (min_le_left _ _)
  have hz0_R : ‖z₀‖ ≤ R := by dsimp [R]; linarith [le_max_left ‖z₀‖ ‖w₀‖]
  have hw0_R : ‖w₀‖ ≤ R := by dsimp [R]; linarith [le_max_right ‖z₀‖ ‖w₀‖]
  have hz_R : ‖z‖ ≤ R := by
    have := norm_sub_norm_le z z₀
    rw [dist_eq_norm] at hz_lt1
    dsimp [R] at *; linarith [le_max_left ‖z₀‖ ‖w₀‖]
  have hw_R : ‖w‖ ≤ R := by
    have := norm_sub_norm_le w w₀
    rw [dist_eq_norm] at hw_lt1
    dsimp [R] at *; linarith [le_max_right ‖z₀‖ ‖w₀‖]
  have hd_zz0 : bergmanDist m α z z₀ ≤ C * ‖z₀ - z‖ :=
    bergmanDist_line_le hm hα hR hz_R hz0_R
  have hd_ww0 : bergmanDist m α w w₀ ≤ C * ‖w₀ - w‖ :=
    bergmanDist_line_le hm hα hR hw_R hw0_R
  have htri1 : bergmanDist m α z w ≤ bergmanDist m α z₀ w₀ + C * ‖z₀ - z‖ + C * ‖w₀ - w‖ := by
    have t1 := bergmanDist_triangle hm0 hα z z₀ w
    have t2 := bergmanDist_triangle hm0 hα z₀ w₀ w
    rw [bergmanDist_symm m α w₀ w] at t2
    linarith
  have htri2 : bergmanDist m α z₀ w₀ ≤ bergmanDist m α z w + C * ‖z₀ - z‖ + C * ‖w₀ - w‖ := by
    have t1 := bergmanDist_triangle hm0 hα z₀ z w₀
    have t2 := bergmanDist_triangle hm0 hα z w w₀
    rw [bergmanDist_symm m α z₀ z] at t1
    linarith
  rw [Real.dist_eq, abs_lt]
  have hzz0 : ‖z₀ - z‖ < ε / (2 * (C + 1)) := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact lt_of_lt_of_le hdist.1 (min_le_right _ _)
  have hww0 : ‖w₀ - w‖ < ε / (2 * (C + 1)) := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have hstep : 0 < ε / (2 * (C + 1)) := div_pos hε (by positivity)
  have hC1 : C + 1 ≠ 0 := by linarith
  have hb1 : C * ‖z₀ - z‖ < ε / 2 := by
    calc
      C * ‖z₀ - z‖ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hzz0.le hC
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_right (by linarith) hstep
      _ = ε / 2 := by field_simp [hC1]
  have hb2 : C * ‖w₀ - w‖ < ε / 2 := by
    calc
      C * ‖w₀ - w‖ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hww0.le hC
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_right (by linarith) hstep
      _ = ε / 2 := by field_simp [hC1]
  simp only [Function.uncurry_apply_pair]
  constructor <;> linarith

/-- Joint measurability of `bergmanDist m α` on `ℂ × ℂ`. -/
theorem bergmanDist_measurable {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    Measurable (Function.uncurry (bergmanDist m α)) :=
  (bergmanDist_continuous hm hα).measurable

end

end

end Papers.arxiv_2610_33937
