module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentin V. Andreev, Miron B. Bekker, Joseph A. Cima, "Remark Concerning Cesàro Operator on the
Hardy Space H^p(ℂ_+) in the Upper Half-Plane", arXiv:2601.01201 (v1),
https://arxiv.org/abs/2601.01201. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_01201/README.md. -/

public import PaperLib.Analysis.Complex.HardySpace.UpperHalfPlane
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# The Cesàro Operator `C` and Shifted Operator `V` on `H^p(ℂ_+)` (`1 < p < ∞`)

This module defines the Cesàro integral operator `(C f)(z) = z⁻¹ ∫_0^z f(ζ) dζ = ∫_0^1 f(s z) ds`
and the shifted operator `V = (2(p - 1)/p) C - I` on the upper half-plane Hardy space `H^p(ℂ_+)`
for `1 < p < ∞`, and proves boundedness `‖C‖ ≤ p / (p - 1)` via Minkowski's integral inequality.

## Main declarations

* `cesaroRaw`, `cesaroRaw_def`, `cesaroRaw_apply`, `cesaroRaw_congr`:
  raw integral formula `(C f)(z) = ∫ s in 0..1, f (s * z)`.
* `intervalIntegrable_cesaro_slice`, `differentiableOn_cesaroRaw`:
  interval integrability of `s ↦ f (s * z)` on `[0, 1]` and holomorphicity of `cesaroRaw f` on
  `ℂ_+` for `f ∈ H^p(ℂ_+)` (`1 < p`).
* `inUpperHalfPlaneHardy_cesaroRaw`, `upperHalfPlaneHardyNorm_cesaroRaw_le`:
  preservation of `H^p(ℂ_+)` and norm bound `‖C f‖_{H^p} ≤ (p / (p - 1)) ‖f‖_{H^p}`.
* `cesaroOp`, `cesaroOp_apply`, `norm_cesaroOp_le`:
  the bounded `ℂ`-linear Cesàro operator `C : H^p(ℂ_+) →L[ℂ] H^p(ℂ_+)`.
* `shiftedCesaroOp`, `shiftedCesaroOp_apply`, `norm_shiftedCesaroOp_le`:
  the shifted bounded `ℂ`-linear operator `V = (2(p - 1)/p) C - I : H^p(ℂ_+) →L[ℂ] H^p(ℂ_+)`.

## Source correspondence

`arXiv:2601.01201v1` (`Remark.tex`, lines 117–139):

* `\label{Cesaro-definition}` (line 119): `cesaroRaw`, `cesaroOp`, `cesaroOp_apply`.
* Line 121: `inUpperHalfPlaneHardy_cesaroRaw`, `norm_cesaroOp_le`.
* `\label{V-definition}` (line 129): `shiftedCesaroOp`, `shiftedCesaroOp_apply`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2601_01201

/-! ### Raw Cesàro Integral and Holomorphicity on `ℂ_+` -/

/-- The raw Cesàro integral operator `(C f)(z) = z⁻¹ ∫_0^z f(ζ) dζ = ∫_0^1 f(s z) ds`. -/
def cesaroRaw (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..(1 : ℝ), f ((s : ℂ) * z)

/-- Definitional formula for `cesaroRaw`. -/
theorem cesaroRaw_def (f : ℂ → ℂ) :
    cesaroRaw f = fun z : ℂ ↦ ∫ s in (0 : ℝ)..(1 : ℝ), f ((s : ℂ) * z) := by
  ext z
  rw [cesaroRaw]

/-- Pointwise evaluation formula for `cesaroRaw`. -/
@[simp]
theorem cesaroRaw_apply (f : ℂ → ℂ) (z : ℂ) :
    cesaroRaw f z = ∫ s in (0 : ℝ)..(1 : ℝ), f ((s : ℂ) * z) := by
  rw [cesaroRaw]

/-- Congruence of `cesaroRaw` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem cesaroRaw_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cesaroRaw f z = cesaroRaw g z := by
  change 0 < z.im at hz
  rw [cesaroRaw_apply, cesaroRaw_apply]
  refine intervalIntegral.integral_congr_ae ?_
  refine .of_forall fun s hs ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hmem : (s : ℂ) * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((s : ℂ) * z).im
    simp [mul_pos hs.1 hz]
  exact hfg hmem

/-- For `f ∈ H^p(ℂ_+)` (`1 < p`) and `z ∈ ℂ_+`, `s ↦ f (s * z)` is interval integrable on
`[0, 1]`. -/
theorem intervalIntegrable_cesaro_slice {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : Complex.InUpperHalfPlaneHardy p f) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    IntervalIntegrable (fun s : ℝ ↦ f ((s : ℂ) * z)) volume 0 1 := by
  change 0 < z.im at hz
  let C : ℝ := (4 / Real.pi) * z.im ^ (-1 / p) * Complex.upperHalfPlaneHardyNorm p f
  have hC : 0 ≤ C := by
    have := hf.norm_nonneg
    positivity [Real.pi_pos]
  have hrpow_int : IntervalIntegrable (fun s : ℝ ↦ C * s ^ (-1 / p)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' ?_).const_mul C
    have h1 : 1 / p < 1 := (div_lt_one (by linarith)).mpr hp
    rw [neg_div]
    linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ f ((s : ℂ) * z)) (Set.Ioc 0 1) := by
    refine hf.differentiableOn.continuousOn.comp (by fun_prop) fun s hs ↦ ?_
    change 0 < ((s : ℂ) * z).im
    simp [mul_pos hs.1 hz]
  have haes : AEStronglyMeasurable (fun s : ℝ ↦ f ((s : ℂ) * z))
      (volume.restrict (Set.uIoc 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  refine hrpow_int.mono_fun' haes ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine .of_forall fun s hs ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hmem : (s : ℂ) * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((s : ℂ) * z).im
    simp [mul_pos hs.1 hz]
  have him : ((s : ℂ) * z).im = s * z.im := by simp
  calc
    ‖f ((s : ℂ) * z)‖ ≤ (4 / Real.pi) * ((s : ℂ) * z).im ^ (-1 / p) *
        Complex.upperHalfPlaneHardyNorm p f :=
      hf.norm_le_const_mul_im_rpow hmem
    _ = (4 / Real.pi) * (s ^ (-1 / p) * z.im ^ (-1 / p)) *
        Complex.upperHalfPlaneHardyNorm p f := by
      rw [him, Real.mul_rpow hs.1.le hz.le]
    _ = C * s ^ (-1 / p) := by
      dsimp only [C]
      ring

/-- For `f ∈ H^p(ℂ_+)` (`1 < p`), `cesaroRaw f` is complex-differentiable on `ℂ_+`. -/
theorem differentiableOn_cesaroRaw {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : Complex.InUpperHalfPlaneHardy p f) :
    DifferentiableOn ℂ (cesaroRaw f) UpperHalfPlane.upperHalfPlaneSet := by
  intro z₀ hz₀
  change 0 < z₀.im at hz₀
  let r : ℝ := z₀.im / 2
  have hr : 0 < r := half_pos hz₀
  have hball_uhp : ∀ z ∈ Metric.ball z₀ r, r ≤ z.im := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have him : z₀.im - z.im ≤ r :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm (z₀ - z))).trans
        (by simpa [norm_sub_rev] using hz.le)
    dsimp only [r] at him ⊢
    linarith
  let C : ℝ := (16 / Real.pi) * (2 : ℝ) ^ (1 / p) * r ^ (-1 - 1 / p) *
    Complex.upperHalfPlaneHardyNorm p f
  let bound : ℝ → ℝ := fun s ↦ C * s ^ (-1 / p)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc 0 1)) := by
    have hi : IntervalIntegrable bound volume 0 1 := by
      refine (intervalIntegral.intervalIntegrable_rpow' ?_).const_mul C
      have h1 : 1 / p < 1 := (div_lt_one (by linarith)).mpr hp
      rw [neg_div]
      linarith
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  have hd_loc := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc 0 1))
    (F := fun z : ℂ ↦ fun s : ℝ ↦ f ((s : ℂ) * z))
    (F' := fun z : ℂ ↦ fun s : ℝ ↦ deriv f ((s : ℂ) * z) * (s : ℂ))
    (Metric.ball_mem_nhds z₀ hr)
    (?_)
    (?_)
    (?_)
    (?_)
    hbound_int
    (?_)
  · have hrew : (fun z : ℂ ↦ ∫ s in Set.Ioc (0 : ℝ) 1, f ((s : ℂ) * z)) = cesaroRaw f := by
      ext z
      rw [cesaroRaw_apply, intervalIntegral.integral_of_le zero_le_one]
    rw [hrew] at hd_loc
    exact hd_loc.2.differentiableAt.differentiableWithinAt
  · filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    have hzim : 0 < z.im := lt_of_lt_of_le hr (hball_uhp z hz)
    have hcont : ContinuousOn (fun s : ℝ ↦ f ((s : ℂ) * z)) (Set.Ioc 0 1) := by
      refine hf.differentiableOn.continuousOn.comp (by fun_prop) fun s hs ↦ ?_
      change 0 < ((s : ℂ) * z).im
      simp [mul_pos hs.1 hzim]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_cesaro_slice hp hf hz₀)
  · have hderiv_holo : DifferentiableOn ℂ (deriv f) UpperHalfPlane.upperHalfPlaneSet :=
      DifferentiableOn.deriv hf.differentiableOn UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hcont : ContinuousOn (fun s : ℝ ↦ deriv f ((s : ℂ) * z₀) * (s : ℂ)) (Set.Ioc 0 1) := by
      refine (hderiv_holo.continuousOn.comp (by fun_prop) fun s hs ↦ ?_).mul (by fun_prop)
      change 0 < ((s : ℂ) * z₀).im
      simp [mul_pos hs.1 hz₀]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun s hs z hz ↦ ?_
    have hzim : r ≤ z.im := hball_uhp z hz
    have hsz_uhp : (s : ℂ) * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((s : ℂ) * z).im
      simp [mul_pos hs.1 (lt_of_lt_of_le hr hzim)]
    have hsz_im : s * r ≤ ((s : ℂ) * z).im := by
      have : ((s : ℂ) * z).im = s * z.im := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hzim hs.1.le
    have hexp_nonpos : -1 - 1 / p ≤ 0 := by
      have : 0 < 1 / p := by positivity
      linarith
    have hrpow_mono : ((s : ℂ) * z).im ^ (-1 - 1 / p) ≤ (s * r) ^ (-1 - 1 / p) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hs.1 hr) hsz_im hexp_nonpos
    have hs_norm : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    have hs_pow : s ^ (-1 - 1 / p) * s = s ^ (-1 / p) := by
      conv_lhs =>
        rhs
        rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs.1]
      congr 1
      ring
    rw [norm_mul, hs_norm]
    calc
      ‖deriv f ((s : ℂ) * z)‖ * s
        ≤ ((16 / Real.pi) * (2 : ℝ) ^ (1 / p) * ((s : ℂ) * z).im ^ (-1 - 1 / p) *
            Complex.upperHalfPlaneHardyNorm p f) * s :=
          mul_le_mul_of_nonneg_right (hf.norm_deriv_le_const_mul_im_rpow hsz_uhp) hs.1.le
      _ ≤ ((16 / Real.pi) * (2 : ℝ) ^ (1 / p) * (s * r) ^ (-1 - 1 / p) *
            Complex.upperHalfPlaneHardyNorm p f) * s := by
          gcongr
          · exact hs.1.le
          · exact hf.norm_nonneg
      _ = C * (s ^ (-1 - 1 / p) * s) := by
          rw [Real.mul_rpow hs.1.le hr.le]
          dsimp only [C]
          ring
      _ = bound s := by
          rw [hs_pow]
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun s hs z hz ↦ ?_
    have hzim : 0 < z.im := lt_of_lt_of_le hr (hball_uhp z hz)
    have hsz_uhp : (s : ℂ) * z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((s : ℂ) * z).im
      simp [mul_pos hs.1 hzim]
    have hdf : DifferentiableAt ℂ f ((s : ℂ) * z) :=
      hf.differentiableOn.differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hsz_uhp)
    have hlin : HasDerivAt (fun w : ℂ ↦ (s : ℂ) * w) (s : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (s : ℂ)
    exact hdf.hasDerivAt.comp z hlin

/-! ### Hardy Space Preservation and Minkowski Norm Bound -/

private lemma integral_Ioc_rpow_neg_inv {p : ℝ} (hp : 1 < p) :
    (∫ s in Set.Ioc (0 : ℝ) 1, s ^ (-1 / p)) = p / (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : -1 < -1 / p := by
    have h1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
    rw [neg_div]
    linarith
  have hne : -1 / p + 1 ≠ 0 := by linarith
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hexp),
    Real.zero_rpow hne, Real.one_rpow, sub_zero]
  have h1p : -1 / p + 1 = (p - 1) / p := by
    field_simp [hp0.ne']
    ring
  rw [h1p, one_div_div]

/-- **Hardy space preservation and `p / (p - 1)` norm bound for the Cesàro operator**:
for `1 < p < ∞` and `f ∈ H^p(ℂ_+)`, `cesaroRaw f ∈ H^p(ℂ_+)` and
`‖cesaroRaw f‖_{H^p} ≤ (p / (p - 1)) * ‖f‖_{H^p}`. -/
theorem inUpperHalfPlaneHardy_cesaroRaw_and_norm_le {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : Complex.InUpperHalfPlaneHardy p f) :
    Complex.InUpperHalfPlaneHardy p (cesaroRaw f) ∧
      Complex.upperHalfPlaneHardyNorm p (cesaroRaw f) ≤
        (p / (p - 1)) * Complex.upperHalfPlaneHardyNorm p f := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hdiff : DifferentiableOn ℂ (cesaroRaw f) UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_cesaroRaw hp hf
  let B : ℝ := (p / (p - 1)) * Complex.upperHalfPlaneHardyNorm p f
  have hB : 0 ≤ B := mul_nonneg (by positivity) hf.norm_nonneg
  have hslice : ∀ y : ℝ, 0 < y →
      Integrable (fun x : ℝ ↦ ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) volume ∧
        (∫ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p) ≤ B := by
    intro y hy
    let K : ℝ → ℝ → ℝ≥0∞ := fun x s ↦
      ‖f (((s * x : ℝ) : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ₑ
    have hK_cont : ContinuousOn (Function.uncurry K) (Set.univ ×ˢ Set.Ioc (0 : ℝ) 1) := by
      refine ENNReal.continuous_coe.comp_continuousOn ?_
      have hmap : ContinuousOn
          (fun q : ℝ × ℝ ↦ ((q.2 * q.1 : ℝ) : ℂ) + ((q.2 * y : ℝ) : ℂ) * I)
          (Set.univ ×ˢ Set.Ioc (0 : ℝ) 1) := by fun_prop
      have hmaps : Set.MapsTo
          (fun q : ℝ × ℝ ↦ ((q.2 * q.1 : ℝ) : ℂ) + ((q.2 * y : ℝ) : ℂ) * I)
          (Set.univ ×ˢ Set.Ioc (0 : ℝ) 1) UpperHalfPlane.upperHalfPlaneSet := by
        intro q hq
        change 0 < (((q.2 * q.1 : ℝ) : ℂ) + ((q.2 * y : ℝ) : ℂ) * I).im
        simp [mul_pos hq.2.1 hy]
      exact (hf.differentiableOn.continuousOn.comp hmap hmaps).nnNorm
    have hK_aem : AEMeasurable (Function.uncurry K)
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have hmeas_set : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) 1) :=
        MeasurableSet.univ.prod measurableSet_Ioc
      have h1 : AEMeasurable (Function.uncurry K)
          ((volume.prod volume).restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) 1)) :=
        hK_cont.aemeasurable hmeas_set
      have hprod_eq : (volume.prod volume).restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) 1) =
          volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rwa [hprod_eq] at h1
    have hpt_enorm : ∀ x : ℝ,
        ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, K x s := by
      intro x
      have hx_uhp : (x : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < ((x : ℂ) + (y : ℂ) * I).im
        simp [hy]
      have hint_s := intervalIntegrable_cesaro_slice hp hf hx_uhp
      have hint_Ioc : IntegrableOn (fun s : ℝ ↦ f ((s : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
          (Set.Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_s
      calc
        ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ
          = ‖∫ s in Set.Ioc (0 : ℝ) 1, f ((s : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ₑ := by
              rw [cesaroRaw_apply, intervalIntegral.integral_of_le zero_le_one]
        _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖f ((s : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1, K x s := by
              refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
              dsimp only [K]
              congr 2
              push_cast
              ring
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume)
      (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) hK_aem hp.le
    have hinner_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        (∫⁻ x : ℝ, K x s ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (s ^ (-1 / p) * Complex.upperHalfPlaneHardyNorm p f) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hslice_sy := hf.slice_integral_le_normPow (mul_pos hs0 hy)
      have hint_sy := hf.integrable_slice (mul_pos hs0 hy)
      have hmap_s : Measure.map (fun x : ℝ ↦ s * x) volume = ENNReal.ofReal s⁻¹ • volume := by
        simpa [abs_of_pos hs0] using Real.map_volume_mul_left hs0.ne'
      have hemb_s : MeasurableEmbedding (fun x : ℝ ↦ s * x) :=
        (Homeomorph.mulLeft₀ s hs0.ne').measurableEmbedding
      have hint_sxy : Integrable
          (fun x : ℝ ↦ ‖f (((s * x : ℝ) : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ ^ p) volume := by
        have h1 : Integrable (fun u : ℝ ↦ ‖f ((u : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ ^ p)
            (Measure.map (fun x : ℝ ↦ s * x) volume) := by
          rw [hmap_s]
          exact hint_sy.smul_measure ENNReal.ofReal_ne_top
        exact hemb_s.integrable_map_iff.mp h1
      have hcomp_real : (∫ x : ℝ, ‖f (((s * x : ℝ) : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ ^ p) =
          s⁻¹ * ∫ u : ℝ, ‖f ((u : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ ^ p := by
        have h1 := hemb_s.integral_map (μ := volume)
          (fun u : ℝ ↦ ‖f ((u : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ ^ p)
        rw [hmap_s, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hs0.le),
          smul_eq_mul] at h1
        exact h1.symm
      have hlin_sxy : (∫⁻ x : ℝ, K x s ^ p) =
          ENNReal.ofReal (∫ x : ℝ, ‖f (((s * x : ℝ) : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ ^ p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sxy
          (.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
        refine lintegral_congr fun x ↦ ?_
        dsimp only [K]
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
      rw [hlin_sxy, hcomp_real,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        (s⁻¹ * ∫ u : ℝ, ‖f ((u : ℂ) + ((s * y : ℝ) : ℂ) * I)‖ ^ p) ^ (1 / p)
          ≤ (s⁻¹ * Complex.upperHalfPlaneHardyNormPow p f) ^ (1 / p) :=
              Real.rpow_le_rpow (by positivity)
                (mul_le_mul_of_nonneg_left hslice_sy (inv_nonneg.mpr hs0.le)) (by positivity)
        _ = (s⁻¹) ^ (1 / p) * Complex.upperHalfPlaneHardyNorm p f := by
              rw [Real.mul_rpow (inv_nonneg.mpr hs0.le) hf.normPow_nonneg,
                Complex.upperHalfPlaneHardyNorm_def]
        _ = s ^ (-1 / p) * Complex.upperHalfPlaneHardyNorm p f := by
              rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, neg_div]
    have houter_bound : (∫⁻ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal B := by
      have h1 : (∫⁻ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p) ^ (1 / p) ≤
          (∫⁻ x : ℝ, (∫⁻ s in Set.Ioc (0 : ℝ) 1, K x s) ^ p) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
        exact ENNReal.rpow_le_rpow (hpt_enorm x) hp0.le
      have h2 : ∫⁻ s in Set.Ioc (0 : ℝ) 1, (∫⁻ x : ℝ, K x s ^ p) ^ (1 / p) ≤
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (s ^ (-1 / p) * Complex.upperHalfPlaneHardyNorm p f) :=
        setLIntegral_mono_ae (by measurability) (.of_forall fun s hs ↦ hinner_s s hs)
      have hrhs_int : IntegrableOn
          (fun s : ℝ ↦ s ^ (-1 / p) * Complex.upperHalfPlaneHardyNorm p f)
          (Set.Ioc (0 : ℝ) 1) volume := by
        have hi : IntervalIntegrable
            (fun s : ℝ ↦ s ^ (-1 / p) * Complex.upperHalfPlaneHardyNorm p f) volume 0 1 := by
          refine (intervalIntegral.intervalIntegrable_rpow' ?_).mul_const _
          have h1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
          rw [neg_div]
          linarith
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
      have h3 : (∫⁻ s in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (s ^ (-1 / p) * Complex.upperHalfPlaneHardyNorm p f)) =
          ENNReal.ofReal B := by
        rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs ↦
            mul_nonneg (Real.rpow_nonneg hs.1.le _) hf.norm_nonneg)]
        congr 1
        rw [integral_mul_const, integral_Ioc_rpow_neg_inv hp]
      exact h1.trans (hmink.trans (h2.trans h3.le))
    have hline_uhp : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := fun x ↦ by
      change 0 < ((x : ℂ) + (y : ℂ) * I).im
      simp [hy]
    have hcont_x : Continuous (fun x : ℝ ↦ ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) :=
      (hdiff.continuousOn.comp_continuous (by fun_prop) hline_uhp).norm.rpow_const
        fun _ ↦ Or.inr hp0.le
    have hlin_fin : (∫⁻ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p) < ⊤ := by
      have hlt : (∫⁻ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p) ^ (1 / p) < ⊤ :=
        lt_of_le_of_lt houter_bound ENNReal.ofReal_lt_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ⊤ hlt
    have hint_x : Integrable (fun x : ℝ ↦ ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) volume := by
      refine ⟨hcont_x.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (∫⁻ x : ℝ, ‖‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p‖ₑ) =
          ∫⁻ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le, ofReal_norm]
      rw [heq]
      exact hlin_fin
    have hbound_x : (∫ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p) ≤ B := by
      have hlin_eq : (∫⁻ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p) =
          ENNReal.ofReal (∫ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_x
          (.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
      have hnonneg_x : 0 ≤ ∫ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
      rw [hlin_eq, ENNReal.ofReal_rpow_of_nonneg hnonneg_x (by positivity)] at houter_bound
      exact (ENNReal.ofReal_le_ofReal_iff hB).mp houter_bound
    exact ⟨hint_x, hbound_x⟩
  have hhardy : Complex.InUpperHalfPlaneHardy p (cesaroRaw f) := by
    rw [Complex.inUpperHalfPlaneHardy_def]
    refine ⟨hp.le, hdiff, B ^ p, Real.rpow_nonneg hB p, fun y hy ↦ ?_⟩
    obtain ⟨hint, hrpow⟩ := hslice y hy
    refine ⟨hint, ?_⟩
    have hnonneg : 0 ≤ ∫ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
    calc
      (∫ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p)
        = ((∫ x : ℝ, ‖cesaroRaw f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ ≤ B ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hrpow hp0.le
  exact ⟨hhardy, hhardy.norm_le_of_slice_rpow_le hB fun y hy ↦ (hslice y hy).2⟩

/-- For `1 < p < ∞` and `f ∈ H^p(ℂ_+)`, `cesaroRaw f` belongs to `H^p(ℂ_+)`. -/
theorem inUpperHalfPlaneHardy_cesaroRaw {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : Complex.InUpperHalfPlaneHardy p f) :
    Complex.InUpperHalfPlaneHardy p (cesaroRaw f) :=
  (inUpperHalfPlaneHardy_cesaroRaw_and_norm_le hp hf).1

/-- Norm bound `‖cesaroRaw f‖_{H^p} ≤ (p / (p - 1)) * ‖f‖_{H^p}` for `1 < p < ∞`. -/
theorem upperHalfPlaneHardyNorm_cesaroRaw_le {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : Complex.InUpperHalfPlaneHardy p f) :
    Complex.upperHalfPlaneHardyNorm p (cesaroRaw f) ≤
      (p / (p - 1)) * Complex.upperHalfPlaneHardyNorm p f :=
  (inUpperHalfPlaneHardy_cesaroRaw_and_norm_le hp hf).2

/-! ### Bounded Operators `C` and `V` on `UpperHalfPlaneHardySpace p` -/

/-- The Cesàro operator `C : H^p(ℂ_+) →L[ℂ] H^p(ℂ_+)` (`1 < p < ∞`), acting on `f ∈ H^p(ℂ_+)` and
`z ∈ ℂ_+` by `(C f)(z) = z⁻¹ ∫_0^z f(ζ) dζ = ∫_0^1 f(s z) ds`. -/
def cesaroOp {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    Complex.UpperHalfPlaneHardySpace p →L[ℂ] Complex.UpperHalfPlaneHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.UpperHalfPlaneHardySpace.ofInHardy
        (inUpperHalfPlaneHardy_cesaroRaw hp f.mem_hardy)
      map_add' := fun f g ↦ by
        apply Complex.UpperHalfPlaneHardySpace.eq_of_eqOn
        intro z hz
        simp only [Complex.UpperHalfPlaneHardySpace.add_apply,
          Complex.UpperHalfPlaneHardySpace.ofInHardy_apply _ hz, cesaroRaw_apply]
        exact intervalIntegral.integral_add (E := ℂ)
          (intervalIntegrable_cesaro_slice hp f.mem_hardy hz)
          (intervalIntegrable_cesaro_slice hp g.mem_hardy hz)
      map_smul' := fun c f ↦ by
        apply Complex.UpperHalfPlaneHardySpace.eq_of_eqOn
        intro z hz
        simp only [RingHom.id_apply, Complex.UpperHalfPlaneHardySpace.smul_apply,
          Complex.UpperHalfPlaneHardySpace.ofInHardy_apply _ hz, cesaroRaw_apply]
        exact intervalIntegral.integral_const_mul c _ }
    (p / (p - 1))
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Complex.UpperHalfPlaneHardySpace.norm_ofInHardy_eq,
        Complex.UpperHalfPlaneHardySpace.norm_def]
      exact upperHalfPlaneHardyNorm_cesaroRaw_le hp f.mem_hardy

/-- Pointwise evaluation of `cesaroOp hp f` on `UpperHalfPlane.upperHalfPlaneSet`. -/
@[simp]
theorem cesaroOp_apply {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (f : Complex.UpperHalfPlaneHardySpace p) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cesaroOp hp f z = cesaroRaw f z := by
  simp [cesaroOp, hz]

/-- Operator norm bound `‖cesaroOp hp‖ ≤ p / (p - 1)` for `1 < p < ∞`. -/
theorem norm_cesaroOp_le {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ‖cesaroOp hp‖ ≤ p / (p - 1) :=
  LinearMap.mkContinuous_norm_le _ (by have : 0 < p - 1 := sub_pos.mpr hp; positivity) _

/-- The shifted Cesàro operator `V = (2(p - 1)/p) C - I : H^p(ℂ_+) →L[ℂ] H^p(ℂ_+)` (`1 < p < ∞`). -/
def shiftedCesaroOp {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    Complex.UpperHalfPlaneHardySpace p →L[ℂ] Complex.UpperHalfPlaneHardySpace p :=
  (((2 * (p - 1) / p : ℝ) : ℂ) • cesaroOp hp) -
    ContinuousLinearMap.id ℂ (Complex.UpperHalfPlaneHardySpace p)

/-- Pointwise evaluation of `shiftedCesaroOp hp f` on `UpperHalfPlane.upperHalfPlaneSet`. -/
@[simp]
theorem shiftedCesaroOp_apply {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (f : Complex.UpperHalfPlaneHardySpace p) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    shiftedCesaroOp hp f z =
      ((2 * (p - 1) / p : ℝ) : ℂ) * cesaroRaw f z - f z := by
  simp [shiftedCesaroOp, hz]

/-- Operator norm bound `‖shiftedCesaroOp hp‖ ≤ 3` for `1 < p < ∞`. -/
theorem norm_shiftedCesaroOp_le {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    ‖shiftedCesaroOp hp‖ ≤ 3 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hcoeff_nonneg : 0 ≤ 2 * (p - 1) / p := by positivity
  have hnorm_coeff : ‖((2 * (p - 1) / p : ℝ) : ℂ)‖ = 2 * (p - 1) / p := by
    rw [Complex.norm_real, Real.norm_of_nonneg hcoeff_nonneg]
  have hprod : ‖((2 * (p - 1) / p : ℝ) : ℂ)‖ * ‖cesaroOp hp‖ ≤ 2 := by
    rw [hnorm_coeff]
    calc
      (2 * (p - 1) / p) * ‖cesaroOp hp‖ ≤ (2 * (p - 1) / p) * (p / (p - 1)) :=
        mul_le_mul_of_nonneg_left (norm_cesaroOp_le hp) hcoeff_nonneg
      _ = 2 := by field_simp [hp0.ne', hp1.ne']
  calc
    ‖shiftedCesaroOp hp‖
      ≤ ‖((2 * (p - 1) / p : ℝ) : ℂ) • cesaroOp hp‖ +
          ‖ContinuousLinearMap.id ℂ (Complex.UpperHalfPlaneHardySpace p)‖ :=
        norm_sub_le _ _
    _ ≤ ‖((2 * (p - 1) / p : ℝ) : ℂ)‖ * ‖cesaroOp hp‖ + 1 := by
        gcongr
        · exact norm_smul_le _ _
        · exact ContinuousLinearMap.norm_id_le
    _ ≤ 2 + 1 := by linarith
    _ = 3 := by norm_num

end Papers.arxiv_2601_01201
