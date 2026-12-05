module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kushaeva, S. Nasyrov, "Comparison of
   hyperbolic metric and triangular ratio metric in a square", arXiv:2602.04733,
   https://arxiv.org/abs/2602.04733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConformalRadius
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_04733.SquareGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Schwarz–Christoffel Conformal Map of the Open Square

This module defines the explicit Schwarz–Christoffel conformal map
`squareMap : ball 0 1 → openSquare`, establishes its 8-fold symmetries, ray and diagonal
evaluations, Noshiro–Warschawski injectivity, circle-arc monotonicity, and
`BijOn squareMap (ball 0 1) openSquare`, constructs its conformal inverse `squareInv`, computes
`tanh (domainHyperbolicDist openSquare x y / 2)`, proves preimage radius bounds on `[-a_r, a_r]^2`,
and establishes the boundary-distance to conformal-radius bound.

## Main declarations

* `squareIntegrand`, `rawSquareMap`, `squareMap`, `squareInv`: the Schwarz–Christoffel conformal
  map from `Metric.ball (0 : ℂ) 1` onto `openSquare`, its 8-fold symmetries, real/diagonal ray
  formulas, Noshiro–Warschawski injectivity, arc monotonicity, and `BijOn squareMap (ball 0 1)
  openSquare`.
* `hasConformalMap_squareMap`, `conformalRadius_zero_openSquare`,
  `tanh_half_domainHyperbolicDist_openSquare`, `norm_squareInv_le_of_mem_square`,
  `conformalRadius_openSquare_ge_diagonal_bound`: conformal radius, exact hyperbolic tangent
  formula, preimage disk containment, and boundary-distance to conformal-radius bound.

## Source correspondence

Formalizes the Schwarz–Christoffel conformal map (eqs. (14), (15), and (2) upper bound) from
`arXiv:2602.04733v2` (`Kushaeva_Nasyrov_25_05_2026arx.tex`).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### Schwarz–Christoffel Integrand, Symmetries, and Ray/Radial Formulas -/

/-- The Schwarz–Christoffel integrand `(1 + ζ^4)^(-1/2)` on the unit disk. -/
noncomputable def squareIntegrand (ζ : ℂ) : ℂ := (1 + ζ ^ 4) ^ (-1 / 2 : ℂ)

/-- Unnormalized Schwarz–Christoffel integral `∫_0^z (1 + ζ^4)^(-1/2) dζ`. -/
noncomputable def rawSquareMap (z : ℂ) : ℂ := Complex.wedgeIntegral 0 z squareIntegrand

/-- The normalized Schwarz–Christoffel conformal map from `ball 0 1` onto `openSquare`. -/
noncomputable def squareMap (z : ℂ) : ℂ :=
  (((∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) * rawSquareMap z

theorem squareIntegrand_def (ζ : ℂ) : squareIntegrand ζ = (1 + ζ ^ 4) ^ (-1 / 2 : ℂ) := rfl
theorem rawSquareMap_def (z : ℂ) : rawSquareMap z = Complex.wedgeIntegral 0 z squareIntegrand := rfl
theorem squareMap_def (z : ℂ) : squareMap z =
    (((∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) * rawSquareMap z := rfl

private lemma continuous_one_add_pow_four_rpow :
    Continuous (fun t : ℝ ↦ (1 + t ^ 4) ^ (-1 / 2 : ℝ)) :=
  (continuous_const.add (continuous_id.pow 4)).rpow continuous_const fun t ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 4).ne'

private lemma one_add_pow_four_rpow_pos (t : ℝ) : 0 < (1 + t ^ 4) ^ (-1 / 2 : ℝ) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma intervalIntegral_one_add_pow_four_pos :
    0 < ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ) :=
  intervalIntegral.integral_pos zero_lt_one continuous_one_add_pow_four_rpow.continuousOn
    (fun t _ ↦ (one_add_pow_four_rpow_pos t).le) ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩

private lemma intervalIntegral_one_add_pow_four_strictMono :
    StrictMono (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) := by
  intro a b hab
  have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_one_add_pow_four_rpow.intervalIntegrable 0 a)
    (continuous_one_add_pow_four_rpow.intervalIntegrable a b)
  rw [← sub_pos, show (∫ t in (0 : ℝ)..b, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) -
      ∫ t in (0 : ℝ)..a, (1 + t ^ 4) ^ (-1 / 2 : ℝ) =
      ∫ t in a..b, (1 + t ^ 4) ^ (-1 / 2 : ℝ) by linarith]
  exact intervalIntegral.integral_pos hab continuous_one_add_pow_four_rpow.continuousOn
    (fun t _ ↦ (one_add_pow_four_rpow_pos t).le) ⟨a, left_mem_Icc.mpr hab.le,
      one_add_pow_four_rpow_pos a⟩

private lemma one_sub_pow_four_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1 - t ^ 4 := by
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  nlinarith [sq_nonneg t]

private lemma aVal_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
      (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) := by
  refine div_pos (intervalIntegral.integral_pos hr0 (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    ⟨0, left_mem_Icc.mpr hr0.le, by norm_num⟩)
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) intervalIntegral_one_add_pow_four_pos)
  · exact ((continuousAt_const.sub (continuousAt_id.pow 4)).rpow continuousAt_const
      (Or.inl (one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [ht.1],
        ht.2.trans_lt hr1⟩).ne')).continuousWithinAt
  · exact Real.rpow_nonneg (one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [ht.1],
      ht.2.trans_lt hr1⟩).le _

private lemma intervalIntegrable_one_sub_pow_four :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 4) ^ (-1 / 2 : ℝ)) volume 0 1 := by
  have hpow : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := (-1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
    rw [sub_zero, sub_self] at h; exact h.symm
  refine hpow.mono_fun'
    ((continuous_const.sub (continuous_id.pow 4)).measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le zero_le_one] at ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  · have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hle : 1 - t ≤ 1 - t ^ 4 := by
      have hsum : 1 ≤ 1 + t + t ^ 2 + t ^ 3 := by nlinarith [ht.1, ht1, sq_nonneg t]
      rw [show 1 - t ^ 4 = (1 - t) * (1 + t + t ^ 2 + t ^ 3) by ring]
      exact le_mul_of_one_le_right h1t.le hsum
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h1t.trans_le hle).le _)]
    exact Real.rpow_le_rpow_of_nonpos h1t hle (by norm_num)

private lemma continuousOn_integral_one_sub_pow_four :
    ContinuousOn (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) (Set.Icc 0 1) := by
  rw [show Set.Icc (0 : ℝ) 1 = [[0, 1]] from (uIcc_of_le zero_le_one).symm]
  exact intervalIntegral.continuousOn_primitive_interval' intervalIntegrable_one_sub_pow_four
    left_mem_uIcc

private lemma integral_one_sub_pow_four_subst (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∫ u in (0 : ℝ)..(Real.sqrt 2 * R / Real.sqrt (1 + R ^ 4)), (1 - u ^ 4) ^ (-1 / 2 : ℝ) =
      Real.sqrt 2 * ∫ t in (0 : ℝ)..R, (1 + t ^ 4) ^ (-1 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun t ↦ Real.sqrt 2 * t / Real.sqrt (1 + t ^ 4)
  let f' : ℝ → ℝ := fun t ↦ Real.sqrt 2 * (1 - t ^ 4) / ((1 + t ^ 4) * Real.sqrt (1 + t ^ 4))
  let g : ℝ → ℝ := fun u ↦ (1 - u ^ 4) ^ (-1 / 2 : ℝ)
  have hf_deriv : ∀ t ∈ Set.uIcc 0 R, HasDerivAt f (f' t) t := fun t _ ↦ by
    have hpos : 0 < 1 + t ^ 4 := by positivity
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * s) (Real.sqrt 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
    have hden_in : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 4) (4 * t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t).const_add 1
    have hden : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 4))
        (4 * t ^ 3 / (2 * Real.sqrt (1 + t ^ 4))) t := by
      convert HasDerivAt.sqrt hden_in hpos.ne' using 1
    refine (hnum.div hden (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
    have hsq : Real.sqrt (1 + t ^ 4) ^ 2 = 1 + t ^ 4 := Real.sq_sqrt hpos.le
    dsimp only [f']; field_simp [(Real.sqrt_pos.mpr hpos).ne']; nlinarith [hsq]
  have hf_lt1 : ∀ t ∈ Set.uIcc 0 R, f t < 1 := fun t ht ↦ by
    rw [uIcc_of_le hR0] at ht
    have hpos : 0 < 1 + t ^ 4 := by positivity
    have ht1 : t < 1 := ht.2.trans_lt hR1
    dsimp only [f]; rw [div_lt_one (Real.sqrt_pos.mpr hpos)]
    have hsq_lt : (Real.sqrt 2 * t) ^ 2 < Real.sqrt (1 + t ^ 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hpos.le]
      nlinarith [ht.1, sq_nonneg (1 - t ^ 2), sub_pos.mpr (by nlinarith [ht.1, ht1] : t ^ 2 < 1)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) ht.1, Real.sqrt_nonneg (1 + t ^ 4)]
  have hf_nonneg : ∀ t ∈ Set.uIcc 0 R, 0 ≤ f t := fun t ht ↦ by
    rw [uIcc_of_le hR0] at ht
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) ht.1) (Real.sqrt_nonneg _)
  have hf'_cont : ContinuousOn f' [[0, R]] := ContinuousOn.div (by fun_prop) (by fun_prop)
    fun t _ ↦ (mul_pos (by positivity : 0 < 1 + t ^ 4) (Real.sqrt_pos.mpr (by positivity))).ne'
  have hg_cont : ContinuousOn g (f '' [[0, R]]) := fun _ ⟨t, ht, h⟩ ↦ h ▸
    ((continuousAt_const.sub (continuousAt_id.pow 4)).rpow continuousAt_const
      (Or.inl (one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [hf_nonneg t ht],
        hf_lt1 t ht⟩).ne')).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv''
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [min_eq_left hR0, max_eq_right hR0] at ht
      exact (hf_deriv t (uIcc_of_le hR0 ▸ Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    hf'_cont hg_cont
  rw [show f 0 = 0 by simp [f], show f R = Real.sqrt 2 * R / Real.sqrt (1 + R ^ 4) from rfl] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hR0] at ht; have hpos : 0 < 1 + t ^ 4 := by positivity
  have h1t4 : 0 < 1 - t ^ 4 :=
    one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2.trans_lt hR1⟩
  have hsub4 : 1 - f t ^ 4 = ((1 - t ^ 4) / (1 + t ^ 4)) ^ 2 := by
    have h4 : Real.sqrt (1 + t ^ 4) ^ 4 = (1 + t ^ 4) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le]
    have hs2 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
    dsimp only [f]; rw [div_pow, mul_pow, hs2, h4]; field_simp [hpos.ne']; ring
  have hg_val : g (f t) = (1 + t ^ 4) / (1 - t ^ 4) := by
    dsimp only [g]; rw [hsub4, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos h1t4 hpos).le,
      show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one, inv_div]
  have hrpow : (1 + t ^ 4) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + t ^ 4))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  dsimp only [Function.comp_apply, f']; rw [hg_val, hrpow]
  field_simp [h1t4.ne', hpos.ne', (Real.sqrt_pos.mpr hpos).ne']

theorem integral_one_sub_pow_four_eq_sqrt_two_mul :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ) =
      Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun R ↦ Real.sqrt 2 * R / Real.sqrt (1 + R ^ 4)
  have hf_tend : Tendsto f (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt f 1 := ContinuousAt.div (continuousAt_const.mul continuousAt_id)
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_id.pow 4)))
      (Real.sqrt_ne_zero'.mpr (by norm_num))
    have h1 : f 1 = 1 := by
      dsimp only [f]; rw [one_pow, show (1 : ℝ) + 1 = 2 by norm_num, mul_one,
        div_self (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    simpa [h1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hf_mem : ∀ᶠ R in 𝓝[<] (1 : ℝ), f R ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with R ⟨hR0, _⟩
    refine ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hR0.le) (Real.sqrt_nonneg _), ?_⟩
    have hpos : 0 < 1 + R ^ 4 := by positivity
    rw [div_le_one (Real.sqrt_pos.mpr hpos)]
    have hsq : (Real.sqrt 2 * R) ^ 2 ≤ Real.sqrt (1 + R ^ 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hpos.le]
      nlinarith [sq_nonneg (1 - R ^ 2)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hR0.le, Real.sqrt_nonneg (1 + R ^ 4)]
  have h_lhs : Tendsto (fun R ↦ ∫ u in (0 : ℝ)..f R, (1 - u ^ 4) ^ (-1 / 2 : ℝ))
      (𝓝[<] 1) (𝓝 (∫ u in (0 : ℝ)..1, (1 - u ^ 4) ^ (-1 / 2 : ℝ))) :=
    (continuousOn_integral_one_sub_pow_four 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hf_tend, hf_mem⟩)
  have h_rhs : Tendsto (fun R ↦ Real.sqrt 2 * ∫ t in (0 : ℝ)..R, (1 + t ^ 4) ^ (-1 / 2 : ℝ))
      (𝓝[<] 1) (𝓝 (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))) :=
    (continuous_const.mul (intervalIntegral.continuous_primitive
      (fun a b ↦ continuous_one_add_pow_four_rpow.intervalIntegrable a b)
      0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun R ↦ ∫ u in (0 : ℝ)..f R, (1 - u ^ 4) ^ (-1 / 2 : ℝ)) =ᶠ[𝓝[<] 1]
      fun R ↦ Real.sqrt 2 * ∫ t in (0 : ℝ)..R, (1 + t ^ 4) ^ (-1 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with R ⟨hR0, hR1⟩
    exact integral_one_sub_pow_four_subst R hR0.le hR1
  exact tendsto_nhds_unique (h_lhs.congr' heq) h_rhs

theorem one_add_pow_four_re_pos {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + ζ ^ 4).re := by
  rw [mem_ball_zero_iff] at hζ
  have hnorm : ‖ζ ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg ζ) hζ (by norm_num)
  exact TauCeti.re_pos_of_norm_sub_one_lt_one (by simpa using hnorm)

private lemma one_add_pow_four_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    1 + ζ ^ 4 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_pow_four_re_pos hζ))

theorem squareIntegrand_re_pos {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    0 < (squareIntegrand ζ).re := by
  have hre := one_add_pow_four_re_pos hζ
  have hne := Complex.slitPlane_ne_zero (one_add_pow_four_mem_slitPlane hζ)
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [squareIntegrand_def, Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log (1 + ζ ^ 4) * (-1 / 2 : ℂ)).im = -((1 + ζ ^ 4).arg / 2) := by
    have hc : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, log_im]; ring
  rw [him]; rcases abs_lt.mp harg with ⟨hl, hr⟩
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem differentiableOn_squareIntegrand :
    DifferentiableOn ℂ squareIntegrand (Metric.ball (0 : ℂ) 1) := fun _ hζ ↦
  (((differentiableAt_const (1 : ℂ)).add (differentiableAt_id.pow 4)).cpow_const
    (one_add_pow_four_mem_slitPlane hζ)).differentiableWithinAt
theorem hasDerivAt_rawSquareMap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt rawSquareMap (squareIntegrand z) z :=
  differentiableOn_squareIntegrand.isConservativeOn.hasDerivAt_wedgeIntegral
    differentiableOn_squareIntegrand.continuousOn hz
theorem hasDerivAt_squareMap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt squareMap
      ((((∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) * squareIntegrand z) z :=
  (hasDerivAt_rawSquareMap hz).const_mul _
theorem differentiableOn_squareMap :
    DifferentiableOn ℂ squareMap (Metric.ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_squareMap hz).differentiableAt.differentiableWithinAt
@[simp]
theorem rawSquareMap_zero : rawSquareMap 0 = 0 := by simp [rawSquareMap_def, Complex.wedgeIntegral]
@[simp]
theorem squareMap_zero : squareMap 0 = 0 := by simp [squareMap_def]
theorem deriv_squareMap_zero :
    deriv squareMap 0 = (((∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
  simpa [squareIntegrand_def] using (hasDerivAt_squareMap (Metric.mem_ball_self one_pos)).deriv

theorem rawSquareMap_I_mul {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    rawSquareMap (I * z) = I * rawSquareMap z := by
  have hmaps : MapsTo (fun w : ℂ ↦ I * w) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun _ hw ↦ by simpa [mem_ball_zero_iff, norm_mul] using hw
  have hdiff : DifferentiableOn ℂ rawSquareMap (Metric.ball (0 : ℂ) 1) :=
    fun _ hw ↦ (hasDerivAt_rawSquareMap hw).differentiableAt.differentiableWithinAt
  have heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun u ↦ rawSquareMap (I * u)) w = deriv (fun u ↦ I * rawSquareMap u) w := by
    intro w hw
    have hd1 : HasDerivAt (fun u ↦ rawSquareMap (I * u)) (squareIntegrand (I * w) * I) w :=
      (hasDerivAt_rawSquareMap (hmaps hw)).comp w (by simpa using (hasDerivAt_id w).const_mul I)
    have hd2 : HasDerivAt (fun u ↦ I * rawSquareMap u) (I * squareIntegrand w) w :=
      (hasDerivAt_rawSquareMap hw).const_mul I
    have hint : squareIntegrand (I * w) = squareIntegrand w := by
      simp only [squareIntegrand_def, mul_pow, Complex.I_pow_four, one_mul]
    rw [hd1.deriv, hd2.deriv, hint, mul_comm]
  exact isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected
    (hdiff.comp (differentiableOn_id.const_mul I) hmaps) (hdiff.const_mul I)
    heq (Metric.mem_ball_self one_pos) (by simp) hz

theorem squareMap_I_mul {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    squareMap (I * z) = I * squareMap z := by simp only [squareMap_def, rawSquareMap_I_mul hz]; ring

theorem squareMap_neg {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    squareMap (-z) = -squareMap z := by
  have hzI : I * z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_mul] using hz
  calc squareMap (-z) = squareMap (I * (I * z)) := by simp [← mul_assoc]
    _ = I * squareMap (I * z) := squareMap_I_mul hzI
    _ = -squareMap z := by rw [squareMap_I_mul hz, ← mul_assoc, I_mul_I, neg_one_mul]

theorem rawSquareMap_conj {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    rawSquareMap (conj z) = conj (rawSquareMap z) := by
  rw [mem_ball_zero_iff] at hz
  have hz_sq : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply, ← sq, ← sq] at h; nlinarith [norm_nonneg z]
  have hconj_integrand : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      squareIntegrand (conj w) = conj (squareIntegrand w) := fun w hw ↦ by
    have harg := (Complex.mem_slitPlane_iff_arg.mp (one_add_pow_four_mem_slitPlane hw)).1
    have hc := Complex.cpow_conj (1 + w ^ 4) (-1 / 2 : ℂ) harg
    have hc_exp : conj (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by
      rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, conj_ofReal]
    rw [hc_exp, show conj (1 + w ^ 4) = 1 + conj w ^ 4 by simp] at hc
    have hc2 := congrArg (starRingEnd ℂ) hc
    rw [Complex.conj_conj] at hc2; exact hc2.symm
  have hhor : ∫ x in (0 : ℝ)..z.re, squareIntegrand (x : ℂ) =
      conj (∫ x in (0 : ℝ)..z.re, squareIntegrand (x : ℂ)) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx_abs : |x| ≤ |z.re| := by
      rcases le_or_gt 0 z.re with h0 | h0
      · rw [uIcc_of_le h0] at hx; rw [abs_of_nonneg hx.1, abs_of_nonneg h0]; exact hx.2
      · rw [uIcc_of_ge h0.le] at hx; rw [abs_of_nonpos hx.2, abs_of_nonpos h0.le]; linarith [hx.1]
    have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hx_abs.trans_lt ((Complex.abs_re_le_norm z).trans_lt hz)
    simpa using hconj_integrand (x : ℂ) hx_mem
  have hvert : ∫ y in (0 : ℝ)..(-z.im), squareIntegrand (z.re + y * I) =
      -(conj (∫ y in (0 : ℝ)..z.im, squareIntegrand (z.re + y * I))) := by
    have hneg : ∫ y in (0 : ℝ)..z.im, squareIntegrand (z.re + ((-y : ℝ) : ℂ) * I) =
        -(∫ y in (0 : ℝ)..(-z.im), squareIntegrand (z.re + y * I)) := by
      have h0 := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ squareIntegrand (z.re + y * I))
        (a := 0) (b := z.im)
      rw [neg_zero, intervalIntegral.integral_symm 0 (-z.im)] at h0; simpa using h0
    have hconj_y : ∫ y in (0 : ℝ)..z.im, squareIntegrand (z.re + ((-y : ℝ) : ℂ) * I) =
        conj (∫ y in (0 : ℝ)..z.im, squareIntegrand (z.re + y * I)) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy_sq : y ^ 2 ≤ z.im ^ 2 := by
        rcases le_or_gt 0 z.im with h0 | h0
        · rw [uIcc_of_le h0] at hy; nlinarith [hy.1, hy.2]
        · rw [uIcc_of_ge h0.le] at hy; nlinarith [hy.1, hy.2]
      have hy_mem : (z.re : ℂ) + (y : ℂ) * I ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have hnsq : ‖(z.re : ℂ) + (y : ℂ) * I‖ ^ 2 = z.re ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [← sq]
        nlinarith [norm_nonneg ((z.re : ℂ) + (y : ℂ) * I)]
      rw [show (z.re : ℂ) + ((-y : ℝ) : ℂ) * I = conj ((z.re : ℂ) + (y : ℂ) * I) by simp]
      exact hconj_integrand ((z.re : ℂ) + (y : ℂ) * I) hy_mem
    calc ∫ y in (0 : ℝ)..(-z.im), squareIntegrand (z.re + y * I)
        = -(∫ y in (0 : ℝ)..z.im, squareIntegrand (z.re + ((-y : ℝ) : ℂ) * I)) := by
          rw [hneg, neg_neg]
      _ = -(conj (∫ y in (0 : ℝ)..z.im, squareIntegrand (z.re + y * I))) := by rw [hconj_y]
  simp only [rawSquareMap_def, Complex.wedgeIntegral, zero_re, zero_im, conj_re, conj_im,
    ofReal_zero, zero_mul, add_zero, smul_eq_mul, map_add, map_mul, conj_I, ← hhor, hvert]
  ring

theorem squareMap_conj {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    squareMap (conj z) = conj (squareMap z) := by
  simp only [squareMap_def, rawSquareMap_conj hz, map_mul, conj_ofReal]

theorem injOn_squareMap : Set.InjOn squareMap (Metric.ball (0 : ℂ) 1) := by
  refine (convex_ball (0 : ℂ) 1).injOn_of_re_mul_deriv_pos (1 : ℂ) fun z hz ↦ ?_
  rw [RCLike.re_to_complex, one_mul, (hasDerivAt_squareMap hz).deriv, re_ofReal_mul]
  exact mul_pos (inv_pos.mpr intervalIntegral_one_add_pow_four_pos) (squareIntegrand_re_pos hz)

/-- Exact evaluation of `squareMap` on the real line. -/
theorem squareMap_ofReal (r : ℝ) :
    squareMap (r : ℂ) =
      (((∫ t in (0 : ℝ)..r, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) /
        (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hraw : rawSquareMap (r : ℂ) =
      ((∫ t in (0 : ℝ)..r, (1 + t ^ 4) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    simp only [rawSquareMap_def, Complex.wedgeIntegral, zero_re, zero_im, ofReal_re, ofReal_im,
      ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_same, smul_zero]
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hc : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h1 : (1 + (t : ℂ) ^ 4) = ((1 + t ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [squareIntegrand_def, hc, h1, ← ofReal_cpow (by positivity : 0 ≤ 1 + t ^ 4)]
  rw [squareMap_def, hraw, ← ofReal_mul, inv_mul_eq_div]

theorem squareMap_diagonal {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    squareMap (((r / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)) =
      (((∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
        (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) * (1 + I) := by
  let u : ℝ → ℂ := fun t ↦ ((t / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)
  have hu_mem : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, u t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff]
    have hnorm1I : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    rw [show u t = ((t / Real.sqrt 2 : ℝ) : ℂ) * (1 + I) from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, hnorm1I, abs_div, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
      div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    exact abs_lt.mpr ht
  have hu_pow4 : ∀ t : ℝ, 1 + u t ^ 4 = ((1 - t ^ 4 : ℝ) : ℂ) := fun t ↦ by
    have h2 : (1 + I : ℂ) ^ 2 = 2 * I := by
      rw [add_sq, one_pow, I_sq]; ring
    have h1I : (1 + I : ℂ) ^ 4 = -4 := by
      rw [show (1 + I : ℂ) ^ 4 = ((1 + I : ℂ) ^ 2) ^ 2 by ring, h2, mul_pow, I_sq]; ring
    have hs2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hs4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
      rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hs2]; norm_num
    dsimp only [u]; rw [mul_pow, ofReal_div, div_pow, hs4, h1I]; push_cast; ring
  let g1 : ℝ → ℂ := fun t ↦ rawSquareMap (u t)
  let g2 : ℝ → ℂ := fun t ↦
    (((∫ s in (0 : ℝ)..t, (1 - s ^ 4) ^ (-1 / 2 : ℝ)) / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)
  have hd1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g1
      ((((1 - t ^ 4) ^ (-1 / 2 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)) t := fun t ht ↦ by
    have hu_d : HasDerivAt u (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)) t := by
      simpa [u] using ((hasDerivAt_id t).div_const (Real.sqrt 2)).ofReal_comp.mul_const (1 + I)
    refine ((hasDerivAt_rawSquareMap (hu_mem t ht)).scomp t hu_d).congr_deriv ?_
    have hint : squareIntegrand (u t) = (((1 - t ^ 4) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      have hce : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [squareIntegrand_def, hu_pow4, hce, ← ofReal_cpow (one_sub_pow_four_pos_of_mem_Ioo ht).le]
    rw [smul_eq_mul, hint]; push_cast; ring
  have hd2 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g2
      ((((1 - t ^ 4) ^ (-1 / 2 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)) t := fun t ht ↦ by
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 - s ^ 4) ^ (-1 / 2 : ℝ)) (Set.Ioo (-1 : ℝ) 1) :=
      fun s hs ↦ ((continuousAt_const.sub (continuousAt_id.pow 4)).rpow continuousAt_const
        (Or.inl (one_sub_pow_four_pos_of_mem_Ioo hs).ne')).continuousWithinAt
    have hint_ab : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 4) ^ (-1 / 2 : ℝ)) volume 0 t :=
      (hcont.mono fun s hs ↦ by
        rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).intervalIntegrable
    have hftc := intervalIntegral.integral_hasDerivAt_right hint_ab
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht) (isOpen_Ioo.continuousOn_iff.mp hcont ht)
    simpa [g2] using (hftc.div_const (Real.sqrt 2)).ofReal_comp.mul_const (1 + I)
  have heq : EqOn g1 g2 (Set.Ioo (-1 : ℝ) 1) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun t ht ↦ (hd1 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hd2 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hd1 t ht).deriv.trans (hd2 t ht).deriv.symm)
      (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) (by simp [g1, g2, u])
  have hraw := heq hr; dsimp only [g1, g2, u] at hraw
  rw [squareMap_def, hraw, ← mul_assoc, ← ofReal_mul, div_eq_inv_mul, div_eq_inv_mul]
  congr 1; push_cast; ring

theorem norm_rawSquareMap_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖rawSquareMap z‖ ≤ ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hmem_seg : ∀ t ∈ [[(0 : ℝ), 1]], (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2]
  have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun s : ℝ ↦ rawSquareMap ((s : ℂ) * z)) (z * squareIntegrand ((t : ℂ) * z)) t :=
    fun t ht ↦ by
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
      exact ((hasDerivAt_rawSquareMap (hmem_seg t ht)).scomp t hmul).congr_deriv
        (by rw [smul_eq_mul])
  have hint_c : IntervalIntegrable (fun t : ℝ ↦ z * squareIntegrand ((t : ℂ) * z)) volume 0 1 := by
    have hc : ContinuousOn (fun t : ℝ ↦ z * squareIntegrand ((t : ℂ) * z)) (Set.Icc 0 1) :=
      continuousOn_const.mul (differentiableOn_squareIntegrand.continuousOn.comp
        (continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ hmem_seg t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hraw : rawSquareMap z = ∫ t in (0 : ℝ)..1, z * squareIntegrand ((t : ℂ) * z) := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c).symm
  have hle1 : ‖rawSquareMap z‖ ≤ ∫ t in (0 : ℝ)..1, ‖z * squareIntegrand ((t : ℂ) * z)‖ := by
    rw [hraw]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hint_r : IntervalIntegrable (fun t : ℝ ↦ ‖z‖ * (1 - (t * ‖z‖) ^ 4) ^ (-1 / 2 : ℝ))
      volume 0 1 := by
    have hsubf : Continuous (fun t : ℝ ↦ 1 - (t * ‖z‖) ^ 4) := by fun_prop
    exact (continuousOn_const.mul (hsubf.continuousOn.rpow_const fun t ht ↦
      Or.inl (one_sub_pow_four_pos_of_mem_Ioo
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).ne')).intervalIntegrable_of_Icc zero_le_one
  have hle2 : (∫ t in (0 : ℝ)..1, ‖z * squareIntegrand ((t : ℂ) * z)‖) ≤
      ∫ t in (0 : ℝ)..1, ‖z‖ * (1 - (t * ‖z‖) ^ 4) ^ (-1 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_c.norm hint_r fun t ht ↦ ?_
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ hz_pos.le
    have hce : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [squareIntegrand_def, hce, Complex.norm_cpow_real]
    have h1 : 0 < 1 - (t * ‖z‖) ^ 4 :=
      one_sub_pow_four_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have h2 : 1 - (t * ‖z‖) ^ 4 ≤ ‖1 + ((t : ℂ) * z) ^ 4‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(((t : ℂ) * z) ^ 4))
      rwa [sub_neg_eq_add, norm_one, norm_neg, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1] at htri
    exact Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num)
  have hsub : ∫ t in (0 : ℝ)..1, ‖z‖ * (1 - (t * ‖z‖) ^ 4) ^ (-1 / 2 : ℝ) =
      ∫ s in (0 : ℝ)..‖z‖, (1 - s ^ 4) ^ (-1 / 2 : ℝ) := by
    have hs := intervalIntegral.smul_integral_comp_mul_right
      (fun s : ℝ ↦ (1 - s ^ 4) ^ (-1 / 2 : ℝ)) ‖z‖ (a := 0) (b := 1)
    rwa [smul_eq_mul, zero_mul, one_mul, ← intervalIntegral.integral_const_mul] at hs
  exact hle1.trans (hle2.trans_eq hsub)

theorem norm_squareMap_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖squareMap z‖ ≤ (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹ *
      ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := by
  rw [squareMap_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr intervalIntegral_one_add_pow_four_pos).le]
  exact mul_le_mul_of_nonneg_left (norm_rawSquareMap_le hz)
    (inv_pos.mpr intervalIntegral_one_add_pow_four_pos).le

/-! ### Circle-Arc Monotonicity, `BijOn squareMap`, `squareInv`, and Conformal Bounds -/

private lemma circle_integrand_re_pos_and_im_nonneg {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 4) :
    let ζ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    let w : ℂ := ζ * squareIntegrand ζ
    0 < w.re ∧ 0 ≤ w.im := by
  intro ζ w
  have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hζ_ne : ζ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
  have hz_re := one_add_pow_four_re_pos hζ_mem
  have hz_ne := Complex.slitPlane_ne_zero (one_add_pow_four_mem_slitPlane hζ_mem)
  have hz_pow4 : ζ ^ 4 = ((r ^ 4 : ℝ) : ℂ) * Complex.exp (((4 * θ : ℝ) : ℂ) * I) := by
    dsimp only [ζ]; rw [mul_pow, ← ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hz_im : 0 ≤ (1 + ζ ^ 4).im := by
    rw [add_im, one_im, zero_add, hz_pow4, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (pow_nonneg hr0.le 4)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have harg0 : 0 ≤ (1 + ζ ^ 4).arg := Complex.arg_nonneg_iff.mpr hz_im
  have harg1 : (1 + ζ ^ 4).arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))).2
  have hw_re : 0 < w.re := by
    have hw_eq :
        w = (r : ℂ) * Complex.exp ((θ : ℂ) * I + Complex.log (1 + ζ ^ 4) * (-1 / 2 : ℂ)) := by
      dsimp only [w, ζ]
      rw [squareIntegrand_def, Complex.cpow_def_of_ne_zero hz_ne, mul_assoc, ← Complex.exp_add]
    rw [hw_eq, re_ofReal_mul, Complex.exp_re]
    refine mul_pos hr0 (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_))
    have him : ((θ : ℂ) * I + Complex.log (1 + ζ ^ 4) * (-1 / 2 : ℂ)).im =
        θ - (1 + ζ ^ 4).arg / 2 := by
      have hc : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        hc, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, Complex.log_im]; ring
    rw [him]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hw_sq_im : 0 ≤ (w ^ 2).im := by
    have hsi_sq : squareIntegrand ζ ^ 2 = (1 + ζ ^ 4)⁻¹ := by
      rw [squareIntegrand_def, Complex.cpow_def_of_ne_zero hz_ne, sq, ← Complex.exp_add,
        show Complex.log (1 + ζ ^ 4) * (-1 / 2 : ℂ) + Complex.log (1 + ζ ^ 4) * (-1 / 2 : ℂ) =
          -Complex.log (1 + ζ ^ 4) by ring, Complex.exp_neg, Complex.exp_log hz_ne]
    have hw_sq : w ^ 2 = ((ζ ^ 2)⁻¹ + ζ ^ 2)⁻¹ := by
      dsimp only [w]; rw [mul_pow, hsi_sq]; field_simp [hζ_ne, hz_ne]
    have hZ_im : ((ζ ^ 2)⁻¹ + ζ ^ 2).im ≤ 0 := by
      have hζ2 : ζ ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
        dsimp only [ζ]; rw [mul_pow, ← ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
      have hζ2_inv :
          (ζ ^ 2)⁻¹ = (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(2 * θ) : ℝ) : ℂ) * I) := by
        rw [hζ2, mul_inv, ← ofReal_inv, ← Complex.exp_neg]; congr 2; push_cast; ring
      rw [hζ2_inv, hζ2, add_im, im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have hsin : 0 ≤ Real.sin (2 * θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hr2 : r ^ 2 < (r ^ 2)⁻¹ := by
        have h1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
        linarith [one_lt_inv_iff₀.mpr ⟨sq_pos_of_pos hr0, h1⟩]
      nlinarith
    rw [hw_sq, Complex.inv_im]; exact div_nonneg (neg_nonneg.mpr hZ_im) (Complex.normSq_nonneg _)
  have him2 : (w ^ 2).im = 2 * w.re * w.im := by rw [sq, mul_im]; ring
  rw [him2] at hw_sq_im; exact ⟨hw_re, by nlinarith⟩

private lemma squareMap_circle_mono_bounds {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 4) :
    let z := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    let a_r := (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
      (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))
    let b_r := (∫ t in (0 : ℝ)..r, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) /
      (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))
    a_r ≤ (squareMap z).re ∧ (squareMap z).re ≤ b_r ∧
      0 ≤ (squareMap z).im ∧ (squareMap z).im ≤ a_r := by
  let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * I)
  have hγ_mem : ∀ t : ℝ, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  let Cinv : ℝ := (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹
  have hCinv_pos : 0 < Cinv := inv_pos.mpr intervalIntegral_one_add_pow_four_pos
  have hderiv : ∀ t ∈ Set.Icc 0 (Real.pi / 4),
      HasDerivAt (fun s : ℝ ↦ (squareMap (γ s)).re)
        (-(Cinv * (γ t * squareIntegrand (γ t)).im)) t ∧
      HasDerivAt (fun s : ℝ ↦ (squareMap (γ s)).im)
        (Cinv * (γ t * squareIntegrand (γ t)).re) t := fun t _ ↦ by
    have hγ_d : HasDerivAt γ (I * γ t) t := by
      have harg_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
      exact ((harg_d.cexp).const_mul (r : ℂ)).congr_deriv (by dsimp only [γ]; ring)
    have hs_d' : HasDerivAt (fun s : ℝ ↦ squareMap (γ s))
        (((Cinv : ℝ) : ℂ) * (I * (γ t * squareIntegrand (γ t)))) t :=
      ((hasDerivAt_squareMap (hγ_mem t)).scomp t hγ_d).congr_deriv
        (by rw [smul_eq_mul]; simp only [Cinv]; ring)
    have hre : HasDerivAt (fun s : ℝ ↦ (squareMap (γ s)).re)
        (-(Cinv * (γ t * squareIntegrand (γ t)).im)) t := by
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hs_d').congr_deriv ?_
      simp [Complex.reCLM_apply]; ring
    have him : HasDerivAt (fun s : ℝ ↦ (squareMap (γ s)).im)
        (Cinv * (γ t * squareIntegrand (γ t)).re) t := by
      refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hs_d').congr_deriv ?_
      simp [Complex.imCLM_apply]
    exact ⟨hre, him⟩
  have hre_anti : AntitoneOn (fun s : ℝ ↦ (squareMap (γ s)).re) (Set.Icc 0 (Real.pi / 4)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (Real.pi / 4))
      (fun t ht ↦ (hderiv t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).1.hasDerivWithinAt)
      fun t ht ↦ neg_nonpos.mpr (mul_nonneg hCinv_pos.le
        (circle_integrand_re_pos_and_im_nonneg hr0 hr1 (interior_subset ht).1
          (interior_subset ht).2).2)
  have him_mono : MonotoneOn (fun s : ℝ ↦ (squareMap (γ s)).im) (Set.Icc 0 (Real.pi / 4)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 4))
      (fun t ht ↦ (hderiv t ht).2.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).2.hasDerivWithinAt)
      fun t ht ↦ (mul_pos hCinv_pos (circle_integrand_re_pos_and_im_nonneg hr0 hr1
        (interior_subset ht).1 (interior_subset ht).2).1).le
  have hpi4_val : γ (Real.pi / 4) = ((r / Real.sqrt 2 : ℝ) : ℂ) * (1 + I) := by
    have h2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]
    dsimp only [γ]
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four, h2]
    push_cast; ring
  have h0_eq : squareMap (γ 0) = (((∫ t in (0 : ℝ)..r, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) /
      (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
    simpa [γ] using squareMap_ofReal r
  have hpi4_eq : squareMap (γ (Real.pi / 4)) =
      (((∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
        (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) * (1 + I) := by
    rw [hpi4_val]; exact squareMap_diagonal ⟨by linarith, hr1⟩
  have hpi4_re : (squareMap (γ (Real.pi / 4))).re =
      (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
        (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) := by
    rw [hpi4_eq, re_ofReal_mul, add_re, one_re, I_re, add_zero, mul_one]
  have hpi4_im : (squareMap (γ (Real.pi / 4))).im =
      (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
        (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) := by
    rw [hpi4_eq, im_ofReal_mul, add_im, one_im, I_im, zero_add, mul_one]
  have h0_re : (squareMap (γ 0)).re = (∫ t in (0 : ℝ)..r, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) /
      (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) := by rw [h0_eq, ofReal_re]
  have h0_im : (squareMap (γ 0)).im = 0 := by rw [h0_eq, ofReal_im]
  exact ⟨hpi4_re ▸ hre_anti ⟨hθ0, hθ1⟩ ⟨by positivity, le_rfl⟩ hθ1,
    h0_re ▸ hre_anti ⟨le_rfl, by positivity⟩ ⟨hθ0, hθ1⟩ hθ0,
    h0_im ▸ him_mono ⟨le_rfl, by positivity⟩ ⟨hθ0, hθ1⟩ hθ0,
    hpi4_im ▸ him_mono ⟨hθ0, hθ1⟩ ⟨by positivity, le_rfl⟩ hθ1⟩

private lemma exists_symm_sector_of_norm_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    ∃ θ ∈ Set.Icc 0 (Real.pi / 4),
      max |(squareMap z).re| |(squareMap z).im| =
        max |(squareMap ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re|
            |(squareMap ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).im| := by
  have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm ▸ hr1)
  let w1 : ℂ := if |z.re| < |z.im| then I * z else z
  have hw1_ball : w1 ∈ Metric.ball (0 : ℂ) 1 := by
    dsimp only [w1]; split_ifs
    · simpa [mem_ball_zero_iff, norm_mul] using hz_ball
    · exact hz_ball
  have hw1_norm : ‖w1‖ = r := by dsimp only [w1]; split_ifs <;> simp [hz_norm]
  have hw1_abs : |w1.im| ≤ |w1.re| := by
    dsimp only [w1]; split_ifs with h
    · rw [show (I * z).re = -z.im by simp, show (I * z).im = z.re by simp, abs_neg]; exact h.le
    · exact not_lt.mp h
  have hw1_max : max |(squareMap w1).re| |(squareMap w1).im| =
      max |(squareMap z).re| |(squareMap z).im| := by
    dsimp only [w1]; split_ifs
    · rw [squareMap_I_mul hz_ball, show (I * squareMap z).re = -(squareMap z).im by simp,
        show (I * squareMap z).im = (squareMap z).re by simp, abs_neg, max_comm]
    · rfl
  let w2 : ℂ := if w1.re < 0 then -w1 else w1
  have hw2_ball : w2 ∈ Metric.ball (0 : ℂ) 1 := by
    dsimp only [w2]; split_ifs
    · simpa [mem_ball_zero_iff] using hw1_ball
    · exact hw1_ball
  have hw2_norm : ‖w2‖ = r := by dsimp only [w2]; split_ifs <;> simp [hw1_norm]
  have hw2_re : 0 ≤ w2.re := by
    dsimp only [w2]; split_ifs with h
    · rw [neg_re]; linarith
    · exact not_lt.mp h
  have hw2_abs : |w2.im| ≤ w2.re := by
    rw [← abs_of_nonneg hw2_re]; dsimp only [w2]; split_ifs <;> simpa using hw1_abs
  have hw2_max : max |(squareMap w2).re| |(squareMap w2).im| =
      max |(squareMap w1).re| |(squareMap w1).im| := by
    dsimp only [w2]; split_ifs
    · rw [squareMap_neg hw1_ball]; simp
    · rfl
  let w3 : ℂ := if w2.im < 0 then conj w2 else w2
  have hw3_norm : ‖w3‖ = r := by dsimp only [w3]; split_ifs <;> simp [hw2_norm]
  have hw3_re : 0 ≤ w3.re := by dsimp only [w3]; split_ifs <;> simpa using hw2_re
  have hw3_im : 0 ≤ w3.im := by
    dsimp only [w3]; split_ifs with h
    · rw [conj_im]; linarith
    · exact not_lt.mp h
  have hw3_le : w3.im ≤ w3.re := by
    rw [← abs_of_nonneg hw3_im]; dsimp only [w3]; split_ifs <;> simpa using hw2_abs
  have hw3_max : max |(squareMap w3).re| |(squareMap w3).im| =
      max |(squareMap w2).re| |(squareMap w2).im| := by
    dsimp only [w3]; split_ifs
    · rw [squareMap_conj hw2_ball]; simp
    · rfl
  have hw3_re_pos : 0 < w3.re := by
    rcases eq_or_lt_of_le hw3_re with h0 | hpos
    · exfalso
      have h0' : w3 = 0 := Complex.ext h0.symm (le_antisymm (hw3_le.trans h0.symm.le) hw3_im)
      rw [h0', norm_zero] at hw3_norm; linarith
    · exact hpos
  let θ : ℝ := w3.arg
  have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.mpr hw3_im
  have hθ_lt : θ < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw3_re_pos))).2
  have hθ1 : θ ≤ Real.pi / 4 := by
    by_contra hgt; have hgt' : Real.pi / 4 < θ := not_le.mp hgt
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hgt'
    have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_lt.le hgt'
    have hle : Real.sin θ ≤ Real.cos θ := by
      have h1 := Complex.norm_mul_sin_arg w3; have h2 := Complex.norm_mul_cos_arg w3
      rw [hw3_norm] at h1 h2; nlinarith
    rw [Real.sin_pi_div_four] at hsin; rw [Real.cos_pi_div_four] at hcos; linarith
  have hw3_eq : w3 = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    calc w3 = ‖w3‖ * Complex.exp (w3.arg * I) := (Complex.norm_mul_exp_arg_mul_I w3).symm
      _ = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by rw [hw3_norm]
  exact ⟨θ, ⟨hθ0, hθ1⟩, by rw [← hw1_max, ← hw2_max, ← hw3_max, hw3_eq]⟩

theorem bounds_squareMap_of_norm_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
        (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) ≤
      max |(squareMap z).re| |(squareMap z).im| ∧
    max |(squareMap z).re| |(squareMap z).im| ≤
      (∫ t in (0 : ℝ)..r, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) /
        (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hmax⟩ := exists_symm_sector_of_norm_eq hr0 hr1 hz
  obtain ⟨ha_le, hle_b, him0, him_a⟩ := squareMap_circle_mono_bounds hr0 hr1 hθ0 hθ1
  rw [hmax]
  have hre0 : 0 ≤ (squareMap ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re :=
    (aVal_pos hr0 hr1).le.trans ha_le
  rw [abs_of_nonneg hre0, abs_of_nonneg him0, max_eq_left (him_a.trans ha_le)]
  exact ⟨ha_le, hle_b⟩

theorem mapsTo_squareMap : Set.MapsTo squareMap (Metric.ball (0 : ℂ) 1) openSquare := by
  intro z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hle := (bounds_squareMap_of_norm_eq hr0 hr1 (mem_sphere_zero_iff_norm.mpr rfl)).2
  have hlt1 : (∫ t in (0 : ℝ)..‖z‖, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) /
      (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) < 1 :=
    (div_lt_one intervalIntegral_one_add_pow_four_pos).mpr
      (intervalIntegral_one_add_pow_four_strictMono hr1)
  rw [mem_openSquare_iff_abs]
  have hmax_lt : max |(squareMap z).re| |(squareMap z).im| < 1 := hle.trans_lt hlt1
  exact ⟨(le_max_left _ _).trans_lt hmax_lt, (le_max_right _ _).trans_lt hmax_lt⟩

theorem subsquare_subset_image_ball_squareMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let a_r := (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
      (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))
    Set.Ioo (-a_r) a_r ×ℂ Set.Ioo (-a_r) a_r ⊆ squareMap '' Metric.ball (0 : ℂ) r := by
  intro a_r
  let S : Set ℂ := Set.Ioo (-a_r) a_r ×ℂ Set.Ioo (-a_r) a_r
  let U : Set ℂ := squareMap '' Metric.ball (0 : ℂ) r
  have ha_pos : 0 < a_r := aVal_pos hr0 hr1
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    simp only [S, Complex.mem_reProdIm] at hx hy ⊢
    have h1 := convex_Ioo (-a_r) a_r hx.1 hy.1 ha hb hab
    have h2 := convex_Ioo (-a_r) a_r hx.2 hy.2 ha hb hab
    simpa [real_smul] using And.intro h1 h2
  have hU_open : IsOpen U :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (differentiableOn_squareMap.mono (Metric.ball_subset_ball hr1.le))
      (injOn_squareMap.mono (Metric.ball_subset_ball hr1.le))
  have hSU_ne : (S ∩ U).Nonempty := ⟨0, by
    simpa [S] using ⟨⟨neg_lt_zero.mpr ha_pos, ha_pos⟩, ⟨neg_lt_zero.mpr ha_pos, ha_pos⟩⟩,
    0, Metric.mem_ball_self hr0, by simp⟩
  have hcl_sub : closure U ⊆ squareMap '' Metric.closedBall (0 : ℂ) r :=
    closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
        (differentiableOn_squareMap.continuousOn.mono
          (Metric.closedBall_subset_ball hr1))).isClosed
  refine hS_conv.isPreconnected.subset_of_closure_inter_subset hU_open hSU_ne ?_
  rintro w ⟨hw_cl, hw_S⟩
  obtain ⟨z, hz_cl, rfl⟩ := hcl_sub hw_cl
  rw [mem_closedBall_zero_iff] at hz_cl
  rcases eq_or_lt_of_le hz_cl with hz_eq | hz_lt
  · exfalso
    have hlow : a_r ≤ max |(squareMap z).re| |(squareMap z).im| :=
      (bounds_squareMap_of_norm_eq hr0 hr1 (mem_sphere_zero_iff_norm.mpr hz_eq)).1
    simp only [S, Complex.mem_reProdIm, Set.mem_Ioo, ← abs_lt] at hw_S
    linarith [max_lt hw_S.1 hw_S.2]
  · exact ⟨z, mem_ball_zero_iff.mpr hz_lt, rfl⟩

theorem bijOn_squareMap : Set.BijOn squareMap (Metric.ball (0 : ℂ) 1) openSquare := by
  refine ⟨mapsTo_squareMap, injOn_squareMap, fun w hw ↦ ?_⟩
  rw [mem_openSquare_iff_abs] at hw
  let m := max |w.re| |w.im|; have hm_lt : m < 1 := max_lt hw.1 hw.2
  let aFun : ℝ → ℝ := fun r ↦ (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
    (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))
  have ha_tend : Tendsto aFun (𝓝[<] 1) (𝓝 1) := by
    have hB_tend : Tendsto (fun r ↦ ∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ))
        (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ))) :=
      (continuousOn_integral_one_sub_pow_four 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
          by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr; exact ⟨hr.1.le, hr.2.le⟩⟩)
    have hdiv := hB_tend.div_const (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))
    rwa [integral_one_sub_pow_four_eq_sqrt_two_mul,
      div_self (mul_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two)
        intervalIntegral_one_add_pow_four_pos.ne')] at hdiv
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo 0 1 ∧ m < aFun r :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))
      (ha_tend.eventually (lt_mem_nhds hm_lt))
  obtain ⟨r, ⟨hr0, hr1⟩, hm_lt_r⟩ := hev.exists
  have hw_S : w ∈ Set.Ioo (-aFun r) (aFun r) ×ℂ Set.Ioo (-aFun r) (aFun r) := by
    simp only [Complex.mem_reProdIm, Set.mem_Ioo, ← abs_lt]
    exact ⟨(le_max_left _ _).trans_lt hm_lt_r, (le_max_right _ _).trans_lt hm_lt_r⟩
  obtain ⟨z, hz_ball, rfl⟩ := subsquare_subset_image_ball_squareMap hr0 hr1 hw_S
  exact ⟨z, Metric.ball_subset_ball hr1.le hz_ball, rfl⟩

/-- Conformal inverse of `squareMap` mapping `openSquare` onto `Metric.ball (0 : ℂ) 1`. -/
noncomputable def squareInv : ℂ → ℂ := Function.invFunOn squareMap (Metric.ball 0 1)

theorem squareInv_def : squareInv = Function.invFunOn squareMap (Metric.ball 0 1) := rfl

theorem bijOn_squareInv : Set.BijOn squareInv openSquare (Metric.ball (0 : ℂ) 1) :=
  ⟨bijOn_squareMap.surjOn.mapsTo_invFunOn,
    bijOn_squareMap.surjOn.rightInvOn_invFunOn.injOn,
    fun z hz ↦ ⟨squareMap z, bijOn_squareMap.mapsTo hz,
      bijOn_squareMap.injOn.leftInvOn_invFunOn hz⟩⟩

@[simp]
theorem squareInv_squareMap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    squareInv (squareMap z) = z := bijOn_squareMap.injOn.leftInvOn_invFunOn hz
@[simp]
theorem squareMap_squareInv {w : ℂ} (hw : w ∈ openSquare) :
    squareMap (squareInv w) = w := bijOn_squareMap.surjOn.rightInvOn_invFunOn hw
@[simp]
theorem squareInv_zero : squareInv 0 = 0 := by
  conv_lhs => rw [← squareMap_zero]; exact squareInv_squareMap (Metric.mem_ball_self one_pos)

theorem squareInv_I_mul {w : ℂ} (hw : w ∈ openSquare) : squareInv (I * w) = I * squareInv w := by
  have hz := bijOn_squareInv.mapsTo hw
  have hIz : I * squareInv w ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, norm_mul] using hz
  conv_lhs => rw [← squareMap_squareInv hw, ← squareMap_I_mul hz, squareInv_squareMap hIz]
theorem squareInv_neg {w : ℂ} (hw : w ∈ openSquare) : squareInv (-w) = -squareInv w := by
  have hz := bijOn_squareInv.mapsTo hw
  have hnz : -squareInv w ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  conv_lhs => rw [← squareMap_squareInv hw, ← squareMap_neg hz, squareInv_squareMap hnz]
theorem squareInv_conj {w : ℂ} (hw : w ∈ openSquare) : squareInv (conj w) = conj (squareInv w) := by
  have hz := bijOn_squareInv.mapsTo hw
  have hcz : conj (squareInv w) ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  conv_lhs => rw [← squareMap_squareInv hw, ← squareMap_conj hz, squareInv_squareMap hcz]
theorem differentiableOn_squareInv : DifferentiableOn ℂ squareInv openSquare := by
  have h := DifferentiableOn.invFunOn differentiableOn_squareMap isOpen_ball injOn_squareMap
  rwa [bijOn_squareMap.image_eq] at h
theorem hasDerivAt_squareInv {w : ℂ} (hw : w ∈ openSquare) :
    HasDerivAt squareInv
      ((((∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
        (1 + squareInv w ^ 4) ^ (1 / 2 : ℂ)) w := by
  have hz := bijOn_squareInv.mapsTo hw
  have hd := TauCeti.hasDerivAt_invFunOn differentiableOn_squareMap isOpen_ball injOn_squareMap hz
  rw [squareMap_squareInv hw, (hasDerivAt_squareMap hz).deriv] at hd
  refine hd.congr_deriv ?_
  rw [mul_inv, ← ofReal_inv, inv_inv, squareIntegrand_def,
    show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg, inv_inv]
theorem hasConformalMap_squareMap : Complex.HasConformalMap squareMap openSquare 0 :=
  ⟨squareMap_zero, differentiableOn_squareMap, bijOn_squareMap⟩
theorem conformalRadius_zero_openSquare :
    Complex.conformalRadius (0 : ℂ) openSquare =
      (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹ := by
  rw [hasConformalMap_squareMap.conformalRadius_eq_norm_deriv, deriv_squareMap_zero,
    Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr intervalIntegral_one_add_pow_four_pos).le]

theorem domainHyperbolicDist_openSquare_eq {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    Complex.domainHyperbolicDist openSquare x y =
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist (squareInv x) (squareInv y)) := by
  have hux := bijOn_squareInv.mapsTo hx; have huy := bijOn_squareInv.mapsTo hy
  have hle1 : Complex.domainHyperbolicDist openSquare x y ≤
      Complex.domainHyperbolicDist (Metric.ball (0 : ℂ) 1) (squareInv x) (squareInv y) := by
    conv_lhs => rw [← squareMap_squareInv hx, ← squareMap_squareInv hy]
    exact Complex.domainHyperbolicDist_map_le
      Complex.isHyperbolicDomain_ball_zero_one.isHyperbolicOpen isHyperbolicOpen_openSquare
      differentiableOn_squareMap bijOn_squareMap.mapsTo hux _
  have hle2 := Complex.domainHyperbolicDist_map_le isHyperbolicOpen_openSquare
    Complex.isHyperbolicDomain_ball_zero_one.isHyperbolicOpen differentiableOn_squareInv
    bijOn_squareInv.mapsTo hx y
  rw [le_antisymm hle1 hle2, Complex.domainHyperbolicDist_ball_zero_one hux huy]

theorem tanh_half_domainHyperbolicDist_openSquare {x y : ℂ}
    (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) =
      ‖squareInv x - squareInv y‖ / ‖1 - conj (squareInv y) * squareInv x‖ := by
  have hux : ‖squareInv x‖ < 1 := mem_ball_zero_iff.mp (bijOn_squareInv.mapsTo hx)
  have huy : ‖squareInv y‖ < 1 := mem_ball_zero_iff.mp (bijOn_squareInv.mapsTo hy)
  have hnn : 0 ≤ 2 * TauCeti.hyperbolicDist (squareInv x) (squareInv y) :=
    mul_nonneg (by norm_num) (TauCeti.hyperbolicDist_nonneg _ _)
  rw [domainHyperbolicDist_openSquare_eq hx hy, ENNReal.toReal_ofReal hnn,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    TauCeti.tanh_hyperbolicDist hux huy, TauCeti.pseudoHyperbolicExpr_def, norm_div]

/-- **Preimage radius bound**: if `w` lies in `[-a_r, a_r]^2`, then `‖squareInv w‖ ≤ r`. -/
theorem norm_squareInv_le_of_mem_square {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ}
    (hre : |w.re| ≤ (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
      (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)))
    (him : |w.im| ≤ (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
      (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))) :
    ‖squareInv w‖ ≤ r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [intervalIntegral.integral_same, zero_div] at hre him
    have hw0 : w = 0 := Complex.ext (abs_nonpos_iff.mp hre) (abs_nonpos_iff.mp him)
    simp [hw0]
  · let a_r := (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
      (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))
    have ha_pos : 0 < a_r := aVal_pos hr_pos hr1
    have ha_lt1 : a_r < 1 := by
      have hm := squareMap_circle_mono_bounds hr_pos hr1 (by positivity) le_rfl
      exact (hm.1.trans hm.2.1).trans_lt ((div_lt_one intervalIntegral_one_add_pow_four_pos).mpr
        (intervalIntegral_one_add_pow_four_strictMono hr1))
    have hw_open : w ∈ openSquare :=
      mem_openSquare_iff_abs.mpr ⟨hre.trans_lt ha_lt1, him.trans_lt ha_lt1⟩
    let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hs_mem : ∀ n : ℕ, ((s n : ℝ) : ℂ) * w ∈ Set.Ioo (-a_r) a_r ×ℂ Set.Ioo (-a_r) a_r := by
      intro n
      have hdiv_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hs0 : 0 < s n := sub_pos.mpr hdiv_lt
      have hs1 : s n < 1 := sub_lt_self 1 (by positivity)
      simp only [Complex.mem_reProdIm, Set.mem_Ioo, ← abs_lt, re_ofReal_mul, im_ofReal_mul,
        abs_mul, abs_of_pos hs0]
      exact ⟨(mul_le_mul_of_nonneg_left hre hs0.le).trans_lt
        (by simpa using mul_lt_mul_of_pos_right hs1 ha_pos),
        (mul_le_mul_of_nonneg_left him hs0.le).trans_lt
        (by simpa using mul_lt_mul_of_pos_right hs1 ha_pos)⟩
    have hnorm_lt : ∀ n : ℕ, ‖squareInv (((s n : ℝ) : ℂ) * w)‖ ≤ r := fun n ↦ by
      obtain ⟨z, hz_ball, hz_eq⟩ := subsquare_subset_image_ball_squareMap hr_pos hr1 (hs_mem n)
      rw [← hz_eq, squareInv_squareMap (Metric.ball_subset_ball hr1.le hz_ball)]
      exact (mem_ball_zero_iff.mp hz_ball).le
    have hs_tend : Tendsto (fun n : ℕ ↦ ((s n : ℝ) : ℂ) * w) atTop (𝓝 w) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto s atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds
    have hinv_tend : Tendsto (fun n : ℕ ↦ ‖squareInv (((s n : ℝ) : ℂ) * w)‖) atTop
        (𝓝 ‖squareInv w‖) :=
      ((differentiableOn_squareInv.continuousOn.continuousAt
        (isOpen_openSquare.mem_nhds hw_open)).norm.tendsto).comp hs_tend
    exact le_of_tendsto hinv_tend (Eventually.of_forall hnorm_lt)

/-- For every `x ∈ openSquare`, `x + dist(x, ∂K) * openSquare ⊆ openSquare`, giving
`2 * infDist x openSquareᶜ / conformalRadius x openSquare ≤ 2 * ∫₀¹ (1 + t^4)^(-1/2) dt`. -/
theorem conformalRadius_openSquare_ge_diagonal_bound {x : ℂ} (hx : x ∈ openSquare) :
    (fun w ↦ (Metric.infDist x openSquareᶜ : ℂ) * w + x) '' openSquare ⊆ openSquare ∧
      2 * Metric.infDist x openSquareᶜ / Complex.conformalRadius x openSquare ≤
        2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ) := by
  set d : ℝ := Metric.infDist x openSquareᶜ
  have hd_eq : d = min (1 - |x.re|) (1 - |x.im|) := dist_openSquare_compl hx
  have hx_abs := mem_openSquare_iff_abs.mp hx
  have hd_pos : 0 < d := by rw [hd_eq]; exact lt_min (by linarith) (by linarith)
  have hsub : (fun w ↦ (d : ℂ) * w + x) '' openSquare ⊆ openSquare := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_openSquare_iff_abs] at hw ⊢
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul]
    have hcoord : ∀ (u v : ℝ), |u| < 1 → d ≤ 1 - |v| → |d * u + v| < 1 := fun u v hu hdv ↦ by
      calc |d * u + v| ≤ |d * u| + |v| := abs_add_le _ _
        _ = d * |u| + |v| := by rw [abs_mul, abs_of_pos hd_pos]
        _ < d * 1 + |v| := by gcongr
        _ ≤ (1 - |v|) + |v| := by rw [mul_one]; gcongr
        _ = 1 := by ring
    exact ⟨hcoord w.re x.re hw.1 (hd_eq ▸ min_le_left _ _),
      hcoord w.im x.im hw.2 (hd_eq ▸ min_le_right _ _)⟩
  refine ⟨hsub, ?_⟩
  let T : ℂ → ℂ := fun w ↦ (d : ℂ) * w + x
  have hd_ne : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd_pos.ne'
  let Dx : Set ℂ := T '' openSquare
  have hT_diff : DifferentiableOn ℂ T openSquare := fun _ _ ↦
    (((differentiableAt_const (d : ℂ)).mul differentiableAt_id).add
      (differentiableAt_const x)).differentiableWithinAt
  have hT_bij : Set.BijOn T openSquare Dx :=
    ⟨Set.mapsTo_image T openSquare, fun _ _ _ _ h ↦ mul_left_cancel₀ hd_ne (add_right_cancel h),
      Set.surjOn_image T openSquare⟩
  have hconf_Dx : Complex.HasConformalMap (T ∘ squareMap) Dx x := by
    simpa [T] using hasConformalMap_squareMap.comp hT_diff hT_bij
  obtain ⟨f, hf⟩ := Complex.exists_hasConformalMap_of_isSimplyConnected isOpen_openSquare
    isSimplyConnected_openSquare openSquare_ne_univ hx
  have hmono := Complex.conformalRadius_mono hconf_Dx hf hsub
  have hDx_rad : Complex.conformalRadius x Dx =
      d * (∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ))⁻¹ := by
    have haff := Complex.conformalRadius_affine hd_ne x 0 openSquare
    simp only [mul_zero, zero_add, Complex.norm_real, Real.norm_of_nonneg hd_pos.le,
      conformalRadius_zero_openSquare] at haff
    exact haff
  have hc_pos := intervalIntegral_one_add_pow_four_pos
  calc 2 * d / Complex.conformalRadius x openSquare
      ≤ 2 * d / Complex.conformalRadius x Dx :=
        div_le_div_of_nonneg_left (by positivity) hconf_Dx.conformalRadius_pos hmono
    _ = 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ) := by
        rw [hDx_rad]; field_simp [hd_pos.ne', hc_pos.ne']

end Papers.arxiv_2602_04733
