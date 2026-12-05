module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_34447.Auxiliary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Analytic Threshold Bounds (`arXiv:2610.34447`, §4)

This module formalizes the purely analytic inequalities of Section 4 of Marius Müller, *An
Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`):

* `Papers.arxiv_2610_34447.thresholdIntegral` and `Papers.arxiv_2610_34447.improvedThreshold`:
  the explicit threshold integral and its supremum `h_*` from Theorem 2 and Corollary 4.2.
* Proposition 4.3:
  `improvedThreshold θ ≤ (1 / √θ) * sup_{r > 0} (2 r / cosh r)`.
* Remark 4.4: `r ↦ 2 r / cosh r` attains its supremum over `(0, ∞)` at a unique
  point `r_* > 0`.
* Lemma 4.6: `c₀ ^ 2 < 6`.
* Lemma 4.5: `sup_{r > 0} (2 r / cosh r) < 8 / c₀ ^ 2`, giving the
  strict improvement `improvedThreshold θ < (1 / √θ) * (8 / c₀ ^ 2)` of Theorem 2 (using the
  degree-5 Taylor truncation of `exp (√13 / 3)` to verify `α > 0`).
* Sharp strict gap `thresholdIntegral θ b s < improvedThreshold θ` for `0 < b ≤ θ` and `0 < s`.

## Main declarations

* `Papers.arxiv_2610_34447.thresholdIntegral`, `Papers.arxiv_2610_34447.improvedThreshold`,
  `Papers.arxiv_2610_34447.thresholdIntegral_eq_u_sub`,
  `Papers.arxiv_2610_34447.thresholdIntegral_pos`,
  `Papers.arxiv_2610_34447.improvedThreshold_pos`
* `Papers.arxiv_2610_34447.improvedThreshold_le_inv_sqrt_mul_sup_two_mul_div_cosh`
* `Papers.arxiv_2610_34447.existsUnique_max_two_mul_div_cosh`,
  `Papers.arxiv_2610_34447.sSup_two_mul_div_cosh_eq_of_isMax`
* `Papers.arxiv_2610_34447.c0_eq_two_mul_integral_sqrt_cos`,
  `Papers.arxiv_2610_34447.c0_sq_lt_six`
* `Papers.arxiv_2610_34447.sup_two_mul_div_cosh_lt_eight_div_c0Sq`,
  `Papers.arxiv_2610_34447.improvedThreshold_lt_inv_sqrt_mul_eight_div_c0Sq`
* `Papers.arxiv_2610_34447.thresholdIntegral_lt_improvedThreshold_of_le`

## Source correspondence

* `AltCaffarelliElastica.tex`, §1 and §4:
  * Theorem 2 & Corollary 4.2:
    `Papers.arxiv_2610_34447.thresholdIntegral`, `Papers.arxiv_2610_34447.improvedThreshold`,
    `Papers.arxiv_2610_34447.improvedThreshold_lt_inv_sqrt_mul_eight_div_c0Sq`.
  * Proposition 4.3:
    `Papers.arxiv_2610_34447.improvedThreshold_le_inv_sqrt_mul_sup_two_mul_div_cosh`.
  * Remark 4.4:
    `Papers.arxiv_2610_34447.existsUnique_max_two_mul_div_cosh`,
    `Papers.arxiv_2610_34447.sSup_two_mul_div_cosh_eq_of_isMax`.
  * Lemma 4.5:
    `Papers.arxiv_2610_34447.sup_two_mul_div_cosh_lt_eight_div_c0Sq`.
  * Lemma 4.6:
    `Papers.arxiv_2610_34447.c0_sq_lt_six`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Interval Topology

namespace Papers.arxiv_2610_34447

/-! ### Threshold integral, `u = √(1 - y)` substitution, and supremum `h_*` -/

/-- Change of variables `y = 1 - u ^ 2` removing the `(1 - y)^(-1/2)` singularity at `y = 1`. -/
private lemma integral_mul_inv_sqrt_one_sub {a : ℝ} (ha : a ≤ 1) (F : ℝ → ℝ) :
    (∫ y in a..(1 : ℝ), F y * (1 / Real.sqrt (1 - y))) =
      2 * ∫ u in (0 : ℝ)..(Real.sqrt (1 - a)), F (1 - u ^ 2) := by
  set U := Real.sqrt (1 - a)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hφ_cont : ContinuousOn (fun u : ℝ ↦ 1 - u ^ 2) [[(0 : ℝ), U]] :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  have hφ_deriv : ∀ u ∈ Ioo (min (0 : ℝ) U) (max (0 : ℝ) U),
      HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := fun u _ ↦ by
    simpa [neg_mul] using (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
  have hφ_nonpos : ∀ u ∈ Ioo (min (0 : ℝ) U) (max (0 : ℝ) U), -2 * u ≤ 0 := by
    intro u hu
    rw [min_eq_left hU] at hu
    linarith [hu.1]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun y ↦ F y * (1 / Real.sqrt (1 - y))) hφ_cont hφ_deriv hφ_nonpos
  have hφ0 : (1 : ℝ) - (0 : ℝ) ^ 2 = 1 := by norm_num
  have hφU : (1 : ℝ) - U ^ 2 = a := by
    rw [Real.sq_sqrt (sub_nonneg.2 ha)]
    ring
  rw [hφ0, hφU, intervalIntegral.integral_symm a 1] at hsub
  have hlhs : (∫ u in (0 : ℝ)..U,
      ((fun y ↦ F y * (1 / Real.sqrt (1 - y))) ∘ fun t ↦ 1 - t ^ 2) u * (-2 * u)) =
      -(2 * ∫ u in (0 : ℝ)..U, F (1 - u ^ 2)) := by
    rw [intervalIntegral.integral_of_le hU, intervalIntegral.integral_of_le hU]
    have hcongr : ∫ u in Ioc (0 : ℝ) U,
        ((fun y ↦ F y * (1 / Real.sqrt (1 - y))) ∘ fun t ↦ 1 - t ^ 2) u * (-2 * u) =
        ∫ u in Ioc (0 : ℝ) U, (-2 : ℝ) * F (1 - u ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu_pos : 0 < u := hu.1
      simp only [Function.comp_apply, sub_sub_cancel, Real.sqrt_sq hu_pos.le]
      field_simp [hu_pos.ne']
    rw [hcongr, MeasureTheory.integral_const_mul]
    ring
  linarith

/-- The integral `1 / √(θ + b) * ∫_{θ/(θ+b)}^1 (s^2 y / (1 + s^2 y^2)^(5/4)) * (1 / √(1 - y)) dy`
from Proposition 4.1 and Theorem 2. -/
def thresholdIntegral (θ b s : ℝ) : ℝ :=
  (1 / Real.sqrt (θ + b)) *
    ∫ y in (θ / (θ + b))..(1 : ℝ),
      (s ^ 2 * y / (1 + s ^ 2 * y ^ 2) ^ (5 / 4 : ℝ)) * (1 / Real.sqrt (1 - y))

/-- Definitional formula for `Papers.arxiv_2610_34447.thresholdIntegral`. -/
theorem thresholdIntegral_def (θ b s : ℝ) :
    thresholdIntegral θ b s =
      (1 / Real.sqrt (θ + b)) *
        ∫ y in (θ / (θ + b))..(1 : ℝ),
          (s ^ 2 * y / (1 + s ^ 2 * y ^ 2) ^ (5 / 4 : ℝ)) * (1 / Real.sqrt (1 - y)) := by
  rw [thresholdIntegral]

/-- The improved nonexistence threshold `h_* = sup_{b, s > 0} thresholdIntegral θ b s`
(`AltCaffarelliElastica.tex`, Theorem 2 and Corollary 4.2 ). -/
def improvedThreshold (θ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ thresholdIntegral θ p.1 p.2) '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))

/-- Definitional formula for `Papers.arxiv_2610_34447.improvedThreshold`. -/
theorem improvedThreshold_def (θ : ℝ) :
    improvedThreshold θ =
      sSup ((fun p : ℝ × ℝ ↦ thresholdIntegral θ p.1 p.2) '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  rw [improvedThreshold]

/-- Change of variables `y = 1 - u ^ 2` expressing `thresholdIntegral θ b s` as an integral with a
continuous integrand on `[0, √(b / (θ + b))]`. -/
theorem thresholdIntegral_eq_u_sub {θ b s : ℝ} (hθ : 0 < θ) (hb : 0 < b) :
    thresholdIntegral θ b s =
      (2 / Real.sqrt (θ + b)) *
        ∫ u in (0 : ℝ)..(Real.sqrt (b / (θ + b))),
          s ^ 2 * (1 - u ^ 2) / (1 + s ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ) := by
  have hsum : 0 < θ + b := add_pos hθ hb
  have ha : θ / (θ + b) ≤ 1 := (div_le_one hsum).2 (by linarith)
  have hsub1 : 1 - θ / (θ + b) = b / (θ + b) := by
    field_simp [hsum.ne']
    ring
  rw [thresholdIntegral_def,
    integral_mul_inv_sqrt_one_sub ha (fun y ↦ s ^ 2 * y / (1 + s ^ 2 * y ^ 2) ^ (5 / 4 : ℝ)),
    hsub1]
  ring

private lemma continuous_uIntegrand (s : ℝ) :
    Continuous (fun u : ℝ ↦ s ^ 2 * (1 - u ^ 2) / (1 + s ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ)) := by
  have h1 : Continuous (fun u : ℝ ↦ 1 - u ^ 2) := continuous_const.sub (continuous_pow 2)
  have hnum : Continuous (fun u : ℝ ↦ s ^ 2 * (1 - u ^ 2)) := continuous_const.mul h1
  have hbase : Continuous (fun u : ℝ ↦ 1 + s ^ 2 * (1 - u ^ 2) ^ 2) :=
    continuous_const.add (continuous_const.mul (h1.pow 2))
  have hden : Continuous (fun u : ℝ ↦ (1 + s ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ)) :=
    hbase.rpow_const fun _ ↦ Or.inl (by positivity)
  exact hnum.div hden fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Strict positivity of `thresholdIntegral θ b s` for `θ, b, s > 0`. -/
theorem thresholdIntegral_pos {θ b s : ℝ} (hθ : 0 < θ) (hb : 0 < b) (hs : 0 < s) :
    0 < thresholdIntegral θ b s := by
  rw [thresholdIntegral_eq_u_sub hθ hb]
  have hsum : 0 < θ + b := add_pos hθ hb
  have hU_pos : 0 < Real.sqrt (b / (θ + b)) := Real.sqrt_pos.2 (div_pos hb hsum)
  have hpref : 0 < 2 / Real.sqrt (θ + b) := div_pos zero_lt_two (Real.sqrt_pos.2 hsum)
  have hpos_on : ∀ u ∈ Icc (0 : ℝ) (Real.sqrt (b / (θ + b))),
      0 < s ^ 2 * (1 - u ^ 2) / (1 + s ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ) := by
    intro u hu
    have hu_sq : u ^ 2 ≤ b / (θ + b) := by
      calc
        u ^ 2 ≤ Real.sqrt (b / (θ + b)) ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
        _ = b / (θ + b) := Real.sq_sqrt (div_pos hb hsum).le
    have h1u : 0 < 1 - u ^ 2 := by
      have hlt : b / (θ + b) < 1 := (div_lt_one hsum).2 (by linarith)
      linarith
    exact div_pos (mul_pos (sq_pos_of_pos hs) h1u) (Real.rpow_pos_of_pos (by positivity) _)
  have hint : 0 < ∫ u in (0 : ℝ)..(Real.sqrt (b / (θ + b))),
      s ^ 2 * (1 - u ^ 2) / (1 + s ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ) :=
    intervalIntegral.integral_pos hU_pos (continuous_uIntegrand s).continuousOn
      (fun u hu ↦ (hpos_on u (Ioc_subset_Icc_self hu)).le)
      ⟨0, ⟨le_rfl, hU_pos.le⟩, hpos_on 0 ⟨le_rfl, hU_pos.le⟩⟩
  exact mul_pos hpref hint

/-! ### Proposition 4.3: upper bound via `2 r / cosh r` -/

/-- Exact evaluation `∫_0^U 1 / (1 - u ^ 2) du = (1 / 2) * log ((1 + U) / (1 - U))` for
`U ∈ [0, 1)`. -/
private lemma integral_inv_one_sub_sq {U : ℝ} (hU0 : 0 ≤ U) (hU1 : U < 1) :
    (∫ u in (0 : ℝ)..U, (1 : ℝ) / (1 - u ^ 2)) = (1 / 2 : ℝ) * Real.log ((1 + U) / (1 - U)) := by
  let F : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (Real.log (1 + u) - Real.log (1 - u))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) U, HasDerivAt F ((1 : ℝ) / (1 - u ^ 2)) u := by
    intro u hu
    rw [uIcc_of_le hU0] at hu
    have h1p : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    have h1m : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + u)) u := by
      have h := ((hasDerivAt_id u).const_add (1 : ℝ)).log h1p
      simpa using h
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - u)) u := by
      have h := ((hasDerivAt_id u).const_sub (1 : ℝ)).log h1m
      simpa using h
    have hd := (hd1.sub hd2).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    have hne : (1 : ℝ) - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    field_simp [h1p, h1m, hne]
    ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / (1 - u ^ 2)) (uIcc (0 : ℝ) U) := by
    rw [uIcc_of_le hU0]
    refine continuousOn_const.div (continuous_const.sub (continuous_pow 2)).continuousOn ?_
    intro u hu
    nlinarith [hu.1, hu.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  rw [hftc]
  simp only [F, add_zero, sub_zero, Real.log_one, sub_self, mul_zero, sub_zero]
  rw [Real.log_div (by linarith : (1 : ℝ) + U ≠ 0) (by linarith : (1 : ℝ) - U ≠ 0)]

private lemma sqrt_div_add_lt_one {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) :
    Real.sqrt (b / (θ + b)) < 1 := by
  rw [Real.sqrt_lt' zero_lt_one]
  norm_num
  exact (div_lt_one (add_pos hθ hb)).2 (by linarith)

/-- Exact evaluation `(2 / √(θ + b)) * ∫_0^{√(b/(θ+b))} 1/(1 - u^2) du = (1 / √θ) * (2 r / cosh r)`
with `r = arsinh (√(b / θ))`. -/
private lemma two_div_sqrt_mul_integral_inv_one_sub_sq {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) :
    (2 / Real.sqrt (θ + b)) * (∫ u in (0 : ℝ)..(Real.sqrt (b / (θ + b))), (1 : ℝ) / (1 - u ^ 2)) =
      (1 / Real.sqrt θ) *
        (2 * Real.arsinh (Real.sqrt (b / θ)) / Real.cosh (Real.arsinh (Real.sqrt (b / θ)))) := by
  have hsum : 0 < θ + b := add_pos hθ hb
  set U := Real.sqrt (b / (θ + b))
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hU1 : U < 1 := sqrt_div_add_lt_one hθ hb
  rw [integral_inv_one_sub_sq hU0 hU1]
  set x := Real.sqrt (b / θ)
  have hx_sq : x ^ 2 = b / θ := Real.sq_sqrt (div_pos hb hθ).le
  have h1x_eq : 1 + x ^ 2 = (θ + b) / θ := by
    rw [hx_sq]
    field_simp [hθ.ne']
  have hsqrt_1x : Real.sqrt (1 + x ^ 2) = Real.sqrt (θ + b) / Real.sqrt θ := by
    rw [h1x_eq, Real.sqrt_div hsum.le]
  have hU_eq : U = Real.sqrt b / Real.sqrt (θ + b) := Real.sqrt_div hb.le (θ + b)
  have hx_eq : x = Real.sqrt b / Real.sqrt θ := Real.sqrt_div hb.le θ
  have hfrac : (1 + U) / (1 - U) = (x + Real.sqrt (1 + x ^ 2)) ^ 2 := by
    have hst_pos : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
    have hss_pos : 0 < Real.sqrt (θ + b) := Real.sqrt_pos.2 hsum
    have hdiff : Real.sqrt (θ + b) ^ 2 - Real.sqrt b ^ 2 = Real.sqrt θ ^ 2 := by
      rw [Real.sq_sqrt hsum.le, Real.sq_sqrt hb.le, Real.sq_sqrt hθ.le]
      ring
    have hsub_ne : Real.sqrt (θ + b) - Real.sqrt b ≠ 0 := by
      have : Real.sqrt b < Real.sqrt (θ + b) := Real.sqrt_lt_sqrt hb.le (by linarith)
      linarith
    rw [hU_eq, hsqrt_1x, hx_eq]
    field_simp [hss_pos.ne', hst_pos.ne', hsub_ne]
    rw [← hdiff]
    ring
  have hlog : Real.log ((1 + U) / (1 - U)) = 2 * Real.arsinh x := by
    rw [hfrac, Real.log_pow, Nat.cast_ofNat, Real.arsinh]
  rw [hlog, Real.cosh_arsinh, hsqrt_1x]
  have hst_ne : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.2 hθ).ne'
  have hss_ne : Real.sqrt (θ + b) ≠ 0 := (Real.sqrt_pos.2 hsum).ne'
  field_simp [hst_ne, hss_ne]

/-- Pointwise bound in Proposition 4.3: for every `θ, b, s > 0`,
`thresholdIntegral θ b s ≤ (1 / √θ) * (2 r / cosh r)` where `r = arsinh (√(b / θ)) > 0`. -/
private lemma thresholdIntegral_le_inv_sqrt_mul_two_mul_div_cosh
    {θ b s : ℝ} (hθ : 0 < θ) (hb : 0 < b) (hs : 0 < s) :
    thresholdIntegral θ b s ≤
      (1 / Real.sqrt θ) *
        (2 * Real.arsinh (Real.sqrt (b / θ)) / Real.cosh (Real.arsinh (Real.sqrt (b / θ)))) := by
  set U := Real.sqrt (b / (θ + b))
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hU1 : U < 1 := sqrt_div_add_lt_one hθ hb
  rw [thresholdIntegral_eq_u_sub hθ hb, ← two_div_sqrt_mul_integral_inv_one_sub_sq hθ hb]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / (1 - u ^ 2)) (Icc 0 U) := by
    refine continuousOn_const.div (continuous_const.sub (continuous_pow 2)).continuousOn ?_
    intro u hu
    nlinarith [hu.1, hu.2]
  refine intervalIntegral.integral_mono_on hU0
    ((continuous_uIntegrand s).continuousOn.intervalIntegrable_of_Icc hU0)
    (hcont_rhs.intervalIntegrable_of_Icc hU0) ?_
  intro u hu
  have hy_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  set y := 1 - u ^ 2
  have h1sy : (1 : ℝ) ≤ 1 + s ^ 2 * y ^ 2 := by
    have : 0 ≤ s ^ 2 * y ^ 2 := by positivity
    linarith
  have hrpow : 1 + s ^ 2 * y ^ 2 ≤ (1 + s ^ 2 * y ^ 2) ^ (5 / 4 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1sy (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hden : s ^ 2 * y ^ 2 ≤ (1 + s ^ 2 * y ^ 2) ^ (5 / 4 : ℝ) := by linarith
  have hsy2_pos : 0 < s ^ 2 * y ^ 2 := mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos hy_pos)
  calc
    s ^ 2 * y / (1 + s ^ 2 * y ^ 2) ^ (5 / 4 : ℝ)
      ≤ s ^ 2 * y / (s ^ 2 * y ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hsy2_pos hden
    _ = 1 / y := by field_simp [hs.ne', hy_pos.ne']

/-- Boundedness above of `{ 2 * r / cosh r | r > 0 }` (bounded above by `4`). -/
theorem bddAbove_two_mul_div_cosh_image :
    BddAbove ((fun r : ℝ ↦ 2 * r / Real.cosh r) '' Ioi (0 : ℝ)) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hcosh_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hexp_ge : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
  have hexp_neg : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hcosh_gt : r / 2 < Real.cosh r := by
    rw [Real.cosh_eq]
    linarith
  rw [div_le_iff₀ hcosh_pos]
  linarith

/-- Boundedness above of `{ thresholdIntegral θ b s | b > 0, s > 0 }` for `θ > 0`. -/
theorem bddAbove_thresholdIntegral_image {θ : ℝ} (hθ : 0 < θ) :
    BddAbove ((fun p : ℝ × ℝ ↦ thresholdIntegral θ p.1 p.2) '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  refine ⟨(1 / Real.sqrt θ) * sSup ((fun r : ℝ ↦ 2 * r / Real.cosh r) '' Ioi (0 : ℝ)), ?_⟩
  rintro _ ⟨⟨b, s⟩, ⟨hb, hs⟩, rfl⟩
  have hr_pos : 0 < Real.arsinh (Real.sqrt (b / θ)) :=
    Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 (div_pos hb hθ))
  have hle_sup : 2 * Real.arsinh (Real.sqrt (b / θ)) /
      Real.cosh (Real.arsinh (Real.sqrt (b / θ))) ≤
      sSup ((fun r : ℝ ↦ 2 * r / Real.cosh r) '' Ioi (0 : ℝ)) :=
    le_csSup bddAbove_two_mul_div_cosh_image ⟨Real.arsinh (Real.sqrt (b / θ)), hr_pos, rfl⟩
  exact (thresholdIntegral_le_inv_sqrt_mul_two_mul_div_cosh hθ hb hs).trans
    (mul_le_mul_of_nonneg_left hle_sup (div_nonneg zero_le_one (Real.sqrt_nonneg _)))

/-- For every `θ, b, s > 0`, `thresholdIntegral θ b s ≤ improvedThreshold θ`. -/
theorem thresholdIntegral_le_improvedThreshold {θ b s : ℝ}
    (hθ : 0 < θ) (hb : 0 < b) (hs : 0 < s) :
    thresholdIntegral θ b s ≤ improvedThreshold θ :=
  le_csSup (bddAbove_thresholdIntegral_image hθ) ⟨(b, s), ⟨hb, hs⟩, rfl⟩

/-- Strict positivity `0 < improvedThreshold θ` for `θ > 0`. -/
theorem improvedThreshold_pos {θ : ℝ} (hθ : 0 < θ) : 0 < improvedThreshold θ :=
  (thresholdIntegral_pos hθ zero_lt_one zero_lt_one).trans_le
    (thresholdIntegral_le_improvedThreshold hθ zero_lt_one zero_lt_one)

/-- Proposition 4.3 (, `AltCaffarelliElastica.tex`):
`h_* ≤ (1 / √θ) * sup_{r > 0} (2 r / cosh r)` for every `θ > 0`. -/
theorem improvedThreshold_le_inv_sqrt_mul_sup_two_mul_div_cosh {θ : ℝ} (hθ : 0 < θ) :
    improvedThreshold θ ≤
      (1 / Real.sqrt θ) * sSup ((fun r : ℝ ↦ 2 * r / Real.cosh r) '' Ioi (0 : ℝ)) := by
  rw [improvedThreshold_def]
  refine csSup_le ⟨thresholdIntegral θ 1 1, ⟨(1, 1), ⟨zero_lt_one, zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨b, s⟩, ⟨hb, hs⟩, rfl⟩
  have hr_pos : 0 < Real.arsinh (Real.sqrt (b / θ)) :=
    Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 (div_pos hb hθ))
  have hle_sup : 2 * Real.arsinh (Real.sqrt (b / θ)) /
      Real.cosh (Real.arsinh (Real.sqrt (b / θ))) ≤
      sSup ((fun r : ℝ ↦ 2 * r / Real.cosh r) '' Ioi (0 : ℝ)) :=
    le_csSup bddAbove_two_mul_div_cosh_image ⟨Real.arsinh (Real.sqrt (b / θ)), hr_pos, rfl⟩
  exact (thresholdIntegral_le_inv_sqrt_mul_two_mul_div_cosh hθ hb hs).trans
    (mul_le_mul_of_nonneg_left hle_sup (div_nonneg zero_le_one (Real.sqrt_nonneg _)))

/-! ### Remark 4.4: unique positive maximizer of `2 r / cosh r` -/

private lemma hasDerivAt_two_mul_div_cosh (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * t / Real.cosh t)
      (2 * (Real.cosh r - r * Real.sinh r) / Real.cosh r ^ 2) r := by
  have hd_num : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  have hd := hd_num.div (Real.hasDerivAt_cosh r) (Real.cosh_pos r).ne'
  refine hd.congr_deriv ?_
  ring

private lemma hasDerivAt_cosh_sub_mul_sinh (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh t - t * Real.sinh t) (-r * Real.cosh r) r := by
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t * Real.sinh t) (Real.sinh r + r * Real.cosh r) r := by
    have hp := (hasDerivAt_id r).fun_mul (Real.hasDerivAt_sinh r)
    refine hp.congr_deriv ?_
    simp only [id_eq]
    ring
  have hd := (Real.hasDerivAt_cosh r).sub hd_prod
  refine hd.congr_deriv ?_
  ring

private lemma strictAntiOn_cosh_sub_mul_sinh :
    StrictAntiOn (fun r : ℝ ↦ Real.cosh r - r * Real.sinh r) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (Real.continuous_cosh.sub (continuous_id.mul Real.continuous_sinh)).continuousOn ?_
  intro r hr
  rw [interior_Ici] at hr
  rw [(hasDerivAt_cosh_sub_mul_sinh r).deriv]
  have hpos : 0 < r * Real.cosh r := mul_pos hr (Real.cosh_pos r)
  linarith

/-- Remark 4.4 (, `AltCaffarelliElastica.tex`): the function `r ↦ 2 r / cosh r`
attains its maximum on `(0, ∞)` at a unique point `r_* > 0`. -/
theorem existsUnique_max_two_mul_div_cosh :
    ∃! rStar : ℝ, 0 < rStar ∧
      ∀ r > 0, 2 * r / Real.cosh r ≤ 2 * rStar / Real.cosh rStar := by
  let e : ℝ → ℝ := fun r ↦ Real.cosh r - r * Real.sinh r
  let h : ℝ → ℝ := fun r ↦ 2 * r / Real.cosh r
  have he_cont : Continuous e := Real.continuous_cosh.sub (continuous_id.mul Real.continuous_sinh)
  have hh_cont : Continuous h :=
    (continuous_const.mul continuous_id).div Real.continuous_cosh fun r ↦ (Real.cosh_pos r).ne'
  have he0 : e 0 = 1 := by simp [e]
  have he2 : e 2 < 0 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [h2]
      nlinarith
    have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp2
    have hval : e 2 = (3 * Real.exp (-2) - Real.exp 2) / 2 := by
      simp only [e, Real.cosh_eq, Real.sinh_eq]
      ring
    linarith
  have hzero_mem : (0 : ℝ) ∈ Icc (e 2) (e 0) := ⟨he2.le, by linarith⟩
  obtain ⟨rStar, hrStar_Icc, hrStar_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) he_cont.continuousOn hzero_mem
  have hrStar_pos : 0 < rStar := by
    rcases eq_or_lt_of_le hrStar_Icc.1 with h0 | hpos
    · exfalso
      rw [← h0, he0] at hrStar_eq
      norm_num at hrStar_eq
    · exact hpos
  have hh_mono : StrictMonoOn h (Icc 0 rStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 rStar) hh_cont.continuousOn ?_
    intro r hr
    rw [interior_Icc] at hr
    rw [(hasDerivAt_two_mul_div_cosh r).deriv]
    have he_pos : 0 < e r := by
      have hgt : e rStar < e r :=
        strictAntiOn_cosh_sub_mul_sinh hr.1.le hrStar_pos.le hr.2
      linarith
    exact div_pos (by linarith) (sq_pos_of_pos (Real.cosh_pos r))
  have hh_anti : StrictAntiOn h (Ici rStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici rStar) hh_cont.continuousOn ?_
    intro r hr
    rw [interior_Ici] at hr
    rw [(hasDerivAt_two_mul_div_cosh r).deriv]
    have he_neg : e r < 0 := by
      have hlt : e r < e rStar :=
        strictAntiOn_cosh_sub_mul_sinh hrStar_pos.le (hrStar_pos.trans hr).le hr
      linarith
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (Real.cosh_pos r))
  refine ⟨rStar, ⟨hrStar_pos, ?_⟩, ?_⟩
  · intro r hr
    rcases le_total r rStar with hle | hge
    · exact hh_mono.monotoneOn ⟨hr.le, hle⟩ ⟨hrStar_pos.le, le_rfl⟩ hle
    · exact hh_anti.antitoneOn le_rfl hge hge
  · rintro r' ⟨hr'_pos, hr'_max⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstrict : h r' < h rStar :=
        hh_mono ⟨hr'_pos.le, hlt.le⟩ ⟨hrStar_pos.le, le_rfl⟩ hlt
      linarith [hr'_max rStar hrStar_pos]
    · have hstrict : h r' < h rStar := hh_anti le_rfl hgt.le hgt
      linarith [hr'_max rStar hrStar_pos]

/-- When `rStar > 0` maximizes `r ↦ 2 r / cosh r` on `(0, ∞)`, the supremum equals
`2 * rStar / cosh rStar` (Remark 4.4, ). -/
theorem sSup_two_mul_div_cosh_eq_of_isMax {rStar : ℝ} (hrStar : 0 < rStar)
    (hmax : ∀ r > 0, 2 * r / Real.cosh r ≤ 2 * rStar / Real.cosh rStar) :
    sSup ((fun r : ℝ ↦ 2 * r / Real.cosh r) '' Ioi (0 : ℝ)) =
      2 * rStar / Real.cosh rStar := by
  refine le_antisymm ?_ (le_csSup bddAbove_two_mul_div_cosh_image ⟨rStar, hrStar, rfl⟩)
  refine csSup_le ⟨2 * rStar / Real.cosh rStar, ⟨rStar, hrStar, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hmax r hr

/-! ### Lemma 4.6: `c₀ ^ 2 < 6` -/

/-- Trigonometric representation `c₀ = 2 * ∫_0^{π/2} √(cos t) dt` via `s = tan t`
(`AltCaffarelliElastica.tex`, proof of Lemma 4.6 ). -/
theorem c0_eq_two_mul_integral_sqrt_cos :
    c0 = 2 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos t) := by
  have h_eq_T : ∀ T ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (∫ t in (0 : ℝ)..T, Real.sqrt (Real.cos t)) = auxG (Real.tan T) := by
    intro T hT
    have hT0 : 0 ≤ T := hT.1.le
    have hcos_pos : ∀ t ∈ uIcc (0 : ℝ) T, 0 < Real.cos t := by
      intro t ht
      rw [uIcc_of_le hT0] at ht
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], lt_of_le_of_lt ht.2 hT.2⟩
    have htan_deriv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := fun t ht ↦
      Real.hasDerivAt_tan (hcos_pos t ht).ne'
    have hsec_cont : ContinuousOn (fun t : ℝ ↦ 1 / Real.cos t ^ 2) (uIcc (0 : ℝ) T) :=
      continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (hcos_pos t ht).ne'
    have hg_cont : Continuous (fun s : ℝ ↦ (1 + s ^ 2) ^ (-(5 / 4 : ℝ))) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun s ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + s ^ 2))
    have hsub := intervalIntegral.integral_comp_mul_deriv htan_deriv hsec_cont hg_cont
    rw [Real.tan_zero, ← auxG_def] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hc : 0 < Real.cos t := hcos_pos t ht
    have h1tan : 1 + Real.tan t ^ 2 = (Real.cos t ^ 2)⁻¹ := by
      have h := Real.one_add_tan_sq_mul_cos_sq_eq_one hc.ne'
      exact eq_inv_of_mul_eq_one_left h
    simp only [Function.comp_apply, h1tan]
    have hinv_pow : (Real.cos t ^ 2)⁻¹ = (Real.cos t) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hc.le, Real.rpow_two]
    rw [hinv_pow, ← Real.rpow_mul hc.le]
    have hsec_eq : 1 / Real.cos t ^ 2 = (Real.cos t) ^ (-2 : ℝ) := by
      rw [one_div, Real.rpow_neg hc.le, Real.rpow_two]
    rw [hsec_eq, ← Real.rpow_add hc, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hcont_lhs : Continuous (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.sqrt (Real.cos t)) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (Real.continuous_sqrt.comp Real.continuous_cos).intervalIntegrable a b) 0
  have ht_lhs : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.sqrt (Real.cos t))
      (𝓝[<] (Real.pi / 2)) (𝓝 (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos t))) :=
    (hcont_lhs.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have ht_rhs : Tendsto (fun T : ℝ ↦ auxG (Real.tan T)) (𝓝[<] (Real.pi / 2)) (𝓝 (c0 / 2)) :=
    tendsto_auxG_atTop.comp Real.tendsto_tan_pi_div_two
  have hev : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.sqrt (Real.cos t)) =ᶠ[𝓝[<] (Real.pi / 2)]
      fun T : ℝ ↦ auxG (Real.tan T) := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with T hT
    exact h_eq_T T hT
  have heq : (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos t)) = c0 / 2 :=
    tendsto_nhds_unique ht_lhs (ht_rhs.congr' hev.symm)
  linarith

/-- Degree-3 Taylor upper bound `√(1 - x) ≤ 1 - x / 2 - x ^ 2 / 8 - x ^ 3 / 16` for `x ∈ [0, 1]`. -/
private lemma sqrt_one_sub_le_poly {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 - x ^ 2 / 8 - x ^ 3 / 16 := by
  have hP_nonneg : 0 ≤ 1 - x / 2 - x ^ 2 / 8 - x ^ 3 / 16 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx3 : x ^ 3 ≤ 1 := by nlinarith
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨hP_nonneg, ?_⟩
  have hdiff : (1 - x / 2 - x ^ 2 / 8 - x ^ 3 / 16) ^ 2 - (1 - x) =
      5 / 64 * x ^ 4 + 1 / 64 * x ^ 5 + 1 / 256 * x ^ 6 := by ring
  have hnn : 0 ≤ 5 / 64 * x ^ 4 + 1 / 64 * x ^ 5 + 1 / 256 * x ^ 6 := by positivity
  linarith

/-- Lemma 4.6 (, `AltCaffarelliElastica.tex`): `c₀ ^ 2 < 6`. -/
theorem c0_sq_lt_six : c0 ^ 2 < 6 := by
  let F : ℝ → ℝ := fun t ↦
    5 / 32 * t + Real.sin t - 5 / 32 * Real.sin t * Real.cos t - 1 / 48 * Real.sin t ^ 3
  let g : ℝ → ℝ := fun t ↦
    (5 + 15 * Real.cos t - 5 * Real.cos t ^ 2 + Real.cos t ^ 3) / 16
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (g t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ 5 / 32 * x) (5 / 32) t := by
      simpa using (hasDerivAt_id t).const_mul (5 / 32 : ℝ)
    have h2 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h3 : HasDerivAt (fun x : ℝ ↦ 5 / 32 * Real.sin x * Real.cos x)
        (5 / 32 * (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t))) t := by
      have hp := (h2.const_mul (5 / 32 : ℝ)).mul (Real.hasDerivAt_cos t)
      refine hp.congr_deriv ?_
      ring
    have h4 : HasDerivAt (fun x : ℝ ↦ 1 / 48 * Real.sin x ^ 3)
        (1 / 16 * Real.sin t ^ 2 * Real.cos t) t := by
      have hp := (h2.pow 3).const_mul (1 / 48 : ℝ)
      refine hp.congr_deriv ?_
      ring
    have htot := ((h1.add h2).sub h3).sub h4
    refine htot.congr_deriv ?_
    have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
    have hneg : Real.sin t * -Real.sin t = -(Real.sin t ^ 2) := by ring
    dsimp only [g]
    rw [hneg, hsc]
    ring
  have hpoint : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), Real.sqrt (Real.cos t) ≤ g t := by
    intro t ht
    have hcos_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    have hcos_eq : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      have hsc := Real.cos_sq' (t / 2)
      have h2t : 2 * (t / 2) = t := by ring
      rw [h2t] at h
      linarith
    set x := 2 * Real.sin (t / 2) ^ 2
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by linarith
    have hle := sqrt_one_sub_le_poly hx0 hx1
    rw [← hcos_eq] at hle
    have hge : 1 - x / 2 - x ^ 2 / 8 - x ^ 3 / 16 = g t := by
      dsimp only [g]
      have hx_eq : x = 1 - Real.cos t := by linarith
      rw [hx_eq]
      ring
    linarith
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hint_g : (∫ t in (0 : ℝ)..(Real.pi / 2), g t) = 5 / 64 * Real.pi + 47 / 48 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hg_cont.intervalIntegrable _ _)]
    simp only [F, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
    ring
  have hint_le : (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos t)) ≤
      5 / 64 * Real.pi + 47 / 48 := by
    rw [← hint_g]
    exact intervalIntegral.integral_mono_on hpi2
      ((Real.continuous_sqrt.comp Real.continuous_cos).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) hpoint
  have hc0_le : c0 ≤ 5 / 32 * Real.pi + 47 / 24 := by
    rw [c0_eq_two_mul_integral_sqrt_cos]
    linarith
  have hpi_lt : Real.pi < 22 / 7 := lt_trans Real.pi_lt_d4 (by norm_num)
  have hc0_lt : c0 < 823 / 336 := by linarith
  have hc0_pos : 0 < c0 := c0_pos
  nlinarith

/-! ### Lemma 4.5 and Theorem 2 strict improvement -/

/-- Verification that `α := 4 * (√13 - 3 * log ((3 + √13) / 2)) > 0` via the degree-5 Taylor lower
bound of `exp (√13 / 3)`. -/
private lemma alpha_pos :
    0 < 4 * (Real.sqrt 13 - 3 * Real.log ((3 + Real.sqrt 13) / 2)) := by
  have h13_pos : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  have h13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have harg_pos : 0 < (3 + Real.sqrt 13) / 2 := by positivity
  have hlog_lt : Real.log ((3 + Real.sqrt 13) / 2) < Real.sqrt 13 / 3 := by
    rw [Real.log_lt_iff_lt_exp harg_pos]
    have htaylor := Real.sum_le_exp_of_nonneg (div_nonneg h13_pos.le (by norm_num : (0 : ℝ) ≤ 3)) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at htaylor
    norm_num [Nat.factorial] at htaylor
    have hpow2 : Real.sqrt 13 ^ 2 = 13 := h13_sq
    have hpow3 : Real.sqrt 13 ^ 3 = 13 * Real.sqrt 13 := by
      calc
        Real.sqrt 13 ^ 3 = Real.sqrt 13 ^ 2 * Real.sqrt 13 := by ring
        _ = 13 * Real.sqrt 13 := by rw [hpow2]
    have hpow4 : Real.sqrt 13 ^ 4 = 169 := by
      calc
        Real.sqrt 13 ^ 4 = (Real.sqrt 13 ^ 2) ^ 2 := by ring
        _ = 169 := by rw [hpow2]; norm_num
    have hpow5 : Real.sqrt 13 ^ 5 = 169 * Real.sqrt 13 := by
      calc
        Real.sqrt 13 ^ 5 = Real.sqrt 13 ^ 4 * Real.sqrt 13 := by ring
        _ = 169 * Real.sqrt 13 := by rw [hpow4]
    have hp2 : (Real.sqrt 13 / 3) ^ 2 = 13 / 9 := by rw [div_pow, hpow2]; norm_num
    have hp3 : (Real.sqrt 13 / 3) ^ 3 = 13 * Real.sqrt 13 / 27 := by
      rw [div_pow, hpow3]; norm_num
    have hp4 : (Real.sqrt 13 / 3) ^ 4 = 169 / 81 := by rw [div_pow, hpow4]; norm_num
    have hp5 : (Real.sqrt 13 / 3) ^ 5 = 169 * Real.sqrt 13 / 243 := by
      rw [div_pow, hpow5]; norm_num
    rw [hp2, hp3, hp4, hp5] at htaylor
    have hnum : 2351 * Real.sqrt 13 < 9015 := by nlinarith
    linarith
  linarith

/-- Lemma 4.5 (, `AltCaffarelliElastica.tex`):
`sup_{r > 0} (2 r / cosh r) < 8 / c₀ ^ 2`. -/
theorem sup_two_mul_div_cosh_lt_eight_div_c0Sq :
    sSup ((fun r : ℝ ↦ 2 * r / Real.cosh r) '' Ioi (0 : ℝ)) < 8 / c0 ^ 2 := by
  let f : ℝ → ℝ := fun r ↦ 8 * Real.cosh r - 2 * c0 ^ 2 * r
  let r0 : ℝ := Real.arsinh (c0 ^ 2 / 4)
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (8 * Real.sinh r - 2 * c0 ^ 2) r := fun r ↦ by
    have h1 := (Real.hasDerivAt_cosh r).const_mul (8 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * c0 ^ 2 * t) (2 * c0 ^ 2) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * c0 ^ 2)
    exact h1.sub h2
  have hf_cont : Continuous f :=
    (continuous_const.mul Real.continuous_cosh).sub (continuous_const.mul continuous_id)
  have hsinh_r0 : Real.sinh r0 = c0 ^ 2 / 4 := Real.sinh_arsinh (c0 ^ 2 / 4)
  have hf_anti : AntitoneOn f (Iic r0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic r0) hf_cont.continuousOn
      (fun r _ ↦ (hf_deriv r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Iic] at hr
    rw [(hf_deriv r).deriv]
    have hlt : Real.sinh r < Real.sinh r0 := Real.sinh_strictMono hr
    linarith
  have hf_mono : MonotoneOn f (Ici r0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici r0) hf_cont.continuousOn
      (fun r _ ↦ (hf_deriv r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Ici] at hr
    rw [(hf_deriv r).deriv]
    have hgt : Real.sinh r0 < Real.sinh r := Real.sinh_strictMono hr
    linarith
  have hf_ge : ∀ r : ℝ, f r0 ≤ f r := by
    intro r
    rcases le_total r r0 with hle | hge
    · exact hf_anti hle le_rfl hle
    · exact hf_mono le_rfl hge hge
  let g : ℝ → ℝ := fun z ↦ 8 * (Real.sqrt (1 + z ^ 2) - z * Real.arsinh z)
  have hfr0 : f r0 = g (c0 ^ 2 / 4) := by
    dsimp only [f, g, r0]
    rw [Real.cosh_arsinh]
    ring
  have hg_deriv : ∀ z : ℝ, HasDerivAt g (-8 * Real.arsinh z) z := by
    intro z
    have h1z : 0 < 1 + z ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 h1z
    have hd_sq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
        (z / Real.sqrt (1 + z ^ 2)) z := by
      have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * z) z := by
        simpa using (hasDerivAt_pow 2 z).const_add (1 : ℝ)
      convert hinner.sqrt h1z.ne' using 1
      field_simp [hsq_pos.ne']
    have hd_prod : HasDerivAt (fun t : ℝ ↦ t * Real.arsinh t)
        (Real.arsinh z + z * (Real.sqrt (1 + z ^ 2))⁻¹) z := by
      have hp := (hasDerivAt_id z).fun_mul (Real.hasDerivAt_arsinh z)
      refine hp.congr_deriv ?_
      simp only [id_eq]
      ring
    have hd := (hd_sq.sub hd_prod).const_mul (8 : ℝ)
    refine hd.congr_deriv ?_
    rw [div_eq_mul_inv]
    ring
  have hg_cont : Continuous g :=
    continuous_const.mul ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).sub
      (continuous_id.mul Real.continuous_arsinh))
  have hg_anti : StrictAntiOn g (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont.continuousOn ?_
    intro z hz
    rw [interior_Ici] at hz
    rw [(hg_deriv z).deriv]
    have hpos : 0 < Real.arsinh z := Real.arsinh_pos_iff.2 hz
    linarith
  have hc0_sq_pos : 0 < c0 ^ 2 := sq_pos_of_pos c0_pos
  have hc0_div_lt : c0 ^ 2 / 4 < 3 / 2 := by linarith [c0_sq_lt_six]
  have hα_eq : g (3 / 2) = 4 * (Real.sqrt 13 - 3 * Real.log ((3 + Real.sqrt 13) / 2)) := by
    dsimp only [g]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h13 : Real.sqrt (1 + (3 / 2 : ℝ) ^ 2) = Real.sqrt 13 / 2 := by
      have h1 : (1 : ℝ) + (3 / 2 : ℝ) ^ 2 = 13 / 4 := by norm_num
      rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 13), hsqrt4]
    have hars : Real.arsinh (3 / 2 : ℝ) = Real.log ((3 + Real.sqrt 13) / 2) := by
      rw [Real.arsinh, h13]
      congr 1
      ring
    rw [h13, hars]
    ring
  set α := 4 * (Real.sqrt 13 - 3 * Real.log ((3 + Real.sqrt 13) / 2))
  have hα_pos : 0 < α := alpha_pos
  have hα_lt : α < f r0 := by
    rw [hfr0, ← hα_eq]
    exact hg_anti (Set.mem_Ici.2 (by positivity)) (by norm_num) hc0_div_lt
  obtain ⟨rStar, ⟨hrStar_pos, hrStar_max⟩, _⟩ := existsUnique_max_two_mul_div_cosh
  rw [sSup_two_mul_div_cosh_eq_of_isMax hrStar_pos hrStar_max]
  have hfrStar : α < 8 * Real.cosh rStar - 2 * c0 ^ 2 * rStar :=
    lt_of_lt_of_le hα_lt (hf_ge rStar)
  have hden_pos : 0 < c0 ^ 2 * Real.cosh rStar := mul_pos hc0_sq_pos (Real.cosh_pos rStar)
  rw [div_lt_div_iff₀ (Real.cosh_pos rStar) hc0_sq_pos]
  linarith

/-- Second sentence of Theorem 2 (, `AltCaffarelliElastica.tex`):
`improvedThreshold θ < (1 / √θ) * (8 / c₀ ^ 2)` for every `θ > 0`. -/
theorem improvedThreshold_lt_inv_sqrt_mul_eight_div_c0Sq {θ : ℝ} (hθ : 0 < θ) :
    improvedThreshold θ < (1 / Real.sqrt θ) * (8 / c0 ^ 2) :=
  (improvedThreshold_le_inv_sqrt_mul_sup_two_mul_div_cosh hθ).trans_lt
    (mul_lt_mul_of_pos_left sup_two_mul_div_cosh_lt_eight_div_c0Sq
      (div_pos zero_lt_one (Real.sqrt_pos.2 hθ)))

/-! ### Sharp strict gap `thresholdIntegral θ b s < improvedThreshold θ` for `0 < b ≤ θ` -/

/-- Elementary weighted AM-GM bound `t ^ 2 / (1 + t ^ 2) ^ (5 / 4) ≤ 4 / 5 ^ (5 / 4)`. -/
private lemma sq_div_one_add_sq_rpow_le (t : ℝ) :
    t ^ 2 / (1 + t ^ 2) ^ (5 / 4 : ℝ) ≤ 4 / (5 : ℝ) ^ (5 / 4 : ℝ) := by
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h1t_pos : (0 : ℝ) < (1 + t ^ 2) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [div_le_div_iff₀ h1t_pos h5_pos]
  have hpow4 : (t ^ 2 * (5 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ (4 * (1 + t ^ 2) ^ (5 / 4 : ℝ)) ^ 4 := by
    have h54 : ((5 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 = 3125 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    have h14 : ((1 + t ^ 2) ^ (5 / 4 : ℝ)) ^ 4 = (1 + t ^ 2) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
      norm_num
    rw [mul_pow, mul_pow, h54, h14]
    set u := t ^ 2
    have hu : 0 ≤ u := sq_nonneg t
    have hfac : 4 ^ 4 * (1 + u) ^ 5 - u ^ 4 * 3125 =
        (u - 4) ^ 2 * (256 * u ^ 3 + 203 * u ^ 2 + 88 * u + 16) := by ring
    have hnn : 0 ≤ (u - 4) ^ 2 * (256 * u ^ 3 + 203 * u ^ 2 + 88 * u + 16) := by positivity
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).1 hpow4

/-- Rational upper bound `Real.arsinh 1 < 15 / 17`. -/
private lemma arsinh_one_lt : Real.arsinh 1 < 15 / 17 := by
  rw [Real.arsinh, Real.log_lt_iff_lt_exp (by positivity)]
  have hsqrt2 : Real.sqrt 2 < 99 / 70 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have htaylor := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 17) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at htaylor
  norm_num [Nat.factorial] at htaylor
  have h12 : (1 : ℝ) + Real.sqrt (1 + 1 ^ 2) < 169 / 70 := by
    have : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
    rw [this]
    linarith
  linarith

/-- Strict upper bound `thresholdIntegral θ b s < (668 / 1000) / √θ` for `0 < b ≤ θ` and `0 < s`. -/
private lemma thresholdIntegral_lt_of_le {θ b s : ℝ}
    (hθ : 0 < θ) (hb0 : 0 < b) (hb : b ≤ θ) (hs : 0 < s) :
    thresholdIntegral θ b s < (668 / 1000 : ℝ) / Real.sqrt θ := by
  set U := Real.sqrt (b / (θ + b))
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hU1 : U < 1 := sqrt_div_add_lt_one hθ hb0
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hstep1 : thresholdIntegral θ b s ≤
      (4 / (5 : ℝ) ^ (5 / 4 : ℝ)) *
        ((2 / Real.sqrt (θ + b)) * ∫ u in (0 : ℝ)..U, (1 : ℝ) / (1 - u ^ 2)) := by
    rw [thresholdIntegral_eq_u_sub hθ hb0]
    have hrhs_eq : (4 / (5 : ℝ) ^ (5 / 4 : ℝ)) *
        ((2 / Real.sqrt (θ + b)) * ∫ u in (0 : ℝ)..U, (1 : ℝ) / (1 - u ^ 2)) =
        (2 / Real.sqrt (θ + b)) *
          ∫ u in (0 : ℝ)..U, (4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * ((1 : ℝ) / (1 - u ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hrhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two (Real.sqrt_nonneg _))
    have hcont_rhs : ContinuousOn
        (fun u : ℝ ↦ (4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * (1 / (1 - u ^ 2))) (Icc 0 U) := by
      refine continuousOn_const.mul
        (continuousOn_const.div (continuous_const.sub (continuous_pow 2)).continuousOn ?_)
      intro u hu
      nlinarith [hu.1, hu.2]
    refine intervalIntegral.integral_mono_on hU0
      ((continuous_uIntegrand s).continuousOn.intervalIntegrable_of_Icc hU0)
      (hcont_rhs.intervalIntegrable_of_Icc hU0) ?_
    intro u hu
    have hy_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    set y := 1 - u ^ 2
    have hbound := sq_div_one_add_sq_rpow_le (s * y)
    have hsy : s ^ 2 * y / (1 + s ^ 2 * y ^ 2) ^ (5 / 4 : ℝ) =
        ((s * y) ^ 2 / (1 + (s * y) ^ 2) ^ (5 / 4 : ℝ)) * (1 / y) := by
      have hsq : (s * y) ^ 2 = s ^ 2 * y ^ 2 := by ring
      rw [hsq]
      field_simp [hy_pos.ne']
    rw [hsy]
    exact mul_le_mul_of_nonneg_right hbound (div_nonneg zero_le_one hy_pos.le)
  rw [two_div_sqrt_mul_integral_inv_one_sub_sq hθ hb0] at hstep1
  set r := Real.arsinh (Real.sqrt (b / θ))
  set r1 := Real.arsinh 1
  have hr_pos : 0 < r := Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 (div_pos hb0 hθ))
  have hr_le : r ≤ r1 := by
    refine Real.arsinh_le_arsinh.2 ?_
    calc
      Real.sqrt (b / θ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ((div_le_one hθ).2 hb)
      _ = 1 := Real.sqrt_one
  have hmono : MonotoneOn (fun t : ℝ ↦ 2 * t / Real.cosh t) (Icc 0 r1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r1)
      ((continuous_const.mul continuous_id).div Real.continuous_cosh
        fun t ↦ (Real.cosh_pos t).ne').continuousOn
      (fun t _ ↦ (hasDerivAt_two_mul_div_cosh t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_two_mul_div_cosh t).deriv]
    have he_r1 : 0 < Real.cosh r1 - r1 * Real.sinh r1 := by
      have hc1 : Real.cosh r1 = Real.sqrt 2 := by
        dsimp only [r1]
        rw [Real.cosh_arsinh]
        norm_num
      have hs1 : Real.sinh r1 = 1 := Real.sinh_arsinh 1
      have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt zero_le_one]
        norm_num
      have hr1_lt' : r1 < 15 / 17 := arsinh_one_lt
      rw [hc1, hs1]
      linarith
    have he_t : Real.cosh r1 - r1 * Real.sinh r1 < Real.cosh t - t * Real.sinh t :=
      strictAntiOn_cosh_sub_mul_sinh ht.1.le (hr_pos.le.trans hr_le) ht.2
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hcosh_le : 2 * r / Real.cosh r ≤ Real.sqrt 2 * r1 := by
    have hle := hmono ⟨hr_pos.le, hr_le⟩ ⟨hr_pos.le.trans hr_le, le_rfl⟩ hr_le
    have hr1_val : 2 * r1 / Real.cosh r1 = Real.sqrt 2 * r1 := by
      have hc1 : Real.cosh r1 = Real.sqrt 2 := by
        dsimp only [r1]
        rw [Real.cosh_arsinh]
        norm_num
      rw [hc1]
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hs2_ne]
      rw [hs2_sq]
      ring
    linarith
  have hconst_lt : (4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * (Real.sqrt 2 * r1) < 668 / 1000 := by
    have h5_gt : (299 / 40 : ℝ) < (5 : ℝ) ^ (5 / 4 : ℝ) := by
      have hpow : (299 / 40 : ℝ) ^ 4 < ((5 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 := by
        have h54 : ((5 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 = 3125 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
          norm_num
        rw [h54]
        norm_num
      exact (pow_lt_pow_iff_left₀ (by norm_num) h5_pos.le (by norm_num : 4 ≠ 0)).1 hpow
    have h4_lt : 4 / (5 : ℝ) ^ (5 / 4 : ℝ) < 160 / 299 := by
      have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by norm_num) h5_gt
      linarith
    have hsqrt2_lt : Real.sqrt 2 < 99 / 70 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hr1_lt : r1 < 15 / 17 := arsinh_one_lt
    have hr1_pos : 0 < r1 := Real.arsinh_pos_iff.2 zero_lt_one
    have hprod1 : Real.sqrt 2 * r1 < (99 / 70) * (15 / 17) :=
      mul_lt_mul'' hsqrt2_lt hr1_lt (Real.sqrt_nonneg _) hr1_pos.le
    have hprod2 : (4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * (Real.sqrt 2 * r1) <
        (160 / 299) * ((99 / 70) * (15 / 17)) :=
      mul_lt_mul'' h4_lt hprod1 (by positivity) (by positivity)
    linarith
  have hst_pos : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hcomb : thresholdIntegral θ b s ≤
      (1 / Real.sqrt θ) * ((4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * (Real.sqrt 2 * r1)) := by
    calc
      thresholdIntegral θ b s
        ≤ (4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * ((1 / Real.sqrt θ) * (2 * r / Real.cosh r)) := hstep1
      _ = (1 / Real.sqrt θ) * ((4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * (2 * r / Real.cosh r)) := by ring
      _ ≤ (1 / Real.sqrt θ) * ((4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * (Real.sqrt 2 * r1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcosh_le (by positivity)) (by positivity)
  have hstrict : (1 / Real.sqrt θ) * ((4 / (5 : ℝ) ^ (5 / 4 : ℝ)) * (Real.sqrt 2 * r1)) <
      (668 / 1000 : ℝ) / Real.sqrt θ := by
    rw [show (668 / 1000 : ℝ) / Real.sqrt θ = (1 / Real.sqrt θ) * (668 / 1000 : ℝ) by ring]
    exact mul_lt_mul_of_pos_left hconst_lt (div_pos zero_lt_one hst_pos)
  exact lt_of_le_of_lt hcomb hstrict

/-- Tangent-line convexity lower bound `(9 * a ^ 4 - 5 * X) / (4 * a ^ 9) ≤ X ^ (-5 / 4)` for
all `X > 0` and `a > 0`. -/
private lemma linear_le_rpow_neg_five_fourths {X a : ℝ} (hX : 0 < X) (ha : 0 < a) :
    (9 * a ^ 4 - 5 * X) / (4 * a ^ 9) ≤ X ^ (-(5 / 4 : ℝ)) := by
  set r := X ^ (1 / 4 : ℝ) / a
  have hX14 : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX _
  have hr_pos : 0 < r := div_pos hX14 ha
  have hX_eq : X = (r * a) ^ 4 := by
    have h1 : r * a = X ^ (1 / 4 : ℝ) := div_mul_cancel₀ _ ha.ne'
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hX.le]
    norm_num
  have hXm54 : X ^ (-(5 / 4 : ℝ)) = 1 / ((r * a) ^ 5) := by
    have h1 : r * a = X ^ (1 / 4 : ℝ) := div_mul_cancel₀ _ ha.ne'
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hX.le, one_div, ← Real.rpow_neg hX.le]
    congr 1
    norm_num
  rw [hXm54, hX_eq, div_le_div_iff₀ (by positivity : 0 < 4 * a ^ 9) (by positivity)]
  have hfac : 1 * (4 * a ^ 9) - (9 * a ^ 4 - 5 * (r * a) ^ 4) * (r * a) ^ 5 =
      a ^ 9 * (r - 1) ^ 2 *
        (5 * r ^ 7 + 10 * r ^ 6 + 15 * r ^ 5 + 20 * r ^ 4 +
          16 * r ^ 3 + 12 * r ^ 2 + 8 * r + 4) := by ring
  have hnn : 0 ≤ a ^ 9 * (r - 1) ^ 2 *
      (5 * r ^ 7 + 10 * r ^ 6 + 15 * r ^ 5 + 20 * r ^ 4 +
        16 * r ^ 3 + 12 * r ^ 2 + 8 * r + 4) := by positivity
  linarith

/-- Exact polynomial antiderivative used for the subinterval lower bounds of
`thresholdIntegral θ ((7 / 4) * θ) 3`. -/
private def polyAntideriv (a u : ℝ) : ℝ :=
  9 * ((9 * a ^ 4 - 5) * (u - u ^ 3 / 3) -
    45 * (u - u ^ 3 + 3 * u ^ 5 / 5 - u ^ 7 / 7)) / (4 * a ^ 9)

private lemma hasDerivAt_polyAntideriv (a u : ℝ) :
    HasDerivAt (polyAntideriv a)
      (9 * (1 - u ^ 2) * (9 * a ^ 4 - 5 * (1 + 9 * (1 - u ^ 2) ^ 2)) / (4 * a ^ 9)) u := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 3) (1 - u ^ 2) u := by
    have h := (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 3)
    refine h.congr_deriv ?_
    ring
  have hd3 : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 + 3 * t ^ 5 / 5 - t ^ 7 / 7)
      (1 - 3 * u ^ 2 + 3 * u ^ 4 - u ^ 6) u := by
    have h := (((hasDerivAt_id u).sub (hasDerivAt_pow 3 u)).add
      (((hasDerivAt_pow 5 u).const_mul 3).div_const 5)).sub ((hasDerivAt_pow 7 u).div_const 7)
    refine h.congr_deriv ?_
    ring
  have htot := (((hd1.const_mul (9 * a ^ 4 - 5)).sub (hd3.const_mul 45)).const_mul 9).div_const
    (4 * a ^ 9)
  refine htot.congr_deriv ?_
  ring

private lemma polyAntideriv_le_integral {u0 u1 a : ℝ}
    (hu0 : 0 ≤ u0) (h01 : u0 ≤ u1) (hu1 : u1 ≤ 1) (ha : 0 < a) :
    polyAntideriv a u1 - polyAntideriv a u0 ≤
      ∫ u in u0..u1,
        (3 : ℝ) ^ 2 * (1 - u ^ 2) / (1 + (3 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ) := by
  let p : ℝ → ℝ := fun u ↦
    9 * (1 - u ^ 2) * (9 * a ^ 4 - 5 * (1 + 9 * (1 - u ^ 2) ^ 2)) / (4 * a ^ 9)
  have hp_cont : Continuous p := by
    dsimp only [p]
    fun_prop
  have hftc : (∫ u in u0..u1, p u) = polyAntideriv a u1 - polyAntideriv a u0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_polyAntideriv a u)
      (hp_cont.intervalIntegrable _ _)
  rw [← hftc]
  refine intervalIntegral.integral_mono_on h01 (hp_cont.intervalIntegrable _ _)
    ((continuous_uIntegrand 3).intervalIntegrable _ _) ?_
  intro u hu
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hX_pos : 0 < 1 + 9 * (1 - u ^ 2) ^ 2 := by positivity
  have hlin := linear_le_rpow_neg_five_fourths hX_pos ha
  have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 9 * (1 - u ^ 2))
  dsimp only [p]
  calc
    9 * (1 - u ^ 2) * (9 * a ^ 4 - 5 * (1 + 9 * (1 - u ^ 2) ^ 2)) / (4 * a ^ 9)
      = 9 * (1 - u ^ 2) * ((9 * a ^ 4 - 5 * (1 + 9 * (1 - u ^ 2) ^ 2)) / (4 * a ^ 9)) := by ring
    _ ≤ 9 * (1 - u ^ 2) * (1 + 9 * (1 - u ^ 2) ^ 2) ^ (-(5 / 4 : ℝ)) := hmul
    _ = (3 : ℝ) ^ 2 * (1 - u ^ 2) / (1 + (3 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ) := by
        rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv]
        norm_num

/-- Strict lower bound `(668 / 1000) / √θ < thresholdIntegral θ ((7 / 4) * θ) 3` via a 5-subinterval
tangent-line polynomial underestimate on `[0, 63 / 79] ⊆ [0, √(7 / 11)]`. -/
private lemma thresholdIntegral_seven_fourths_three_gt {θ : ℝ} (hθ : 0 < θ) :
    (668 / 1000 : ℝ) / Real.sqrt θ < thresholdIntegral θ ((7 / 4) * θ) 3 := by
  have hb : 0 < (7 / 4 : ℝ) * θ := by positivity
  rw [thresholdIntegral_eq_u_sub hθ hb]
  have hsum : θ + (7 / 4 : ℝ) * θ = (11 / 4 : ℝ) * θ := by ring
  have hratio : ((7 / 4 : ℝ) * θ) / (θ + (7 / 4 : ℝ) * θ) = 7 / 11 := by
    rw [hsum]
    field_simp [hθ.ne']
  rw [hratio]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpref : 2 / Real.sqrt (θ + (7 / 4 : ℝ) * θ) = (4 / Real.sqrt 11) / Real.sqrt θ := by
    rw [hsum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11 / 4),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 11), hsqrt4]
    have h11 : Real.sqrt 11 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hst : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.2 hθ).ne'
    field_simp [h11, hst]
    norm_num
  rw [hpref]
  let g : ℝ → ℝ := fun u ↦
    (3 : ℝ) ^ 2 * (1 - u ^ 2) / (1 + (3 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ)
  have hg_int : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d ↦
    (continuous_uIntegrand 3).intervalIntegrable c d
  have h63_le : (63 / 79 : ℝ) ≤ Real.sqrt (7 / 11) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have htail : 0 ≤ ∫ u in (63 / 79 : ℝ)..(Real.sqrt (7 / 11)), g u := by
    refine intervalIntegral.integral_nonneg h63_le fun u hu ↦ ?_
    have hu_sq : u ^ 2 ≤ 7 / 11 := by
      calc
        u ^ 2 ≤ Real.sqrt (7 / 11) ^ 2 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 2
        _ = 7 / 11 := Real.sq_sqrt (by norm_num)
    have h1u : 0 ≤ 1 - u ^ 2 := by linarith
    exact div_nonneg (by positivity) (Real.rpow_pos_of_pos (by positivity) _).le
  have hsplit : (∫ u in (0 : ℝ)..(Real.sqrt (7 / 11)), g u) =
      (∫ u in (0 : ℝ)..(1 / 3 : ℝ), g u) +
      (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), g u) +
      (∫ u in (1 / 2 : ℝ)..(5 / 8 : ℝ), g u) +
      (∫ u in (5 / 8 : ℝ)..(3 / 4 : ℝ), g u) +
      (∫ u in (3 / 4 : ℝ)..(63 / 79 : ℝ), g u) +
      (∫ u in (63 / 79 : ℝ)..(Real.sqrt (7 / 11)), g u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)]
  have hb1 : polyAntideriv (7 / 4) (1 / 3) - polyAntideriv (7 / 4) 0 ≤
      ∫ u in (0 : ℝ)..(1 / 3 : ℝ), g u :=
    polyAntideriv_le_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : polyAntideriv (13 / 8) (1 / 2) - polyAntideriv (13 / 8) (1 / 3) ≤
      ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), g u :=
    polyAntideriv_le_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 : polyAntideriv (3 / 2) (5 / 8) - polyAntideriv (3 / 2) (1 / 2) ≤
      ∫ u in (1 / 2 : ℝ)..(5 / 8 : ℝ), g u :=
    polyAntideriv_le_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 : polyAntideriv (11 / 8) (3 / 4) - polyAntideriv (11 / 8) (5 / 8) ≤
      ∫ u in (5 / 8 : ℝ)..(3 / 4 : ℝ), g u :=
    polyAntideriv_le_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 : polyAntideriv (5 / 4) (63 / 79) - polyAntideriv (5 / 4) (3 / 4) ≤
      ∫ u in (3 / 4 : ℝ)..(63 / 79 : ℝ), g u :=
    polyAntideriv_le_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnum : (555 / 1000 : ℝ) <
      (polyAntideriv (7 / 4) (1 / 3) - polyAntideriv (7 / 4) 0) +
      (polyAntideriv (13 / 8) (1 / 2) - polyAntideriv (13 / 8) (1 / 3)) +
      (polyAntideriv (3 / 2) (5 / 8) - polyAntideriv (3 / 2) (1 / 2)) +
      (polyAntideriv (11 / 8) (3 / 4) - polyAntideriv (11 / 8) (5 / 8)) +
      (polyAntideriv (5 / 4) (63 / 79) - polyAntideriv (5 / 4) (3 / 4)) := by
    simp only [polyAntideriv]
    norm_num
  have hint_gt : (555 / 1000 : ℝ) < ∫ u in (0 : ℝ)..(Real.sqrt (7 / 11)), g u := by
    linarith
  have hprod_gt : (668 / 1000 : ℝ) < (4 / Real.sqrt 11) * (555 / 1000) := by
    have h11_pos : (0 : ℝ) < Real.sqrt 11 := Real.sqrt_pos.2 (by norm_num)
    have h11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    rw [div_mul_eq_mul_div, lt_div_iff₀ h11_pos]
    nlinarith
  have hst_pos : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have h1 : (668 / 1000 : ℝ) / Real.sqrt θ <
      ((4 / Real.sqrt 11) / Real.sqrt θ) * (555 / 1000) := by
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right hprod_gt hst_pos
  have h2 : ((4 / Real.sqrt 11) / Real.sqrt θ) * (555 / 1000) <
      ((4 / Real.sqrt 11) / Real.sqrt θ) * ∫ u in (0 : ℝ)..(Real.sqrt (7 / 11)), g u :=
    mul_lt_mul_of_pos_left hint_gt (div_pos (div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))
      hst_pos)
  exact h1.trans h2

/-- Sharp strict bound for `b ≤ θ`: for all `0 < θ`, `0 < b ≤ θ`, and `0 < s`,
`thresholdIntegral θ b s < improvedThreshold θ`. -/
theorem thresholdIntegral_lt_improvedThreshold_of_le {θ b s : ℝ}
    (hθ : 0 < θ) (hb0 : 0 < b) (hb : b ≤ θ) (hs : 0 < s) :
    thresholdIntegral θ b s < improvedThreshold θ :=
  (thresholdIntegral_lt_of_le hθ hb0 hb hs).trans
    ((thresholdIntegral_seven_fourths_three_gt hθ).trans_le
      (thresholdIntegral_le_improvedThreshold hθ (by positivity) (by norm_num)))

end Papers.arxiv_2610_34447
