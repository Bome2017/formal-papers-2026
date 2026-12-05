module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentin V. Andreev, Miron B. Bekker, Joseph A. Cima, "Remark Concerning Cesàro Operator on the
Hardy Space H^p(ℂ_+) in the Upper Half-Plane", arXiv:2601.01201 (v1),
https://arxiv.org/abs/2601.01201. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_01201/README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Analysis of the Auxiliary Function Φ(p) for the Cesàro Operator on H^p(ℂ_+)

This module formalizes the shift parameter `γ(p)`, the auxiliary Gamma-ratio function `Φ(p)`,
the one-dimensional Beta/Gamma norm integrals, the logarithmic derivative and Gauss digamma series
expansion of `Φ`, the second derivative test at `p = 2`, and the global strict minimum property
`Φ(p) > 1` for `p > 1`, `p ≠ 2`.

## Main declarations

* `cesaroGammaParam`, `cesaroGammaParam_def`, `cesaroGammaParam_apply`,
  `cesaroGammaParam_two`, `cesaroGammaParam_eq_zero_iff`:
  the shift parameter `γ(p) = (2 - p) / (2 * (p - 1))`.
* `cesaroPhi`, `cesaroPhi_def`, `cesaroPhi_apply`,
  `cesaroPhi_eq_four_div_rpow`, `cesaroPhi_eq_sq_gamma_div_sqrt_pi`,
  `cesaroPhi_pos`, `cesaroPhi_two`, `tendsto_cesaroPhi_nhdsGT_one`:
  definition, Legendre duplication forms, positivity, normalization at `2`, and `1⁺` limit `4 / π`.
* `integrable_one_div_sq_add_one_rpow`, `integral_one_div_sq_add_one_rpow`,
  `integrableOn_rpow_div_sq_add_one_rpow_Ioi`,
  `mul_integral_rpow_div_sq_add_one_rpow_Ioi`,
  `mul_integral_rpow_div_sq_add_one_rpow_Ioi_eq_cesaroPhi_mul`,
  `integrable_sq_add_cesaroGammaParam_sq_rpow_div`,
  `integral_sq_add_gamma_rpow_ge`, `integral_sq_add_gamma_rpow_gt_of_ne_two`:
  explicit Beta/Gamma norm integrals and strict comparison inequalities.
* `differentiableAt_cesaroPhi`, `deriv_cesaroPhi_div_cesaroPhi_eq_digamma`,
  `summable_cesaroPhi_gaussTerm`, `deriv_cesaroPhi_div_cesaroPhi_eq_tsum`,
  `deriv_cesaroPhi_two`, `tendsto_deriv_cesaroPhi_nhdsGT_one`,
  `hasSum_one_div_two_mul_add_one_sq`, `differentiableAt_logDeriv_cesaroPhi_two`,
  `deriv_logDeriv_cesaroPhi_two`, `iteratedDeriv_two_cesaroPhi_div_two`,
  `iteratedDeriv_two_cesaroPhi_pos`:
  logarithmic derivative, Gauss series representation, and second derivative at `2`.
* `deriv_cesaroPhi_lt_zero_of_lt_two`, `deriv_cesaroPhi_pos_of_two_lt`,
  `strictAntiOn_cesaroPhi_Ioo`, `strictAntiOn_cesaroPhi_Ioc`,
  `strictMonoOn_cesaroPhi_Ici`, `one_le_cesaroPhi`,
  `one_lt_cesaroPhi_of_ne_two`, `cesaroPhi_eq_one_iff`:
  global monotonicity on `(1, 2]` and `[2, ∞)` and strict minimum `Φ(p) > 1` for `p ≠ 2`.

## Source correspondence

`arXiv:2601.01201v1` (`Remark.tex`, lines 145–207):

* `\label{ft p-norm}` (line 150): `integrable_one_div_sq_add_one_rpow`,
  `integral_one_div_sq_add_one_rpow`.
* Line 162: `cesaroGammaParam`.
* `\label{Vft pnorm}` and lines 164–174: `integrable_sq_add_cesaroGammaParam_sq_rpow_div`,
  `integral_sq_add_gamma_rpow_ge`, `integral_sq_add_gamma_rpow_gt_of_ne_two`,
  `integrableOn_rpow_div_sq_add_one_rpow_Ioi`,
  `mul_integral_rpow_div_sq_add_one_rpow_Ioi`,
  `mul_integral_rpow_div_sq_add_one_rpow_Ioi_eq_cesaroPhi_mul`.
* `\label{Phi}` and lines 176–183: `cesaroPhi`, `cesaroPhi_eq_four_div_rpow`,
  `cesaroPhi_eq_sq_gamma_div_sqrt_pi`.
* Line 186 and `\label{log-der}` (line 190): `deriv_cesaroPhi_div_cesaroPhi_eq_digamma`,
  `deriv_cesaroPhi_div_cesaroPhi_eq_tsum`.
* Lines 192–201: `deriv_cesaroPhi_two`, `tendsto_deriv_cesaroPhi_nhdsGT_one`,
  `hasSum_one_div_two_mul_add_one_sq`, `deriv_logDeriv_cesaroPhi_two`,
  `iteratedDeriv_two_cesaroPhi_div_two`, `iteratedDeriv_two_cesaroPhi_pos`,
  `cesaroPhi_two`, `strictMonoOn_cesaroPhi_Ici`,
  `one_lt_cesaroPhi_of_ne_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped Topology

namespace Papers.arxiv_2601_01201

/-! ### Shift parameter γ(p) -/

/-- The shift parameter `\gamma(p) = (2 - p) / (2(p - 1))` appearing in the image of the test
function under the shifted Cesàro operator. -/
def cesaroGammaParam (p : ℝ) : ℝ :=
  (2 - p) / (2 * (p - 1))

/-- Definitional formula for `cesaroGammaParam`. -/
theorem cesaroGammaParam_def :
    cesaroGammaParam = fun p : ℝ ↦ (2 - p) / (2 * (p - 1)) := by
  ext p
  rw [cesaroGammaParam]

/-- Pointwise evaluation formula for `cesaroGammaParam`. -/
@[grind =]
theorem cesaroGammaParam_apply (p : ℝ) :
    cesaroGammaParam p = (2 - p) / (2 * (p - 1)) := by
  rw [cesaroGammaParam]

/-- The shift parameter vanishes at `p = 2`. -/
@[simp]
theorem cesaroGammaParam_two : cesaroGammaParam 2 = 0 := by
  norm_num [cesaroGammaParam]

/-- For `1 < p`, the shift parameter vanishes if and only if `p = 2`. -/
theorem cesaroGammaParam_eq_zero_iff {p : ℝ} (hp : 1 < p) :
    cesaroGammaParam p = 0 ↔ p = 2 := by
  rw [cesaroGammaParam_apply, div_eq_zero_iff]
  have hden : 2 * (p - 1) ≠ 0 := by linarith
  simp only [hden, or_false]
  constructor <;> intro h <;> linarith

/-! ### Auxiliary function Φ(p) -/

/-- The auxiliary Gamma-ratio function `Φ(p)` bounding `‖V f_t‖_p^p / ‖f_t‖_p^p` from below. -/
def cesaroPhi (p : ℝ) : ℝ :=
  2 * (p - 1) ^ (p - 1) / p ^ (p - 1) *
    (Gamma (1 / 2 + p / 2) * Gamma p / (Gamma (p / 2 + 1) * Gamma (-1 / 2 + p)))

/-- Definitional formula for `cesaroPhi`. -/
theorem cesaroPhi_def :
    cesaroPhi = fun p : ℝ ↦ 2 * (p - 1) ^ (p - 1) / p ^ (p - 1) *
      (Gamma (1 / 2 + p / 2) * Gamma p / (Gamma (p / 2 + 1) * Gamma (-1 / 2 + p))) := by
  ext p
  rw [cesaroPhi]

/-- Pointwise evaluation formula for `cesaroPhi`. -/
@[grind =]
theorem cesaroPhi_apply (p : ℝ) :
    cesaroPhi p = 2 * (p - 1) ^ (p - 1) / p ^ (p - 1) *
      (Gamma (1 / 2 + p / 2) * Gamma p / (Gamma (p / 2 + 1) * Gamma (-1 / 2 + p))) := by
  rw [cesaroPhi]

/-- First rewritten form of `cesaroPhi` for `1 < p`, applying `Γ(p/2 + 1) = (p/2) Γ(p/2)`. -/
theorem cesaroPhi_eq_four_div_rpow {p : ℝ} (hp : 1 < p) :
    cesaroPhi p = 4 * (p - 1) ^ (p - 1) / p ^ p *
      (Gamma (p / 2 + 1 / 2) * Gamma p / (Gamma (p / 2) * Gamma (p - 1 / 2))) := by
  have hp0 : 0 < p := by linarith
  have hp2 : p / 2 ≠ 0 := by positivity
  have hΓhalf : Gamma (p / 2 + 1) = p / 2 * Gamma (p / 2) := Gamma_add_one hp2
  have hpow : p ^ p = p ^ (p - 1) * p := by
    nth_rw 2 [show p = (p - 1) + 1 by ring]
    rw [rpow_add hp0, rpow_one]
  have hΓp2 : Gamma (p / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hΓpm : Gamma (p - 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hppow : p ^ (p - 1) ≠ 0 := (rpow_pos_of_pos hp0 _).ne'
  rw [cesaroPhi_apply, hΓhalf, hpow, show (1 / 2 + p / 2 : ℝ) = p / 2 + 1 / 2 by ring,
    show (-1 / 2 + p : ℝ) = p - 1 / 2 by ring]
  field_simp [hp0.ne', hΓp2, hΓpm, hppow]
  ring

/-- Legendre duplication form of `cesaroPhi` for `1 < p`. -/
theorem cesaroPhi_eq_sq_gamma_div_sqrt_pi {p : ℝ} (hp : 1 < p) :
    cesaroPhi p = 2 / √π * (p - 1) ^ (p - 1) * (2 / p) ^ p *
      (Gamma (p / 2 + 1 / 2) ^ 2 / Gamma (p - 1 / 2)) := by
  have hp0 : 0 < p := by linarith
  have hdup := Gamma_mul_Gamma_add_half (p / 2)
  rw [show 2 * (p / 2) = p by ring] at hdup
  have hΓhalf : Gamma (p / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hΓpm : Gamma (p - 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hppow : p ^ p ≠ 0 := (rpow_pos_of_pos hp0 _).ne'
  have h2div : (2 / p) ^ p = (2 : ℝ) ^ p / p ^ p := div_rpow zero_le_two hp0.le p
  have h2sub : (2 : ℝ) ^ (1 - p) = 2 / (2 : ℝ) ^ p := by
    rw [rpow_sub two_pos, rpow_one]
  rw [cesaroPhi_eq_four_div_rpow hp, h2div]
  have hΓratio : Gamma p / Gamma (p / 2) = Gamma (p / 2 + 1 / 2) / ((2 : ℝ) ^ (1 - p) * √π) := by
    rw [div_eq_div_iff hΓhalf (mul_ne_zero (rpow_pos_of_pos two_pos _).ne' hsqrt)]
    rw [← mul_assoc, mul_comm (Gamma (p / 2 + 1 / 2)) (Gamma (p / 2))]
    exact hdup.symm
  calc
    4 * (p - 1) ^ (p - 1) / p ^ p *
        (Gamma (p / 2 + 1 / 2) * Gamma p / (Gamma (p / 2) * Gamma (p - 1 / 2)))
      = 4 * (p - 1) ^ (p - 1) / p ^ p *
          (Gamma (p / 2 + 1 / 2) * (Gamma p / Gamma (p / 2)) / Gamma (p - 1 / 2)) := by
        ring
    _ = 4 * (p - 1) ^ (p - 1) / p ^ p *
          (Gamma (p / 2 + 1 / 2) * (Gamma (p / 2 + 1 / 2) / ((2 : ℝ) ^ (1 - p) * √π)) /
            Gamma (p - 1 / 2)) := by
        rw [hΓratio]
    _ = 2 / √π * (p - 1) ^ (p - 1) * ((2 : ℝ) ^ p / p ^ p) *
          (Gamma (p / 2 + 1 / 2) ^ 2 / Gamma (p - 1 / 2)) := by
        have h2p : (2 : ℝ) ^ p ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
        rw [h2sub]
        field_simp [hsqrt, hΓpm, hppow, h2p]
        ring

/-- `cesaroPhi p` is strictly positive for all `1 < p`. -/
theorem cesaroPhi_pos {p : ℝ} (hp : 1 < p) : 0 < cesaroPhi p := by
  rw [cesaroPhi_apply]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := by linarith
  have hΓ1 : 0 < Gamma (1 / 2 + p / 2) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma p := Gamma_pos_of_pos hp0
  have hΓ3 : 0 < Gamma (p / 2 + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ4 : 0 < Gamma (-1 / 2 + p) := Gamma_pos_of_pos (by linarith)
  positivity

/-- Normalization of `cesaroPhi` at `p = 2`: `Φ(2) = 1`. -/
@[simp]
theorem cesaroPhi_two : cesaroPhi 2 = 1 := by
  rw [cesaroPhi_apply]
  have h32 : Gamma (3 / 2 : ℝ) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  norm_num [Gamma_two, h32]

private lemma tendsto_sub_one_rpow_sub_one_nhdsGT_one :
    Tendsto (fun p : ℝ ↦ (p - 1) ^ (p - 1)) (𝓝[>] 1) (𝓝 1) := by
  have hcont : Continuous (fun x : ℝ ↦ exp (x * log x)) := continuous_exp.comp continuous_mul_log
  have hlim : Tendsto (fun p : ℝ ↦ exp ((p - 1) * log (p - 1))) (𝓝[>] 1) (𝓝 1) := by
    have hsub : Tendsto (fun p : ℝ ↦ p - 1) (𝓝[>] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun p : ℝ ↦ p - 1) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, zero_mul, exp_zero] using
      (hcont.continuousAt (x := 0)).tendsto.comp hsub
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [rpow_def_of_pos (sub_pos.mpr hp), mul_comm]

/-- Right-hand limit of `cesaroPhi` as `p → 1⁺`: `Φ(p) → 4 / π`. -/
theorem tendsto_cesaroPhi_nhdsGT_one :
    Tendsto cesaroPhi (𝓝[>] 1) (𝓝 (4 / π)) := by
  have hsub_pow : Tendsto (fun p : ℝ ↦ (p - 1) ^ (p - 1)) (𝓝[>] 1) (𝓝 1) :=
    tendsto_sub_one_rpow_sub_one_nhdsGT_one
  have hp_pow : Tendsto (fun p : ℝ ↦ p ^ (p - 1)) (𝓝[>] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ p ^ (p - 1)) 1 :=
      continuousAt_id.rpow (continuousAt_id.sub continuousAt_const) (Or.inl one_ne_zero)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hΓ_half : ∀ m : ℕ, (1 / 2 + (1 : ℝ) / 2) ≠ -(m : ℝ) := by
    intro m hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_one : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := by
    intro m hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_three_half : ∀ m : ℕ, ((1 : ℝ) / 2 + 1) ≠ -(m : ℝ) := by
    intro m hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_one_half : ∀ m : ℕ, (-1 / 2 + (1 : ℝ)) ≠ -(m : ℝ) := by
    intro m hm; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ1 : Tendsto (fun p : ℝ ↦ Gamma (1 / 2 + p / 2)) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun p : ℝ ↦ Gamma (1 / 2 + p / 2)) 1 :=
      ContinuousAt.comp (g := Gamma) (f := fun p : ℝ ↦ 1 / 2 + p / 2)
        (differentiableAt_Gamma hΓ_half).continuousAt (by fun_prop)
    have hval : Gamma (1 / 2 + (1 : ℝ) / 2) = 1 := by
      rw [show (1 / 2 + (1 : ℝ) / 2) = 1 by norm_num, Gamma_one]
    exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hΓ2 : Tendsto (fun p : ℝ ↦ Gamma p) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt Gamma 1 := (differentiableAt_Gamma hΓ_one).continuousAt
    exact (Gamma_one ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hΓ3 : Tendsto (fun p : ℝ ↦ Gamma (p / 2 + 1)) (𝓝[>] 1) (𝓝 (1 / 2 * √π)) := by
    have hc : ContinuousAt (fun p : ℝ ↦ Gamma (p / 2 + 1)) 1 :=
      ContinuousAt.comp (g := Gamma) (f := fun p : ℝ ↦ p / 2 + 1)
        (differentiableAt_Gamma hΓ_three_half).continuousAt (by fun_prop)
    have hval : Gamma ((1 : ℝ) / 2 + 1) = 1 / 2 * √π := by
      rw [Gamma_add_one (by norm_num), Gamma_one_half_eq]
    exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hΓ4 : Tendsto (fun p : ℝ ↦ Gamma (-1 / 2 + p)) (𝓝[>] 1) (𝓝 √π) := by
    have hc : ContinuousAt (fun p : ℝ ↦ Gamma (-1 / 2 + p)) 1 :=
      ContinuousAt.comp (g := Gamma) (f := fun p : ℝ ↦ -1 / 2 + p)
        (differentiableAt_Gamma hΓ_one_half).continuousAt (by fun_prop)
    have hval : Gamma (-1 / 2 + (1 : ℝ)) = √π := by
      rw [show (-1 / 2 + (1 : ℝ)) = 1 / 2 by norm_num, Gamma_one_half_eq]
    exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hsqrt : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hden : (1 / 2 * √π) * √π ≠ 0 := by positivity
  have hlim := (((tendsto_const_nhds (x := (2 : ℝ))).mul hsub_pow).div hp_pow one_ne_zero).mul
    ((hΓ1.mul hΓ2).div (hΓ3.mul hΓ4) hden)
  have hval : 2 * 1 / 1 * (1 * 1 / ((1 / 2 * √π) * √π)) = 4 / π := by
    have hsq : √π * √π = π := mul_self_sqrt pi_pos.le
    calc
      2 * 1 / 1 * (1 * 1 / ((1 / 2 * √π) * √π)) = 2 / (1 / 2 * (√π * √π)) := by ring
      _ = 2 / (1 / 2 * π) := by rw [hsq]
      _ = 4 / π := by ring
  have hlim' : Tendsto cesaroPhi (𝓝[>] 1)
      (𝓝 ((2 * 1 / 1) * (1 * 1 / ((1 / 2 * √π) * √π)))) := by
    simpa only [cesaroPhi_def, Pi.mul_apply, Pi.div_apply] using hlim
  rwa [hval] at hlim'

/-! ### Beta and Gamma norm integrals -/

private lemma integral_Ioo_beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) (Set.Ioo 0 1) volume ∧
      ∫ u : ℝ in Set.Ioo 0 1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
        Gamma a * Gamma b / Gamma (a + b) := by
  let g : ℝ → ℝ := fun u ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)
  let gc : ℝ → ℂ := fun u ↦ (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)
  have hc_int : IntervalIntegrable gc volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hb)
  have hc_Ioo : IntegrableOn gc (Set.Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hc_int
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, gc u = ((g u : ℝ) : ℂ) := by
    intro u hu
    dsimp [gc, g]
    have ha' : ((a : ℂ) - 1) = (((a - 1 : ℝ) : ℂ)) := by push_cast; ring
    have hb' : ((b : ℂ) - 1) = (((b - 1 : ℝ) : ℂ)) := by push_cast; ring
    have h1u : (1 - (u : ℂ)) = (((1 - u : ℝ) : ℂ)) := by push_cast; ring
    rw [ha', hb', h1u, ← Complex.ofReal_cpow hu.1.le,
      ← Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le), ← Complex.ofReal_mul]
  have hg_int : IntegrableOn g (Set.Ioo 0 1) volume := by
    have hre : IntegrableOn (fun u ↦ (gc u).re) (Set.Ioo 0 1) volume :=
      Complex.reCLM.integrable_comp hc_Ioo
    refine hre.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [hcongr u hu, Complex.ofReal_re]
  have hbeta : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ u in Set.Ioo 0 1, g u : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_complex_ofReal]
  have hgamma : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((Gamma a * Gamma b / Gamma (a + b) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa using ha)
      (by simpa using hb)]
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_div]
  refine ⟨hg_int, Complex.ofReal_injective (hbeta.symm.trans hgamma)⟩

private lemma two_mul_integral_Ioi_rpow_div_sq_add_one_rpow {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b)) (Set.Ioi 0) volume ∧
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b) =
        Gamma a * Gamma b / Gamma (a + b) := by
  let φ : ℝ → ℝ := fun x ↦ (x ^ 2 + 1)⁻¹
  let φ' : ℝ → ℝ := fun x ↦ -2 * x / (x ^ 2 + 1) ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)
  have hφ_anti : AntitoneOn φ (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp [φ]
    have hx0 : 0 < x ^ 2 + 1 := by positivity
    exact inv_anti₀ hx0 (by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy])
  have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' x) (Set.Ioi 0) x := by
    intro x _
    have hden : x ^ 2 + 1 ≠ 0 := by positivity
    have hd : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (-(2 * x ^ 1) / (x ^ 2 + 1) ^ 2) x :=
      ((hasDerivAt_pow 2 x).add_const 1).inv hden
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    ring
  have hφ_image : φ '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hgt : 1 < x ^ 2 + 1 := by nlinarith
      exact ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ hgt⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨√((1 - u) / u), sqrt_pos.mpr (div_pos (sub_pos.mpr hu1) hu0), ?_⟩
      dsimp [φ]
      rw [sq_sqrt (div_nonneg (sub_pos.mpr hu1).le hu0.le)]
      field_simp [hu0.ne']
      ring
  have hsubst : ∀ x ∈ Set.Ioi (0 : ℝ),
      (-φ' x) • g (φ x) = 2 * (x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b)) := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    have hden : 0 < x ^ 2 + 1 := by positivity
    have h1sub : 1 - (x ^ 2 + 1)⁻¹ = x ^ 2 / (x ^ 2 + 1) := by
      field_simp [hden.ne']
      ring
    have hnum : x * x ^ (2 * (b - 1)) = x ^ (2 * b - 1) := by
      conv_lhs =>
        lhs
        rw [← rpow_one x]
      rw [← rpow_add hx]
      congr 1
      ring
    have hx2_pow : (x ^ 2) ^ (b - 1) = x ^ (2 * (b - 1)) := by
      rw [← rpow_natCast x 2, ← rpow_mul hx.le]
      congr 1
    have hden_pow : (x ^ 2 + 1) ^ 2 * (x ^ 2 + 1) ^ (b - 1) =
        (x ^ 2 + 1) ^ (a + b) * (x ^ 2 + 1) ^ (-(a - 1)) := by
      rw [← rpow_natCast (x ^ 2 + 1) 2, ← rpow_add hden, ← rpow_add hden]
      congr 1
      ring
    dsimp [φ', g, φ]
    rw [h1sub, inv_rpow hden.le, ← rpow_neg hden.le,
      div_rpow (sq_nonneg x) hden.le, hx2_pow]
    calc
      -(-2 * x / (x ^ 2 + 1) ^ 2) *
          ((x ^ 2 + 1) ^ (-(a - 1)) * (x ^ (2 * (b - 1)) / (x ^ 2 + 1) ^ (b - 1)))
        = 2 * ((x * x ^ (2 * (b - 1))) * (x ^ 2 + 1) ^ (-(a - 1))) /
            ((x ^ 2 + 1) ^ 2 * (x ^ 2 + 1) ^ (b - 1)) := by
          have hden2 : (x ^ 2 + 1) ^ 2 ≠ 0 := by positivity
          have hdenb : (x ^ 2 + 1) ^ (b - 1) ≠ 0 := (rpow_pos_of_pos hden _).ne'
          field_simp [hden2, hdenb]
      _ = 2 * (x ^ (2 * b - 1) * (x ^ 2 + 1) ^ (-(a - 1))) /
            ((x ^ 2 + 1) ^ (a + b) * (x ^ 2 + 1) ^ (-(a - 1))) := by
          rw [hnum, hden_pow]
      _ = 2 * (x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b)) := by
          have hne : (x ^ 2 + 1) ^ (-(a - 1)) ≠ 0 := (rpow_pos_of_pos hden _).ne'
          field_simp [hne]
  obtain ⟨hg_int, hg_val⟩ := integral_Ioo_beta_real ha hb
  have hcov_int := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi hφ_deriv hφ_anti g
  rw [hφ_image] at hcov_int
  have hscaled_int : IntegrableOn (fun x : ℝ ↦ 2 * (x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b)))
      (Set.Ioi 0) volume :=
    (hcov_int.mp hg_int).congr_fun (fun x hx ↦ hsubst x hx) measurableSet_Ioi
  have hres_int : IntegrableOn (fun x : ℝ ↦ x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b))
      (Set.Ioi 0) volume := by
    have hmul : IntegrableOn (fun x : ℝ ↦ 2⁻¹ * (2 * (x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b))))
        (Set.Ioi 0) volume :=
      Integrable.const_mul hscaled_int (2 : ℝ)⁻¹
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    ring
  have hcov_val := integral_image_eq_integral_deriv_smul_of_antitoneOn
    measurableSet_Ioi hφ_deriv hφ_anti g
  rw [hφ_image] at hcov_val
  have hres_val : 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * b - 1) / (x ^ 2 + 1) ^ (a + b) =
      Gamma a * Gamma b / Gamma (a + b) := by
    rw [← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi hsubst, ← hcov_val, hg_val]
  exact ⟨hres_int, hres_val⟩

private lemma integrable_of_even_integrableOn_Ioi {f : ℝ → ℝ}
    (heven : ∀ x : ℝ, f (-x) = f x) (hf : IntegrableOn f (Set.Ioi 0) volume) :
    Integrable f volume := by
  have hf_Iic : IntegrableOn f (Set.Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0) = Set.Ici 0 := by
      ext x; simp
    rw [hpre]
    refine (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf).congr_fun (fun x _ ↦ ?_)
      measurableSet_Ici
    dsimp only [Function.comp_def]
    exact (heven x).symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hf_Iic, hf⟩

/-- Integrability of `x ↦ 1 / (x ^ 2 + 1) ^ p` on `ℝ` for `1 / 2 < p`. -/
theorem integrable_one_div_sq_add_one_rpow {p : ℝ} (hp : 1 / 2 < p) :
    Integrable (fun x : ℝ ↦ 1 / (x ^ 2 + 1) ^ p) volume := by
  have ha : 0 < -1 / 2 + p := by linarith
  obtain ⟨hIoi, _⟩ := two_mul_integral_Ioi_rpow_div_sq_add_one_rpow ha one_half_pos
  have hIoi' : IntegrableOn (fun x : ℝ ↦ 1 / (x ^ 2 + 1) ^ p) (Set.Ioi 0) volume := by
    refine hIoi.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    norm_num [show -1 / 2 + p + 1 / 2 = p by ring]
  exact integrable_of_even_integrableOn_Ioi (fun x ↦ by ring_nf) hIoi'

/-- Exact Beta/Gamma evaluation of `∫ x : ℝ, 1 / (x ^ 2 + 1) ^ p` for `1 / 2 < p`. -/
theorem integral_one_div_sq_add_one_rpow {p : ℝ} (hp : 1 / 2 < p) :
    (∫ x : ℝ, 1 / (x ^ 2 + 1) ^ p) = √π * Gamma (-1 / 2 + p) / Gamma p := by
  have ha : 0 < -1 / 2 + p := by linarith
  obtain ⟨_, hval⟩ := two_mul_integral_Ioi_rpow_div_sq_add_one_rpow ha one_half_pos
  have heq : (fun x : ℝ ↦ 1 / (x ^ 2 + 1) ^ p) = fun x : ℝ ↦ 1 / (|x| ^ 2 + 1) ^ p := by
    ext x; rw [sq_abs]
  rw [heq, integral_comp_abs (f := fun t : ℝ ↦ 1 / (t ^ 2 + 1) ^ p)]
  have hIoi_eq : (∫ x in Set.Ioi (0 : ℝ), 1 / (x ^ 2 + 1) ^ p) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (1 / 2 : ℝ) - 1) / (x ^ 2 + 1) ^ ((-1 / 2 + p) + 1 / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    norm_num [show -1 / 2 + p + 1 / 2 = p by ring]
  rw [hIoi_eq, hval, Gamma_one_half_eq, show -1 / 2 + p + 1 / 2 = p by ring]
  ring

/-- Integrability of `x ↦ x ^ p / (x ^ 2 + 1) ^ p` on `(0, ∞)` for `1 < p`. -/
theorem integrableOn_rpow_div_sq_add_one_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ p / (x ^ 2 + 1) ^ p) (Set.Ioi 0) volume := by
  have ha : 0 < p / 2 - 1 / 2 := by linarith
  have hb : 0 < p / 2 + 1 / 2 := by linarith
  obtain ⟨hIoi, _⟩ := two_mul_integral_Ioi_rpow_div_sq_add_one_rpow ha hb
  refine hIoi.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [show 2 * (p / 2 + 1 / 2) - 1 = p by ring,
    show (p / 2 - 1 / 2) + (p / 2 + 1 / 2) = p by ring]

/-- Beta/Gamma evaluation of the `(0, ∞)` integral `2 * ∫_0^∞ x^p / (x^2 + 1)^p dx` for `1 < p`. -/
theorem two_mul_integral_rpow_div_sq_add_one_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    2 * ∫ x in Set.Ioi (0 : ℝ), x ^ p / (x ^ 2 + 1) ^ p =
      Gamma (p / 2 - 1 / 2) * Gamma (p / 2 + 1 / 2) / Gamma p := by
  have ha : 0 < p / 2 - 1 / 2 := by linarith
  have hb : 0 < p / 2 + 1 / 2 := by linarith
  obtain ⟨_, hval⟩ := two_mul_integral_Ioi_rpow_div_sq_add_one_rpow ha hb
  have hIoi_eq : (∫ x in Set.Ioi (0 : ℝ), x ^ p / (x ^ 2 + 1) ^ p) =
      ∫ x in Set.Ioi (0 : ℝ),
        x ^ (2 * (p / 2 + 1 / 2) - 1) / (x ^ 2 + 1) ^ ((p / 2 - 1 / 2) + (p / 2 + 1 / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    rw [show 2 * (p / 2 + 1 / 2) - 1 = p by ring,
      show (p / 2 - 1 / 2) + (p / 2 + 1 / 2) = p by ring]
  rw [hIoi_eq, hval, show (p / 2 - 1 / 2) + (p / 2 + 1 / 2) = p by ring]

/-- Explicit Gamma-ratio formula for `(2 * (p - 1) / p) ^ p * (2 * ∫_0^∞ x^p / (x^2 + 1)^p dx)`. -/
theorem mul_integral_rpow_div_sq_add_one_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    (2 * (p - 1) / p) ^ p * (2 * ∫ x in Set.Ioi (0 : ℝ), x ^ p / (x ^ 2 + 1) ^ p) =
      2 * √π * ((p - 1) / p) ^ (p - 1) * (Gamma (p / 2 + 1 / 2) / Gamma (p / 2 + 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_sub_ne : (p / 2 - 1 / 2 : ℝ) ≠ 0 := by linarith
  have hp_half_ne : p / 2 ≠ 0 := by linarith
  have hΓ_step1 : Gamma (p / 2 + 1 / 2) = (p / 2 - 1 / 2) * Gamma (p / 2 - 1 / 2) := by
    rw [show p / 2 + 1 / 2 = (p / 2 - 1 / 2) + 1 by ring, Gamma_add_one hp_sub_ne]
  have hΓ_step2 : Gamma (p / 2 + 1) = (p / 2) * Gamma (p / 2) := Gamma_add_one hp_half_ne
  have hdup := Gamma_mul_Gamma_add_half (p / 2)
  rw [show 2 * (p / 2) = p by ring] at hdup
  have hΓhalf_ne : Gamma (p / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hΓp_ne : Gamma p ≠ 0 := (Gamma_pos_of_pos hp0).ne'
  have hΓhalf1_ne : Gamma (p / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hΓsub_ne : Gamma (p / 2 - 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hpow_split : ((p - 1) / p) ^ p = ((p - 1) / p) ^ (p - 1) * ((p - 1) / p) := by
    nth_rw 3 [show p = (p - 1) + 1 by ring]
    rw [rpow_add (div_pos hp1 hp0), rpow_one]
  have h2_mul : (2 * (p - 1) / p) ^ p = (2 : ℝ) ^ p * ((p - 1) / p) ^ p := by
    rw [show 2 * (p - 1) / p = 2 * ((p - 1) / p) by ring,
      mul_rpow zero_le_two (div_pos hp1 hp0).le]
  have h2_cancel : (2 : ℝ) ^ p * (2 : ℝ) ^ (1 - p) = 2 := by
    rw [← rpow_add two_pos, show p + (1 - p) = 1 by ring, rpow_one]
  rw [two_mul_integral_rpow_div_sq_add_one_rpow_Ioi hp, h2_mul, hpow_split]
  have hΓ_prod_eq : Gamma (p / 2 - 1 / 2) * Gamma (p / 2 + 1 / 2) / Gamma p =
      (2 / (p - 1)) * (p / 2) * (2 : ℝ) ^ (1 - p) * √π *
        (Gamma (p / 2 + 1 / 2) / Gamma (p / 2 + 1)) := by
    have h1 : Gamma (p / 2 - 1 / 2) = (2 / (p - 1)) * Gamma (p / 2 + 1 / 2) := by
      have hne : (p / 2 - 1 / 2 : ℝ) ≠ 0 := hp_sub_ne
      rw [hΓ_step1]
      field_simp [hp1.ne', hne]
    have h2 : Gamma p = Gamma (p / 2) * Gamma (p / 2 + 1 / 2) / ((2 : ℝ) ^ (1 - p) * √π) := by
      have hne : (2 : ℝ) ^ (1 - p) * √π ≠ 0 :=
        mul_ne_zero (rpow_pos_of_pos two_pos _).ne' (sqrt_pos.mpr pi_pos).ne'
      rw [eq_div_iff hne, ← mul_assoc]
      exact hdup.symm
    have h3 : Gamma (p / 2) = (2 / p) * Gamma (p / 2 + 1) := by
      rw [hΓ_step2]
      field_simp [hp0.ne']
    rw [h1, h2, h3]
    have hΓpl_ne : Gamma (p / 2 + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have h2pow_ne : (2 : ℝ) ^ (1 - p) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
    field_simp [hp1.ne', hp0.ne', hΓpl_ne, hΓhalf1_ne, h2pow_ne]
  rw [hΓ_prod_eq]
  have h2pow' : (2 : ℝ) ^ (1 - p) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  calc
    (2 : ℝ) ^ p * (((p - 1) / p) ^ (p - 1) * ((p - 1) / p)) *
        (2 / (p - 1) * (p / 2) * (2 : ℝ) ^ (1 - p) * √π *
          (Gamma (p / 2 + 1 / 2) / Gamma (p / 2 + 1)))
      = ((2 : ℝ) ^ p * (2 : ℝ) ^ (1 - p)) *
          ((p - 1) / p * (2 / (p - 1) * (p / 2))) *
          √π * ((p - 1) / p) ^ (p - 1) * (Gamma (p / 2 + 1 / 2) / Gamma (p / 2 + 1)) := by
        ring
    _ = 2 * (1) * √π * ((p - 1) / p) ^ (p - 1) *
          (Gamma (p / 2 + 1 / 2) / Gamma (p / 2 + 1)) := by
        rw [h2_cancel]
        congr 3
        field_simp [hp0.ne', hp1.ne']
    _ = 2 * √π * ((p - 1) / p) ^ (p - 1) * (Gamma (p / 2 + 1 / 2) / Gamma (p / 2 + 1)) := by
        ring

/-- Equality between the weighted `(0, ∞)` integral and `cesaroPhi p * ∫ x, 1 / (x^2 + 1)^p`. -/
theorem mul_integral_rpow_div_sq_add_one_rpow_Ioi_eq_cesaroPhi_mul {p : ℝ} (hp : 1 < p) :
    (2 * (p - 1) / p) ^ p * (2 * ∫ x in Set.Ioi (0 : ℝ), x ^ p / (x ^ 2 + 1) ^ p) =
      cesaroPhi p * ∫ x : ℝ, 1 / (x ^ 2 + 1) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [mul_integral_rpow_div_sq_add_one_rpow_Ioi hp,
    integral_one_div_sq_add_one_rpow (by linarith), cesaroPhi_apply,
    div_rpow hp1.le hp0.le]
  have hΓp_ne : Gamma p ≠ 0 := (Gamma_pos_of_pos hp0).ne'
  have hΓhalf1_ne : Gamma (p / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hΓm_ne : Gamma (-1 / 2 + p) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hppow_ne : p ^ (p - 1) ≠ 0 := (rpow_pos_of_pos hp0 _).ne'
  rw [show (1 / 2 + p / 2 : ℝ) = p / 2 + 1 / 2 by ring,
    show (-1 / 2 + p : ℝ) = (-1 + 2 * p) / 2 by ring]
  have hΓm_ne' : Gamma ((-1 + 2 * p) / 2) ≠ 0 := by
    rw [show (-1 + 2 * p) / 2 = -1 / 2 + p by ring]
    exact hΓm_ne
  field_simp [hΓp_ne, hΓhalf1_ne, hΓm_ne', hppow_ne]

/-- Integrability of `(x^2 + γ(p)^2)^(p/2) / (x^2 + 1)^p` on `ℝ` for `1 < p`. -/
theorem integrable_sq_add_cesaroGammaParam_sq_rpow_div {p : ℝ} (hp : 1 < p) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (x ^ 2 + 1) ^ p)
      volume := by
  let γ := cesaroGammaParam p
  let M : ℝ := (max 1 (γ ^ 2)) ^ (p / 2)
  have hp_half : 1 / 2 < p / 2 := by linarith
  have hdom : Integrable (fun x : ℝ ↦ M * (1 / (x ^ 2 + 1) ^ (p / 2))) volume :=
    (integrable_one_div_sq_add_one_rpow hp_half).const_mul M
  have hcont : Continuous
      (fun x : ℝ ↦ (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (x ^ 2 + 1) ^ p) :=
    Continuous.div
      (Continuous.rpow_const (by fun_prop) (fun x ↦ Or.inr (by linarith)))
      (Continuous.rpow_const (by fun_prop) (fun x ↦ Or.inl (by positivity)))
      (fun x ↦ by positivity)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hden : 0 < x ^ 2 + 1 := by positivity
  have hbase_le : x ^ 2 + γ ^ 2 ≤ max 1 (γ ^ 2) * (x ^ 2 + 1) := by
    have h1 : x ^ 2 ≤ max 1 (γ ^ 2) * x ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg x) (le_max_left 1 (γ ^ 2))
    have h2 : γ ^ 2 ≤ max 1 (γ ^ 2) * 1 := by
      simp
    linarith
  have hrpow_le : (x ^ 2 + γ ^ 2) ^ (p / 2) ≤ M * (x ^ 2 + 1) ^ (p / 2) := by
    calc
      (x ^ 2 + γ ^ 2) ^ (p / 2) ≤ (max 1 (γ ^ 2) * (x ^ 2 + 1)) ^ (p / 2) :=
        rpow_le_rpow (by positivity) hbase_le (by linarith)
      _ = M * (x ^ 2 + 1) ^ (p / 2) := mul_rpow (by positivity) hden.le
  have hden_pow : (x ^ 2 + 1) ^ p = (x ^ 2 + 1) ^ (p / 2) * (x ^ 2 + 1) ^ (p / 2) := by
    rw [← rpow_add hden]
    congr 1
    ring
  rw [Real.norm_of_nonneg (by positivity), hden_pow]
  have hhalf_pos : 0 < (x ^ 2 + 1) ^ (p / 2) := rpow_pos_of_pos hden _
  calc
    (x ^ 2 + γ ^ 2) ^ (p / 2) / ((x ^ 2 + 1) ^ (p / 2) * (x ^ 2 + 1) ^ (p / 2))
      ≤ (M * (x ^ 2 + 1) ^ (p / 2)) / ((x ^ 2 + 1) ^ (p / 2) * (x ^ 2 + 1) ^ (p / 2)) := by
        gcongr
    _ = M * (1 / (x ^ 2 + 1) ^ (p / 2)) := by
        field_simp [hhalf_pos.ne']

/-- Non-strict comparison between the `x^p` lower bound and the `(x^2 + γ(p)^2)^(p/2)` integral
for `1 < p`. -/
theorem integral_sq_add_gamma_rpow_ge {p : ℝ} (hp : 1 < p) :
    2 * ∫ x in Set.Ioi (0 : ℝ), x ^ p / (x ^ 2 + 1) ^ p ≤
      ∫ x : ℝ, (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (x ^ 2 + 1) ^ p := by
  have heven : (fun x : ℝ ↦ (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (x ^ 2 + 1) ^ p) =
      fun x : ℝ ↦ (|x| ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (|x| ^ 2 + 1) ^ p := by
    ext x; rw [sq_abs]
  rw [heven, integral_comp_abs
    (f := fun t : ℝ ↦ (t ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (t ^ 2 + 1) ^ p)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine setIntegral_mono_on (integrableOn_rpow_div_sq_add_one_rpow_Ioi hp)
    (integrable_sq_add_cesaroGammaParam_sq_rpow_div hp).integrableOn measurableSet_Ioi
    fun x hx ↦ ?_
  rw [Set.mem_Ioi] at hx
  have hxp : (x ^ 2) ^ (p / 2) = x ^ p := by
    rw [show x ^ 2 = x ^ (2 : ℝ) by norm_num, ← rpow_mul hx.le]
    congr 1
    ring
  rw [← hxp]
  gcongr
  linarith [sq_nonneg (cesaroGammaParam p)]

/-- Strict comparison between the `x^p` lower bound and the `(x^2 + γ(p)^2)^(p/2)` integral
when `1 < p` and `p ≠ 2`. -/
theorem integral_sq_add_gamma_rpow_gt_of_ne_two {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    2 * ∫ x in Set.Ioi (0 : ℝ), x ^ p / (x ^ 2 + 1) ^ p <
      ∫ x : ℝ, (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (x ^ 2 + 1) ^ p := by
  have hγ : cesaroGammaParam p ≠ 0 := mt (cesaroGammaParam_eq_zero_iff hp).mp hp2
  have hγ2 : 0 < cesaroGammaParam p ^ 2 := sq_pos_of_ne_zero hγ
  have heven : (fun x : ℝ ↦ (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (x ^ 2 + 1) ^ p) =
      fun x : ℝ ↦ (|x| ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (|x| ^ 2 + 1) ^ p := by
    ext x; rw [sq_abs]
  rw [heven, integral_comp_abs
    (f := fun t : ℝ ↦ (t ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (t ^ 2 + 1) ^ p)]
  refine mul_lt_mul_of_pos_left ?_ zero_lt_two
  let f : ℝ → ℝ := fun x ↦ x ^ p / (x ^ 2 + 1) ^ p
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) / (x ^ 2 + 1) ^ p
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := integrableOn_rpow_div_sq_add_one_rpow_Ioi hp
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    (integrable_sq_add_cesaroGammaParam_sq_rpow_div hp).integrableOn
  have hdiff_int : IntegrableOn (fun x ↦ g x - f x) (Set.Ioi 0) volume := hg_int.sub hf_int
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < g x - f x := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    have hxp : (x ^ 2) ^ (p / 2) = x ^ p := by
      rw [show x ^ 2 = x ^ (2 : ℝ) by norm_num, ← rpow_mul hx.le]
      congr 1
      ring
    have hlt : x ^ p < (x ^ 2 + cesaroGammaParam p ^ 2) ^ (p / 2) := by
      rw [← hxp]
      exact rpow_lt_rpow (sq_nonneg x) (by linarith) (by linarith)
    have hden : 0 < (x ^ 2 + 1) ^ p := by positivity
    exact sub_pos.mpr (div_lt_div_of_pos_right hlt hden)
  have hdiff_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), (g x - f x) := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsup : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x ↦ g x - f x) :=
        fun x hx ↦ (hpos x hx).ne'
      rw [Measure.restrict_apply' measurableSet_Ioi, Set.inter_eq_self_of_subset_right hsup]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hpos x hx).le
    · exact hdiff_int
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

/-! ### Logarithmic derivative, Gauss series, and second derivative at p = 2 -/

private lemma hasDerivAt_cesaroPhi_aux {p : ℝ} (hp : 1 < p) :
    HasDerivAt cesaroPhi
      (cesaroPhi p * (log (2 * (1 - 1 / p)) + digamma (p / 2 + 1 / 2) - digamma (p - 1 / 2)))
      p := by
  let L : ℝ → ℝ := fun x ↦ log (2 / √π) + (x - 1) * log (x - 1) + (x * log 2 - x * log x) +
      2 * (log ∘ Gamma) (x / 2 + 1 / 2) - (log ∘ Gamma) (x - 1 / 2)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) * log (x - 1)) (log (p - 1) + 1) p := by
    simpa [Function.comp_def] using
      (hasDerivAt_mul_log hp1.ne').comp p ((hasDerivAt_id p).sub_const 1)
  have h2 : HasDerivAt (fun x : ℝ ↦ x * log 2 - x * log x) (log 2 - (log p + 1)) p := by
    have h2' := ((hasDerivAt_id p).mul_const (log 2)).sub (hasDerivAt_mul_log hp0.ne')
    refine h2'.congr_deriv ?_
    simp
  have hreg1 : ∀ m : ℕ, (p / 2 + 1 / 2 : ℝ) ≠ -(m : ℝ) := fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hreg2 : ∀ m : ℕ, (p - 1 / 2 : ℝ) ≠ -(m : ℝ) := fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * (log ∘ Gamma) (x / 2 + 1 / 2))
      (digamma (p / 2 + 1 / 2)) p := by
    have hd := ((hasDerivAt_log_Gamma hreg1).comp p
      (((hasDerivAt_id p).div_const 2).add_const (1 / 2))).const_mul 2
    refine hd.congr_deriv ?_
    ring
  have h4 : HasDerivAt (fun x : ℝ ↦ (log ∘ Gamma) (x - 1 / 2)) (digamma (p - 1 / 2)) p := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma hreg2).comp p ((hasDerivAt_id p).sub_const (1 / 2))
  have hL : HasDerivAt L
      (log (2 * (1 - 1 / p)) + digamma (p / 2 + 1 / 2) - digamma (p - 1 / 2)) p := by
    have hL' : HasDerivAt L
        (0 + (log (p - 1) + 1) + (log 2 - (log p + 1)) +
          digamma (p / 2 + 1 / 2) - digamma (p - 1 / 2)) p :=
      ((((hasDerivAt_const p (log (2 / √π))).add h1).add h2).add h3).sub h4
    refine hL'.congr_deriv ?_
    have hlog : log (p - 1) + log 2 - log p = log (2 * (1 - 1 / p)) := by
      rw [← log_mul hp1.ne' two_ne_zero, ← log_div (by positivity) hp0.ne']
      congr 1
      field_simp [hp0.ne']
    linarith
  have hexp_eq : ∀ x ∈ Set.Ioi (1 : ℝ), exp (L x) = cesaroPhi x := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x - 1 := sub_pos.mpr hx
    have h2sq : 0 < 2 / √π := by positivity
    have h2x : 0 < 2 / x := by positivity
    have hΓ1 : 0 < Gamma (x / 2 + 1 / 2) := Gamma_pos_of_pos (by linarith)
    have hΓ2 : 0 < Gamma (x - 1 / 2) := Gamma_pos_of_pos (by linarith)
    have hrpow1 : (x - 1) ^ (x - 1) = exp ((x - 1) * log (x - 1)) := by
      rw [rpow_def_of_pos hx1, mul_comm]
    have hrpow2 : (2 / x) ^ x = exp (x * log 2 - x * log x) := by
      rw [rpow_def_of_pos h2x, log_div two_ne_zero hx0.ne']
      ring_nf
    have hexp_sq : exp (2 * log (Gamma (x / 2 + 1 / 2))) = Gamma (x / 2 + 1 / 2) ^ 2 := by
      rw [show 2 * log (Gamma (x / 2 + 1 / 2)) = log (Gamma (x / 2 + 1 / 2) ^ 2) by
        rw [log_pow]; ring]
      exact exp_log (sq_pos_of_pos hΓ1)
    rw [cesaroPhi_eq_sq_gamma_div_sqrt_pi hx, hrpow1, hrpow2]
    dsimp only [L]
    rw [Function.comp_apply, Function.comp_apply, exp_sub, exp_add, exp_add, exp_add,
      exp_log h2sq, hexp_sq, exp_log hΓ2]
    ring
  have hPhi_eq : (fun x ↦ exp (L x)) =ᶠ[𝓝 p] cesaroPhi :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hp) hexp_eq
  have hcomp := (hL.exp).congr_of_eventuallyEq hPhi_eq.symm
  rwa [hexp_eq p hp] at hcomp

/-- `Real.cesaroPhi` is differentiable at every `p > 1`. -/
theorem differentiableAt_cesaroPhi {p : ℝ} (hp : 1 < p) :
    DifferentiableAt ℝ cesaroPhi p :=
  (hasDerivAt_cesaroPhi_aux hp).differentiableAt

/-- Digamma formula for the logarithmic derivative of `Real.cesaroPhi` for `1 < p`. -/
theorem deriv_cesaroPhi_div_cesaroPhi_eq_digamma {p : ℝ} (hp : 1 < p) :
    deriv cesaroPhi p / cesaroPhi p =
      log (2 * (1 - 1 / p)) + digamma (p / 2 + 1 / 2) - digamma (p - 1 / 2) := by
  rw [(hasDerivAt_cesaroPhi_aux hp).deriv, mul_div_cancel_left₀ _ (cesaroPhi_pos hp).ne']

/-- Summability of the Gauss-series summand for `deriv cesaroPhi p / cesaroPhi p` (`1 < p`). -/
theorem summable_cesaroPhi_gaussTerm {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + p - 1 / 2) * ((n : ℝ) + p / 2 + 1 / 2))) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  refine hbase.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : (n : ℝ) ≤ (n : ℝ) + p - 1 / 2 := by linarith
  have h2 : (n : ℝ) ≤ (n : ℝ) + p / 2 + 1 / 2 := by linarith
  have hden_pos : 0 < ((n : ℝ) + p - 1 / 2) * ((n : ℝ) + p / 2 + 1 / 2) :=
    mul_pos (lt_of_lt_of_le hn0 h1) (lt_of_lt_of_le hn0 h2)
  rw [Real.norm_of_nonneg (div_nonneg zero_le_one hden_pos.le)]
  gcongr
  nlinarith

private lemma digamma_eq_euler_add_tsum {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (s + n)) ∧
      digamma s = -eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (s + n)) := by
  have hreg : ∀ m : ℕ, (s : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hr := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc_sum := Complex.summable_gaussSeries (s : ℂ)
  have hr_sum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (s + n)) := by
    have h := Complex.reCLM.summable hc_sum
    refine h.congr fun n ↦ ?_
    have heq : 1 / ((n : ℂ) + 1) - 1 / ((s : ℂ) + n) =
        ((1 / ((n : ℝ) + 1) - 1 / (s + n) : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [Complex.reCLM_apply, heq, Complex.ofReal_re]
  have hgauss := Complex.digamma_eq_gaussSeries hreg
  have hre := congrArg Complex.re hgauss
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at hre
  have htsum : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((s : ℂ) + n))).re =
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (s + n)) := by
    have hmap := Complex.reCLM.map_tsum hc_sum
    simp only [Complex.reCLM_apply] at hmap
    rw [hmap]
    refine tsum_congr fun n ↦ ?_
    have heq : 1 / ((n : ℂ) + 1) - 1 / ((s : ℂ) + n) =
        ((1 / ((n : ℝ) + 1) - 1 / (s + n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_re]
  rw [htsum] at hre
  exact ⟨hr_sum, hre⟩

/-- Gauss series representation of `deriv cesaroPhi p / cesaroPhi p` for `1 < p`. -/
theorem deriv_cesaroPhi_div_cesaroPhi_eq_tsum {p : ℝ} (hp : 1 < p) :
    deriv cesaroPhi p / cesaroPhi p = log (2 * (1 - 1 / p)) +
      (1 - p / 2) * ∑' n : ℕ, 1 / (((n : ℝ) + p - 1 / 2) * ((n : ℝ) + p / 2 + 1 / 2)) := by
  have hs1 : 0 < p / 2 + 1 / 2 := by linarith
  have hs2 : 0 < p - 1 / 2 := by linarith
  obtain ⟨hsum1, hdig1⟩ := digamma_eq_euler_add_tsum hs1
  obtain ⟨hsum2, hdig2⟩ := digamma_eq_euler_add_tsum hs2
  rw [deriv_cesaroPhi_div_cesaroPhi_eq_digamma hp, hdig1, hdig2]
  have hsub :
      (∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (p / 2 + 1 / 2 + n))) -
        (∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (p - 1 / 2 + n))) =
      (1 - p / 2) *
        ∑' n : ℕ, 1 / (((n : ℝ) + p - 1 / 2) * ((n : ℝ) + p / 2 + 1 / 2)) := by
    rw [← hsum1.tsum_sub hsum2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hd1 : (n : ℝ) + p - 1 / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd2 : (n : ℝ) + p / 2 + 1 / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : p - 1 / 2 + (n : ℝ) = (n : ℝ) + p - 1 / 2 := by ring
    have h2 : p / 2 + 1 / 2 + (n : ℝ) = (n : ℝ) + p / 2 + 1 / 2 := by ring
    rw [sub_sub_sub_cancel_left, h1, h2, div_sub_div _ _ hd1 hd2]
    ring
  linarith

/-- The derivative of `cesaroPhi` vanishes at `p = 2`. -/
@[simp]
theorem deriv_cesaroPhi_two : deriv cesaroPhi 2 = 0 := by
  have h := deriv_cesaroPhi_div_cesaroPhi_eq_tsum (by norm_num : (1 : ℝ) < 2)
  norm_num [cesaroPhi_two] at h
  exact h

/-- `deriv cesaroPhi p → -∞` as `p → 1⁺`. -/
theorem tendsto_deriv_cesaroPhi_nhdsGT_one :
    Tendsto (deriv cesaroPhi) (𝓝[>] 1) atBot := by
  let C : ℝ := log 2 - log (1 / 2) + 2
  have harg : Tendsto (fun p : ℝ ↦ 2 * (1 - 1 / p)) (𝓝[>] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun p : ℝ ↦ 2 * (1 - 1 / p)) 1 :=
        continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.div continuousAt_id
          one_ne_zero))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      rw [Set.mem_Ioi] at hp ⊢
      have : 1 / p < 1 := (div_lt_one (by linarith)).mpr hp
      linarith
  have hlog_bot : Tendsto (fun p : ℝ ↦ log (2 * (1 - 1 / p)) + C) (𝓝[>] 1) atBot :=
    (tendsto_log_nhdsGT_zero.comp harg).atBot_add tendsto_const_nhds
  have hquot_bot : Tendsto (fun p : ℝ ↦ deriv cesaroPhi p / cesaroPhi p) (𝓝[>] 1) atBot := by
    refine tendsto_atBot_mono' (𝓝[>] 1) ?_ hlog_bot
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with
      p hp1 hp12
    have h1 : 0 < p / 2 + 1 / 2 := by linarith [hp12.1]
    have h2 : 0 < p - 1 / 2 := by linarith [hp12.1]
    have hd1 : digamma (p / 2 + 1 / 2) ≤ log 2 := by
      have := (digamma_le_log_le h1).1
      have hlog : log (p / 2 + 1 / 2) ≤ log 2 := log_le_log h1 (by linarith [hp12.2])
      exact this.trans hlog
    have hd2 : log (1 / 2) - 2 ≤ digamma (p - 1 / 2) := by
      have hrec := digamma_apply_add_one
        (fun m hm ↦ by linarith [hp12.1, Nat.cast_nonneg (α := ℝ) m] :
          ∀ m : ℕ, (p - 1 / 2 : ℝ) ≠ -(m : ℝ))
      have hlog_le := (digamma_le_log_le h2).2
      have hlog_low : log (1 / 2) ≤ log (p - 1 / 2) :=
        log_le_log one_half_pos (by linarith [hp12.1])
      have hinv : 1 / (p - 1 / 2) ≤ 2 := by
        rw [div_le_iff₀ h2]
        linarith [hp12.1]
      linarith
    rw [deriv_cesaroPhi_div_cesaroPhi_eq_digamma hp1]
    dsimp [C]
    linarith
  have hphi_ge : ∀ᶠ p in 𝓝[>] (1 : ℝ), (1 : ℝ) ≤ cesaroPhi p := by
    have h4pi : (1 : ℝ) < 4 / π := by
      rw [lt_div_iff₀ pi_pos, one_mul]
      exact pi_lt_four
    exact tendsto_cesaroPhi_nhdsGT_one.eventually (eventually_ge_nhds h4pi)
  have hderiv_le : ∀ᶠ p in 𝓝[>] (1 : ℝ),
      deriv cesaroPhi p ≤ deriv cesaroPhi p / cesaroPhi p := by
    filter_upwards [self_mem_nhdsWithin, hphi_ge,
      hquot_bot.eventually (eventually_le_atBot 0)] with p hp1 hge hle0
    have hphi_pos : 0 < cesaroPhi p := cesaroPhi_pos hp1
    have hq : deriv cesaroPhi p = (deriv cesaroPhi p / cesaroPhi p) * cesaroPhi p :=
      (div_mul_cancel₀ _ hphi_pos.ne').symm
    have hle1 : (deriv cesaroPhi p / cesaroPhi p) * cesaroPhi p ≤
        (deriv cesaroPhi p / cesaroPhi p) * 1 :=
      mul_le_mul_of_nonpos_left hge hle0
    linarith
  exact tendsto_atBot_mono' (𝓝[>] 1) hderiv_le hquot_bot

/-- Odd reciprocal squares series `∑_{n=0}^∞ 1 / (2n + 1)^2 = π^2 / 8`. -/
theorem hasSum_one_div_two_mul_add_one_sq :
    HasSum (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have hzeta := hasSum_zeta_two
  have hs := hzeta.summable
  have ho : Summable (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have he_sum : HasSum (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have h := hzeta.mul_left (1 / 4 : ℝ)
    have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2)) =
        fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ 2 := by
      ext k; push_cast; ring
    rw [heq] at h
    convert h using 1
    ring
  have hsplit : HasSum (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)
      (π ^ 2 / 24 + ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    HasSum.even_add_odd he_sum ho.hasSum
  have hsum_eq : π ^ 2 / 24 + ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 6 :=
    tendsto_nhds_unique hsplit.tendsto_sum_nat hzeta.tendsto_sum_nat
  have ho_val : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  have ho_has : HasSum (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
    rw [← ho_val]
    exact ho.hasSum
  refine ho_has.congr_fun fun k ↦ ?_
  push_cast
  ring

private lemma hasSum_one_div_add_three_halves_sq :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 3 / 2) ^ 2) (π ^ 2 / 2 - 4) := by
  have hodd := hasSum_one_div_two_mul_add_one_sq
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ 2)).mpr hodd
  have hmul := hshift.mul_left 4
  have hfun : (fun n : ℕ ↦ 4 * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2)) =
      fun n : ℕ ↦ 1 / ((n : ℝ) + 3 / 2) ^ 2 := by
    ext n
    push_cast
    field_simp
    ring
  rw [hfun] at hmul
  convert hmul using 1
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_pow, div_one]
  ring

private noncomputable def cesaroPhiGaussSum (p : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / (((n : ℝ) + p - 1 / 2) * ((n : ℝ) + p / 2 + 1 / 2))

private lemma continuousOn_cesaroPhiGaussSum :
    ContinuousOn cesaroPhiGaussSum (Set.Ioi 1) := by
  let f : ℕ → ℝ → ℝ := fun n p ↦ 1 / (((n : ℝ) + p - 1 / 2) * ((n : ℝ) + p / 2 + 1 / 2))
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 1 / (n : ℝ) ^ 2
  have hu : Summable u := by
    have hzeta := hasSum_zeta_two.summable
    refine hzeta.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    dsimp [u]
    simp [hn0]
  have hf_cont : ∀ n : ℕ, ContinuousOn (f n) (Set.Ioi 1) := by
    intro n
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun p hp ↦ ?_
    rw [Set.mem_Ioi] at hp
    have h1 : 0 < (n : ℝ) + p - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 0 < (n : ℝ) + p / 2 + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity
  have hbound : ∀ n : ℕ, ∀ p ∈ Set.Ioi (1 : ℝ), ‖f n p‖ ≤ u n := by
    intro n p hp
    rw [Set.mem_Ioi] at hp
    have h1 : 0 < (n : ℝ) + p - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 0 < (n : ℝ) + p / 2 + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
    rcases eq_or_ne n 0 with rfl | hn
    · dsimp [f]
      rw [show u 0 = 2 from rfl]
      simp only [Nat.cast_zero, zero_add]
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      nlinarith
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp [f]
      rw [show u n = 1 / (n : ℝ) ^ 2 from ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
      gcongr
      have ha : (n : ℝ) ≤ (n : ℝ) + p - 1 / 2 := by linarith
      have hb : (n : ℝ) ≤ (n : ℝ) + p / 2 + 1 / 2 := by linarith
      nlinarith
  exact continuousOn_tsum hf_cont hu hbound

private lemma hasDerivAt_logDeriv_cesaroPhi_two :
    HasDerivAt (fun p ↦ deriv cesaroPhi p / cesaroPhi p) ((5 - π ^ 2 / 2) / 2) 2 := by
  have hcontS : ContinuousAt cesaroPhiGaussSum 2 :=
    continuousOn_cesaroPhiGaussSum.continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hS2 : cesaroPhiGaussSum 2 = π ^ 2 / 2 - 4 := by
    have heq : (fun n : ℕ ↦ 1 / (((n : ℝ) + 2 - 1 / 2) * ((n : ℝ) + 2 / 2 + 1 / 2))) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 3 / 2) ^ 2 := by
      ext n; ring
    dsimp [cesaroPhiGaussSum]
    rw [heq, hasSum_one_div_add_three_halves_sq.tsum_eq]
  have hmul : HasDerivAt (fun p ↦ (1 - p / 2) * cesaroPhiGaussSum p)
      (-(1 / 2) * (π ^ 2 / 2 - 4)) 2 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : (fun p : ℝ ↦ slope (fun x ↦ (1 - x / 2) * cesaroPhiGaussSum x) 2 p) =ᶠ[𝓝[≠] 2]
        fun p : ℝ ↦ -(1 / 2) * cesaroPhiGaussSum p := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp2 : p - 2 ≠ 0 := sub_ne_zero.mpr hp
      rw [slope_def_field]
      norm_num
      field_simp [hp2]
      ring
    refine (Tendsto.congr' hslope.symm ?_)
    simpa [hS2] using (tendsto_const_nhds.mul (hcontS.tendsto.mono_left nhdsWithin_le_nhds))
  have hlog : HasDerivAt (fun p : ℝ ↦ log (2 * (1 - 1 / p))) (1 / 2 : ℝ) 2 := by
    have hinner : HasDerivAt (fun p : ℝ ↦ 2 * (1 - 1 / p)) (1 / 2 : ℝ) 2 := by
      have hd := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (2 : ℝ)).inv (by norm_num))
      convert hd.const_mul 2 using 1
      · ext p; simp [one_div]
      · norm_num
    convert hinner.log (by norm_num) using 1
    norm_num
  have hsum : HasDerivAt (fun p : ℝ ↦ log (2 * (1 - 1 / p)) + (1 - p / 2) * cesaroPhiGaussSum p)
      ((5 - π ^ 2 / 2) / 2) 2 := by
    convert hlog.add hmul using 1
    ring
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (2 : ℝ) ∈ Set.Ioi 1)] with p hp
  dsimp [cesaroPhiGaussSum]
  exact deriv_cesaroPhi_div_cesaroPhi_eq_tsum hp

/-- `fun p ↦ deriv cesaroPhi p / cesaroPhi p` is differentiable at `p = 2`. -/
theorem differentiableAt_logDeriv_cesaroPhi_two :
    DifferentiableAt ℝ (fun p ↦ deriv cesaroPhi p / cesaroPhi p) 2 :=
  hasDerivAt_logDeriv_cesaroPhi_two.differentiableAt

/-- Value of the derivative of `deriv cesaroPhi p / cesaroPhi p` at `p = 2`. -/
theorem deriv_logDeriv_cesaroPhi_two :
    deriv (fun p ↦ deriv cesaroPhi p / cesaroPhi p) 2 = (5 - π ^ 2 / 2) / 2 :=
  hasDerivAt_logDeriv_cesaroPhi_two.deriv

/-- Second logarithmic derivative `Φ''(2) / Φ(2) = (5 - π^2 / 2) / 2`. -/
theorem iteratedDeriv_two_cesaroPhi_div_two :
    iteratedDeriv 2 cesaroPhi 2 / cesaroPhi 2 = (5 - π ^ 2 / 2) / 2 := by
  have hphi2 : HasDerivAt cesaroPhi (deriv cesaroPhi 2) 2 :=
    (differentiableAt_cesaroPhi (by norm_num : (1 : ℝ) < 2)).hasDerivAt
  have hprod : HasDerivAt (fun p ↦ (deriv cesaroPhi p / cesaroPhi p) * cesaroPhi p)
      ((5 - π ^ 2 / 2) / 2 * cesaroPhi 2 +
        (deriv cesaroPhi 2 / cesaroPhi 2) * deriv cesaroPhi 2) 2 :=
    hasDerivAt_logDeriv_cesaroPhi_two.mul hphi2
  have heq : (fun p ↦ (deriv cesaroPhi p / cesaroPhi p) * cesaroPhi p) =ᶠ[𝓝 2]
      deriv cesaroPhi := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (2 : ℝ) ∈ Set.Ioi 1)] with p hp
    exact div_mul_cancel₀ _ (cesaroPhi_pos hp).ne'
  have h2 : HasDerivAt (deriv cesaroPhi) ((5 - π ^ 2 / 2) / 2) 2 := by
    have h' := hprod.congr_of_eventuallyEq heq.symm
    simpa [cesaroPhi_two, deriv_cesaroPhi_two] using h'
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv, cesaroPhi_two, div_one]

/-- Strict positivity `Φ''(2) > 0` at `p = 2`. -/
theorem iteratedDeriv_two_cesaroPhi_pos : 0 < iteratedDeriv 2 cesaroPhi 2 := by
  have h := iteratedDeriv_two_cesaroPhi_div_two
  rw [cesaroPhi_two, div_one] at h
  rw [h]
  nlinarith [pi_pos, pi_lt_d2]

/-! ### Global monotonicity and strict minimum Φ(p) > 1 for p ≠ 2 -/

private lemma hasSum_cesaroPhi_log_telescope {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦
      ∫ u in (-1 / 2 : ℝ)..(1 / 2),
        1 / (((n : ℝ) + (p + 1) / 2 + u) * ((n : ℝ) + p - 1 / 2 + u))) ∧
      ((p - 2) / 2) * ∑' n : ℕ,
        ∫ u in (-1 / 2 : ℝ)..(1 / 2),
          1 / (((n : ℝ) + (p + 1) / 2 + u) * ((n : ℝ) + p - 1 / 2 + u)) =
      log (2 * (1 - 1 / p)) := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) + (p + 1) / 2
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + p - 1 / 2
  let J : ℕ → ℝ := fun n ↦ ∫ u in (-1 / 2 : ℝ)..(1 / 2), 1 / ((a n + u) * (b n + u))
  let d : ℕ → ℝ := fun n ↦
    (log (a n + 1 / 2) - log (a n - 1 / 2)) - (log (b n + 1 / 2) - log (b n - 1 / 2))
  have ha_pos : ∀ n : ℕ, ∀ u ∈ uIcc (-1 / 2 : ℝ) (1 / 2), 0 < a n + u := by
    intro n u hu
    rw [uIcc_of_le (by norm_num)] at hu
    dsimp [a]
    linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
  have hb_pos : ∀ n : ℕ, ∀ u ∈ uIcc (-1 / 2 : ℝ) (1 / 2), 0 < b n + u := by
    intro n u hu
    rw [uIcc_of_le (by norm_num)] at hu
    dsimp [b]
    linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
  have hd_eq : ∀ n : ℕ, d n = ((p - 2) / 2) * J n := by
    intro n
    have hd_a : ∀ u ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t ↦ log (a n + t)) (1 / (a n + u)) u := by
      intro u hu
      simpa using ((hasDerivAt_id u).const_add (a n)).log (ha_pos n u hu).ne'
    have hd_b : ∀ u ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t ↦ log (b n + t)) (1 / (b n + u)) u := by
      intro u hu
      simpa using ((hasDerivAt_id u).const_add (b n)).log (hb_pos n u hu).ne'
    have hcont_a : IntervalIntegrable (fun u ↦ 1 / (a n + u)) volume (-1 / 2) (1 / 2) :=
      ContinuousOn.intervalIntegrable fun u hu ↦
        (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (ha_pos n u hu).ne').continuousWithinAt
    have hcont_b : IntervalIntegrable (fun u ↦ 1 / (b n + u)) volume (-1 / 2) (1 / 2) :=
      ContinuousOn.intervalIntegrable fun u hu ↦
        (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (hb_pos n u hu).ne').continuousWithinAt
    have hftc_a := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_a hcont_a
    have hftc_b := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_b hcont_b
    rw [show a n + -1 / 2 = a n - 1 / 2 by ring] at hftc_a
    rw [show b n + -1 / 2 = b n - 1 / 2 by ring] at hftc_b
    dsimp [d]
    rw [← hftc_a, ← hftc_b, ← intervalIntegral.integral_sub hcont_a hcont_b]
    have hdiff : ∀ u ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        1 / (a n + u) - 1 / (b n + u) = ((p - 2) / 2) * (1 / ((a n + u) * (b n + u))) := by
      intro u hu
      have ha0 := (ha_pos n u hu).ne'
      have hb0 := (hb_pos n u hu).ne'
      have hba : b n - a n = (p - 2) / 2 := by dsimp [a, b]; ring
      field_simp [ha0, hb0]
      linarith [hba]
    rw [intervalIntegral.integral_congr hdiff, intervalIntegral.integral_const_mul]
  have hJ_sum : Summable J := by
    have hzeta := hasSum_zeta_two.summable
    refine hzeta.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hle : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        1 / ((a n + u) * (b n + u)) ≤ 1 / (n : ℝ) ^ 2 := by
      intro u hu
      have ha_ge : (n : ℝ) ≤ a n + u := by dsimp [a]; linarith [hu.1]
      have hb_ge : (n : ℝ) ≤ b n + u := by dsimp [b]; linarith [hu.1]
      gcongr
      nlinarith
    have hcont : IntervalIntegrable
        (fun u ↦ 1 / ((a n + u) * (b n + u))) volume (-1 / 2) (1 / 2) :=
      ContinuousOn.intervalIntegrable fun u hu ↦
        (continuousAt_const.div
          ((continuousAt_const.add continuousAt_id).mul
            (continuousAt_const.add continuousAt_id))
          (mul_pos (ha_pos n u hu) (hb_pos n u hu)).ne').continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      hcont intervalIntegrable_const fun u hu ↦ hle u ⟨hu.1, hu.2⟩
    have hJ_nonneg : 0 ≤ J n := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
      have hu' : u ∈ uIcc (-1 / 2 : ℝ) (1 / 2) := by
        rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        exact hu
      exact div_nonneg zero_le_one (mul_pos (ha_pos n u hu') (hb_pos n u hu')).le
    rw [Real.norm_of_nonneg hJ_nonneg]
    have hconst_int : ∫ (_ : ℝ) in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ) / (n : ℝ) ^ 2 =
        1 / (n : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact hmono.trans hconst_int.le
  have hd_sum : Summable d := by
    have hfun : d = fun n ↦ ((p - 2) / 2) * J n := funext hd_eq
    rw [hfun]
    exact hJ_sum.mul_left ((p - 2) / 2)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, d n =
      (log (N + p / 2) - log (p / 2)) - (log (N + p - 1) - log (p - 1)) := by
    intro N
    have htele1 : ∑ n ∈ Finset.range N, (log (a n + 1 / 2) - log (a n - 1 / 2)) =
        log (N + p / 2) - log (p / 2) := by
      have heq : ∀ n : ℕ, log (a n + 1 / 2) - log (a n - 1 / 2) =
          log ((n + 1 : ℕ) + p / 2) - log ((n : ℝ) + p / 2) := by
        intro n
        dsimp [a]
        push_cast
        ring_nf
      simp_rw [heq]
      simpa using Finset.sum_range_sub (fun n : ℕ ↦ log ((n : ℝ) + p / 2)) N
    have htele2 : ∑ n ∈ Finset.range N, (log (b n + 1 / 2) - log (b n - 1 / 2)) =
        log (N + p - 1) - log (p - 1) := by
      have heq : ∀ n : ℕ, log (b n + 1 / 2) - log (b n - 1 / 2) =
          log ((n + 1 : ℕ) + p - 1) - log ((n : ℝ) + p - 1) := by
        intro n
        dsimp [b]
        push_cast
        ring_nf
      simp_rw [heq]
      simpa using Finset.sum_range_sub (fun n : ℕ ↦ log ((n : ℝ) + p - 1)) N
    dsimp [d]
    rw [Finset.sum_sub_distrib, htele1, htele2]
  have hlim_ratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + p / 2) / ((N : ℝ) + p - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + (p / 2) * ((N : ℝ)⁻¹)) atTop (𝓝 (1 + (p / 2) * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    have h2 : Tendsto (fun N : ℕ ↦ 1 + (p - 1) * ((N : ℝ)⁻¹)) atTop (𝓝 (1 + (p - 1) * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    have hdiv : Tendsto
        (fun N : ℕ ↦ (1 + (p / 2) * ((N : ℝ)⁻¹)) / (1 + (p - 1) * ((N : ℝ)⁻¹)))
        atTop (𝓝 1) := by
      have hdiv' : Tendsto
          (fun N : ℕ ↦ (1 + (p / 2) * ((N : ℝ)⁻¹)) / (1 + (p - 1) * ((N : ℝ)⁻¹)))
          atTop (𝓝 ((1 + (p / 2) * 0) / (1 + (p - 1) * 0))) :=
        h1.div h2 (by norm_num)
      simpa using hdiv'
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : (N : ℝ) + p - 1 ≠ 0 := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    field_simp [hN0, hden]
    ring
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, d n) atTop
      (𝓝 (log (2 * (1 - 1 / p)))) := by
    have hlog_eq : log (p - 1) - log (p / 2) = log (2 * (1 - 1 / p)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      rw [← log_div (by linarith) (by linarith)]
      congr 1
      field_simp [hp0]
    have hlog_lim := (continuousAt_log one_ne_zero).tendsto.comp hlim_ratio
    have hconst_lim := hlog_lim.const_add (log (2 * (1 - 1 / p)))
    simp only [Function.comp_def, log_one, add_zero] at hconst_lim
    refine hconst_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hnum : 0 < (N : ℝ) + p / 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hden : 0 < (N : ℝ) + p - 1 := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    rw [hpart N, ← hlog_eq, log_div hnum.ne' hden.ne']
    ring
  have htsum_d : ∑' n : ℕ, d n = log (2 * (1 - 1 / p)) :=
    tendsto_nhds_unique hd_sum.hasSum.tendsto_sum_nat hlim_sum
  have htsum_eq : ((p - 2) / 2) * ∑' n : ℕ, J n = log (2 * (1 - 1 / p)) := by
    rw [← tsum_mul_left]
    simpa [hd_eq] using htsum_d
  exact ⟨hJ_sum, htsum_eq⟩

private lemma one_div_mul_lt_integral_cesaroPhi {p : ℝ} (hp : 1 < p) (n : ℕ) :
    1 / (((n : ℝ) + (p + 1) / 2) * ((n : ℝ) + p - 1 / 2)) <
      ∫ u in (-1 / 2 : ℝ)..(1 / 2),
        1 / (((n : ℝ) + (p + 1) / 2 + u) * ((n : ℝ) + p - 1 / 2 + u)) := by
  let a : ℝ := (n : ℝ) + (p + 1) / 2
  let b : ℝ := (n : ℝ) + p - 1 / 2
  let g : ℝ → ℝ := fun u ↦ 1 / ((a + u) * (b + u))
  have ha1 : 1 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb_half : 1 / 2 < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos_pm : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 < a + u ∧ 0 < b + u ∧ 0 < a - u ∧ 0 < b - u := by
    intro u hu
    refine ⟨by linarith [hu.1], by linarith [hu.1], by linarith [hu.2], by linarith [hu.2]⟩
  have hg_cont_neg : IntervalIntegrable g volume (-1 / 2) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu
    have ha' : 0 < a + u := by linarith [hu.1]
    have hb' : 0 < b + u := by linarith [hu.1]
    positivity
  have hg_cont_pos : IntervalIntegrable g volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu
    have ha' : 0 < a + u := by linarith [hu.1]
    have hb' : 0 < b + u := by linarith [hu.1]
    positivity
  have hg_neg_cont : IntervalIntegrable (fun u ↦ g (-u)) volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu
    have ha' : 0 < a + -u := by linarith [hu.2]
    have hb' : 0 < b + -u := by linarith [hu.2]
    positivity
  have hsplit : ∫ u in (-1 / 2 : ℝ)..(1 / 2), g u = ∫ u in (0 : ℝ)..(1 / 2), (g u + g (-u)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_cont_neg hg_cont_pos]
    have hneg : ∫ u in (-1 / 2 : ℝ)..0, g u = ∫ u in (0 : ℝ)..(1 / 2), g (-u) := by
      have h := (intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1 / 2)).symm
      simpa only [neg_zero, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] using h
    rw [hneg, add_comm, ← intervalIntegral.integral_add hg_cont_pos hg_neg_cont]
  have hconst_eq : 1 / (a * b) = ∫ _u in (0 : ℝ)..(1 / 2), 2 / (a * b) := by
    simp [intervalIntegral.integral_const]
  have hdiff_id : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      (g u + g (-u)) - 2 / (a * b) =
        2 * u ^ 2 * (a ^ 2 + a * b + b ^ 2 - u ^ 2) /
          (a * b * ((a + u) * (b + u)) * ((a - u) * (b - u))) := by
    intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := hpos_pm u hu
    dsimp [g]
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    have heq : a + -u = a - u := by ring
    have heq' : b + -u = b - u := by ring
    rw [heq, heq']
    field_simp [ha0, hb0, h1.ne', h2.ne', h3.ne', h4.ne']
    ring
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 2 / (a * b) ≤ g u + g (-u) := by
    intro u hu
    rw [← sub_nonneg, hdiff_id u hu]
    obtain ⟨h1, h2, h3, h4⟩ := hpos_pm u hu
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
    have hnum : 0 ≤ a ^ 2 + a * b + b ^ 2 - u ^ 2 := by nlinarith
    positivity
  have hlt_pt : 2 / (a * b) < g (1 / 4) + g (-(1 / 4 : ℝ)) := by
    rw [show -(1 / 4 : ℝ) = -((1 / 4 : ℝ)) by rfl, ← sub_pos, hdiff_id (1 / 4) (by norm_num)]
    obtain ⟨h1, h2, h3, h4⟩ := hpos_pm (1 / 4) (by norm_num)
    have hnum : 0 < a ^ 2 + a * b + b ^ 2 - (1 / 4 : ℝ) ^ 2 := by nlinarith
    positivity
  have hcont_rhs : ContinuousOn (fun u ↦ g u + g (-u)) (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦ ?_)
      (ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦ ?_)
    · obtain ⟨h1, h2, _, _⟩ := hpos_pm u hu
      positivity
    · obtain ⟨_, _, h3, h4⟩ := hpos_pm u hu
      exact mul_ne_zero (by linarith : a + -u ≠ 0) (by linarith : b + -u ≠ 0)
  have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1 / 2) continuousOn_const hcont_rhs
    (fun u hu ↦ hle u ⟨hu.1.le, hu.2⟩) ⟨1 / 4, ⟨by norm_num, by norm_num⟩, hlt_pt⟩
  rw [← hconst_eq, ← hsplit] at hstrict
  exact hstrict

private lemma deriv_cesaroPhi_div_cesaroPhi_eq_mul_sub {p : ℝ} (hp : 1 < p) :
    ∃ D : ℝ, 0 < D ∧ deriv cesaroPhi p / cesaroPhi p = ((p - 2) / 2) * D := by
  let J : ℕ → ℝ := fun n ↦
    ∫ u in (-1 / 2 : ℝ)..(1 / 2),
      1 / (((n : ℝ) + (p + 1) / 2 + u) * ((n : ℝ) + p - 1 / 2 + u))
  let K : ℕ → ℝ := fun n ↦
    1 / (((n : ℝ) + p - 1 / 2) * ((n : ℝ) + p / 2 + 1 / 2))
  obtain ⟨hJ_sum, hJ_eq⟩ := hasSum_cesaroPhi_log_telescope hp
  have hK_sum : Summable K := summable_cesaroPhi_gaussTerm hp
  have hKJ : ∀ n : ℕ, K n < J n := fun n ↦ by
    have hlt := one_div_mul_lt_integral_cesaroPhi hp n
    have heq : 1 / (((n : ℝ) + (p + 1) / 2) * ((n : ℝ) + p - 1 / 2)) = K n := by
      dsimp [K]; ring
    rwa [heq] at hlt
  have htsum_lt : ∑' n : ℕ, K n < ∑' n : ℕ, J n :=
    hK_sum.tsum_lt_tsum (fun n ↦ (hKJ n).le) (hKJ 0) hJ_sum
  refine ⟨∑' n : ℕ, J n - ∑' n : ℕ, K n, sub_pos.mpr htsum_lt, ?_⟩
  rw [deriv_cesaroPhi_div_cesaroPhi_eq_tsum hp, ← hJ_eq]
  change ((p - 2) / 2) * ∑' n : ℕ, J n + (1 - p / 2) * ∑' n : ℕ, K n =
    ((p - 2) / 2) * (∑' n : ℕ, J n - ∑' n : ℕ, K n)
  ring

/-- For `1 < p < 2`, the derivative of `cesaroPhi` is strictly negative. -/
theorem deriv_cesaroPhi_lt_zero_of_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    deriv cesaroPhi p < 0 := by
  obtain ⟨D, hD, hquot⟩ := deriv_cesaroPhi_div_cesaroPhi_eq_mul_sub hp1
  have hquot_neg : deriv cesaroPhi p / cesaroPhi p < 0 := by
    rw [hquot]
    exact mul_neg_of_neg_of_pos (by linarith) hD
  have hphi_pos : 0 < cesaroPhi p := cesaroPhi_pos hp1
  exact (div_neg_iff.mp hquot_neg).elim
    (fun h ↦ absurd hphi_pos h.2.not_gt) (fun h ↦ h.1)

/-- For `2 < p`, the derivative of `cesaroPhi` is strictly positive. -/
theorem deriv_cesaroPhi_pos_of_two_lt {p : ℝ} (hp2 : 2 < p) :
    0 < deriv cesaroPhi p := by
  have hp1 : 1 < p := by linarith
  obtain ⟨D, hD, hquot⟩ := deriv_cesaroPhi_div_cesaroPhi_eq_mul_sub hp1
  have hquot_pos : 0 < deriv cesaroPhi p / cesaroPhi p := by
    rw [hquot]
    exact mul_pos (by linarith) hD
  have hphi_pos : 0 < cesaroPhi p := cesaroPhi_pos hp1
  exact (div_pos_iff.mp hquot_pos).elim (fun h ↦ h.1) (fun h ↦ absurd hphi_pos h.2.not_gt)

private lemma continuousOn_cesaroPhi_Ioi : ContinuousOn cesaroPhi (Set.Ioi 1) :=
  fun _ hx ↦ (differentiableAt_cesaroPhi hx).continuousAt.continuousWithinAt

/-- `cesaroPhi` is strictly decreasing on `(1, 2]`. -/
theorem strictAntiOn_cesaroPhi_Ioc : StrictAntiOn cesaroPhi (Set.Ioc 1 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 1 2)
    (continuousOn_cesaroPhi_Ioi.mono Set.Ioc_subset_Ioi_self) fun p hp ↦ ?_
  rw [interior_Ioc] at hp
  exact deriv_cesaroPhi_lt_zero_of_lt_two hp.1 hp.2

/-- `cesaroPhi` is strictly decreasing on `(1, 2)`. -/
theorem strictAntiOn_cesaroPhi_Ioo : StrictAntiOn cesaroPhi (Set.Ioo 1 2) :=
  strictAntiOn_cesaroPhi_Ioc.mono Set.Ioo_subset_Ioc_self

/-- `cesaroPhi` is strictly increasing on `[2, ∞)`. -/
theorem strictMonoOn_cesaroPhi_Ici : StrictMonoOn cesaroPhi (Set.Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2)
    (continuousOn_cesaroPhi_Ioi.mono (Set.Ici_subset_Ioi.mpr one_lt_two)) fun p hp ↦ ?_
  rw [interior_Ici] at hp
  exact deriv_cesaroPhi_pos_of_two_lt hp

/-- For `1 < p ≠ 2`, `cesaroPhi p` is strictly greater than `1`. -/
theorem one_lt_cesaroPhi_of_ne_two {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    1 < cesaroPhi p := by
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · simpa [cesaroPhi_two] using
      strictAntiOn_cesaroPhi_Ioc (⟨hp, hlt.le⟩ : p ∈ Set.Ioc 1 2) (⟨one_lt_two, le_rfl⟩) hlt
  · simpa [cesaroPhi_two] using
      strictMonoOn_cesaroPhi_Ici (le_rfl : (2 : ℝ) ∈ Set.Ici 2) hgt.le hgt

/-- Global lower bound `1 ≤ cesaroPhi p` for all `1 < p`. -/
theorem one_le_cesaroPhi {p : ℝ} (hp : 1 < p) : 1 ≤ cesaroPhi p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact cesaroPhi_two.ge
  · exact (one_lt_cesaroPhi_of_ne_two hp hp2).le

/-- Characterization of the global minimum: for `1 < p`, `Φ(p) = 1` if and only if `p = 2`. -/
theorem cesaroPhi_eq_one_iff {p : ℝ} (hp : 1 < p) : cesaroPhi p = 1 ↔ p = 2 := by
  constructor
  · intro h
    by_contra hp2
    exact (one_lt_cesaroPhi_of_ne_two hp hp2).ne' h
  · rintro rfl
    exact cesaroPhi_two

end Papers.arxiv_2601_01201
