module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2606_28454.ClosedForm
public import Papers.arxiv_2606_28454.Model

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Operating Regimes, Asymptotic Scaling Laws, and Analytic Crossover Thresholds

Formalization under standard Lean axioms of the operating-regime asymptotics (`thm:regions`
parts (a)–(c)), the small- and large-Fresnel-number analytic crossover bounds (`eq:smallNF`,
`supplementary.tex:174-191`), and the operational crossover map (`cor:map` parts (a),(c)) of
Marouan Mizmizi and Sanzhar Yergaliev, *From Focusing to Con-Focusing: Optimal Power Transfer in
Line-of-Sight Near-Field MIMO* (`arXiv:2606.28454v1`).

## Main declarations & source correspondence

- **Joint far-field (`thm:regions`(a))**: `abs_focusingAmp_sub_quad_le`,
  `abs_focusingGain_sub_quad_le`, `abs_focusingGain_sub_one_le`, `tendsto_focusingGain_zero`,
  `norm_steeringPhi_sub_one_le`, `norm_steeringAmp_sub_one_le`, `abs_steeringGain_sub_one_le`,
  `theorem_regions_part_a`.
- **MISO-like regime (`thm:regions`(b), `eq:misoNF`, `supplementary.tex:139-145`)**: `nuZeroParam`,
  `nuZeroParam_eq_tx_div_four`, `tendsto_steeringGain_miso_limit`,
  `exists_const_abs_focusingGain_sub_one_le`, `abs_norm_fresnelF_sq_div_sub_quarter`,
  `theorem_regions_part_b`.
- **Deep near-field (`thm:regions`(c), `eq:deepNF`, `supplementary.tex:147-167`)**:
  `abs_focusingGain_mul_sq_sub_one_le`, `norm_mul_steeringPhi_sub_asymp_le`,
  `abs_norm_steeringAmp_sub_sqrt_le`, `abs_norm_steeringAmp_one_sub_sqrt_le`,
  `theorem_regions_part_c`.
- **Analytic crossover bounds (`eq:smallNF`, `supplementary.tex:174-191`)**:
  `abs_amp_diff_sub_quad_le`, `focusingAmp_gt_norm_steeringAmp_of_small`,
  `steeringGain_lt_focusingGain_of_small`, `focusingGain_lt_steeringGain_of_large`,
  `focusingGain_lt_steeringGain_one_of_ge`.
- **Operational boundary (`cor:map`(a),(c), `main.tex:852-870`)**: `crossoverNF`,
  `crossoverNF_bddAbove`, `crossoverNF_nonempty`, `continuousOn_steeringGain_Ioi`,
  `focusingGain_crossoverNF_eq`, `corollary_map_part_a`, `corollary_map_part_c`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Trigonometric Taylor Bounds and Joint Far-Field Regime -/

private theorem cos_le_one_sub_sq_add_pow_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have h0 : f 0 ≤ f x := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp only [f]; fun_prop)
    (fun t _ ↦ by dsimp only [f]; exact DifferentiableAt.differentiableWithinAt (by fun_prop))
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t :=
        (((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
          ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t))).congr_deriv
          (by ring)
      rw [hd.deriv]; linarith [Real.sin_ge_sub_cube ht.le]) self_mem_Ici hx hx
  dsimp only [f] at h0; linarith [Real.cos_zero]

private theorem sin_le_sub_cube_add_pow_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have h0 : f 0 ≤ f x := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp only [f]; fun_prop)
    (fun t _ ↦ by dsimp only [f]; exact DifferentiableAt.differentiableWithinAt (by fun_prop))
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t :=
        (((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
          ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t))).congr_deriv
          (by ring)
      rw [hd.deriv]; linarith [cos_le_one_sub_sq_add_pow_four ht.le]) self_mem_Ici hx hx
  dsimp only [f] at h0; linarith [Real.sin_zero]

private theorem sinc_bounds (x : ℝ) :
    1 - x ^ 2 / 6 ≤ Real.sinc x ∧ Real.sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  suffices h : ∀ y : ℝ, 0 ≤ y →
      1 - y ^ 2 / 6 ≤ Real.sinc y ∧ Real.sinc y ≤ 1 - y ^ 2 / 6 + y ^ 4 / 120 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have hm := h (-x) (neg_nonneg.mpr hx); rw [Real.sinc_neg] at hm
      have h4 : (-x) ^ 4 = x ^ 4 := by ring
      exact ⟨by linarith [hm.1, neg_sq x], by linarith [hm.2, neg_sq x, h4]⟩
  intro y hy; rcases hy.eq_or_lt with rfl | hypos
  · simp
  · rw [Real.sinc_of_ne_zero hypos.ne', le_div_iff₀ hypos, div_le_iff₀ hypos]
    exact ⟨by linarith [Real.sin_ge_sub_cube hy], by linarith [sin_le_sub_cube_add_pow_five hy]⟩

private theorem exp_neg_I_re_im (θ : ℝ) :
    (Complex.exp (-Complex.I * (θ : ℂ))).re = Real.cos θ ∧
      (Complex.exp (-Complex.I * (θ : ℂ))).im = -Real.sin θ := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  exact ⟨by rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring,
    by rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring⟩

private theorem norm_exp_neg_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, (exp_neg_I_re_im θ).1, (exp_neg_I_re_im θ).2,
      sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.one_sub_sq_div_two_le_cos (x := θ)]
  nlinarith [norm_nonneg (Complex.exp (-Complex.I * (θ : ℂ)) - 1), abs_nonneg θ]

private theorem focusingAmp_nonneg (NF : ℝ) : 0 ≤ focusingAmp NF := by
  rcases lt_trichotomy NF 0 with hneg | rfl | hpos
  · rw [focusingAmp_of_ne_zero hneg.ne,
      show Real.pi * NF / 2 = -(Real.pi * (-NF) / 2) by ring, Real.sineIntegral_neg,
      show 2 / (Real.pi * NF) * -Real.sineIntegral (Real.pi * -NF / 2) =
        2 / (Real.pi * (-NF)) * Real.sineIntegral (Real.pi * (-NF) / 2) by
        field_simp [Real.pi_pos.ne', hneg.ne]]
    have hpos' : 0 < -NF := neg_pos.mpr hneg
    exact (focusingAmp_of_ne_zero hpos'.ne' ▸ focusingAmp_pos_of_pos hpos').le
  · simp
  · exact (focusingAmp_pos_of_pos hpos).le

private theorem focusingAmp_le_one (NF : ℝ) : focusingAmp NF ≤ 1 := by
  rw [focusingAmp_eq_integral]
  exact (intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun u : ℝ ↦
      Real.sinc (Real.pi * NF * u)).intervalIntegrable _ _)
    intervalIntegrable_const fun _ _ ↦ Real.sinc_le_one _).trans_eq (by norm_num)

private theorem focusingGain_le_one (NF : ℝ) : focusingGain NF ≤ 1 := by
  rw [focusingGain_def]; nlinarith [focusingAmp_nonneg NF, focusingAmp_le_one NF]

private theorem focusingAmp_sub_quad_bounds (NF : ℝ) :
    0 ≤ focusingAmp NF - (1 - Real.pi ^ 2 * NF ^ 2 / 72) ∧
      focusingAmp NF - (1 - Real.pi ^ 2 * NF ^ 2 / 72) ≤ Real.pi ^ 4 / 9600 * NF ^ 4 := by
  have hlo_int : ∫ u in (-1 / 2 : ℝ)..(1 / 2), (1 - (Real.pi * NF * u) ^ 2 / 6) =
      1 - Real.pi ^ 2 * NF ^ 2 / 72 := by
    rw [show (fun u : ℝ ↦ 1 - (Real.pi * NF * u) ^ 2 / 6) =
        fun u : ℝ ↦ (1 : ℝ) - (Real.pi ^ 2 * NF ^ 2 / 6) * u ^ 2 by ext u; ring,
      intervalIntegral.integral_sub intervalIntegrable_const
        (((continuous_pow 2).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have hhi_int : ∫ u in (-1 / 2 : ℝ)..(1 / 2),
        (1 - (Real.pi * NF * u) ^ 2 / 6 + (Real.pi * NF * u) ^ 4 / 120) =
      1 - Real.pi ^ 2 * NF ^ 2 / 72 + Real.pi ^ 4 / 9600 * NF ^ 4 := by
    rw [show (fun u : ℝ ↦ 1 - (Real.pi * NF * u) ^ 2 / 6 + (Real.pi * NF * u) ^ 4 / 120) =
        fun u : ℝ ↦ (1 - (Real.pi * NF * u) ^ 2 / 6) + (Real.pi ^ 4 * NF ^ 4 / 120) * u ^ 4 by
        ext u; ring,
      intervalIntegral.integral_add ((by fun_prop : Continuous fun u : ℝ ↦
        1 - (Real.pi * NF * u) ^ 2 / 6).intervalIntegrable _ _)
        (((continuous_pow 4).const_mul _).intervalIntegrable _ _),
      hlo_int, intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have h1 := hlo_int ▸ focusingAmp_eq_integral NF ▸ intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun u : ℝ ↦ 1 - (Real.pi * NF * u) ^ 2 / 6).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.sinc (Real.pi * NF * u)).intervalIntegrable _ _)
    fun u _ ↦ (sinc_bounds (Real.pi * NF * u)).1
  have h2 := hhi_int ▸ focusingAmp_eq_integral NF ▸ intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.sinc (Real.pi * NF * u)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ ↦
      1 - (Real.pi * NF * u) ^ 2 / 6 + (Real.pi * NF * u) ^ 4 / 120).intervalIntegrable _ _)
    fun u _ ↦ (sinc_bounds (Real.pi * NF * u)).2
  exact ⟨by linarith, by linarith⟩

/-- Quartic Taylor bound for the focusing field amplitude (`supplementary.tex:176`). -/
theorem abs_focusingAmp_sub_quad_le (NF : ℝ) :
    |focusingAmp NF - (1 - Real.pi ^ 2 * NF ^ 2 / 72)| ≤ Real.pi ^ 4 / 9600 * NF ^ 4 := by
  rw [abs_of_nonneg (focusingAmp_sub_quad_bounds NF).1]; exact (focusingAmp_sub_quad_bounds NF).2

/-- Quartic Taylor bound for the focusing power gain (`thm:regions`(a)). -/
theorem abs_focusingGain_sub_quad_le (NF : ℝ) :
    |focusingGain NF - (1 - Real.pi ^ 2 / 36 * NF ^ 2)| ≤ 13 * Real.pi ^ 4 / 32400 * NF ^ 4 := by
  have hb := focusingAmp_sub_quad_bounds NF
  set f := focusingAmp NF; set c := Real.pi ^ 2 * NF ^ 2 / 72; set r := f - (1 - c)
  have hf0 : 0 ≤ f := focusingAmp_nonneg NF
  have hf1 : f ≤ 1 := focusingAmp_le_one NF
  have hc0 : 0 ≤ c := by positivity
  have hid : focusingGain NF - (1 - Real.pi ^ 2 / 36 * NF ^ 2) = (f + 1) * r + c * (1 - f) := by
    rw [focusingGain_def]; dsimp only [f, c, r]; ring
  rw [hid, abs_of_nonneg
    (add_nonneg (mul_nonneg (by linarith) hb.1) (mul_nonneg hc0 (by linarith)))]
  calc (f + 1) * r + c * (1 - f)
      ≤ 2 * (Real.pi ^ 4 / 9600 * NF ^ 4) + c * c :=
        add_le_add (mul_le_mul (by linarith) hb.2 hb.1 zero_le_two)
          (mul_le_mul_of_nonneg_left (by linarith [hb.1]) hc0)
    _ = 13 * Real.pi ^ 4 / 32400 * NF ^ 4 := by dsimp only [c]; ring

/-- Quadratic bound $|G_{\mathrm{foc}}(N_{\mathrm{F}}) - 1| \le (\pi^2 / 36) N_{\mathrm{F}}^2$. -/
theorem abs_focusingGain_sub_one_le (NF : ℝ) :
    |focusingGain NF - 1| ≤ Real.pi ^ 2 / 36 * NF ^ 2 := by
  have hb := (focusingAmp_sub_quad_bounds NF).1
  have hf0 : 0 ≤ focusingAmp NF := focusingAmp_nonneg NF
  have hf1 : focusingAmp NF ≤ 1 := focusingAmp_le_one NF
  rw [focusingGain_def, show focusingAmp NF ^ 2 - 1 = -(1 - focusingAmp NF) * (focusingAmp NF + 1)
      by ring, abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  calc (1 - focusingAmp NF) * (focusingAmp NF + 1)
      ≤ (Real.pi ^ 2 * NF ^ 2 / 72) * 2 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    _ = Real.pi ^ 2 / 36 * NF ^ 2 := by ring

/-- Far-field limit $\lim_{N_{\mathrm{F}} \to 0} G_{\mathrm{foc}}(N_{\mathrm{F}}) = 1$. -/
theorem tendsto_focusingGain_zero : Tendsto focusingGain (𝓝 0) (𝓝 1) := by
  rw [funext focusingGain_def]; simpa using tendsto_focusingAmp_zero.pow 2

/-- Linear far-field bound $\|\varphi(\nu) - 1\| \le \pi \nu / 6$ for $\nu \ge 0$. -/
theorem norm_steeringPhi_sub_one_le {ν : ℝ} (hν : 0 ≤ ν) :
    ‖steeringPhi ν - 1‖ ≤ Real.pi * ν / 6 := by
  have h1 : (2 : ℂ) * (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ)) = 1 := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
    norm_num
  have hdiff : steeringPhi ν - 1 = 2 * ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) - 1) := by
    nth_rw 1 [steeringPhi_eq_integral hν, ← h1]
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun u : ℝ ↦ ((1 - u : ℝ) : ℂ)).intervalIntegrable 0 1)]
    exact congrArg (2 * ·) (intervalIntegral.integral_congr fun u _ ↦ by ring)
  rw [hdiff, norm_mul, Complex.norm_ofNat]
  refine ((mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    zero_le_two).trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun u : ℝ ↦ ‖((1 - u : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) - 1)‖).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * (Real.pi * ν * u ^ 2)).intervalIntegrable
        0 1) fun u hu ↦ ?_) zero_le_two)).trans_eq ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    exact mul_le_mul_of_nonneg_left ((norm_exp_neg_I_sub_one_le _).trans_eq
      (abs_of_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hν) (sq_nonneg u))))
      (sub_nonneg.mpr hu.2)
  · rw [show (fun u : ℝ ↦ (1 - u) * (Real.pi * ν * u ^ 2)) =
        fun u : ℝ ↦ (Real.pi * ν) * u ^ 2 - (Real.pi * ν) * u ^ 3 by ext u; ring,
      intervalIntegral.integral_sub (((continuous_pow 2).const_mul _).intervalIntegrable 0 1)
        (((continuous_pow 3).const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    norm_num; ring

/-- Unit-interval representation $F(\sqrt{2\nu}) / \sqrt{2\nu} = \int_0^1 e^{-i\pi\nu u^2}\,du$
for $\nu > 0$. -/
private theorem fresnelF_div_sqrt_eq_integral {ν : ℝ} (hν : 0 < ν) :
    fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) =
      ∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) := by
  set z := Real.sqrt (2 * ν)
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos two_pos hν)
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ)))
    (a := (0 : ℝ)) (b := 1) hz.ne'
  rw [mul_zero, mul_one, Complex.real_smul, ← fresnelF_eq_integral] at hcomp
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hz.ne'), mul_comm _ (z : ℂ)]; symm
  calc ((z : ℂ) * ∫ u in (0 : ℝ)..1,
          Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)))
      = (z : ℂ) * ∫ u in (0 : ℝ)..1,
          Complex.exp (-Complex.I * ((Real.pi / 2 * (z * u) ^ 2 : ℝ) : ℂ)) := by
        congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
        congr 3; rw [mul_pow, Real.sq_sqrt (mul_pos two_pos hν).le]; ring
    _ = fresnelF z := by
        rw [hcomp, ← mul_assoc, show (z : ℂ) * ((z⁻¹ : ℝ) : ℂ) = 1 by
          exact_mod_cast mul_inv_cancel₀ hz.ne', one_mul]

private theorem integrableOn_fresnelF_div_sqrt {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun ν : ℝ ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ))
      (Ioc a b) := by
  have hcont : ContinuousOn
      (fun ν : ℝ ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)) (Ioc a b) :=
    fun ν hν ↦ ContinuousAt.continuousWithinAt <|
      (continuous_fresnelF.comp (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id))).continuousAt.div
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (continuous_const.mul continuous_id))).continuousAt
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (ha.trans_lt hν.1))).ne')
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
  have hz : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (mul_pos two_pos (ha.trans_lt hν.1))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
  exact (div_le_one hz).mpr (norm_fresnelF_le hz.le)

/-- Average integral representation of `steeringAmp` over $[\nu_-, \nu_+]$ for $N_{\mathrm{F}} > 0$
and $\rho > 0$. -/
private theorem steeringAmp_eq_avg_integral {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ) :
    steeringAmp NF ρ =
      ((1 / NF : ℝ) : ℂ) * ∫ ν in nuMinusParam NF ρ..nuPlusParam NF ρ,
        fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) := by
  have hab : nuMinusParam NF ρ ≤ nuPlusParam NF ρ := by
    linarith [nuPlusParam_sub_nuMinusParam NF ρ]
  rw [steeringAmp_of_ne_zero hNF.ne',
    mul_steeringPhi_sub_eq_integral (nuMinusParam_nonneg hNF.le hρ) hab]
  push_cast; ring

private theorem norm_steeringAmp_sub_const_le {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ)
    (c : ℂ) {M : ℝ}
    (hpt : ∀ ν ∈ Ioc (nuMinusParam NF ρ) (nuPlusParam NF ρ),
      ‖fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) - c‖ ≤ M) :
    ‖steeringAmp NF ρ - c‖ ≤ M := by
  set a := nuMinusParam NF ρ; set b := nuPlusParam NF ρ
  have ha : 0 ≤ a := nuMinusParam_nonneg hNF.le hρ
  have hab : a ≤ b := by linarith [nuPlusParam_sub_nuMinusParam NF ρ]
  have hba : b - a = NF := nuPlusParam_sub_nuMinusParam NF ρ
  let g : ℝ → ℂ := fun ν ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)
  have hg_int : IntegrableOn g (Ioc a b) := integrableOn_fresnelF_div_sqrt ha
  have hc_int : ((1 / NF : ℝ) : ℂ) * (∫ _ν in a..b, c) = c := by
    rw [intervalIntegral.integral_const, Complex.real_smul, hba, ← mul_assoc,
      show ((1 / NF : ℝ) : ℂ) * (NF : ℂ) = 1 by exact_mod_cast one_div_mul_cancel hNF.ne', one_mul]
  have hdiff : steeringAmp NF ρ - c = ((1 / NF : ℝ) : ℂ) * ∫ ν in a..b, (g ν - c) := by
    nth_rw 1 [steeringAmp_eq_avg_integral hNF hρ, ← hc_int]
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hg_int) intervalIntegrable_const]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hNF.le),
    intervalIntegral.integral_of_le hab]
  refine ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (hg_int.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt)
      (by positivity))).trans_eq ?_
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul, hba]; field_simp [hNF.ne']

private theorem norm_steeringAmp_le_one {NF ρ : ℝ} (hNF : 0 ≤ NF) (hρ : 0 < ρ) :
    ‖steeringAmp NF ρ‖ ≤ 1 := by
  rcases hNF.eq_or_lt with rfl | hNFpos
  · simp
  · simpa using norm_steeringAmp_sub_const_le hNFpos hρ 0 fun ν hν ↦ by
      have hz : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (mul_pos two_pos
        ((nuMinusParam_nonneg hNFpos.le hρ).trans_lt hν.1))
      rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
      exact (div_le_one hz).mpr (norm_fresnelF_le hz.le)

/-- Linear far-field bound for the steering field amplitude: for $N_{\mathrm{F}} > 0$ and
$\rho > 0$, $\|I_{\mathrm{FF}}(N_{\mathrm{F}}, \rho) - 1\| \le (\pi / 3) \nu_+(N_{\mathrm{F}},
\rho)$. -/
theorem norm_steeringAmp_sub_one_le {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ) :
    ‖steeringAmp NF ρ - 1‖ ≤ Real.pi / 3 * nuPlusParam NF ρ := by
  refine norm_steeringAmp_sub_const_le hNF hρ 1 fun ν hν ↦ ?_
  have hνpos : 0 < ν := (nuMinusParam_nonneg hNF.le hρ).trans_lt hν.1
  have h1 : ∫ _u in (0 : ℝ)..1, (1 : ℂ) = 1 := by simp
  have hrew : fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) - 1 =
      ∫ u in (0 : ℝ)..1,
        (Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) - 1) := by
    nth_rw 1 [fresnelF_div_sqrt_eq_integral hνpos, ← h1]
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 1)
      intervalIntegrable_const]
  rw [hrew]
  refine ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun u : ℝ ↦
        ‖Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) - 1‖).intervalIntegrable 0 1)
      (((continuous_pow 2).const_mul (Real.pi * nuPlusParam NF ρ)).intervalIntegrable 0 1)
      fun u _ ↦ ?_)).trans_eq ?_
  · exact (norm_exp_neg_I_sub_one_le _).trans
      ((abs_of_nonneg (a := Real.pi * ν * u ^ 2) (by positivity)).le.trans (by gcongr; exact hν.2))
  · rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

/-- Linear far-field bound for the steering power gain: for $N_{\mathrm{F}} > 0$ and $\rho > 0$,
$|G_{\mathrm{FF}}(N_{\mathrm{F}}, \rho) - 1| \le (2\pi / 3) \nu_+(N_{\mathrm{F}}, \rho)$. -/
theorem abs_steeringGain_sub_one_le {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ) :
    |steeringGain NF ρ - 1| ≤ 2 * Real.pi / 3 * nuPlusParam NF ρ := by
  have hnn : 0 ≤ ‖steeringAmp NF ρ‖ + 1 := by linarith [norm_nonneg (steeringAmp NF ρ)]
  rw [steeringGain_def, show ‖steeringAmp NF ρ‖ ^ 2 - 1 =
      (‖steeringAmp NF ρ‖ - 1) * (‖steeringAmp NF ρ‖ + 1) by ring, abs_mul, abs_of_nonneg hnn]
  have h1 : |‖steeringAmp NF ρ‖ - 1| ≤ ‖steeringAmp NF ρ - 1‖ := by
    simpa using abs_norm_sub_norm_le (steeringAmp NF ρ) 1
  have h2 : ‖steeringAmp NF ρ‖ + 1 ≤ 2 := by linarith [norm_steeringAmp_le_one hNF.le hρ]
  exact (mul_le_mul (h1.trans (norm_steeringAmp_sub_one_le hNF hρ)) h2
    hnn (mul_nonneg (by positivity) (nuPlusParam_nonneg hNF.le hρ))).trans_eq (by ring)

/-- Joint far-field regime (`thm:regions`(a)): whenever $N_{\mathrm{F}} > 0$ and $0 < \rho \le 1$,
$N_{\mathrm{F}} \le \nu_+(N_{\mathrm{F}}, \rho)$, $|G_{\mathrm{foc}}(N_{\mathrm{F}}) - 1| \le
(\pi^2 / 36) \nu_+(N_{\mathrm{F}}, \rho)^2$, $|G_{\mathrm{FF}}(N_{\mathrm{F}}, \rho) - 1| \le
(2\pi / 3) \nu_+(N_{\mathrm{F}}, \rho)$, and consequently both $G_{\mathrm{foc}}$ and
$G_{\mathrm{FF}}$ converge uniformly to $1$ as $\nu_+(N_{\mathrm{F}}, \rho) \to 0$. -/
theorem theorem_regions_part_a :
    (∀ {NF ρ : ℝ}, 0 < NF → 0 < ρ → NF ≤ nuPlusParam NF ρ ∧
      |focusingGain NF - 1| ≤ Real.pi ^ 2 / 36 * nuPlusParam NF ρ ^ 2 ∧
      |steeringGain NF ρ - 1| ≤ 2 * Real.pi / 3 * nuPlusParam NF ρ) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ {NF ρ : ℝ}, 0 < NF → 0 < ρ → nuPlusParam NF ρ < δ →
      |focusingGain NF - 1| < ε ∧ |steeringGain NF ρ - 1| < ε) := by
  have hNF_le : ∀ {NF ρ : ℝ}, 0 < NF → 0 < ρ → NF ≤ nuPlusParam NF ρ := fun {NF ρ} hNF hρ ↦ by
    linarith [nuPlusParam_sub_nuMinusParam NF ρ, nuMinusParam_nonneg hNF.le hρ]
  have hb1 : ∀ {NF ρ : ℝ}, 0 < NF → 0 < ρ →
      |focusingGain NF - 1| ≤ Real.pi ^ 2 / 36 * nuPlusParam NF ρ ^ 2 := fun hNF hρ ↦
    (abs_focusingGain_sub_one_le _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNF.le (hNF_le hNF hρ) 2) (by positivity))
  refine ⟨fun hNF hρ ↦ ⟨hNF_le hNF hρ, hb1 hNF hρ, abs_steeringGain_sub_one_le hNF hρ⟩,
    fun ε hε ↦ ⟨min 1 (ε / 3), lt_min zero_lt_one (by positivity), fun {NF ρ} hNF hρ hlt ↦ ?_⟩⟩
  have hνp0 : 0 ≤ nuPlusParam NF ρ := nuPlusParam_nonneg hNF.le hρ
  have hνp2 : nuPlusParam NF ρ ^ 2 ≤ nuPlusParam NF ρ := by
    nlinarith [hlt.trans_le (min_le_left _ _)]
  have hνpε : nuPlusParam NF ρ < ε / 3 := hlt.trans_le (min_le_right _ _)
  have hp2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  exact ⟨(hb1 hNF hρ).trans_lt (by nlinarith [Real.pi_lt_four]),
    (abs_steeringGain_sub_one_le hNF hρ).trans_lt (by nlinarith [Real.pi_lt_four])⟩

/-! ### Part 2: MISO-Like Regime and Single-Aperture Fresnel Limit -/

/-- Single-aperture transmit Fresnel parameter $\nu_0(N_{\mathrm{F}}, \rho) = N_{\mathrm{F}} /
(4 \rho)$. -/
def nuZeroParam (NF ρ : ℝ) : ℝ := NF / (4 * ρ)

theorem nuZeroParam_def (NF ρ : ℝ) : nuZeroParam NF ρ = NF / (4 * ρ) := rfl

/-- On any physical link $L$, $\nu_0(N_{\mathrm{F}}, \rho) = N_{\mathrm{t}} / 4 =
L_{\mathrm{t}}^2 / (4 \lambda D)$. -/
theorem nuZeroParam_eq_tx_div_four (L : LinearApertureLink) :
    nuZeroParam (fresnelNumber L) (apertureRatio L) = txFresnelNumber L / 4 := by
  rw [nuZeroParam_def, txFresnelNumber_eq_div_ratio]; ring

private theorem nuPlusParam_miso (ν₀ ρ : ℝ) (hρ : ρ ≠ 0) :
    nuPlusParam (4 * ρ * ν₀) ρ = ν₀ * (1 + ρ) ^ 2 := by
  rw [nuPlusParam_def, symRatio_def]; field_simp [hρ]; ring

private theorem nuMinusParam_miso (ν₀ ρ : ℝ) (hρ : ρ ≠ 0) :
    nuMinusParam (4 * ρ * ν₀) ρ = ν₀ * (1 - ρ) ^ 2 := by
  rw [nuMinusParam_def, symRatio_def]; field_simp [hρ]; ring

/-- Exact MISO limit as $\rho \to 0^+$ at fixed $\nu_0 > 0$:
$\lim_{\rho \to 0^+} G_{\mathrm{FF}}(4 \rho \nu_0, \rho) = |F(\sqrt{2\nu_0})|^2 / (2\nu_0)$. -/
theorem tendsto_steeringGain_miso_limit {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (fun ρ : ℝ ↦ steeringGain (4 * ρ * ν₀) ρ) (𝓝[>] 0)
      (𝓝 (‖fresnelF (Real.sqrt (2 * ν₀))‖ ^ 2 / (2 * ν₀))) := by
  let g : ℝ → ℂ := fun ν ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)
  have hg_cont : ContinuousAt g ν₀ :=
    (continuous_fresnelF.comp (Real.continuous_sqrt.comp
      (continuous_const.mul continuous_id))).continuousAt.div
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id))).continuousAt
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hν₀)).ne')
  have hamp : Tendsto (fun ρ : ℝ ↦ steeringAmp (4 * ρ * ν₀) ρ) (𝓝[>] 0) (𝓝 (g ν₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < δ / (3 * ν₀)))] with
      ρ ⟨hρ0, hρr⟩
    have hρ1 : ρ < 1 := hρr.trans_le (min_le_left _ _)
    have hρδ : 3 * ν₀ * ρ < δ := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 3 * ν₀)).mp (hρr.trans_le (min_le_right _ _))]
    set NF := 4 * ρ * ν₀
    have hNF : 0 < NF := by positivity
    rw [dist_eq_norm]
    refine (norm_steeringAmp_sub_const_le hNF hρ0 (g ν₀) fun ν hν ↦ ?_).trans_lt (half_lt_self hε)
    have hlo : ν₀ - 3 * ν₀ * ρ < nuMinusParam NF ρ := by
      dsimp only [NF]; rw [nuMinusParam_miso ν₀ ρ hρ0.ne']; nlinarith [sq_nonneg ρ]
    have hhi : nuPlusParam NF ρ ≤ ν₀ + 3 * ν₀ * ρ := by
      dsimp only [NF]; rw [nuPlusParam_miso ν₀ ρ hρ0.ne']; nlinarith
    rw [show fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) = g ν from rfl,
      ← dist_eq_norm]
    exact (hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hν.1], by linarith [hν.2]⟩)).le
  have hnorm_sq : ‖g ν₀‖ ^ 2 = ‖fresnelF (Real.sqrt (2 * ν₀))‖ ^ 2 / (2 * ν₀) := by
    dsimp only [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (mul_pos two_pos hν₀).le]
  rw [← hnorm_sq]
  exact (hamp.norm.pow 2).congr fun ρ ↦ (steeringGain_def _ _).symm

/-- Uniform $O(N_{\mathrm{F}}^2)$ focusing bound on $(0, M]$ (`thm:regions`(b)). -/
theorem exists_const_abs_focusingGain_sub_one_le (M : ℝ) :
    ∃ C > 0, ∀ {NF : ℝ}, 0 < NF → NF ≤ M → |focusingGain NF - 1| ≤ C * NF ^ 2 :=
  ⟨Real.pi ^ 2 / 36, by positivity, fun _ _ ↦ abs_focusingGain_sub_one_le _⟩

private theorem norm_one_sub_I_eq : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

private theorem norm_one_sub_I_div_two : ‖((1 - Complex.I) / 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, norm_one_sub_I_eq, Complex.norm_ofNat, eq_div_iff (Real.sqrt_pos.mpr two_pos).ne',
    div_mul_eq_mul_div, Real.mul_self_sqrt zero_le_two, div_self two_ne_zero]

/-- Asymptotic expansion of the MISO Fresnel power factor (`eq:misoNF`): for all $\nu_0 > 0$,
$\bigl||F(\sqrt{2\nu_0})|^2 / (2\nu_0) - 1 / (4\nu_0)\bigr| \le (3 / (\sqrt{2}\pi)) /
(\nu_0 \sqrt{\nu_0})$. -/
theorem abs_norm_fresnelF_sq_div_sub_quarter {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    |‖fresnelF (Real.sqrt (2 * ν₀))‖ ^ 2 / (2 * ν₀) - 1 / (4 * ν₀)| ≤
      (3 / (Real.sqrt 2 * Real.pi)) / (ν₀ * Real.sqrt ν₀) := by
  set z := Real.sqrt (2 * ν₀); set L₀ : ℂ := (1 - Complex.I) / 2
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos two_pos hν₀)
  have hL₀ : ‖L₀‖ = 1 / Real.sqrt 2 := norm_one_sub_I_div_two
  have hL₀_le1 : ‖L₀‖ ≤ 1 := by
    rw [hL₀, div_le_one (Real.sqrt_pos.mpr two_pos)]; exact Real.one_le_sqrt.mpr one_le_two
  have hL₀_sq : ‖L₀‖ ^ 2 = 1 / 2 := by rw [hL₀, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hsum_le : ‖fresnelF z‖ + ‖L₀‖ ≤ 3 := by
    rcases le_or_gt z 1 with hz1 | hz1
    · linarith [norm_fresnelF_le hz.le]
    · have hfz : ‖fresnelF z‖ ≤ ‖L₀‖ + 2 / (Real.pi * z) := by
        rw [show fresnelF z = (fresnelF z - L₀) + L₀ by ring]
        linarith [norm_add_le (fresnelF z - L₀) L₀, norm_fresnelF_sub_limit_le hz]
      have hdiv : 2 / (Real.pi * z) ≤ 1 := by
        rw [div_le_one (mul_pos Real.pi_pos hz)]; nlinarith [Real.pi_gt_three]
      linarith
  have hsum_nn : 0 ≤ ‖fresnelF z‖ + ‖L₀‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnum : |‖fresnelF z‖ ^ 2 - 1 / 2| ≤ 6 / (Real.pi * z) := by
    rw [← hL₀_sq, show ‖fresnelF z‖ ^ 2 - ‖L₀‖ ^ 2 =
      (‖fresnelF z‖ - ‖L₀‖) * (‖fresnelF z‖ + ‖L₀‖) by ring, abs_mul, abs_of_nonneg hsum_nn]
    exact (mul_le_mul ((abs_norm_sub_norm_le _ _).trans (norm_fresnelF_sub_limit_le hz))
      hsum_le hsum_nn (by positivity)).trans_eq (by ring)
  rw [show ‖fresnelF z‖ ^ 2 / (2 * ν₀) - 1 / (4 * ν₀) = (‖fresnelF z‖ ^ 2 - 1 / 2) / (2 * ν₀) by
      field_simp [hν₀.ne']; ring, abs_div, abs_of_pos (mul_pos two_pos hν₀)]
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
  dsimp only [z]; rw [Real.sqrt_mul zero_le_two]
  field_simp [Real.pi_pos.ne', hν₀.ne', (Real.sqrt_pos.mpr two_pos).ne',
    (Real.sqrt_pos.mpr hν₀).ne']; ring

/-- Uniform MISO-edge regime (`thm:regions`(b), `eq:misoNF`): for every $M > 0$ there exist
constants $C_1, C_2 > 0$ such that whenever $0 < N_{\mathrm{F}} \le M$, $0 < \rho \le 1$, and
$M \le \nu_0(N_{\mathrm{F}}, \rho)$, one has $|G_{\mathrm{foc}}(N_{\mathrm{F}}) - 1| \le
C_1 N_{\mathrm{F}}^2$ and $|4 \nu_0(N_{\mathrm{F}}, \rho) G_{\mathrm{FF}}(N_{\mathrm{F}}, \rho) -
1| \le C_2 / \sqrt{\nu_0(N_{\mathrm{F}}, \rho)}$. -/
theorem theorem_regions_part_b (M : ℝ) (hM : 0 < M) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {NF ρ : ℝ}, 0 < NF → NF ≤ M → 0 < ρ → ρ ≤ 1 →
      M ≤ nuZeroParam NF ρ →
      |focusingGain NF - 1| ≤ C₁ * NF ^ 2 ∧
      |4 * nuZeroParam NF ρ * steeringGain NF ρ - 1| ≤ C₂ / Real.sqrt (nuZeroParam NF ρ) := by
  set C₀ : ℝ := 32 / (9 * Real.pi) + 3 * Real.sqrt M / 7
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨Real.pi ^ 2 / 36, by positivity, C₀ * (2 + C₀ / Real.sqrt M), by positivity, ?_⟩
  intro NF ρ hNF hNFM hρ _ hMν₀
  refine ⟨abs_focusingGain_sub_one_le NF, ?_⟩
  set ν₀ := nuZeroParam NF ρ
  have hν₀_pos : 0 < ν₀ := hM.trans_le hMν₀
  have hNF_eq : NF = 4 * ρ * ν₀ := by dsimp only [ν₀]; rw [nuZeroParam_def]; field_simp [hρ.ne']
  have hρ_quarter : ρ ≤ 1 / 4 := by
    have h1 : 4 * ρ * M ≤ NF := by rw [hNF_eq]; exact mul_le_mul_of_nonneg_left hMν₀ (by positivity)
    nlinarith [h1.trans hNFM]
  set a := nuMinusParam NF ρ; set b := nuPlusParam NF ρ
  have ha_eq : a = ν₀ * (1 - ρ) ^ 2 := by
    dsimp only [a]; rw [hNF_eq]; exact nuMinusParam_miso ν₀ ρ hρ.ne'
  have hb_eq : b = ν₀ * (1 + ρ) ^ 2 := by
    dsimp only [b]; rw [hNF_eq]; exact nuPlusParam_miso ν₀ ρ hρ.ne'
  have ha_lo : 9 / 16 * ν₀ ≤ a := by
    rw [ha_eq]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith : (3 / 4 : ℝ) ≤ 1 - ρ)
      2]
  set L₀ : ℂ := (1 - Complex.I) / 2
  have hL₀ : ‖L₀‖ = 1 / Real.sqrt 2 := norm_one_sub_I_div_two
  set A₀ : ℂ := L₀ / ((Real.sqrt (2 * ν₀) : ℝ) : ℂ)
  have hA_diff : ‖steeringAmp NF ρ - A₀‖ ≤
      16 / (9 * Real.pi * ν₀) + 3 * M / (14 * ν₀ * Real.sqrt ν₀) := by
    refine norm_steeringAmp_sub_const_le hNF hρ A₀ fun ν hν ↦ ?_
    have hν_lo : 9 / 16 * ν₀ ≤ ν := ha_lo.trans hν.1.le
    have hν_pos : 0 < ν := by linarith
    have hp1 : ‖(fresnelF (Real.sqrt (2 * ν)) - L₀) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)‖ ≤
        16 / (9 * Real.pi * ν₀) := by
      have hz : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (mul_pos two_pos hν_pos)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
      calc ‖fresnelF (Real.sqrt (2 * ν)) - L₀‖ / Real.sqrt (2 * ν)
          ≤ (2 / (Real.pi * Real.sqrt (2 * ν))) / Real.sqrt (2 * ν) := by
            gcongr; exact norm_fresnelF_sub_limit_le hz
        _ = 1 / (Real.pi * ν) := by
            rw [div_div, mul_assoc, Real.mul_self_sqrt (mul_pos two_pos hν_pos).le]
            field_simp [Real.pi_pos.ne', hν_pos.ne']
        _ ≤ 1 / (Real.pi * (9 / 16 * ν₀)) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hν_lo Real.pi_pos.le)
        _ = 16 / (9 * Real.pi * ν₀) := by field_simp [Real.pi_pos.ne', hν₀_pos.ne']
    have hp2 : ‖L₀ * ((1 : ℂ) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) -
          1 / ((Real.sqrt (2 * ν₀) : ℝ) : ℂ))‖ ≤ 3 * M / (14 * ν₀ * Real.sqrt ν₀) := by
      have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
      have hsν₀ : 0 < Real.sqrt ν₀ := Real.sqrt_pos.mpr hν₀_pos
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hden_pos : 0 < Real.sqrt 2 * Real.sqrt ν * Real.sqrt ν₀ := by positivity
      rw [show (1 : ℂ) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) - 1 / ((Real.sqrt (2 * ν₀) : ℝ) : ℂ) =
          (((Real.sqrt ν₀ - Real.sqrt ν) / (Real.sqrt 2 * Real.sqrt ν * Real.sqrt ν₀) : ℝ) : ℂ) by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hs2.ne', Complex.ofReal_ne_zero.mpr hsν.ne',
            Complex.ofReal_ne_zero.mpr hsν₀.ne'],
        norm_mul, hL₀, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      have hsqrt_lo : 3 / 4 * Real.sqrt ν₀ ≤ Real.sqrt ν := by
        have h := Real.sqrt_le_sqrt hν_lo
        rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 16), show Real.sqrt (9 / 16 : ℝ) = 3 / 4 by
          rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      have ha_sub : -(9 / 16 * NF) ≤ a - ν₀ := by rw [ha_eq, hNF_eq]; nlinarith [sq_nonneg ρ]
      have hb_sub : b - ν₀ ≤ 9 / 16 * NF := by rw [hb_eq, hNF_eq]; nlinarith
      have habs_ν : |ν - ν₀| ≤ 9 / 16 * M :=
        abs_le.mpr ⟨by linarith [hν.1.le], by linarith [hν.2]⟩
      have hden_s : 0 < Real.sqrt ν₀ + Real.sqrt ν := by positivity
      have habs_s : |Real.sqrt ν₀ - Real.sqrt ν| ≤ (9 / 16 * M) / (7 / 4 * Real.sqrt ν₀) := by
        rw [show Real.sqrt ν₀ - Real.sqrt ν = (ν₀ - ν) / (Real.sqrt ν₀ + Real.sqrt ν) from
          (eq_div_iff hden_s.ne').mpr
            (by nlinarith [Real.sq_sqrt hν₀_pos.le, Real.sq_sqrt hν_pos.le]),
          abs_div, abs_sub_comm, abs_of_pos hden_s]
        exact div_le_div₀ (by positivity) habs_ν (by positivity) (by linarith)
      calc 1 / Real.sqrt 2 * (|Real.sqrt ν₀ - Real.sqrt ν| /
              (Real.sqrt 2 * Real.sqrt ν * Real.sqrt ν₀))
          = |Real.sqrt ν₀ - Real.sqrt ν| / (2 * (Real.sqrt ν * Real.sqrt ν₀)) := by
            field_simp [hs2.ne', hsν.ne', hsν₀.ne']; rw [Real.sq_sqrt zero_le_two]; ring
        _ ≤ ((9 / 16 * M) / (7 / 4 * Real.sqrt ν₀)) / (2 * (3 / 4 * ν₀)) := by
            refine div_le_div₀ (by positivity) habs_s (by positivity) ?_
            have := mul_le_mul_of_nonneg_right hsqrt_lo hsν₀.le
            rw [mul_assoc, Real.mul_self_sqrt hν₀_pos.le] at this; linarith
        _ = 3 * M / (14 * ν₀ * Real.sqrt ν₀) := by field_simp [hν₀_pos.ne', hsν₀.ne']; ring
    rw [show fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) - A₀ =
      (fresnelF (Real.sqrt (2 * ν)) - L₀) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) +
        L₀ * ((1 : ℂ) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) - 1 / ((Real.sqrt (2 * ν₀) : ℝ) : ℂ)) by
      dsimp only [A₀]; ring]
    exact (norm_add_le _ _).trans (add_le_add hp1 hp2)
  set B : ℂ := ((2 * Real.sqrt ν₀ : ℝ) : ℂ) * steeringAmp NF ρ
  set B₀ : ℂ := ((2 * Real.sqrt ν₀ : ℝ) : ℂ) * A₀
  have hsν₀ : 0 < Real.sqrt ν₀ := Real.sqrt_pos.mpr hν₀_pos
  have hB₀_norm : ‖B₀‖ = 1 := by
    dsimp only [B₀, A₀]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), hL₀,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', hsν₀.ne']; rw [Real.sq_sqrt zero_le_two]
  have hB_sq : ‖B‖ ^ 2 = 4 * ν₀ * steeringGain NF ρ := by
    dsimp only [B]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hν₀_pos.le, steeringGain_def]; ring
  have hB_diff : ‖B - B₀‖ ≤ C₀ / Real.sqrt ν₀ := by
    rw [show B - B₀ = ((2 * Real.sqrt ν₀ : ℝ) : ℂ) * (steeringAmp NF ρ - A₀) by
      dsimp only [B, B₀]; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hM_le : 3 * M / (7 * ν₀) ≤ 3 * Real.sqrt M / (7 * Real.sqrt ν₀) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),
        show 3 * M * (7 * Real.sqrt ν₀) = 21 * (Real.sqrt M * Real.sqrt M) * Real.sqrt ν₀ by
          rw [Real.mul_self_sqrt hM.le]; ring,
        show 3 * Real.sqrt M * (7 * ν₀) = 21 * (Real.sqrt M * Real.sqrt ν₀) * Real.sqrt ν₀ by
          nth_rw 1 [← Real.mul_self_sqrt hν₀_pos.le]; ring]
      gcongr
    calc 2 * Real.sqrt ν₀ * ‖steeringAmp NF ρ - A₀‖
        ≤ 2 * Real.sqrt ν₀ * (16 / (9 * Real.pi * ν₀) + 3 * M / (14 * ν₀ * Real.sqrt ν₀)) := by
          gcongr
      _ = 32 / (9 * Real.pi * Real.sqrt ν₀) + 3 * M / (7 * ν₀) := by
          rw [mul_add, show 2 * Real.sqrt ν₀ * (16 / (9 * Real.pi * ν₀)) =
              32 / (9 * Real.pi * Real.sqrt ν₀) by
              nth_rw 2 [← Real.mul_self_sqrt hν₀_pos.le]; field_simp [Real.pi_pos.ne', hsν₀.ne'];
              ring,
            show 2 * Real.sqrt ν₀ * (3 * M / (14 * ν₀ * Real.sqrt ν₀)) = 3 * M / (7 * ν₀) by
              field_simp [hν₀_pos.ne', hsν₀.ne']; ring]
      _ ≤ C₀ / Real.sqrt ν₀ := (add_le_add le_rfl hM_le).trans_eq
          (by dsimp only [C₀]; field_simp [Real.pi_pos.ne', hsν₀.ne'])
  have hB_sum : ‖B‖ + 1 ≤ 2 + C₀ / Real.sqrt M := by
    rw [show B = (B - B₀) + B₀ by ring]
    linarith [norm_add_le (B - B₀) B₀, hB₀_norm, hB_diff,
      div_le_div_of_nonneg_left hC₀.le (Real.sqrt_pos.mpr hM) (Real.sqrt_le_sqrt hMν₀)]
  have hB_nn : 0 ≤ ‖B‖ + 1 := by linarith [norm_nonneg B]
  rw [← hB_sq, show ‖B‖ ^ 2 - 1 = (‖B‖ - 1) * (‖B‖ + 1) by ring, abs_mul, abs_of_nonneg hB_nn]
  exact (mul_le_mul ((hB₀_norm ▸ abs_norm_sub_norm_le B B₀).trans hB_diff) hB_sum
    hB_nn (by positivity)).trans_eq (by ring)

/-! ### Part 3: Deep Near-Field Regime and Aperture Cancellation -/

/-- Inverse-square asymptotic for the focusing power gain (`eq:deepNF`): for all $N_{\mathrm{F}} >
0$, $|N_{\mathrm{F}}^2 G_{\mathrm{foc}}(N_{\mathrm{F}}) - 1| \le (24 / \pi^2) / N_{\mathrm{F}}$. -/
theorem abs_focusingGain_mul_sq_sub_one_le {NF : ℝ} (hNF : 0 < NF) :
    |NF ^ 2 * focusingGain NF - 1| ≤ (24 / Real.pi ^ 2) / NF := by
  rcases le_or_gt NF 1 with hle1 | hgt1
  · have h1 : NF ^ 2 * focusingGain NF ≤ 1 :=
      (mul_le_mul (pow_le_pow_left₀ hNF.le hle1 2) (focusingGain_le_one NF)
        (focusingGain_nonneg NF) (by positivity)).trans_eq (by norm_num)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hc : (1 : ℝ) ≤ 24 / Real.pi ^ 2 := by
      rw [one_le_div (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_pos, Real.pi_lt_four]
    exact (by linarith [mul_nonneg (sq_nonneg NF) (focusingGain_nonneg NF)] :
      1 - NF ^ 2 * focusingGain NF ≤ 1).trans (((one_le_div hNF).mpr hle1).trans (by gcongr))
  · set x := Real.pi * NF / 2
    have hx : 0 < x := by positivity
    have hamp_le : |NF * focusingAmp NF - 1| ≤ 8 / (Real.pi ^ 2 * NF) := by
      rw [show NF * focusingAmp NF - 1 = 2 / Real.pi * (Real.sineIntegral x - Real.pi / 2) by
        rw [focusingAmp_of_ne_zero hNF.ne']; dsimp only [x]; field_simp [Real.pi_pos.ne', hNF.ne'],
        abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sineIntegral_sub_pi_div_two_le hx)
        (by positivity)).trans_eq (by dsimp only [x]; field_simp [Real.pi_pos.ne', hNF.ne']; ring)
    have hamp_hi : NF * focusingAmp NF + 1 ≤ 3 := by
      have hle2 : 2 / Real.pi * Real.sineIntegral x ≤ 2 :=
        (mul_le_mul_of_nonneg_left (sineIntegral_le_const hx.le) (by positivity)).trans
          (by rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three])
      rw [focusingAmp_of_ne_zero hNF.ne']
      linarith [show NF * (2 / (Real.pi * NF) * Real.sineIntegral x) =
        2 / Real.pi * Real.sineIntegral x by field_simp [Real.pi_pos.ne', hNF.ne']]
    have hamp_nn : 0 ≤ NF * focusingAmp NF + 1 := by
      have := focusingAmp_nonneg NF; positivity
    rw [focusingGain_def, show NF ^ 2 * focusingAmp NF ^ 2 - 1 =
      (NF * focusingAmp NF - 1) * (NF * focusingAmp NF + 1) by ring, abs_mul, abs_of_nonneg hamp_nn]
    exact (mul_le_mul hamp_le hamp_hi hamp_nn (by positivity)).trans_eq (by ring)

/-- Stationary-phase asymptotic for $\nu \varphi(\nu)$ (`supplementary.tex:148-150`): for all
$\nu \ge 0$, $\bigl\|\nu \varphi(\nu) - \frac{1 - i}{\sqrt{2}} \sqrt{\nu}\bigr\| \le 4 / \pi$. -/
theorem norm_mul_steeringPhi_sub_asymp_le {ν : ℝ} (hν : 0 ≤ ν) :
    ‖(ν : ℂ) * steeringPhi ν - ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * (Real.sqrt ν : ℂ)‖ ≤
      4 / Real.pi := by
  rcases hν.eq_or_lt with rfl | hνpos
  · simp only [ofReal_zero, steeringPhi_zero, mul_one, Real.sqrt_zero, mul_zero, sub_self,
      norm_zero]; positivity
  · set z := Real.sqrt (2 * ν)
    have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos two_pos hνpos)
    have hxs : ν * Real.sqrt (2 / ν) = z := by
      dsimp only [z]; nth_rw 1 [← Real.sqrt_sq hνpos.le]
      rw [← Real.sqrt_mul (sq_nonneg ν), show ν ^ 2 * (2 / ν) = 2 * ν by field_simp [hνpos.ne']]
    have h1 : (ν : ℂ) * steeringPhi ν = (z : ℂ) * fresnelF z -
        (1 - Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) / (Complex.I * (Real.pi : ℂ)) := by
      rw [steeringPhi_of_ne_zero hνpos.ne', mul_sub]; congr 1
      · rw [← mul_assoc]; exact congrArg (· * fresnelF z) (by exact_mod_cast hxs)
      · field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_pos.ne',
          Complex.ofReal_ne_zero.mpr hνpos.ne']
        push_cast; ring
    have h2 : ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * (Real.sqrt ν : ℂ) =
        (z : ℂ) * ((1 - Complex.I) / 2) := by
      dsimp only [z]; rw [Real.sqrt_mul zero_le_two]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne']
      rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt zero_le_two]; ring
    rw [h1, h2, show (z : ℂ) * fresnelF z -
        (1 - Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) / (Complex.I * (Real.pi : ℂ)) -
        (z : ℂ) * ((1 - Complex.I) / 2) =
        (z : ℂ) * (fresnelF z - (1 - Complex.I) / 2) -
          (1 - Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) /
            (Complex.I * (Real.pi : ℂ)) by ring]
    have hp1 : ‖(z : ℂ) * (fresnelF z - (1 - Complex.I) / 2)‖ ≤ 2 / Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le]
      exact (mul_le_mul_of_nonneg_left (norm_fresnelF_sub_limit_le hz) hz.le).trans_eq
        (by field_simp [Real.pi_pos.ne', hz.ne'])
    have hp2 : ‖(1 - Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) /
          (Complex.I * (Real.pi : ℂ))‖ ≤ 2 / Real.pi := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hexp : ‖Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))‖ = 1 := by
        rw [show -Complex.I * ((Real.pi * ν : ℝ) : ℂ) =
          Complex.I * ((-(Real.pi * ν) : ℝ) : ℂ) by push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal _
      exact div_le_div_of_nonneg_right
        ((norm_sub_le _ _).trans (by rw [norm_one, hexp]; norm_num)) Real.pi_pos.le
    exact (norm_sub_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))

private theorem sqrt_nuPlusParam_sub_sqrt_nuMinusParam {NF ρ : ℝ} (hNF : 0 ≤ NF) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    Real.sqrt (nuPlusParam NF ρ) - Real.sqrt (nuMinusParam NF ρ) = Real.sqrt (ρ * NF) := by
  have hp : nuPlusParam NF ρ = NF * (1 + ρ) ^ 2 / (4 * ρ) := by
    rw [nuPlusParam_def, symRatio_def]; field_simp [hρ0.ne']; ring
  have hm : nuMinusParam NF ρ = NF * (1 - ρ) ^ 2 / (4 * ρ) := by
    rw [nuMinusParam_def, symRatio_def]; field_simp [hρ0.ne']; ring
  have hs4 : Real.sqrt (4 * ρ) = 2 * Real.sqrt ρ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rw [hp, hm, Real.sqrt_div (mul_nonneg hNF (sq_nonneg _)),
    Real.sqrt_div (mul_nonneg hNF (sq_nonneg _)), Real.sqrt_mul hNF, Real.sqrt_mul hNF,
    Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith), hs4, Real.sqrt_mul hρ0.le]
  field_simp [(Real.sqrt_pos.mpr hρ0).ne']; rw [Real.sq_sqrt hρ0.le]; ring

private theorem norm_one_sub_I_div_sqrt_two : ‖((1 - Complex.I) / (Real.sqrt 2 : ℂ))‖ = 1 := by
  rw [norm_div, norm_one_sub_I_eq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_self (Real.sqrt_pos.mpr two_pos).ne']

private theorem sqrt_div_self_eq {c NF : ℝ} (hc : 0 ≤ c) (hNF : 0 < NF) :
    Real.sqrt (c / NF) = Real.sqrt (c * NF) / NF := by
  rw [Real.sqrt_div hc, Real.sqrt_mul hc, eq_div_iff hNF.ne', div_mul_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.mpr hNF).ne', mul_assoc, Real.mul_self_sqrt hNF.le]

/-- Deep-near-field steering amplitude asymptotic (`supplementary.tex:155-156`): for all
$N_{\mathrm{F}} > 0$ and $0 < \rho \le 1$,
$\bigl|\|I_{\mathrm{FF}}(N_{\mathrm{F}}, \rho)\| - \sqrt{\rho / N_{\mathrm{F}}}\bigr| \le
8 / (\pi N_{\mathrm{F}})$. -/
theorem abs_norm_steeringAmp_sub_sqrt_le {NF ρ : ℝ} (hNF : 0 < NF) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    |‖steeringAmp NF ρ‖ - Real.sqrt (ρ / NF)| ≤ 8 / (Real.pi * NF) := by
  set u : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)
  set νp := nuPlusParam NF ρ; set νm := nuMinusParam NF ρ
  have hbound : ‖(NF : ℂ) * steeringAmp NF ρ - u * ((Real.sqrt (ρ * NF) : ℝ) : ℂ)‖ ≤
      8 / Real.pi := by
    rw [show (NF : ℂ) * steeringAmp NF ρ - u * ((Real.sqrt (ρ * NF) : ℝ) : ℂ) =
      ((νp : ℂ) * steeringPhi νp - u * (Real.sqrt νp : ℂ)) -
        ((νm : ℂ) * steeringPhi νm - u * (Real.sqrt νm : ℂ)) by
      rw [steeringAmp_of_ne_zero hNF.ne', mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hNF.ne'),
        ← sqrt_nuPlusParam_sub_sqrt_nuMinusParam hNF.le hρ0 hρ1]; push_cast; ring]
    exact (norm_sub_le _ _).trans ((add_le_add
      (norm_mul_steeringPhi_sub_asymp_le (nuPlusParam_nonneg hNF.le hρ0))
      (norm_mul_steeringPhi_sub_asymp_le (nuMinusParam_nonneg hNF.le hρ0))).trans_eq (by ring))
  have hdiv : steeringAmp NF ρ - u * ((Real.sqrt (ρ / NF) : ℝ) : ℂ) =
      ((NF : ℂ) * steeringAmp NF ρ - u * ((Real.sqrt (ρ * NF) : ℝ) : ℂ)) / (NF : ℂ) := by
    rw [sqrt_div_self_eq hρ0.le hNF]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hNF.ne']
  rw [show Real.sqrt (ρ / NF) = ‖u * ((Real.sqrt (ρ / NF) : ℝ) : ℂ)‖ by
    rw [norm_mul, norm_one_sub_I_div_sqrt_two, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hNF.le]
  exact (div_le_div_of_nonneg_right hbound hNF.le).trans_eq (div_div _ _ _)

/-- Sharpened equal-aperture steering amplitude asymptotic (`supplementary.tex:190-191`): at
$\rho = 1$, since $\nu_- = 0$, $\bigl|\|I_{\mathrm{FF}}(N_{\mathrm{F}}, 1)\| - \sqrt{1 /
N_{\mathrm{F}}}\bigr| \le 4 / (\pi N_{\mathrm{F}})$ for all $N_{\mathrm{F}} > 0$. -/
theorem abs_norm_steeringAmp_one_sub_sqrt_le {NF : ℝ} (hNF : 0 < NF) :
    |‖steeringAmp NF 1‖ - Real.sqrt (1 / NF)| ≤ 4 / (Real.pi * NF) := by
  set u : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)
  have hdiv : steeringAmp NF 1 - u * ((Real.sqrt (1 / NF) : ℝ) : ℂ) =
      ((NF : ℂ) * steeringPhi NF - u * (Real.sqrt NF : ℂ)) / (NF : ℂ) := by
    rw [steeringAmp_one, sqrt_div_self_eq zero_le_one hNF, one_mul]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hNF.ne']
  rw [show Real.sqrt (1 / NF) = ‖u * ((Real.sqrt (1 / NF) : ℝ) : ℂ)‖ by
    rw [norm_mul, norm_one_sub_I_div_sqrt_two, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hNF.le]
  exact (div_le_div_of_nonneg_right (norm_mul_steeringPhi_sub_asymp_le hNF.le) hNF.le).trans_eq
    (div_div _ _ _)

/-- Deep near-field regime (`thm:regions`(c), `eq:deepNF`): for any $0 < \rho \le 1$, there exist
constants $C_1, C_2 > 0$ such that for all $N_{\mathrm{F}} \ge 1$,
$|N_{\mathrm{F}}^2 G_{\mathrm{foc}}(N_{\mathrm{F}}) - 1| \le C_1 / N_{\mathrm{F}}$ and
$|G_{\mathrm{FF}}(N_{\mathrm{F}}, \rho) - \rho / N_{\mathrm{F}}| \le C_2 / (N_{\mathrm{F}}
\sqrt{N_{\mathrm{F}}})$. -/
theorem theorem_regions_part_c {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (∃ C₁ > 0, ∀ {NF : ℝ}, 1 ≤ NF → |NF ^ 2 * focusingGain NF - 1| ≤ C₁ / NF) ∧
    (∃ C₂ > 0, ∀ {NF : ℝ}, 1 ≤ NF →
      |steeringGain NF ρ - ρ / NF| ≤ C₂ / (NF * Real.sqrt NF)) := by
  refine ⟨⟨24 / Real.pi ^ 2, by positivity, fun hNF ↦
    abs_focusingGain_mul_sq_sub_one_le (zero_lt_one.trans_le hNF)⟩, ?_⟩
  refine ⟨8 / Real.pi * (2 + 8 / Real.pi), by positivity, fun {NF} hNF ↦ ?_⟩
  have hNF0 : 0 < NF := zero_lt_one.trans_le hNF
  have hsNF : 0 < Real.sqrt NF := Real.sqrt_pos.mpr hNF0
  have hsub := abs_norm_steeringAmp_sub_sqrt_le hNF0 hρ0 hρ1
  have hsqrt_le : Real.sqrt (ρ / NF) ≤ 1 / Real.sqrt NF := by
    rw [Real.sqrt_div hρ0.le]; exact div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr hρ1) hsNF.le
  have hinv_le : 1 / NF ≤ 1 / Real.sqrt NF := one_div_le_one_div_of_le hsNF
    (by calc Real.sqrt NF = Real.sqrt NF * 1 := (mul_one _).symm
      _ ≤ Real.sqrt NF * Real.sqrt NF :=
          mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hNF) hsNF.le
      _ = NF := Real.mul_self_sqrt hNF0.le)
  have hsum_le : ‖steeringAmp NF ρ‖ + Real.sqrt (ρ / NF) ≤ (2 + 8 / Real.pi) / Real.sqrt NF := by
    have h8 : 8 / (Real.pi * NF) ≤ (8 / Real.pi) / Real.sqrt NF := by
      rw [show 8 / (Real.pi * NF) = (8 / Real.pi) * (1 / NF) by ring,
        show (8 / Real.pi) / Real.sqrt NF = (8 / Real.pi) * (1 / Real.sqrt NF) by ring]
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    linarith [(abs_le.mp hsub).2, show 1 / Real.sqrt NF + (8 / Real.pi) / Real.sqrt NF +
      1 / Real.sqrt NF = (2 + 8 / Real.pi) / Real.sqrt NF by ring]
  have hsum_nn : 0 ≤ ‖steeringAmp NF ρ‖ + Real.sqrt (ρ / NF) :=
    add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [steeringGain_def, ← Real.sq_sqrt (div_nonneg hρ0.le hNF0.le),
    show ‖steeringAmp NF ρ‖ ^ 2 - Real.sqrt (ρ / NF) ^ 2 =
      (‖steeringAmp NF ρ‖ - Real.sqrt (ρ / NF)) * (‖steeringAmp NF ρ‖ + Real.sqrt (ρ / NF)) by ring,
    abs_mul, abs_of_nonneg hsum_nn]
  exact (mul_le_mul hsub hsum_le hsum_nn (by positivity)).trans_eq (by ring)

/-! ### Part 4: Analytic Small-$N_{\mathrm{F}}$ and Large-$N_{\mathrm{F}}$ Crossover Bounds -/

private theorem unit_integral_sandwich {P E : ℝ} {f p q : ℝ → ℝ}
    (hf : Continuous f) (hp : Continuous p) (hp_int : ∫ t in (0 : ℝ)..1, p t = P)
    (hq : Continuous q) (hq_int : ∫ t in (0 : ℝ)..1, q t = E)
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, p t ≤ f t ∧ f t ≤ p t + q t) :
    P ≤ ∫ t in (0 : ℝ)..1, f t ∧ ∫ t in (0 : ℝ)..1, f t ≤ P + E := by
  refine ⟨hp_int ▸ intervalIntegral.integral_mono_on zero_le_one (hp.intervalIntegrable 0 1)
    (hf.intervalIntegrable 0 1) fun t ht ↦ (hpt t ht).1, ?_⟩
  have hadd : ∫ t in (0 : ℝ)..1, (p t + q t) = P + E := by
    rw [intervalIntegral.integral_add (hp.intervalIntegrable 0 1) (hq.intervalIntegrable 0 1),
      hp_int, hq_int]
  exact hadd ▸ intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable 0 1)
    ((hp.add hq).intervalIntegrable 0 1) fun t ht ↦ (hpt t ht).2

private theorem avg_sandwich_Ioc {a b NF P E : ℝ} (hab : a ≤ b) (hNF : 0 < NF) (hba : b - a = NF)
    {f p : ℝ → ℝ} (hf : IntegrableOn f (Ioc a b)) (hp : Continuous p)
    (hp_int : ∫ ν in a..b, p ν = NF * P)
    (hpt : ∀ ν ∈ Ioc a b, p ν ≤ f ν ∧ f ν ≤ p ν + E) :
    0 ≤ (1 / NF) * (∫ ν in a..b, f ν) - P ∧ (1 / NF) * (∫ ν in a..b, f ν) - P ≤ E := by
  have hp_ioc : IntegrableOn p (Ioc a b) := hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlo : ∫ ν in a..b, p ν ≤ ∫ ν in a..b, f ν := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_on hp_ioc hf measurableSet_Ioc fun ν hν ↦ (hpt ν hν).1
  have hhi : ∫ ν in a..b, f ν ≤ NF * (P + E) := by
    have h1 : ∫ ν in a..b, f ν ≤ ∫ ν in a..b, (p ν + E) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on hf (hp_ioc.add (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
        measurableSet_Ioc fun ν hν ↦ (hpt ν hν).2
    have h2 : ∫ ν in a..b, (p ν + E) = NF * (P + E) := by
      rw [intervalIntegral.integral_add (hp.intervalIntegrable a b) intervalIntegrable_const,
        hp_int, intervalIntegral.integral_const, smul_eq_mul, hba]; ring
    exact h1.trans_eq h2
  have hm1 := mul_le_mul_of_nonneg_left (hp_int ▸ hlo) (div_nonneg zero_le_one hNF.le)
  have hm2 := mul_le_mul_of_nonneg_left hhi (div_nonneg zero_le_one hNF.le)
  rw [show (1 / NF) * (NF * P) = P by field_simp [hNF.ne']] at hm1
  rw [show (1 / NF) * (NF * (P + E)) = P + E by field_simp [hNF.ne']] at hm2
  exact ⟨by linarith, by linarith⟩

private theorem steeringAmp_re_im_taylor {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ) :
    (0 ≤ (steeringAmp NF ρ).re -
        (1 - Real.pi ^ 2 * (3 * symRatio ρ ^ 2 + 1) / 120 * NF ^ 2) ∧
      (steeringAmp NF ρ).re -
        (1 - Real.pi ^ 2 * (3 * symRatio ρ ^ 2 + 1) / 120 * NF ^ 2) ≤
        Real.pi ^ 4 / 216 * (symRatio ρ * NF) ^ 4) ∧
    (0 ≤ (steeringAmp NF ρ).im - -(Real.pi / 6 * (symRatio ρ * NF)) ∧
      (steeringAmp NF ρ).im - -(Real.pi / 6 * (symRatio ρ * NF)) ≤
        Real.pi ^ 3 / 42 * (symRatio ρ * NF) ^ 3) := by
  set s := symRatio ρ; set u := s * NF
  set a := nuMinusParam NF ρ; set b := nuPlusParam NF ρ
  have hs1 : 1 ≤ s := one_le_symRatio hρ
  have ha : 0 ≤ a := nuMinusParam_nonneg hNF.le hρ
  have hab : a ≤ b := by linarith [nuPlusParam_sub_nuMinusParam NF ρ]
  have hba : b - a = NF := nuPlusParam_sub_nuMinusParam NF ρ
  have hb_u : b ≤ u := by dsimp only [b, u]; rw [nuPlusParam_def]; nlinarith
  let g : ℝ → ℂ := fun ν ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)
  have hg_ioc : IntegrableOn g (Ioc a b) := integrableOn_fresnelF_div_sqrt ha
  have hg_int : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hg_ioc
  have hre_avg : (steeringAmp NF ρ).re = (1 / NF) * ∫ ν in a..b, (g ν).re := by
    rw [steeringAmp_eq_avg_integral hNF hρ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hg_int]
    rfl
  have him_avg : (steeringAmp NF ρ).im = (1 / NF) * ∫ ν in a..b, (g ν).im := by
    rw [steeringAmp_eq_avg_integral hNF hρ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hg_int]
    rfl
  have hpt : ∀ ν ∈ Ioc a b,
      (1 - Real.pi ^ 2 * ν ^ 2 / 10 ≤ (g ν).re ∧
        (g ν).re ≤ 1 - Real.pi ^ 2 * ν ^ 2 / 10 + Real.pi ^ 4 / 216 * u ^ 4) ∧
      (-Real.pi * ν / 3 ≤ (g ν).im ∧
        (g ν).im ≤ -Real.pi * ν / 3 + Real.pi ^ 3 / 42 * u ^ 3) := fun ν hν ↦ by
    have hνpos : 0 < ν := ha.trans_lt hν.1
    have hνu : ν ≤ u := hν.2.trans hb_u
    have hf_int : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-Complex.I * ((Real.pi * ν * t ^ 2 : ℝ) : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-Complex.I * ((Real.pi * ν * t ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 1
    have hgre : (g ν).re = ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * ν * t ^ 2) := by
      dsimp only [g]
      rw [fresnelF_div_sqrt_eq_integral hνpos, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hf_int]
      exact intervalIntegral.integral_congr fun t _ ↦ (exp_neg_I_re_im _).1
    have hgim : (g ν).im = ∫ t in (0 : ℝ)..1, -Real.sin (Real.pi * ν * t ^ 2) := by
      dsimp only [g]
      rw [fresnelF_div_sqrt_eq_integral hνpos, ← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm hf_int]
      exact intervalIntegral.integral_congr fun t _ ↦ (exp_neg_I_re_im _).2
    constructor
    · rw [hgre]
      refine unit_integral_sandwich (by fun_prop) (by fun_prop)
        (p := fun t : ℝ ↦ 1 - (Real.pi * ν * t ^ 2) ^ 2 / 2) ?_ (by fun_prop)
        (q := fun t : ℝ ↦ (Real.pi ^ 4 * u ^ 4 / 24) * t ^ 8) ?_ fun t _ ↦ ?_
      · rw [show (fun t : ℝ ↦ 1 - (Real.pi * ν * t ^ 2) ^ 2 / 2) =
            fun t : ℝ ↦ (1 : ℝ) - (Real.pi ^ 2 * ν ^ 2 / 2) * t ^ 4 by ext t; ring,
          intervalIntegral.integral_sub intervalIntegrable_const
            (((continuous_pow 4).const_mul _).intervalIntegrable 0 1),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
        norm_num; ring
      · rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
      · have hθ : 0 ≤ Real.pi * ν * t ^ 2 := by positivity
        have hle4 : (Real.pi * ν * t ^ 2) ^ 4 / 24 ≤ (Real.pi ^ 4 * u ^ 4 / 24) * t ^ 8 :=
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hθ (b := Real.pi * u * t ^ 2) (by gcongr) 4)
            (by norm_num)).trans_eq (by ring)
        exact ⟨Real.one_sub_sq_div_two_le_cos, by linarith [cos_le_one_sub_sq_add_pow_four hθ]⟩
    · rw [hgim]
      refine unit_integral_sandwich (by fun_prop) (by fun_prop)
        (p := fun t : ℝ ↦ (-Real.pi * ν) * t ^ 2) ?_ (by fun_prop)
        (q := fun t : ℝ ↦ (Real.pi ^ 3 * u ^ 3 / 6) * t ^ 6) ?_ fun t _ ↦ ?_
      · rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
      · rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
      · have hθ : 0 ≤ Real.pi * ν * t ^ 2 := by positivity
        have hle3 : (Real.pi * ν * t ^ 2) ^ 3 / 6 ≤ (Real.pi ^ 3 * u ^ 3 / 6) * t ^ 6 :=
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hθ (b := Real.pi * u * t ^ 2) (by gcongr) 3)
            (by norm_num)).trans_eq (by ring)
        exact ⟨by linarith [Real.sin_le hθ], by linarith [Real.sin_ge_sub_cube hθ]⟩
  rw [hre_avg, him_avg]
  refine ⟨avg_sandwich_Ioc hab hNF hba (Complex.reCLM.integrable_comp hg_ioc)
      (p := fun ν : ℝ ↦ 1 - Real.pi ^ 2 * ν ^ 2 / 10) (by fun_prop) ?_ (fun ν hν ↦ (hpt ν hν).1),
    avg_sandwich_Ioc hab hNF hba (Complex.imCLM.integrable_comp hg_ioc)
      (p := fun ν : ℝ ↦ -Real.pi * ν / 3) (by fun_prop) ?_ (fun ν hν ↦ (hpt ν hν).2)⟩
  · rw [show (fun ν : ℝ ↦ 1 - Real.pi ^ 2 * ν ^ 2 / 10) =
        fun ν : ℝ ↦ (1 : ℝ) - (Real.pi ^ 2 / 10) * ν ^ 2 by ext ν; ring,
      intervalIntegral.integral_sub intervalIntegrable_const
        (((continuous_pow 2).const_mul _).intervalIntegrable a b),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    dsimp only [a, b, s]; rw [nuMinusParam_def, nuPlusParam_def]; norm_num; ring
  · rw [show (fun ν : ℝ ↦ -Real.pi * ν / 3) = fun ν : ℝ ↦ (-Real.pi / 3) * ν by ext ν; ring,
      intervalIntegral.integral_const_mul, integral_id]
    dsimp only [a, b, u, s]; rw [nuMinusParam_def, nuPlusParam_def]; ring

private theorem abs_amp_diff_sub_quad_le_sharp {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ)
    (hsmall : symRatio ρ * NF ≤ 157 / 1000) :
    |focusingAmp NF - ‖steeringAmp NF ρ‖ -
        (2 * symRatio ρ ^ 2 - 1) * Real.pi ^ 2 / 180 * NF ^ 2| ≤
      (11 / 100) * (symRatio ρ * NF) ^ 3 := by
  obtain ⟨⟨hre_lo, hre_hi⟩, ⟨him_lo, him_hi⟩⟩ := steeringAmp_re_im_taylor hNF hρ
  set s := symRatio ρ; set u := s * NF
  have hs1 : 1 ≤ s := one_le_symRatio hρ
  have hs2_1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hu0 : 0 < u := mul_pos (symRatio_pos hρ) hNF
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  have hNF_le_u : NF ≤ u := le_mul_of_one_le_left hNF.le hs1
  have hpi_hi : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
  have hpi2_hi : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi 2
  have hpi3_hi : Real.pi ^ 3 ≤ (315 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi 3
  have hpi4_hi : Real.pi ^ 4 ≤ (315 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi 4
  set are := Real.pi ^ 2 * (3 * s ^ 2 + 1) / 120 * NF ^ 2
  set ere := (steeringAmp NF ρ).re - (1 - are)
  set bim := Real.pi / 6 * u
  set eim := (steeringAmp NF ρ).im - (-bim)
  have hare_nn : 0 ≤ are := by positivity
  have here_nn : 0 ≤ ere := hre_lo
  have heim_nn : 0 ≤ eim := him_lo
  have hare_le : are ≤ (34 / 100) * u ^ 2 := by
    have h1 : are ≤ ((315 / 100 : ℝ) ^ 2 / 30) * u ^ 2 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul hpi2_hi (by linarith : 3 * s ^ 2 + 1 ≤ 4 * s ^ 2)
          (by positivity) (by positivity)) (by norm_num)) (sq_nonneg NF)).trans_eq
        (by dsimp only [u]; ring)
    exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg u))
  have here_le : ere ≤ (46 / 100) * u ^ 4 :=
    hre_hi.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hpi4_hi (by norm_num)).trans (by norm_num)) hu4_nn)
  have heim_le : eim ≤ (75 / 100) * u ^ 3 :=
    him_hi.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hpi3_hi (by norm_num)).trans (by norm_num)) (by positivity))
  clear hre_lo hre_hi him_lo him_hi
  have hbim_nn : 0 ≤ bim := by positivity
  have hbim_le : bim ≤ (53 / 100) * u := by
    dsimp only [bim]; linarith [mul_le_mul_of_nonneg_right hpi_hi hu0.le]
  have hu2_le : u ^ 2 ≤ (157 / 1000) ^ 2 := pow_le_pow_left₀ hu0.le hsmall 2
  have hu4_le : u ^ 4 ≤ (157 / 1000) ^ 4 := pow_le_pow_left₀ hu0.le hsmall 4
  have h1_are : 0 ≤ 1 - are := by linarith [hare_le, hu2_le]
  set Eff := are ^ 2 + 2 * (1 - are) * ere + ere ^ 2 - 2 * bim * eim + eim ^ 2
  have hff_eq : steeringGain NF ρ =
      (1 - Real.pi ^ 2 * (4 * s ^ 2 + 3) / 180 * NF ^ 2) + Eff := by
    rw [steeringGain_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      show (steeringAmp NF ρ).re = 1 - are + ere by dsimp only [ere]; ring,
      show (steeringAmp NF ρ).im = -bim + eim by dsimp only [eim]; ring]
    dsimp only [Eff, are, bim, u]; ring
  have hEff_abs : |Eff| ≤ (110 / 100) * u ^ 4 := by
    rw [abs_le]
    have hare2 : are ^ 2 ≤ (12 / 100) * u ^ 4 :=
      (pow_le_pow_left₀ hare_nn hare_le 2).trans
        (by rw [show ((34 / 100) * u ^ 2) ^ 2 = (34 / 100) ^ 2 * u ^ 4 by ring]; linarith)
    have here2 : ere ^ 2 ≤ (1 / 100) * u ^ 4 :=
      (pow_le_pow_left₀ here_nn here_le 2).trans
        (by rw [show ((46 / 100) * u ^ 4) ^ 2 = (46 / 100) ^ 2 * u ^ 4 * u ^ 4 by ring]
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu4_le (by norm_num)) hu4_nn).trans (by linarith))
    have heim2 : eim ^ 2 ≤ (2 / 100) * u ^ 4 :=
      (pow_le_pow_left₀ heim_nn heim_le 2).trans
        (by rw [show ((75 / 100) * u ^ 3) ^ 2 = (75 / 100) ^ 2 * u ^ 2 * u ^ 4 by ring]
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hu2_le (by norm_num)) hu4_nn).trans (by linarith))
    have hbe : bim * eim ≤ (40 / 100) * u ^ 4 :=
      (mul_le_mul hbim_le heim_le heim_nn (by positivity)).trans
        (by rw [show (53 / 100) * u * ((75 / 100) * u ^ 3) = (3975 / 10000) * u ^ 4 by ring]
            linarith)
    have hae : (1 - are) * ere ≤ (46 / 100) * u ^ 4 := by
      rw [sub_mul, one_mul]; linarith [mul_nonneg hare_nn here_nn]
    exact ⟨by dsimp only [Eff]; linarith [sq_nonneg are, sq_nonneg ere, sq_nonneg eim,
        mul_nonneg h1_are here_nn],
      by dsimp only [Eff]; linarith [mul_nonneg hbim_nn heim_nn]⟩
  have hfoc_abs : |focusingGain NF - (1 - Real.pi ^ 2 / 36 * NF ^ 2)| ≤ (5 / 100) * u ^ 4 :=
    (abs_focusingGain_sub_quad_le NF).trans
      (mul_le_mul ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi4_hi (by norm_num))
        (by norm_num)).trans (by norm_num))
        (pow_le_pow_left₀ hNF.le hNF_le_u 4) (by positivity) (by positivity))
  set L := (2 * s ^ 2 - 1) * Real.pi ^ 2 / 180 * NF ^ 2
  set Etot := (focusingGain NF - steeringGain NF ρ) - 2 * L
  have hEtot_abs : |Etot| ≤ (115 / 100) * u ^ 4 := by
    rw [show Etot = (focusingGain NF - (1 - Real.pi ^ 2 / 36 * NF ^ 2)) - Eff by
      dsimp only [Etot, L]; rw [hff_eq]; ring]
    exact (abs_sub _ _).trans (by linarith)
  set S := focusingAmp NF + ‖steeringAmp NF ρ‖
  have hS_hi : S ≤ 2 :=
    (add_le_add (focusingAmp_le_one NF) (norm_steeringAmp_le_one hNF.le hρ)).trans_eq (by norm_num)
  have h2S : 2 - S ≤ (48 / 100) * u ^ 2 := by
    have hc : Real.pi ^ 2 * NF ^ 2 / 72 ≤ (14 / 100) * u ^ 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul hpi2_hi (pow_le_pow_left₀ hNF.le hNF_le_u 2)
        (sq_nonneg NF) (by positivity)) (by norm_num)).trans
        (by rw [show (315 / 100) ^ 2 * u ^ 2 / 72 = (441 / 3200) * u ^ 2 by ring]
            linarith [sq_nonneg u])
    have hst_lo : 1 - (34 / 100) * u ^ 2 ≤ ‖steeringAmp NF ρ‖ :=
      (by dsimp only [ere] at here_nn; linarith :
        1 - (34 / 100) * u ^ 2 ≤ (steeringAmp NF ρ).re).trans (Complex.re_le_norm _)
    dsimp only [S]; linarith [(focusingAmp_sub_quad_bounds NF).1]
  have hS_lo : 19 / 10 ≤ S := by linarith [h2S, hu2_le]
  have hS_pos : 0 < S := by linarith
  have hL_nn : 0 ≤ L := mul_nonneg (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (by norm_num)) (sq_nonneg NF)
  have hL_hi : L ≤ (12 / 100) * u ^ 2 := by
    have h2s : (2 * s ^ 2 - 1) * NF ^ 2 ≤ 2 * u ^ 2 := by
      rw [show 2 * u ^ 2 = 2 * s ^ 2 * NF ^ 2 by dsimp only [u]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg NF)
    exact ((show L = (Real.pi ^ 2 / 180) * ((2 * s ^ 2 - 1) * NF ^ 2) by dsimp only [L]; ring) ▸
      mul_le_mul (div_le_div_of_nonneg_right hpi2_hi (by norm_num)) h2s
        (mul_nonneg (by linarith) (sq_nonneg NF)) (by positivity)).trans (by linarith [sq_nonneg u])
  have hδ_id : focusingAmp NF - ‖steeringAmp NF ρ‖ - L = (Etot + L * (2 - S)) / S := by
    rw [eq_div_iff hS_pos.ne']
    have hsq_diff : (focusingAmp NF - ‖steeringAmp NF ρ‖) * S =
        focusingGain NF - steeringGain NF ρ := by
      dsimp only [S]; rw [focusingGain_def, steeringGain_def]; ring
    dsimp only [Etot]; linear_combination hsq_diff
  rw [hδ_id, abs_div, abs_of_pos hS_pos]
  have hnum_le : |Etot + L * (2 - S)| ≤ (121 / 100) * u ^ 4 := by
    have hLS_nn : 0 ≤ L * (2 - S) := mul_nonneg hL_nn (by linarith)
    have hLS_hi : L * (2 - S) ≤ (6 / 100) * u ^ 4 :=
      (mul_le_mul hL_hi h2S (by linarith) (by positivity)).trans
        (by rw [show (12 / 100) * u ^ 2 * ((48 / 100) * u ^ 2) = (576 / 10000) * u ^ 4 by ring]
            linarith)
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hLS_nn]; linarith)
  have hu4_le3 : u ^ 4 ≤ (157 / 1000) * u ^ 3 := by
    rw [show u ^ 4 = u * u ^ 3 by ring]; exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hS_lo).trans
    (by linarith [hu4_le3, show 0 ≤ u ^ 3 by positivity])

/-- Analytic small-$N_{\mathrm{F}}$ amplitude-difference expansion (`eq:smallNF`,
`supplementary.tex:178-180`) for $0 < \sigma(\rho) N_{\mathrm{F}} \le 0.157$. -/
theorem abs_amp_diff_sub_quad_le {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ)
    (hsmall : symRatio ρ * NF ≤ 157 / 1000) :
    |focusingAmp NF - ‖steeringAmp NF ρ‖ -
        (2 * symRatio ρ ^ 2 - 1) * Real.pi ^ 2 / 180 * NF ^ 2| ≤
      (35 / 100) * (symRatio ρ * NF) ^ 3 := by
  have hs0 : 0 < symRatio ρ := symRatio_pos hρ
  exact (abs_amp_diff_sub_quad_le_sharp hNF hρ hsmall).trans
    (by linarith [show 0 ≤ (symRatio ρ * NF) ^ 3 by positivity])

/-- Strict focusing amplitude dominance (`supplementary.tex:184-185`) for
$0 < \sigma(\rho) N_{\mathrm{F}} \le 0.157$. -/
theorem focusingAmp_gt_norm_steeringAmp_of_small {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ)
    (hsmall : symRatio ρ * NF ≤ 157 / 1000) :
    ‖steeringAmp NF ρ‖ < focusingAmp NF := by
  have hrem := (abs_le.mp (abs_amp_diff_sub_quad_le_sharp hNF hρ hsmall)).1
  set s := symRatio ρ; set u := s * NF
  have hs1 : 1 ≤ s := one_le_symRatio hρ
  have hu0 : 0 < u := mul_pos (symRatio_pos hρ) hNF
  have hlead : (54 / 1000) * u ^ 2 ≤ (2 * s ^ 2 - 1) * Real.pi ^ 2 / 180 * NF ^ 2 := by
    have hs2 : s ^ 2 ≤ 2 * s ^ 2 - 1 := by nlinarith
    have hpi2 : (314 / 100 : ℝ) ^ 2 / 180 ≤ Real.pi ^ 2 / 180 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d2]) 2)
        (by norm_num)
    calc (54 / 1000) * u ^ 2 ≤ ((314 / 100 : ℝ) ^ 2 / 180) * (s ^ 2 * NF ^ 2) := by
          dsimp only [u]; nlinarith [sq_nonneg (s * NF)]
      _ ≤ (Real.pi ^ 2 / 180) * ((2 * s ^ 2 - 1) * NF ^ 2) :=
          mul_le_mul hpi2 (mul_le_mul_of_nonneg_right hs2 (sq_nonneg NF))
            (by positivity) (by positivity)
      _ = (2 * s ^ 2 - 1) * Real.pi ^ 2 / 180 * NF ^ 2 := by ring
  have herr : (11 / 100) * u ^ 3 ≤ (18 / 1000) * u ^ 2 := by
    have : (11 / 100) * u ≤ 18 / 1000 := by linarith
    nlinarith [sq_nonneg u]
  linarith [sq_pos_of_pos hu0]

/-- Strict focusing power-gain dominance for $0 < \sigma(\rho) N_{\mathrm{F}} \le 0.157$. -/
theorem steeringGain_lt_focusingGain_of_small {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ)
    (hsmall : symRatio ρ * NF ≤ 157 / 1000) :
    steeringGain NF ρ < focusingGain NF := by
  rw [steeringGain_def, focusingGain_def]
  nlinarith [focusingAmp_gt_norm_steeringAmp_of_small hNF hρ hsmall, norm_nonneg (steeringAmp NF ρ)]

private theorem focusingAmp_le_const_div {NF : ℝ} (hNF : 0 < NF) :
    focusingAmp NF ≤ (3704 / 1000) / (Real.pi * NF) := by
  rw [focusingAmp_of_ne_zero hNF.ne', div_mul_eq_mul_div, mul_comm 2]
  exact div_le_div_of_nonneg_right
    (by linarith [sineIntegral_le_const (by positivity : 0 ≤ Real.pi * NF / 2)]) (by positivity)

/-- Large-$N_{\mathrm{F}}$ steering dominance (`supplementary.tex:186-189`) for $0 < \rho \le 1$
and $N_{\mathrm{F}} \ge 13.9 / \rho$. -/
theorem focusingGain_lt_steeringGain_of_large {NF ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hlarge : 139 / (10 * ρ) ≤ NF) :
    focusingGain NF < steeringGain NF ρ := by
  have hNF : 0 < NF := lt_of_lt_of_le (by positivity) hlarge
  have hρNF : 139 / 10 ≤ ρ * NF := by
    linarith [(div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hρ0)).mp hlarge]
  have hnum_lt : (11704 / 1000) / Real.pi < Real.sqrt (ρ * NF) :=
    ((div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d6).trans
      (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (11704 / 1000) / 3.141592)]
          exact Real.sqrt_lt_sqrt (by positivity) (by norm_num))).trans_le (Real.sqrt_le_sqrt hρNF)
  have hdiv_lt : (11704 / 1000) / (Real.pi * NF) < Real.sqrt (ρ / NF) := by
    rw [sqrt_div_self_eq hρ0.le hNF, ← div_div]; exact div_lt_div_of_pos_right hnum_lt hNF
  have hamp_lt : focusingAmp NF < ‖steeringAmp NF ρ‖ := by
    linarith [focusingAmp_le_const_div hNF,
      (abs_le.mp (abs_norm_steeringAmp_sub_sqrt_le hNF hρ0 hρ1)).1,
      show (3704 / 1000) / (Real.pi * NF) + 8 / (Real.pi * NF) = (11704 / 1000) / (Real.pi * NF) by
        ring]
  rw [focusingGain_def, steeringGain_def]; nlinarith [focusingAmp_nonneg NF]

/-- Sharpened equal-aperture steering dominance (`supplementary.tex:190`) for
$N_{\mathrm{F}} \ge 6.02$. -/
theorem focusingGain_lt_steeringGain_one_of_ge {NF : ℝ} (hlarge : 602 / 100 ≤ NF) :
    focusingGain NF < steeringGain NF 1 := by
  have hNF : 0 < NF := lt_of_lt_of_le (by norm_num) hlarge
  have hnum_lt : (7704 / 1000) / Real.pi < Real.sqrt NF :=
    ((div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d6).trans
      (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (7704 / 1000) / 3.141592)]
          exact Real.sqrt_lt_sqrt (by positivity) (by norm_num))).trans_le
      (Real.sqrt_le_sqrt hlarge)
  have hdiv_lt : (7704 / 1000) / (Real.pi * NF) < Real.sqrt (1 / NF) := by
    rw [sqrt_div_self_eq zero_le_one hNF, one_mul, ← div_div]
    exact div_lt_div_of_pos_right hnum_lt hNF
  have hamp_lt : focusingAmp NF < ‖steeringAmp NF 1‖ := by
    linarith [focusingAmp_le_const_div hNF,
      (abs_le.mp (abs_norm_steeringAmp_one_sub_sqrt_le hNF)).1,
      show (3704 / 1000) / (Real.pi * NF) + 4 / (Real.pi * NF) = (7704 / 1000) / (Real.pi * NF) by
        ring]
  rw [focusingGain_def, steeringGain_def]; nlinarith [focusingAmp_nonneg NF]

/-! ### Part 5: Operational Crossover Boundary `crossoverNF` and Asymmetry Map -/

/-- Operational crossover Fresnel number $N_{\mathrm{F}}^\star(\rho) = \sup\{N_{\mathrm{F}} > 0 :
G_{\mathrm{FF}}(N_{\mathrm{F}}, \rho) \le G_{\mathrm{foc}}(N_{\mathrm{F}})\}$ (`cor:map`). -/
def crossoverNF (ρ : ℝ) : ℝ := sSup {NF : ℝ | 0 < NF ∧ steeringGain NF ρ ≤ focusingGain NF}

theorem crossoverNF_def (ρ : ℝ) :
    crossoverNF ρ = sSup {NF : ℝ | 0 < NF ∧ steeringGain NF ρ ≤ focusingGain NF} := rfl

private theorem mem_crossoverSet_small {ρ : ℝ} (hρ : 0 < ρ) :
    157 / (1000 * symRatio ρ) ∈ {NF : ℝ | 0 < NF ∧ steeringGain NF ρ ≤ focusingGain NF} := by
  have hs : 0 < symRatio ρ := symRatio_pos hρ
  exact ⟨by positivity, (steeringGain_lt_focusingGain_of_small (by positivity) hρ
    (le_of_eq (by field_simp [hs.ne']))).le⟩

/-- Boundedness above of the focusing-dominant set for $0 < \rho \le 1$. -/
theorem crossoverNF_bddAbove {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    BddAbove {NF : ℝ | 0 < NF ∧ steeringGain NF ρ ≤ focusingGain NF} :=
  ⟨139 / (10 * ρ), fun NF hNF ↦ by
    by_contra! hgt
    exact (focusingGain_lt_steeringGain_of_large hρ0 hρ1 hgt.le).not_ge hNF.2⟩

/-- Nonemptiness of the focusing-dominant set for $\rho > 0$, witnessed by
$0.157 / \sigma(\rho)$. -/
theorem crossoverNF_nonempty {ρ : ℝ} (hρ : 0 < ρ) :
    {NF : ℝ | 0 < NF ∧ steeringGain NF ρ ≤ focusingGain NF}.Nonempty :=
  ⟨157 / (1000 * symRatio ρ), mem_crossoverSet_small hρ⟩

/-- Continuity of $N_{\mathrm{F}} \mapsto G_{\mathrm{FF}}(N_{\mathrm{F}}, \rho)$ on $(0, \infty)$
for $\rho > 0$. -/
theorem continuousOn_steeringGain_Ioi {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (fun NF : ℝ ↦ steeringGain NF ρ) (Ioi 0) := by
  have hp_cont : Continuous fun NF : ℝ ↦ nuPlusParam NF ρ := by
    rw [funext fun NF ↦ nuPlusParam_def NF ρ]; fun_prop
  have hm_cont : Continuous fun NF : ℝ ↦ nuMinusParam NF ρ := by
    rw [funext fun NF ↦ nuMinusParam_def NF ρ]; fun_prop
  have hphi_p : ContinuousOn (fun NF : ℝ ↦ steeringPhi (nuPlusParam NF ρ)) (Ioi 0) :=
    continuousOn_steeringPhi_Ici.comp hp_cont.continuousOn fun NF hNF ↦
      nuPlusParam_nonneg (mem_Ioi.mp hNF).le hρ
  have hphi_m : ContinuousOn (fun NF : ℝ ↦ steeringPhi (nuMinusParam NF ρ)) (Ioi 0) :=
    continuousOn_steeringPhi_Ici.comp hm_cont.continuousOn fun NF hNF ↦
      nuMinusParam_nonneg (mem_Ioi.mp hNF).le hρ
  have hnum : ContinuousOn (fun NF : ℝ ↦
      ((nuPlusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuPlusParam NF ρ) -
        ((nuMinusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuMinusParam NF ρ)) (Ioi 0) :=
    ((Complex.continuous_ofReal.comp hp_cont).continuousOn.mul hphi_p).sub
      ((Complex.continuous_ofReal.comp hm_cont).continuousOn.mul hphi_m)
  have hamp : ContinuousOn (fun NF : ℝ ↦ steeringAmp NF ρ) (Ioi 0) :=
    (hnum.div Complex.continuous_ofReal.continuousOn fun NF hNF ↦
      Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hNF).ne').congr fun NF hNF ↦
      steeringAmp_of_ne_zero (mem_Ioi.mp hNF).ne' ρ
  exact (hamp.norm.pow 2).congr fun NF _ ↦ steeringGain_def NF ρ

/-- At the operational boundary $N_{\mathrm{F}}^\star(\rho)$, focusing and steering gains are equal
for every $0 < \rho \le 1$. -/
theorem focusingGain_crossoverNF_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    focusingGain (crossoverNF ρ) = steeringGain (crossoverNF ρ) ρ := by
  set S := {NF : ℝ | 0 < NF ∧ steeringGain NF ρ ≤ focusingGain NF}
  set x := crossoverNF ρ
  have hx_eq : x = sSup S := crossoverNF_def ρ
  have hbdd : BddAbove S := crossoverNF_bddAbove hρ0 hρ1
  have hx_pos : 0 < x :=
    (mem_crossoverSet_small hρ0).1.trans_le (hx_eq ▸ le_csSup hbdd (mem_crossoverSet_small hρ0))
  have hd_cont : ContinuousAt (fun t ↦ focusingGain t - steeringGain t ρ) x :=
    ((by rw [funext focusingGain_def]; exact continuous_focusingAmp.pow 2 :
        Continuous focusingGain).continuousAt).sub
      ((continuousOn_steeringGain_Ioi hρ0).continuousAt (Ioi_mem_nhds hx_pos))
  by_contra hne_eq
  rcases lt_or_gt_of_ne hne_eq with hlt | hgt
  · obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (hd_cont.eventually (gt_mem_nhds (sub_neg.mpr hlt)))
    have hle : x ≤ x - ε := hx_eq ▸ csSup_le (crossoverNF_nonempty hρ0) fun t ht ↦ by
      by_contra! hgt_t
      have htx : t ≤ x := hx_eq ▸ le_csSup hbdd ht
      have hmem : t ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htx)]; linarith
      exact (hball hmem).not_ge (sub_nonneg.mpr ht.2)
    linarith
  · obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (hd_cont.eventually (lt_mem_nhds (sub_pos.mpr hgt)))
    have hmem : x + ε / 2 ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hinS : x + ε / 2 ∈ S := ⟨by linarith, (sub_pos.mp (hball hmem)).le⟩
    have hle : x + ε / 2 ≤ x := hx_eq ▸ le_csSup hbdd hinS
    linarith

/-- Asymmetry map brackets and operational boundary (`cor:map`(a)): for every $0 < \rho \le 1$,
focusing strictly dominates on $(0, 0.157 / \sigma(\rho)]$, steering strictly dominates on
$[13.9 / \rho, \infty)$ and everywhere above $N_{\mathrm{F}}^\star(\rho)$, and
$0.157 / \sigma(\rho) \le N_{\mathrm{F}}^\star(\rho) \le 13.9 / \rho$. -/
theorem corollary_map_part_a {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (∀ NF : ℝ, 0 < NF → NF ≤ 157 / (1000 * symRatio ρ) → steeringGain NF ρ < focusingGain NF) ∧
    (∀ NF : ℝ, 139 / (10 * ρ) ≤ NF → focusingGain NF < steeringGain NF ρ) ∧
    (157 / (1000 * symRatio ρ) ≤ crossoverNF ρ ∧ crossoverNF ρ ≤ 139 / (10 * ρ)) ∧
    (∀ NF : ℝ, crossoverNF ρ < NF → focusingGain NF < steeringGain NF ρ) := by
  have hs : 0 < symRatio ρ := symRatio_pos hρ0
  have h1 : ∀ NF : ℝ, 0 < NF → NF ≤ 157 / (1000 * symRatio ρ) →
      steeringGain NF ρ < focusingGain NF := fun NF hNF hle ↦
    steeringGain_lt_focusingGain_of_small hNF hρ0 (by
      have := mul_le_mul_of_nonneg_left hle hs.le
      rwa [show symRatio ρ * (157 / (1000 * symRatio ρ)) = 157 / 1000 by
        field_simp [hs.ne']] at this)
  have h2 : ∀ NF : ℝ, 139 / (10 * ρ) ≤ NF → focusingGain NF < steeringGain NF ρ :=
    fun _ hle ↦ focusingGain_lt_steeringGain_of_large hρ0 hρ1 hle
  have hlo : 157 / (1000 * symRatio ρ) ≤ crossoverNF ρ :=
    le_csSup (crossoverNF_bddAbove hρ0 hρ1) (mem_crossoverSet_small hρ0)
  have hhi : crossoverNF ρ ≤ 139 / (10 * ρ) :=
    csSup_le (crossoverNF_nonempty hρ0) fun NF hNF ↦ by
      by_contra! hgt; exact (h2 NF hgt.le).not_ge hNF.2
  refine ⟨h1, h2, ⟨hlo, hhi⟩, fun NF hgt ↦ ?_⟩
  by_contra! hle
  exact hgt.not_ge (le_csSup (crossoverNF_bddAbove hρ0 hρ1)
    ⟨(mem_crossoverSet_small hρ0).1.trans_le (hlo.trans hgt.le), hle⟩)

/-- Divergence of the operational crossover boundary in the MISO limit (`cor:map`(c)):
$\lim_{\rho \to 0^+} N_{\mathrm{F}}^\star(\rho) = +\infty$. -/
theorem corollary_map_part_c : Tendsto crossoverNF (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  set M := max 1 B
  have hM1 : 1 ≤ M := le_max_left 1 B
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hfg_pos : 0 < focusingGain M := by
    rw [focusingGain_def]; exact sq_pos_of_pos (focusingAmp_pos_of_pos hM)
  obtain ⟨_, -, C₂, hC₂, hb⟩ := theorem_regions_part_b M hM
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : 0 < M * focusingGain M / (1 + C₂)))] with ρ ⟨hρ0, hρ_lt⟩
  have hρ_quarter : ρ ≤ 1 / 4 := hρ_lt.le.trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := hρ_quarter.trans (by norm_num)
  set ν₀ := nuZeroParam M ρ
  have hMν₀ : M ≤ ν₀ := by
    dsimp only [ν₀]; rw [nuZeroParam_def, le_div_iff₀ (by positivity)]; nlinarith
  have h4ν₀ : 4 * ν₀ * steeringGain M ρ ≤ 1 + C₂ := by
    linarith [(abs_le.mp (hb hM le_rfl hρ0 hρ1 hMν₀).2).2,
      div_le_self hC₂.le (Real.one_le_sqrt.mpr (hM1.trans hMν₀))]
  have hlt4 : 1 + C₂ < 4 * ν₀ * focusingGain M := by
    rw [show 4 * ν₀ * focusingGain M = M * focusingGain M / ρ by
      dsimp only [ν₀]; rw [nuZeroParam_def]; field_simp [hρ0.ne'], lt_div_iff₀ hρ0]
    linarith [(lt_div_iff₀ (by positivity : 0 < 1 + C₂)).mp (hρ_lt.trans_le (min_le_right _ _))]
  exact (le_max_right 1 B).trans (le_csSup (crossoverNF_bddAbove hρ0 hρ1)
    ⟨hM, by nlinarith [hM.trans_le hMν₀]⟩)

end Papers.arxiv_2606_28454
