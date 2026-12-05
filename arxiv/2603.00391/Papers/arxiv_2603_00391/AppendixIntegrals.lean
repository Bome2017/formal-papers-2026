module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix Arcsine-Weighted Integrals and Logarithmic-Potential Fubini Identities

Closed-form evaluations and integrability/Fubini bridges for integrals on `(a, b)` weighted by
`1 / √((b - x) * (x - a))`, derived via affine transfer to
`ProbabilityTheory.equilibriumArcsineMeasure` and trigonometric substitution
`x = (a + b) / 2 + (b - a) / 2 * cos θ`.

## Main declarations

* `Papers.arxiv_2603_00391.intervalIntegral_div_sqrt_eq_equilibriumArcsineMeasure`,
  `Papers.arxiv_2603_00391.intervalIntegral_div_sqrt_eq_cos`,
  `Papers.arxiv_2603_00391.setIntegral_Ioo_div_sqrt_eq_intervalIntegral`,
  `Papers.arxiv_2603_00391.integrableOn_div_sqrt_iff_integrable_equilibriumArcsineMeasure`,
  `Papers.arxiv_2603_00391.integrableOn_div_sqrt_of_continuousOn`,
  `Papers.arxiv_2603_00391.intervalIntegrable_div_sqrt_of_continuousOn`
* `Papers.arxiv_2603_00391.integral_one_div_sqrt`,
  `Papers.arxiv_2603_00391.integral_log_div_sqrt`,
  `Papers.arxiv_2603_00391.integral_log_div_sqrt_eq_pi_mul_log`,
  `Papers.arxiv_2603_00391.integral_id_div_sqrt`,
  `Papers.arxiv_2603_00391.integral_inv_div_sqrt`,
  `Papers.arxiv_2603_00391.integral_inv_sq_div_sqrt`,
  `Papers.arxiv_2603_00391.integral_inv_sq_div_sqrt_eq_sqrt_pow`,
  `Papers.arxiv_2603_00391.integral_inv_cube_div_sqrt`,
  `Papers.arxiv_2603_00391.integral_inv_cube_div_sqrt_eq_sqrt_pow`
* `Papers.arxiv_2603_00391.integral_log_abs_sub_div_sqrt`,
  `Papers.arxiv_2603_00391.integrableOn_log_abs_sub_div_sqrt`,
  `Papers.arxiv_2603_00391.intervalIntegrable_log_abs_sub_div_sqrt`,
  `Papers.arxiv_2603_00391.integrableOn_log_abs_sub_mul_div_sqrt_prod`,
  `Papers.arxiv_2603_00391.intervalIntegrable_integral_log_abs_sub_mul_div_sqrt`,
  `Papers.arxiv_2603_00391.integral_integral_log_abs_sub_mul_div_sqrt`

## Source correspondence

Corresponds to `pLUEdoubletime.tex` (`arXiv:2603.00391v1`):
* Appendix ("Some Relevant Integral Identities", lines 1513–1521, including `\label{app5}`):
  all six arcsine-weighted integrals for `0 < a < b`.
* Section 4.2 (line 969, citing equation (5.18) of [MuLyu24]): logarithmic kernel identity
  `integral_log_abs_sub_div_sqrt` and its Fubini application to `\label{LA}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### Master change-of-variables and integrability bridge -/

private lemma sqrt_affine_sub_mul {a b : ℝ} (hab : a < b) (t : ℝ) :
    Real.sqrt ((b - ((a + b) / 2 + (b - a) / 2 * t)) *
        (((a + b) / 2 + (b - a) / 2 * t) - a)) =
      (b - a) / 2 * Real.sqrt (1 - t ^ 2) := by
  have hr : 0 < (b - a) / 2 := by linarith
  have hfac : (b - ((a + b) / 2 + (b - a) / 2 * t)) *
      (((a + b) / 2 + (b - a) / 2 * t) - a) = ((b - a) / 2) ^ 2 * (1 - t ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]

/-- Affine transfer of an arcsine-weighted interval integral on `[a, b]` to an integral against
`ProbabilityTheory.equilibriumArcsineMeasure` on `[-1, 1]`. -/
theorem intervalIntegral_div_sqrt_eq_equilibriumArcsineMeasure {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) :
    ∫ x in a..b, f x / Real.sqrt ((b - x) * (x - a)) =
      Real.pi * ∫ t, f ((a + b) / 2 + (b - a) / 2 * t) ∂equilibriumArcsineMeasure := by
  set m : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub := intervalIntegral.integral_comp_mul_add
    (fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) hr.ne' m (a := (-1 : ℝ)) (b := 1)
  rw [show r * (-1) + m = a by dsimp [m, r]; ring, show r * 1 + m = b by dsimp [m, r]; ring,
    smul_eq_mul] at hsub
  have hrew : ∀ t : ℝ, f (r * t + m) / Real.sqrt ((b - (r * t + m)) * ((r * t + m) - a)) =
      r⁻¹ * (Real.pi * (f (m + r * t) * equilibriumArcsineDensity t)) := fun t ↦ by
    rw [show r * t + m = m + r * t by ring, sqrt_affine_sub_mul hab t,
      equilibriumArcsineDensity_def]
    by_cases hsq : Real.sqrt (1 - t ^ 2) = 0
    · simp [hsq]
    · field_simp [hr.ne', Real.pi_pos.ne', hsq]; dsimp [r]; ring
  simp_rw [hrew] at hsub
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
  have hcancel := mul_left_cancel₀ (inv_ne_zero hr.ne') hsub.symm
  rw [hcancel, integral_equilibriumArcsineMeasure_eq_intervalIntegral]

/-- Trigonometric change-of-variables identity `x = (a + b) / 2 + (b - a) / 2 * cos θ` for
arcsine-weighted interval integrals on `[a, b]`. -/
theorem intervalIntegral_div_sqrt_eq_cos {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x / Real.sqrt ((b - x) * (x - a)) =
      ∫ θ in (0 : ℝ)..Real.pi, f ((a + b) / 2 + (b - a) / 2 * Real.cos θ) := by
  rw [intervalIntegral_div_sqrt_eq_equilibriumArcsineMeasure hab f,
    integral_equilibriumArcsineMeasure_eq_integral_cos, mul_inv_cancel_left₀ Real.pi_pos.ne']

/-- The `Set.Ioo a b` set integral of an arcsine-weighted integrand agrees with its interval
integral on `a..b`. -/
theorem setIntegral_Ioo_div_sqrt_eq_intervalIntegral {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x in Set.Ioo a b, f x / Real.sqrt ((b - x) * (x - a)) =
      ∫ x in a..b, f x / Real.sqrt ((b - x) * (x - a)) := by
  rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Characterization of `IntegrableOn` for arcsine-weighted integrands on `(a, b)` via
integrability against `ProbabilityTheory.equilibriumArcsineMeasure`. -/
theorem integrableOn_div_sqrt_iff_integrable_equilibriumArcsineMeasure {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) :
    IntegrableOn (fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) (Set.Ioo a b) ↔
      Integrable (fun t ↦ f ((a + b) / 2 + (b - a) / 2 * t)) equilibriumArcsineMeasure := by
  set m : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have h1 : IntegrableOn (fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) (Set.Ioo a b) ↔
      IntervalIntegrable (fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
      integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  have h2 : IntervalIntegrable (fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) volume a b ↔
      IntervalIntegrable (fun t ↦ f (m + r * t) / (r * Real.sqrt (1 - t ^ 2))) volume (-1) 1 := by
    have hadd := IntervalIntegrable.comp_add_right_iff
      (f := fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) (a := -r) (b := r) (c := m)
    have hmul := IntervalIntegrable.comp_mul_left_iff
      (f := fun y ↦ f (y + m) / Real.sqrt ((b - (y + m)) * ((y + m) - a)))
      (a := -r) (b := r) (c := r) hr.ne'
    rw [show -r + m = a by dsimp [m, r]; ring, show r + m = b by dsimp [m, r]; ring] at hadd
    rw [neg_div, div_self hr.ne'] at hmul
    rw [← hadd, ← hmul]
    refine ⟨fun h ↦ h.congr fun t _ ↦ ?_, fun h ↦ h.congr fun t _ ↦ ?_⟩ <;>
    · rw [show r * t + m = m + r * t by ring, sqrt_affine_sub_mul hab t]
  have h3 : IntervalIntegrable (fun t ↦ f (m + r * t) / (r * Real.sqrt (1 - t ^ 2)))
      volume (-1) 1 ↔
      IntegrableOn (fun t ↦ equilibriumArcsineDensity t • f (m + r * t))
        (Set.Ioc (-1 : ℝ) 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hscale : (fun t ↦ f (m + r * t) / (r * Real.sqrt (1 - t ^ 2))) =
        fun t ↦ (Real.pi / r) * (equilibriumArcsineDensity t • f (m + r * t)) := by
      ext t; rw [smul_eq_mul, equilibriumArcsineDensity_def]
      by_cases hsq : Real.sqrt (1 - t ^ 2) = 0
      · simp [hsq]
      · field_simp [hr.ne', Real.pi_pos.ne', hsq]
    rw [hscale, IntegrableOn,
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (div_ne_zero Real.pi_pos.ne' hr.ne'))]
    rfl
  have h4 : IntegrableOn (fun t ↦ equilibriumArcsineDensity t • f (m + r * t))
      (Set.Ioc (-1 : ℝ) 1) ↔
      Integrable (fun t ↦ f (m + r * t)) equilibriumArcsineMeasure := by
    rw [equilibriumArcsineMeasure_eq_withDensity,
      integrable_withDensity_iff_integrable_smul₀'
        measurable_equilibriumArcsineDensity.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (equilibriumArcsineDensity_nonneg _)]
    rfl
  exact h1.trans (h2.trans (h3.trans h4))

/-- Any function continuous on `[a, b]` is arcsine-weighted integrable on `(a, b)`. -/
theorem integrableOn_div_sqrt_of_continuousOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntegrableOn (fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) (Set.Ioo a b) := by
  rw [integrableOn_div_sqrt_iff_integrable_equilibriumArcsineMeasure hab f]
  refine integrable_equilibriumArcsineMeasure_of_continuousOn ?_
  refine hf.comp (by fun_prop : Continuous fun t : ℝ ↦ (a + b) / 2 + (b - a) / 2 * t).continuousOn
    fun t ht ↦ ⟨by nlinarith [ht.1, hab], by nlinarith [ht.2, hab]⟩

/-- Any function continuous on `[a, b]` is arcsine-weighted `IntervalIntegrable` on `a..b`. -/
theorem intervalIntegrable_div_sqrt_of_continuousOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun x ↦ f x / Real.sqrt ((b - x) * (x - a))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  exact integrableOn_div_sqrt_of_continuousOn hab hf

/-! ### Elementary Appendix identities (constant, linear, and logarithmic) -/

private lemma affine_rc_params {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < (b - a) / 2 ∧ 1 < (a + b) / (b - a) ∧
      ((b - a) / 2) * ((a + b) / (b - a)) = (a + b) / 2 ∧
      ((b - a) / 2) * Real.sqrt (((a + b) / (b - a)) ^ 2 - 1) = Real.sqrt (a * b) ∧
      ∀ t : ℝ, (a + b) / 2 + (b - a) / 2 * t = ((b - a) / 2) * ((a + b) / (b - a) + t) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := by linarith
  have hr : 0 < (b - a) / 2 := by linarith
  have hrc : ((b - a) / 2) * ((a + b) / (b - a)) = (a + b) / 2 := by field_simp [hba.ne']
  refine ⟨hr, (one_lt_div hba).mpr (by linarith), hrc, ?_, fun t ↦ by rw [mul_add, hrc]⟩
  have hsq : ((a + b) / (b - a)) ^ 2 - 1 = (a * b) / ((b - a) / 2) ^ 2 := by
    field_simp [hba.ne']; ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le, mul_div_cancel₀ _ hr.ne']

/-- Arcsine-weighted constant integral:
$\int_a^b \frac{dx}{\sqrt{(b - x)(x - a)}} = \pi$ for $a < b$. -/
theorem integral_one_div_sqrt {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, 1 / Real.sqrt ((b - x) * (x - a)) = Real.pi := by
  rw [intervalIntegral_div_sqrt_eq_cos hab (fun _ ↦ 1)]; simp

/-- Arcsine-weighted linear integral:
$\int_a^b \frac{x\,dx}{\sqrt{(b - x)(x - a)}} = \frac{a + b}{2} \pi$ for $a < b$. -/
theorem integral_id_div_sqrt {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, x / Real.sqrt ((b - x) * (x - a)) = (a + b) / 2 * Real.pi := by
  rw [intervalIntegral_div_sqrt_eq_cos hab (fun x ↦ x),
    intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_zero, sub_self,
    mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- Arcsine-weighted logarithmic integral in arithmetic-geometric mean form:
$\int_a^b \frac{\ln x\,dx}{\sqrt{(b - x)(x - a)}} = \pi \ln \frac{a + b + 2\sqrt{ab}}{4}$
for $0 < a < b$. -/
theorem integral_log_div_sqrt_eq_pi_mul_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, Real.log x / Real.sqrt ((b - x) * (x - a)) =
      Real.pi * Real.log ((a + b + 2 * Real.sqrt (a * b)) / 4) := by
  set r : ℝ := (b - a) / 2
  set c : ℝ := (a + b) / (b - a)
  obtain ⟨hr, hc1, hrc, hsqrt_c, haff⟩ := affine_rc_params ha hab
  rw [intervalIntegral_div_sqrt_eq_equilibriumArcsineMeasure hab Real.log]
  have hsplit : ∫ t, Real.log ((a + b) / 2 + (b - a) / 2 * t) ∂equilibriumArcsineMeasure =
      Real.log r + ∫ t, Real.log (c + t) ∂equilibriumArcsineMeasure := by
    have hae : (fun t ↦ Real.log ((a + b) / 2 + (b - a) / 2 * t)) =ᵐ[equilibriumArcsineMeasure]
        fun t ↦ Real.log r + Real.log (c + t) := by
      filter_upwards [ae_mem_Icc_equilibriumArcsineMeasure] with t ht
      have hct : 0 < c + t := by linarith [ht.1, hc1]
      rw [haff t, Real.log_mul hr.ne' hct.ne']
    have hint_c : Integrable (fun t ↦ Real.log (c + t)) equilibriumArcsineMeasure :=
      integrable_equilibriumArcsineMeasure_of_continuousOn
        (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1, hc1])
    rw [integral_congr_ae hae, integral_add (integrable_const _) hint_c, integral_const]; simp
  have hsym : ∫ t, Real.log (c + t) ∂equilibriumArcsineMeasure =
      ∫ t, Real.log (c - t) ∂equilibriumArcsineMeasure := by
    rw [integral_equilibriumArcsineMeasure_eq_integral_cos,
      integral_equilibriumArcsineMeasure_eq_integral_cos]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.log (c + Real.cos θ)) Real.pi (a := (0 : ℝ)) (b := Real.pi)
    simp_rw [Real.cos_pi_sub, sub_zero, sub_self] at hcomp
    exact hcomp.symm.trans (intervalIntegral.integral_congr fun _ _ ↦ by ring_nf)
  have hpot : ∫ t, Real.log (c - t) ∂equilibriumArcsineMeasure =
      Real.log (c + Real.sqrt (c ^ 2 - 1)) - Real.log 2 := by
    have hlp := logPotential_equilibriumArcsineMeasure_of_one_lt hc1
    rw [logPotential_def] at hlp
    have hae : (fun t : ℝ ↦ -Real.log ‖(c : ℂ) - (t : ℂ)‖) =ᵐ[equilibriumArcsineMeasure]
        fun t : ℝ ↦ -Real.log (c - t) := by
      filter_upwards [ae_mem_Icc_equilibriumArcsineMeasure] with t ht
      have hpos : 0 < c - t := by linarith [ht.2, hc1]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [integral_congr_ae hae, integral_neg] at hlp; linarith
  have hpos_sum : 0 < c + Real.sqrt (c ^ 2 - 1) := by linarith [Real.sqrt_nonneg (c ^ 2 - 1)]
  rw [hsplit, hsym, hpot, ← Real.log_div hpos_sum.ne' two_ne_zero,
    ← Real.log_mul hr.ne' (div_pos hpos_sum two_pos).ne']
  congr 2; rw [← mul_div_assoc, mul_add, hrc, hsqrt_c]; ring

/-- Arcsine-weighted logarithmic integral:
$\int_a^b \frac{\ln x\,dx}{\sqrt{(b - x)(x - a)}} = 2\pi \ln \frac{\sqrt{a} + \sqrt{b}}{2}$
for $0 < a < b$. -/
theorem integral_log_div_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, Real.log x / Real.sqrt ((b - x) * (x - a)) =
      2 * Real.pi * Real.log ((Real.sqrt a + Real.sqrt b) / 2) := by
  have hb : 0 < b := ha.trans hab
  rw [integral_log_div_sqrt_eq_pi_mul_log ha hab]
  have hsq : (a + b + 2 * Real.sqrt (a * b)) / 4 = ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 := by
    rw [Real.sqrt_mul ha.le]
    have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    ring_nf; linarith
  rw [hsq, Real.log_pow]; push_cast; ring

/-! ### Inverse-power Appendix integrals via parametric differentiation -/

private lemma integral_inv_add_cos {c : ℝ} (hc : 1 < c) :
    ∫ θ in (0 : ℝ)..Real.pi, 1 / (c + Real.cos θ) = Real.pi / Real.sqrt (c ^ 2 - 1) := by
  set s : ℝ := Real.sqrt (c ^ 2 - 1)
  set k : ℝ := Real.sqrt ((c - 1) / (c + 1))
  have hc_sub : 0 < c - 1 := by linarith
  have hc_add : 0 < c + 1 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hc_sub hc_add)
  have hk_sq : k ^ 2 = (c - 1) / (c + 1) := Real.sq_sqrt (div_pos hc_sub hc_add).le
  have hks : k * (c + 1) = s := by
    rw [← Real.sqrt_sq (mul_pos hk_pos hc_add).le, mul_pow, hk_sq,
      show (c - 1) / (c + 1) * (c + 1) ^ 2 = c ^ 2 - 1 by field_simp [hc_add.ne']; ring]
  let g : ℝ → ℝ := fun θ ↦ 1 / (c + Real.cos θ)
  let F : ℝ → ℝ := fun θ ↦ (2 / s) * Real.arctan (k * Real.tan (θ / 2))
  have hg_cont : Continuous g :=
    continuous_const.div (continuous_const.add Real.continuous_cos) fun θ ↦ by
      linarith [Real.neg_one_le_cos θ]
  have hprim_tendsto :
      Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..t, g θ) (𝓝[<] Real.pi)
        (𝓝 (∫ θ in (0 : ℝ)..Real.pi, g θ)) :=
    ((intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b)
      0).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ θ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (g θ) θ := by
    intro t ht θ hθ
    rw [Set.uIcc_of_le ht.1.le] at hθ
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, ht.2]⟩
    have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have htan_d : HasDerivAt (fun u ↦ k * Real.tan (u / 2))
        (k * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))) θ := by
      simpa [Function.comp] using ((Real.hasDerivAt_tan hcos_pos.ne').comp θ hhalf).const_mul k
    have hF_d := (htan_d.arctan).const_mul (2 / s)
    have hden_ne : c + Real.cos θ ≠ 0 := by linarith [Real.neg_one_le_cos θ]
    have hden2_ne : 1 + (k * Real.tan (θ / 2)) ^ 2 ≠ 0 := by positivity
    convert hF_d using 1
    dsimp only [g]; rw [Real.tan_eq_sin_div_cos]
    have htrig1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have htrig2 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this; exact this.symm
    have halg : s * (Real.cos (θ / 2) ^ 2 + k ^ 2 * Real.sin (θ / 2) ^ 2) =
        k * (c + Real.cos θ) := by
      have hinner : (c + 1) * (Real.cos (θ / 2) ^ 2 + k ^ 2 * Real.sin (θ / 2) ^ 2) =
          c + Real.cos θ := by
        rw [hk_sq, mul_add, ← mul_assoc, mul_div_cancel₀ _ hc_add.ne']
        linear_combination c * htrig1 + htrig2
      rw [← hks, mul_assoc, hinner]
    field_simp [hs_pos.ne', hk_pos.ne', hcos_pos.ne', hden_ne, hden2_ne]
    nlinarith [halg]
  have hF_eq : ∀ᶠ t in 𝓝[<] Real.pi, ∫ θ in (0 : ℝ)..t, g θ = F t := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hF_deriv t ht)
      (hg_cont.intervalIntegrable 0 t)]; simp [F]
  have hF_tendsto : Tendsto F (𝓝[<] Real.pi) (𝓝 (Real.pi / s)) := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_id.div_const 2).tendsto Real.pi |>.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t / 2 < Real.pi / 2; linarith [ht.out]
    have hatan : Tendsto (fun t : ℝ ↦ Real.arctan (k * Real.tan (t / 2)))
        (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        ((Real.tendsto_tan_pi_div_two.comp hdiv).const_mul_atTop hk_pos)
    have hmul := hatan.const_mul (2 / s)
    rwa [show (2 / s) * (Real.pi / 2) = Real.pi / s by field_simp [hs_pos.ne']] at hmul
  exact tendsto_nhds_unique hprim_tendsto (hF_tendsto.congr' (hF_eq.mono fun _ h ↦ h.symm))

private lemma hasDerivAt_integral_inv_add_cos_pow (n : ℕ) {c : ℝ} (hc : 1 < c) :
    HasDerivAt (fun u ↦ ∫ θ in (0 : ℝ)..Real.pi, 1 / (u + Real.cos θ) ^ (n + 1))
      (-((n + 1 : ℝ)) * ∫ θ in (0 : ℝ)..Real.pi, 1 / (c + Real.cos θ) ^ (n + 2)) c := by
  set ε : ℝ := (c - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let F : ℝ → ℝ → ℝ := fun u θ ↦ 1 / (u + Real.cos θ) ^ (n + 1)
  let F' : ℝ → ℝ → ℝ := fun u θ ↦ -((n + 1 : ℝ)) / (u + Real.cos θ) ^ (n + 2)
  have hpos_ball : ∀ u ∈ Metric.ball c ε, ∀ θ : ℝ, ε ≤ u + Real.cos θ := by
    intro u hu θ; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    have := Real.neg_one_le_cos θ; dsimp [ε] at hu ⊢; linarith
  have hcont_F : ∀ u ∈ Metric.ball c ε, Continuous (F u) := fun u hu ↦
    continuous_const.div ((continuous_const.add Real.continuous_cos).pow _) fun θ ↦
      pow_ne_zero _ (lt_of_lt_of_le hε (hpos_ball u hu θ)).ne'
  have hcont_F' : Continuous (F' c) :=
    continuous_const.div ((continuous_const.add Real.continuous_cos).pow _) fun θ ↦
      pow_ne_zero _ (lt_of_lt_of_le hε (hpos_ball c (Metric.mem_ball_self hε) θ)).ne'
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball c ε) (F := F) (F' := F')
    (bound := fun _ ↦ (n + 1 : ℝ) / ε ^ (n + 2))
    (Metric.ball_mem_nhds c hε)
    (by filter_upwards [Metric.ball_mem_nhds c hε] with u hu
        exact (hcont_F u hu).aestronglyMeasurable)
    ((hcont_F c (Metric.mem_ball_self hε)).intervalIntegrable 0 Real.pi)
    hcont_F'.aestronglyMeasurable
    (Eventually.of_forall fun θ _ u hu ↦ by
      have hlow : ε ≤ u + Real.cos θ := hpos_ball u hu θ
      have hupos : 0 < u + Real.cos θ := hε.trans_le hlow
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
        abs_of_pos (pow_pos hupos _)]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hε _)
        (pow_le_pow_left₀ hε.le hlow _))
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun θ _ u hu ↦ by
      have hupos : 0 < u + Real.cos θ := hε.trans_le (hpos_ball u hu θ)
      have hpow : HasDerivAt (fun v ↦ (v + Real.cos θ) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (u + Real.cos θ) ^ n * 1) u :=
        ((hasDerivAt_id u).add_const (Real.cos θ)).pow (n + 1)
      have hinv := (hasDerivAt_const u (1 : ℝ)).fun_div hpow (pow_ne_zero _ hupos.ne')
      convert hinv using 1; dsimp only [F']; push_cast
      field_simp [pow_ne_zero (n + 1) hupos.ne', pow_ne_zero (n + 2) hupos.ne']
      rw [← pow_mul, show (n + 1) * 2 = (n + 2) + n by omega, pow_add]; ring)
  have hrew : ∫ θ in (0 : ℝ)..Real.pi, F' c θ =
      -((n + 1 : ℝ)) * ∫ θ in (0 : ℝ)..Real.pi, 1 / (c + Real.cos θ) ^ (n + 2) := by
    simp_rw [F', show ∀ θ : ℝ, -((n + 1 : ℝ)) / (c + Real.cos θ) ^ (n + 2) =
      -((n + 1 : ℝ)) * (1 / (c + Real.cos θ) ^ (n + 2)) by intro; ring]
    exact intervalIntegral.integral_const_mul _ _
  exact hrew ▸ hmain.2

private lemma integral_inv_add_cos_sq {c : ℝ} (hc : 1 < c) :
    ∫ θ in (0 : ℝ)..Real.pi, 1 / (c + Real.cos θ) ^ 2 =
      Real.pi * c / Real.sqrt (c ^ 2 - 1) ^ 3 := by
  have hd1 := hasDerivAt_integral_inv_add_cos_pow 0 hc
  simp only [Nat.cast_zero, zero_add, pow_one] at hd1
  have heq : (fun u ↦ ∫ θ in (0 : ℝ)..Real.pi, 1 / (u + Real.cos θ)) =ᶠ[𝓝 c]
      fun u ↦ Real.pi / Real.sqrt (u ^ 2 - 1) := by
    filter_upwards [Ioi_mem_nhds hc] with u hu using integral_inv_add_cos hu
  have hd2 : HasDerivAt (fun u ↦ Real.pi / Real.sqrt (u ^ 2 - 1))
      (-(Real.pi * c / Real.sqrt (c ^ 2 - 1) ^ 3)) c := by
    have hpos : 0 < c ^ 2 - 1 := by nlinarith
    have hs_pos : 0 < Real.sqrt (c ^ 2 - 1) := Real.sqrt_pos.mpr hpos
    have hsub : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * c) c := by
      simpa using (hasDerivAt_pow 2 c).sub_const 1
    have hdiv := (hasDerivAt_const c Real.pi).fun_div (hsub.sqrt hpos.ne') hs_pos.ne'
    convert hdiv using 1; field_simp [hs_pos.ne']; ring
  linarith [hd1.unique (hd2.congr_of_eventuallyEq heq)]

private lemma integral_inv_add_cos_cube {c : ℝ} (hc : 1 < c) :
    ∫ θ in (0 : ℝ)..Real.pi, 1 / (c + Real.cos θ) ^ 3 =
      Real.pi * (2 * c ^ 2 + 1) / (2 * Real.sqrt (c ^ 2 - 1) ^ 5) := by
  have hd1 := hasDerivAt_integral_inv_add_cos_pow 1 hc
  simp only [Nat.cast_one] at hd1
  have heq : (fun u ↦ ∫ θ in (0 : ℝ)..Real.pi, 1 / (u + Real.cos θ) ^ 2) =ᶠ[𝓝 c]
      fun u ↦ Real.pi * u / Real.sqrt (u ^ 2 - 1) ^ 3 := by
    filter_upwards [Ioi_mem_nhds hc] with u hu using integral_inv_add_cos_sq hu
  have hd2 : HasDerivAt (fun u ↦ Real.pi * u / Real.sqrt (u ^ 2 - 1) ^ 3)
      (-(Real.pi * (2 * c ^ 2 + 1) / Real.sqrt (c ^ 2 - 1) ^ 5)) c := by
    have hpos : 0 < c ^ 2 - 1 := by nlinarith
    have hs_pos : 0 < Real.sqrt (c ^ 2 - 1) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt hpos.le
    have hsub : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * c) c := by
      simpa using (hasDerivAt_pow 2 c).sub_const 1
    have hnum : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi c := by
      simpa using (hasDerivAt_id c).const_mul Real.pi
    have hden : HasDerivAt (fun u ↦ Real.sqrt (u ^ 2 - 1) ^ 3)
        (3 * Real.sqrt (c ^ 2 - 1) ^ 2 * (2 * c / (2 * Real.sqrt (c ^ 2 - 1)))) c := by
      simpa using (hsub.sqrt hpos.ne').fun_pow 3
    have hdiv := hnum.fun_div hden (pow_ne_zero 3 hs_pos.ne')
    convert hdiv using 1; field_simp [hs_pos.ne']; nlinarith [hsq]
  have hunique := hd1.unique (hd2.congr_of_eventuallyEq heq)
  rw [show (1 : ℕ) + 2 = 3 by rfl] at hunique
  rw [show Real.pi * (2 * c ^ 2 + 1) / (2 * Real.sqrt (c ^ 2 - 1) ^ 5) =
    (Real.pi * (2 * c ^ 2 + 1) / Real.sqrt (c ^ 2 - 1) ^ 5) / 2 by ring]
  linarith

private lemma integral_inv_pow_div_sqrt_eq_cos (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, 1 / (x ^ k * Real.sqrt ((b - x) * (x - a))) =
      (((b - a) / 2) ^ k)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, 1 / ((a + b) / (b - a) + Real.cos θ) ^ k := by
  obtain ⟨_, _, _, _, haff⟩ := affine_rc_params ha hab
  have hrew : (fun x ↦ 1 / (x ^ k * Real.sqrt ((b - x) * (x - a)))) =
      fun x ↦ (1 / x ^ k) / Real.sqrt ((b - x) * (x - a)) := by ext x; rw [div_div]
  rw [hrew, intervalIntegral_div_sqrt_eq_cos hab (fun x ↦ 1 / x ^ k)]
  simp_rw [haff, mul_pow, one_div, mul_inv]
  exact intervalIntegral.integral_const_mul _ _

/-- Arcsine-weighted reciprocal integral:
$\int_a^b \frac{dx}{x\sqrt{(b - x)(x - a)}} = \frac{\pi}{\sqrt{ab}}$ for $0 < a < b$. -/
theorem integral_inv_div_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, 1 / (x * Real.sqrt ((b - x) * (x - a))) = Real.pi / Real.sqrt (a * b) := by
  set r : ℝ := (b - a) / 2
  set c : ℝ := (a + b) / (b - a)
  obtain ⟨hr, hc1, _, hsqrt_c, _⟩ := affine_rc_params ha hab
  have h1 := integral_inv_pow_div_sqrt_eq_cos 1 ha hab
  simp only [pow_one] at h1
  rw [h1, integral_inv_add_cos hc1, ← hsqrt_c]
  field_simp [hr.ne', (Real.sqrt_pos.mpr (by nlinarith : 0 < c ^ 2 - 1)).ne']

/-- Arcsine-weighted inverse-square integral in `Real.sqrt (a * b) ^ 3` form:
$\int_a^b \frac{dx}{x^2\sqrt{(b - x)(x - a)}} = \frac{a + b}{2(\sqrt{ab})^3}\pi$
for $0 < a < b$. -/
theorem integral_inv_sq_div_sqrt_eq_sqrt_pow {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, 1 / (x ^ 2 * Real.sqrt ((b - x) * (x - a))) =
      (a + b) / (2 * Real.sqrt (a * b) ^ 3) * Real.pi := by
  set r : ℝ := (b - a) / 2
  set c : ℝ := (a + b) / (b - a)
  obtain ⟨hr, hc1, _, hsqrt_c, _⟩ := affine_rc_params ha hab
  rw [integral_inv_pow_div_sqrt_eq_cos 2 ha hab, integral_inv_add_cos_sq hc1, ← hsqrt_c, mul_pow]
  field_simp [hr.ne', (Real.sqrt_pos.mpr (by nlinarith : 0 < c ^ 2 - 1)).ne']

/-- Arcsine-weighted inverse-square integral:
$\int_a^b \frac{dx}{x^2\sqrt{(b - x)(x - a)}} = \frac{a + b}{2(ab)^{3/2}}\pi$
for $0 < a < b$. -/
theorem integral_inv_sq_div_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, 1 / (x ^ 2 * Real.sqrt ((b - x) * (x - a))) =
      (a + b) / (2 * (a * b) ^ ((3 : ℝ) / 2)) * Real.pi := by
  have hb : 0 < b := ha.trans hab
  rw [integral_inv_sq_div_sqrt_eq_sqrt_pow ha hab,
    show Real.sqrt (a * b) ^ 3 = (a * b) ^ ((3 : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]

/-- Arcsine-weighted inverse-cube integral in `Real.sqrt (a * b) ^ 5` form:
$\int_a^b \frac{dx}{x^3\sqrt{(b - x)(x - a)}} = \frac{3(a + b)^2 - 4ab}{8(\sqrt{ab})^5}\pi$
for $0 < a < b$. -/
theorem integral_inv_cube_div_sqrt_eq_sqrt_pow {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, 1 / (x ^ 3 * Real.sqrt ((b - x) * (x - a))) =
      (3 * (a + b) ^ 2 - 4 * a * b) / (8 * Real.sqrt (a * b) ^ 5) * Real.pi := by
  set r : ℝ := (b - a) / 2
  set c : ℝ := (a + b) / (b - a)
  obtain ⟨hr, hc1, _, hsqrt_c, _⟩ := affine_rc_params ha hab
  rw [integral_inv_pow_div_sqrt_eq_cos 3 ha hab, integral_inv_add_cos_cube hc1, ← hsqrt_c, mul_pow]
  field_simp [hr.ne', (Real.sqrt_pos.mpr (by nlinarith : 0 < c ^ 2 - 1)).ne',
    (by linarith : b - a ≠ 0)]
  ring

/-- Arcsine-weighted inverse-cube integral:
$\int_a^b \frac{dx}{x^3\sqrt{(b - x)(x - a)}} = \frac{3(a + b)^2 - 4ab}{8(ab)^{5/2}}\pi$
for $0 < a < b$. -/
theorem integral_inv_cube_div_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, 1 / (x ^ 3 * Real.sqrt ((b - x) * (x - a))) =
      (3 * (a + b) ^ 2 - 4 * a * b) / (8 * (a * b) ^ ((5 : ℝ) / 2)) * Real.pi := by
  have hb : 0 < b := ha.trans hab
  rw [integral_inv_cube_div_sqrt_eq_sqrt_pow ha hab,
    show Real.sqrt (a * b) ^ 5 = (a * b) ^ ((5 : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]

/-! ### Logarithmic kernel identity, integrability, and Fubini theorem -/

private lemma equilibriumArcsineMeasure_eq_map_cos :
    equilibriumArcsineMeasure =
      (ENNReal.ofReal Real.pi)⁻¹ • (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).map Real.cos := by
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hfin_map : IsFiniteMeasure ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).map Real.cos) :=
    Measure.isFiniteMeasure_map _ _
  have hfin_smul : IsFiniteMeasure
      ((ENNReal.ofReal Real.pi)⁻¹ • (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).map Real.cos) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos))
        (measure_lt_top _ _)⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_equilibriumArcsineMeasure_eq_integral_cos, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul,
    integral_map Real.continuous_cos.aemeasurable f.continuous.aestronglyMeasurable,
    intervalIntegral.integral_of_le Real.pi_pos.le]

private lemma ae_ne_equilibriumArcsineMeasure (y : ℝ) :
    ∀ᵐ t ∂equilibriumArcsineMeasure, t ≠ y := by
  have hac : equilibriumArcsineMeasure ≪ volume := by
    rw [equilibriumArcsineMeasure_eq_withDensity]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  rw [ae_iff]; exact hac (by simp : volume {t : ℝ | ¬t ≠ y} = 0)

private lemma integrable_log_abs_sub_equilibriumArcsineMeasure (t₀ : ℝ) :
    Integrable (fun t : ℝ ↦ Real.log |t - t₀|) equilibriumArcsineMeasure := by
  rw [equilibriumArcsineMeasure_eq_map_cos]
  refine Integrable.smul_measure ?_
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
  have hmeas : Measurable fun t : ℝ ↦ Real.log |t - t₀| := by fun_prop
  rw [integrable_map_measure hmeas.aestronglyMeasurable Real.continuous_cos.aemeasurable]
  change IntegrableOn (fun θ ↦ Real.log |Real.cos θ - t₀|) (Set.Ioc (0 : ℝ) Real.pi)
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  obtain ⟨w, hw1, hJw⟩ := Complex.exists_one_le_norm_joukowsky_eq (t₀ : ℂ)
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw0
  have hfac (θ : ℝ) : (t₀ : ℂ) - (Real.cos θ : ℂ) =
      (circleMap 0 1 θ - w) * (circleMap 0 1 (-θ) - w) / (2 * w) := by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [← hJw, Complex.joukowsky_def,
      show circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
      show circleMap 0 1 (-θ) = Complex.exp (-((θ : ℂ) * Complex.I)) by simp [circleMap],
      Complex.ofReal_cos, Complex.cos, neg_mul]
    field_simp [hw_ne]; linear_combination -hexp
  have hint_pos : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - w‖)
      volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const 1
  have hint_neg : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 (-θ) - w‖)
      volume 0 (2 * Real.pi) := by
    have hcomp := hint_pos.comp_sub_left (2 * Real.pi); rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm.congr fun θ _ ↦ by
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, periodic_circleMap 0 1 (-θ)]
  have hae_exp (s : ℝ → ℝ) (hs : ∀ x, s (s x) = x) :
      ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 (s θ) - w ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := Set.range fun k : ℤ ↦ s (w.arg + 2 * Real.pi * k))
      (fun θ hθ ↦ ?_) ((Set.countable_range _).measure_zero volume)
    have heq : Complex.exp ((s θ : ℂ) * Complex.I) = w := by
      simpa [circleMap] using sub_eq_zero.mp (not_not.mp hθ)
    have hnw : ‖w‖ = 1 := by rw [← heq, Complex.norm_exp_ofReal_mul_I]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (heq.trans (by simpa [hnw] using Complex.norm_mul_exp_arg_mul_I w :
        Complex.exp ((w.arg : ℂ) * Complex.I) = w).symm)
    have hseq : s θ = w.arg + 2 * Real.pi * k := Complex.ofReal_injective
      (mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk))
    exact ⟨k, by dsimp only; rw [← hseq, hs]⟩
  have hae_eq : (fun θ : ℝ ↦ Real.log |Real.cos θ - t₀|) =ᵐ[volume]
      fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - w‖ + Real.log ‖circleMap 0 1 (-θ) - w‖ -
        (Real.log 2 + Real.log ‖w‖) := by
    filter_upwards [hae_exp id fun _ ↦ rfl, hae_exp Neg.neg neg_neg] with θ h1 h2
    dsimp only [id_eq] at h1
    have hnorm : |Real.cos θ - t₀| = ‖(t₀ : ℂ) - (Real.cos θ : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm, hfac θ, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Real.log_div (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)).ne'
        (mul_pos two_pos hw0).ne',
      Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2),
      Real.log_mul two_ne_zero hw0.ne']
  have hint_full : IntervalIntegrable (fun θ : ℝ ↦ Real.log |Real.cos θ - t₀|)
      volume 0 (2 * Real.pi) :=
    ((hint_pos.add hint_neg).sub intervalIntegrable_const).congr_ae
      (ae_restrict_of_ae hae_eq.symm)
  exact hint_full.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc_of_le Real.pi_pos.le (by linarith [Real.pi_pos])))

private lemma ae_log_abs_sub_affine_eq {a b : ℝ} (hab : a < b) (y : ℝ) :
    (fun t ↦ Real.log |((a + b) / 2 + (b - a) / 2 * t) - y|)
      =ᵐ[equilibriumArcsineMeasure]
      fun t ↦ Real.log ((b - a) / 2) + Real.log |t - (2 * y - (a + b)) / (b - a)| := by
  have hr : 0 < (b - a) / 2 := by linarith
  filter_upwards [ae_ne_equilibriumArcsineMeasure ((2 * y - (a + b)) / (b - a))] with t ht
  have hsub : ((a + b) / 2 + (b - a) / 2 * t) - y =
      (b - a) / 2 * (t - (2 * y - (a + b)) / (b - a)) := by
    field_simp [(by linarith : b - a ≠ 0)]; ring
  rw [hsub, abs_mul, abs_of_pos hr, Real.log_mul hr.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr ht))]

/-- The logarithmic kernel `x ↦ log |x - y| / √((b - x) * (x - a))` is integrable on `(a, b)`
for every `y : ℝ` whenever `a < b`. -/
theorem integrableOn_log_abs_sub_div_sqrt {a b : ℝ} (hab : a < b) (y : ℝ) :
    IntegrableOn (fun x ↦ Real.log |x - y| / Real.sqrt ((b - x) * (x - a))) (Set.Ioo a b) := by
  rw [integrableOn_div_sqrt_iff_integrable_equilibriumArcsineMeasure hab (fun x ↦ Real.log |x - y|)]
  exact ((integrable_const (Real.log ((b - a) / 2))).add
    (integrable_log_abs_sub_equilibriumArcsineMeasure _)).congr
    (ae_log_abs_sub_affine_eq hab y).symm

/-- The logarithmic kernel `x ↦ log |x - y| / √((b - x) * (x - a))` is `IntervalIntegrable`
on `a..b` for every `y : ℝ` whenever `a < b`. -/
theorem intervalIntegrable_log_abs_sub_div_sqrt {a b : ℝ} (hab : a < b) (y : ℝ) :
    IntervalIntegrable (fun x ↦ Real.log |x - y| / Real.sqrt ((b - x) * (x - a))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  exact integrableOn_log_abs_sub_div_sqrt hab y

/-- Constant arcsine-weighted logarithmic potential on `[a, b]`:
$\int_a^b \frac{\ln |x - y|\,dx}{\sqrt{(b - x)(x - a)}} = \pi \ln(b - a) - 2\pi \ln 2$
for all $a < b$ and $y \in [a, b]$. -/
theorem integral_log_abs_sub_div_sqrt {a b y : ℝ} (hab : a < b) (hy : y ∈ Set.Icc a b) :
    ∫ x in a..b, Real.log |x - y| / Real.sqrt ((b - x) * (x - a)) =
      Real.pi * Real.log (b - a) - 2 * Real.pi * Real.log 2 := by
  set ty : ℝ := (2 * y - (a + b)) / (b - a)
  have hba : 0 < b - a := by linarith
  have hty : ty ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [ty]; rw [Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [intervalIntegral_div_sqrt_eq_equilibriumArcsineMeasure hab (fun x ↦ Real.log |x - y|)]
  have hpot : ∫ t, Real.log |t - ty| ∂equilibriumArcsineMeasure = -Real.log 2 := by
    have hlp := logPotential_equilibriumArcsineMeasure_of_mem_Icc hty
    rw [logPotential_def] at hlp
    have hnorm : (fun t : ℝ ↦ -Real.log ‖(ty : ℂ) - (t : ℂ)‖) =
        fun t : ℝ ↦ -Real.log |t - ty| := by
      ext t; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm, integral_neg] at hlp; linarith
  rw [integral_congr_ae (ae_log_abs_sub_affine_eq hab y),
    integral_add (integrable_const _) (integrable_log_abs_sub_equilibriumArcsineMeasure ty),
    integral_const, hpot, Real.log_div hba.ne' two_ne_zero]
  simp only [probReal_univ, one_smul]; ring

private lemma integral_abs_log_abs_sub_div_sqrt_le {a b y : ℝ} (hab : a < b)
    (hy : y ∈ Set.Icc a b) :
    ∫ x in Set.Ioo a b, abs (Real.log |x - y|) / Real.sqrt ((b - x) * (x - a)) ≤
      Real.pi * (2 * max (Real.log (b - a)) 0 - Real.log (b - a) + 2 * Real.log 2) := by
  set M : ℝ := max (Real.log (b - a)) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hpt : ∀ x ∈ Set.Ioo a b,
      abs (Real.log |x - y|) / Real.sqrt ((b - x) * (x - a)) ≤
        (2 * M - Real.log |x - y|) / Real.sqrt ((b - x) * (x - a)) := by
    intro x hx
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hleM : Real.log |x - y| ≤ M := by
      by_cases hxy : x = y
      · simp [hxy, hM0]
      · exact (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hxy))
          (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)).trans (le_max_left _ _)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hint_const : IntegrableOn (fun x ↦ (2 * M) / Real.sqrt ((b - x) * (x - a))) (Set.Ioo a b) :=
    integrableOn_div_sqrt_of_continuousOn hab continuousOn_const
  have hint_log : IntegrableOn (fun x ↦ Real.log |x - y| / Real.sqrt ((b - x) * (x - a)))
      (Set.Ioo a b) := integrableOn_log_abs_sub_div_sqrt hab y
  have hint_rhs : IntegrableOn (fun x ↦ (2 * M - Real.log |x - y|) / Real.sqrt ((b - x) * (x - a)))
      (Set.Ioo a b) := by
    have hsub : (fun x ↦ (2 * M - Real.log |x - y|) / Real.sqrt ((b - x) * (x - a))) =
        fun x ↦ (2 * M) / Real.sqrt ((b - x) * (x - a)) -
          Real.log |x - y| / Real.sqrt ((b - x) * (x - a)) := by ext x; rw [sub_div]
    rw [hsub]; exact hint_const.sub hint_log
  have hint_lhs : IntegrableOn (fun x ↦ abs (Real.log |x - y|) / Real.sqrt ((b - x) * (x - a)))
      (Set.Ioo a b) := by
    have heq : (fun x ↦ abs (Real.log |x - y|) / Real.sqrt ((b - x) * (x - a))) =
        fun x ↦ ‖Real.log |x - y| / Real.sqrt ((b - x) * (x - a))‖ := by
      ext x; rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [heq]; exact hint_log.norm
  calc
    ∫ x in Set.Ioo a b, abs (Real.log |x - y|) / Real.sqrt ((b - x) * (x - a))
        ≤ ∫ x in Set.Ioo a b, (2 * M - Real.log |x - y|) / Real.sqrt ((b - x) * (x - a)) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hpt
    _ = ∫ x in Set.Ioo a b, ((2 * M) / Real.sqrt ((b - x) * (x - a)) -
          Real.log |x - y| / Real.sqrt ((b - x) * (x - a))) := by
          congr 1; ext x; rw [sub_div]
    _ = (∫ x in Set.Ioo a b, (2 * M) / Real.sqrt ((b - x) * (x - a))) -
          ∫ x in Set.Ioo a b, Real.log |x - y| / Real.sqrt ((b - x) * (x - a)) :=
          integral_sub hint_const hint_log
    _ = (2 * M) * (∫ x in a..b, 1 / Real.sqrt ((b - x) * (x - a))) -
          ∫ x in a..b, Real.log |x - y| / Real.sqrt ((b - x) * (x - a)) := by
          rw [setIntegral_Ioo_div_sqrt_eq_intervalIntegral hab (fun _ ↦ 2 * M),
            setIntegral_Ioo_div_sqrt_eq_intervalIntegral hab (fun x ↦ Real.log |x - y|)]
          simp_rw [show ∀ x : ℝ, (2 * M) / Real.sqrt ((b - x) * (x - a)) =
            (2 * M) * (1 / Real.sqrt ((b - x) * (x - a))) by intro; ring]
          rw [intervalIntegral.integral_const_mul]
    _ = Real.pi * (2 * M - Real.log (b - a) + 2 * Real.log 2) := by
          rw [integral_one_div_sqrt hab, integral_log_abs_sub_div_sqrt hab hy]; ring

/-- Joint integrability of `(x, y) ↦ log |x - y| * σ y / √((b - x) * (x - a))` on
`(a, b) × (a, b)` for any `IntegrableOn σ (Set.Ioo a b)`. -/
theorem integrableOn_log_abs_sub_mul_div_sqrt_prod {a b : ℝ} (hab : a < b)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo a b)) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2| * σ p.2 / Real.sqrt ((b - p.1) * (p.1 - a)))
      (Set.Ioo a b ×ˢ Set.Ioo a b) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  change Integrable
    (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2| * σ p.2 / Real.sqrt ((b - p.1) * (p.1 - a)))
    (volume.restrict (Set.Ioo a b ×ˢ Set.Ioo a b))
  rw [show volume.restrict (Set.Ioo a b ×ˢ Set.Ioo a b) = μ.prod μ by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
  have hker_meas : Measurable
      (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2| / Real.sqrt ((b - p.1) * (p.1 - a))) := by
    fun_prop
  have h1f : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2| * σ p.2 / Real.sqrt ((b - p.1) * (p.1 - a)))
      (μ.prod μ) := by
    have hrew : (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2| * σ p.2 / Real.sqrt ((b - p.1) * (p.1 - a))) =
        fun p : ℝ × ℝ ↦ (Real.log |p.1 - p.2| / Real.sqrt ((b - p.1) * (p.1 - a))) * σ p.2 := by
      ext p; ring
    rw [hrew]; exact hker_meas.aestronglyMeasurable.mul hσ.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff' h1f]
  refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · have hrew : (fun x ↦ Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a))) =
        fun x ↦ σ y * (Real.log |x - y| / Real.sqrt ((b - x) * (x - a))) := by ext x; ring
    rw [hrew]; exact (integrableOn_log_abs_sub_div_sqrt hab y).const_mul (σ y)
  · set C : ℝ := Real.pi * (2 * max (Real.log (b - a)) 0 - Real.log (b - a) + 2 * Real.log 2)
    refine (hσ.norm.const_mul C).mono' (h1f.norm.prod_swap.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hnorm_eq : (fun x ↦ ‖Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a))‖) =
        fun x ↦ |σ y| * (abs (Real.log |x - y|) / Real.sqrt ((b - x) * (x - a))) := by
      ext x; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    rw [Real.norm_eq_abs, hnorm_eq, integral_const_mul, abs_of_nonneg
      (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦
        div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))), Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (integral_abs_log_abs_sub_div_sqrt_le hab (Set.Ioo_subset_Icc_self hy)) (abs_nonneg _)

private lemma integrable_log_abs_sub_mul_div_sqrt_prod_measure {a b : ℝ} (hab : a < b)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo a b)) :
    Integrable
      (Function.uncurry fun x y : ℝ ↦
        Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a)))
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  have h := integrableOn_log_abs_sub_mul_div_sqrt_prod hab hσ
  change Integrable _ (volume.restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) at h
  rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h

/-- For any `IntegrableOn σ (Set.Ioo a b)`, the weighted logarithmic potential
`x ↦ (∫ y in a..b, log |x - y| * σ y) / √((b - x) * (x - a))` is `IntervalIntegrable` on `a..b`.
-/
theorem intervalIntegrable_integral_log_abs_sub_mul_div_sqrt {a b : ℝ} (hab : a < b)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo a b)) :
    IntervalIntegrable
      (fun x ↦ (∫ y in a..b, Real.log |x - y| * σ y) / Real.sqrt ((b - x) * (x - a)))
      volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  refine (integrable_log_abs_sub_mul_div_sqrt_prod_measure hab hσ).integral_prod_left.congr
    (Eventually.of_forall fun x ↦ ?_)
  change ∫ y in Set.Ioo a b, Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a)) =
    (∫ y in a..b, Real.log |x - y| * σ y) / Real.sqrt ((b - x) * (x - a))
  rw [intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_div]

/-- Fubini identity for the logarithmic-potential integral weighted by `1 / √((b - x) * (x - a))`:
$\int_a^b \left(\int_a^b \ln|x - y|\,\sigma(y)\,dy\right) \frac{dx}{\sqrt{(b - x)(x - a)}}
  = (\pi\ln(b - a) - 2\pi\ln 2)\int_a^b \sigma(y)\,dy$. -/
theorem integral_integral_log_abs_sub_mul_div_sqrt {a b : ℝ} (hab : a < b)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (Set.Ioo a b)) :
    ∫ x in a..b, (∫ y in a..b, Real.log |x - y| * σ y) / Real.sqrt ((b - x) * (x - a)) =
      (Real.pi * Real.log (b - a) - 2 * Real.pi * Real.log 2) * ∫ y in a..b, σ y := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hprod := integrable_log_abs_sub_mul_div_sqrt_prod_measure hab hσ
  have hL : ∫ x in a..b, (∫ y in a..b, Real.log |x - y| * σ y) / Real.sqrt ((b - x) * (x - a)) =
      ∫ x, ∫ y, Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a)) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      integral_div]
  have hR : ∫ y, ∫ x, Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a)) ∂μ ∂μ =
      (Real.pi * Real.log (b - a) - 2 * Real.pi * Real.log 2) * ∫ y in a..b, σ y := by
    have hinner : ∀ y ∈ Set.Ioo a b,
        ∫ x, Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a)) ∂μ =
          (Real.pi * Real.log (b - a) - 2 * Real.pi * Real.log 2) * σ y := by
      intro y hy
      have hrew : (fun x ↦ Real.log |x - y| * σ y / Real.sqrt ((b - x) * (x - a))) =
          fun x ↦ σ y * (Real.log |x - y| / Real.sqrt ((b - x) * (x - a))) := by ext x; ring
      rw [hrew, integral_const_mul,
        setIntegral_Ioo_div_sqrt_eq_intervalIntegral hab (fun x ↦ Real.log |x - y|),
        integral_log_abs_sub_div_sqrt hab (Set.Ioo_subset_Icc_self hy), mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
      intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hL.trans ((integral_integral_swap hprod).trans hR)

end Papers.arxiv_2603_00391
