module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijiang Zhao, Yifeng Xiong, "Input
   Distribution Design for Ranging-Oriented OFDM-ISAC Systems Under Frequency-Selective Fading",
   arXiv:2604.26778 (v1), https://arxiv.org/abs/2604.26778. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Function, Radial Partition Function, Polar Reduction, and Quartic-Exponential PDFs

Foundational definitions and polar-coordinate integral reductions supporting the quartic-exponential
maximum-entropy formalization of `arXiv:2604.26778` (Section 4.1  and
Appendix B eqs. (34a)–(35d), (37a)–(37e)):

1. **Error Function & Radial Partition Function (`erf`, `erfc`, `quarticRadialPartition`)**:
   Real error function $\mathrm{erf}(u) = \frac{2}{\sqrt{\pi}} \int_0^u e^{-t^2}\,\mathrm{d}t$,
   complementary error function $\mathrm{erfc}(u) = 1 - \mathrm{erf}(u)$, derivatives, strict
   monotonicity, shifted Gaussian half-line integral
   $\int_{-u}^\infty e^{-t^2}\,\mathrm{d}t = \frac{\sqrt{\pi}}{2}(1 + \mathrm{erf}(u))$, the bound
   $|\mathrm{erf}(u)| < 1$, and the closed-form radial partition formula (eq. (29),
   Appendix B eqs. (37a)–(37e)):
   $$Z_1(a, c) = \int_0^\infty e^{-c\eta^2 + a\eta}\,\mathrm{d}\eta
     = \sqrt{\frac{\pi}{4c}} \exp\left(\frac{a^2}{4c}\right)
       \left(1 + \mathrm{erf}\left(\frac{a}{2\sqrt{c}}\right)\right).$$
2. **Complex Polar Reduction & Quartic-Exponential Density (`quarticComplexPartition`,
   `quarticComplexPDF`, `quarticRadialPDF`)**:
   Complex polar integration $\int_{\mathbb{C}} g(\|z\|^2)\,\mathrm{d}z = \pi \int_0^\infty
   g(\eta)\,\mathrm{d}\eta$, yielding $Z_0(a, c) = \pi Z_1(a, c)$ (Appendix B eqs. (34a)–(34d)),
   normalization of the complex quartic-exponential density
   $p_{\rv{z}}(z) = Z_0(a,c)^{-1} \exp(-c\|z\|^4 + a\|z\|^2)$ (eq. (27), )
   and radial density $p(\eta)$, and reduction of complex even moments to radial moments on
   $(0, \infty)$ (Appendix B eqs. (35a)–(35d)).

## Main declarations

- Error function and radial partition: `Papers.arxiv_2604_26778.erf`,
  `Papers.arxiv_2604_26778.erfc`, `Papers.arxiv_2604_26778.hasDerivAt_erf`,
  `Papers.arxiv_2604_26778.erf_strictMono`,
  `Papers.arxiv_2604_26778.integral_Ioi_gaussian_from`,
  `Papers.arxiv_2604_26778.one_add_erf_pos`, `Papers.arxiv_2604_26778.abs_erf_lt_one`,
  `Papers.arxiv_2604_26778.quarticRadialPartition`,
  `Papers.arxiv_2604_26778.quarticRadialPartition_eq`,
  `Papers.arxiv_2604_26778.quarticRadialPartition_pos`.
- Complex polar reduction and PDFs:
  `Papers.arxiv_2604_26778.integrableOn_Ioi_quarticExp`,
  `Papers.arxiv_2604_26778.integral_complex_comp_norm_sq`,
  `Papers.arxiv_2604_26778.integrable_complex_comp_norm_sq`,
  `Papers.arxiv_2604_26778.quarticComplexPartition`,
  `Papers.arxiv_2604_26778.quarticComplexPartition_eq_pi_mul`,
  `Papers.arxiv_2604_26778.quarticComplexPartition_pos`,
  `Papers.arxiv_2604_26778.quarticComplexPDF`, `Papers.arxiv_2604_26778.quarticRadialPDF`,
  `Papers.arxiv_2604_26778.integral_quarticComplexPDF`,
  `Papers.arxiv_2604_26778.integral_quarticRadialPDF`,
  `Papers.arxiv_2604_26778.integral_norm_sq_mul_quarticComplexPDF`,
  `Papers.arxiv_2604_26778.integral_norm_pow_four_mul_quarticComplexPDF`.

## Source correspondence

- Section 4.1 eqs. (27), (29), , and Appendix B
  eqs. (34a)–(35d), (37a)–(37e): `erf`, `erfc`, `quarticRadialPartition`,
  `quarticRadialPartition_eq`, `quarticComplexPartition`, `quarticComplexPartition_eq_pi_mul`,
  `quarticComplexPDF`, `quarticRadialPDF`, `integral_quarticComplexPDF`,
  `integral_quarticRadialPDF`, `integral_norm_sq_mul_quarticComplexPDF`,
  `integral_norm_pow_four_mul_quarticComplexPDF`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology ENNReal

namespace Papers.arxiv_2604_26778

/-! ### 1. Error function `erf` / `erfc`, Gaussian half-line integral, and partition function `Z₁`
-/

section ErfAndPartition

/-- Real error function $\mathrm{erf}(u) = \frac{2}{\sqrt{\pi}} \int_0^u e^{-t^2}\,\mathrm{d}t$.
-/
noncomputable def erf (u : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2))

/-- Definitional unfolding of `erf`. -/
theorem erf_def (u : ℝ) :
    erf u = (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2)) := by rfl

/-- The complementary error function $\mathrm{erfc}(u) = 1 - \mathrm{erf}(u)$. -/
noncomputable def erfc (u : ℝ) : ℝ := 1 - erf u

/-- Definitional unfolding of `erfc`. -/
theorem erfc_def (u : ℝ) : erfc u = 1 - erf u := by rfl

@[simp, grind =] theorem erf_zero : erf 0 = 0 := by
  simp [erf_def]

@[simp, grind =] theorem erfc_zero : erfc 0 = 1 := by
  simp [erfc_def, erf_zero]

/-- The error function is an odd function: $\mathrm{erf}(-u) = -\mathrm{erf}(u)$. -/
@[simp, grind =] theorem erf_neg (u : ℝ) : erf (-u) = -erf u := by
  rw [erf_def, erf_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -u)
    (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
  simp only [neg_sq, neg_zero, neg_neg] at hcomp
  rw [hcomp, intervalIntegral.integral_symm u 0, mul_neg, neg_neg]

/-- Reflection identity for the complementary error function:
$\mathrm{erfc}(-u) = 1 + \mathrm{erf}(u)$. -/
theorem erfc_neg (u : ℝ) : erfc (-u) = 1 + erf u := by
  rw [erfc_def, erf_neg, sub_neg_eq_add]

/-- The error function has derivative $\frac{2}{\sqrt{\pi}} e^{-u^2}$ at every $u \in \mathbb{R}$.
-/
theorem hasDerivAt_erf (u : ℝ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(t ^ 2))) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_mul
    (2 / Real.sqrt Real.pi)

/-- Derivative of `erf` at `u`. -/
@[simp, grind =] theorem deriv_erf (u : ℝ) :
    deriv erf u = (2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) :=
  (hasDerivAt_erf u).deriv

/-- `erf` is differentiable on `ℝ`. -/
theorem differentiable_erf : Differentiable ℝ erf :=
  fun u ↦ (hasDerivAt_erf u).differentiableAt

/-- `erf` is continuous on `ℝ`. -/
theorem continuous_erf : Continuous erf :=
  differentiable_erf.continuous

/-- `erf` is strictly increasing on `ℝ`. -/
theorem erf_strictMono : StrictMono erf := by
  refine strictMono_of_hasDerivAt_pos hasDerivAt_erf (fun u ↦ ?_)
  exact mul_pos (div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)

/-- Standard Gaussian integral on the positive half-line $(0, \infty)$:
$\int_0^\infty e^{-t^2}\,\mathrm{d}t = \frac{\sqrt{\pi}}{2}$. -/
theorem integral_Ioi_gaussian_zero :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  exact h

/-- Shifted Gaussian integral on $(-u, \infty)$ (Appendix B eqs. (37c)–(37e)):
$\int_{-u}^\infty e^{-t^2}\,\mathrm{d}t = \frac{\sqrt{\pi}}{2} (1 + \mathrm{erf}(u))$. -/
theorem integral_Ioi_gaussian_from (u : ℝ) :
    ∫ t in Set.Ioi (-u), Real.exp (-(t ^ 2)) = (Real.sqrt Real.pi / 2) * (1 + erf u) := by
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq one_pos
  have hsplit := intervalIntegral.integral_interval_add_Ioi
    (a := -u) (b := (0 : ℝ)) hint.integrableOn hint.integrableOn
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u)
    (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
  simp only [neg_sq, neg_zero] at hneg
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [← hsplit, ← hneg, integral_Ioi_gaussian_zero, erf_def]
  field_simp [hpi]
  ring

/-- Strict positivity of $1 + \mathrm{erf}(u)$ for all $u \in \mathbb{R}$. -/
theorem one_add_erf_pos (u : ℝ) : 0 < 1 + erf u := by
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq one_pos
  have hpos : 0 < ∫ t in Set.Ioi (-u), Real.exp (-(t ^ 2)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le) hint.integrableOn]
    have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-(t ^ 2))) = Set.univ := by
      ext t; simp [(Real.exp_pos _).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    exact bot_lt_top
  rw [integral_Ioi_gaussian_from] at hpos
  exact pos_of_mul_pos_right hpos (div_nonneg (Real.sqrt_nonneg _) zero_le_two)

/-- Strict positivity of $\mathrm{erfc}(u) = 1 - \mathrm{erf}(u)$ for all $u \in \mathbb{R}$. -/
theorem erfc_pos (u : ℝ) : 0 < erfc u := by
  have h := one_add_erf_pos (-u)
  rwa [erf_neg, ← sub_eq_add_neg, ← erfc_def] at h

/-- Strict bound $|\mathrm{erf}(u)| < 1$ for all $u \in \mathbb{R}$. -/
theorem abs_erf_lt_one (u : ℝ) : |erf u| < 1 := by
  rw [abs_lt]
  have h1 := one_add_erf_pos u
  have h2 := erfc_pos u
  rw [erfc_def] at h2
  exact ⟨by linarith, by linarith⟩

private lemma integral_comp_sub_right_Ioi (g : ℝ → ℝ) (a d : ℝ) :
    ∫ x in Set.Ioi a, g (x - d) = ∫ x in Set.Ioi (a - d), g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self (fun y ↦ (Set.Ioi (a - d)).indicator g y) d]
  congr 1; ext1 x
  by_cases hx : x ∈ Set.Ioi a
  · have hxd : x - d ∈ Set.Ioi (a - d) := sub_lt_sub_right hx d
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxd]
  · have hxd : x - d ∉ Set.Ioi (a - d) := fun h ↦ hx ((sub_lt_sub_iff_right d).mp h)
    simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxd]

/-- Radial partition integral $Z_1(a, c) = \int_0^\infty \exp(-c\eta^2 + a\eta)\,\mathrm{d}\eta$
(Appendix B eq. (37a)). -/
noncomputable def quarticRadialPartition (a c : ℝ) : ℝ :=
  ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η)

/-- Definitional unfolding of `quarticRadialPartition`. -/
theorem quarticRadialPartition_def (a c : ℝ) :
    quarticRadialPartition a c = ∫ η in Set.Ioi (0 : ℝ), Real.exp (-c * η ^ 2 + a * η) := by rfl

/-- **Proposition 2 (Radial Partition Function Formula, eq. (29) & Appendix B eqs. (37a)–(37e))**:
For all $a \in \mathbb{R}$ and $c > 0$,
$$Z_1(a, c) = \sqrt{\frac{\pi}{4c}} \exp\left(\frac{a^2}{4c}\right)
  \left(1 + \mathrm{erf}\left(\frac{a}{2\sqrt{c}}\right)\right).$$ -/
theorem quarticRadialPartition_eq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    quarticRadialPartition a c =
      Real.sqrt (Real.pi / (4 * c)) * Real.exp (a ^ 2 / (4 * c)) *
        (1 + erf (a / (2 * Real.sqrt c))) := by
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_ne : Real.sqrt c ≠ 0 := hsc_pos.ne'
  have hsq : ∀ η : ℝ, -c * η ^ 2 + a * η =
      a ^ 2 / (4 * c) - (Real.sqrt c * η - a / (2 * Real.sqrt c)) ^ 2 := by
    intro η
    have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    calc -c * η ^ 2 + a * η
        = -(Real.sqrt c ^ 2) * η ^ 2 + a * η := by rw [hcsq]
      _ = a ^ 2 / (4 * (Real.sqrt c ^ 2)) -
            (Real.sqrt c * η - a / (2 * Real.sqrt c)) ^ 2 := by
          field_simp [hsc_ne]; ring
      _ = a ^ 2 / (4 * c) - (Real.sqrt c * η - a / (2 * Real.sqrt c)) ^ 2 := by rw [hcsq]
  have hexp : (fun η : ℝ ↦ Real.exp (-c * η ^ 2 + a * η)) =
      fun η : ℝ ↦ Real.exp (a ^ 2 / (4 * c)) *
        Real.exp (-((Real.sqrt c * η - a / (2 * Real.sqrt c)) ^ 2)) := by
    ext η
    rw [hsq η, sub_eq_add_neg, Real.exp_add]
  rw [quarticRadialPartition_def, hexp, integral_const_mul]
  have hmul := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ Real.exp (-((x - a / (2 * Real.sqrt c)) ^ 2))) 0 hsc_pos
  simp only [mul_zero, smul_eq_mul] at hmul
  rw [hmul, integral_comp_sub_right_Ioi (fun t : ℝ ↦ Real.exp (-(t ^ 2))) 0
    (a / (2 * Real.sqrt c)), zero_sub, integral_Ioi_gaussian_from]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_div : Real.sqrt (Real.pi / (4 * c)) = Real.sqrt Real.pi / (2 * Real.sqrt c) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  rw [hsqrt_div]
  ring

/-- For $c > 0$, the radial partition function $Z_1(a, c)$ is strictly positive. -/
theorem quarticRadialPartition_pos (a : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < quarticRadialPartition a c := by
  rw [quarticRadialPartition_eq a hc]
  exact mul_pos
    (mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos (mul_pos four_pos hc))) (Real.exp_pos _))
    (one_add_erf_pos _)

end ErfAndPartition

/-! ### 2. Complex polar reduction `Z₀ = π Z₁` and quartic-exponential probability densities -/

section PolarReductionAndPDF

/-- Integrability of `η ↦ η ^ s * exp (-c * η ^ 2 + a * η)` on `(0, ∞)` for `s > -1` and `c > 0`. -/
theorem integrableOn_Ioi_rpow_mul_quarticExp (s a : ℝ) {c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    IntegrableOn (fun η : ℝ ↦ η ^ s * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
  have hsc : 0 < c / 2 := half_pos hc
  have hbound : ∃ M : ℝ, 0 < M ∧ ∀ η : ℝ, 0 < η →
      ‖η ^ s * Real.exp (-c * η ^ 2 + a * η)‖ ≤ M * (η ^ s * Real.exp (-(c / 2) * η ^ 2)) := by
    refine ⟨Real.exp (a ^ 2 / (2 * c)), Real.exp_pos _, fun η hη ↦ ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hη.le _) (Real.exp_pos _).le),
      mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hη.le _)
    have hsq : 0 ≤ (Real.sqrt (c / 2) * η - a / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
    have hcsq : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt hsc.le
    have hne : Real.sqrt (c / 2) ≠ 0 := (Real.sqrt_pos.mpr hsc).ne'
    have hid : -c * η ^ 2 + a * η - (a ^ 2 / (2 * c) + -(c / 2) * η ^ 2) =
        -(Real.sqrt (c / 2) * η - a / (2 * Real.sqrt (c / 2))) ^ 2 := by
      calc -c * η ^ 2 + a * η - (a ^ 2 / (2 * c) + -(c / 2) * η ^ 2)
          = -(c / 2) * η ^ 2 + a * η - a ^ 2 / (4 * (c / 2)) := by ring
        _ = -(Real.sqrt (c / 2) ^ 2) * η ^ 2 + a * η -
              a ^ 2 / (4 * (Real.sqrt (c / 2) ^ 2)) := by rw [hcsq]
        _ = -(Real.sqrt (c / 2) * η - a / (2 * Real.sqrt (c / 2))) ^ 2 := by
              field_simp [hne]; ring
    linarith
  obtain ⟨M, _, hM⟩ := hbound
  refine ((integrableOn_rpow_mul_exp_neg_mul_sq hsc hs).const_mul M).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact fun η hη ↦ (continuousAt_rpow_const _ _ (Or.inl hη.ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
    exact hM η hη

/-- Integrability of `η ↦ η ^ k * exp (-c * η ^ 2 + a * η)` on `(0, ∞)` for `k : ℕ` and `c > 0`. -/
theorem integrableOn_Ioi_pow_mul_quarticExp (k : ℕ) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun η : ℝ ↦ η ^ k * Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint := integrableOn_Ioi_rpow_mul_quarticExp (k : ℝ) a hk hc
  refine hint.congr_fun (fun η _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.rpow_natCast]

/-- Integrability of `η ↦ Real.exp (-c * η ^ 2 + a * η)` on `(0, ∞)` for `c > 0`. -/
theorem integrableOn_Ioi_quarticExp (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun η : ℝ ↦ Real.exp (-c * η ^ 2 + a * η)) (Set.Ioi 0) := by
  simpa using integrableOn_Ioi_pow_mul_quarticExp 0 a hc

/-- **Complex polar-coordinate reduction for radial functions** (Appendix B eqs. (34a)–(34d),
(35a)–(35d)): for any real-valued function `g : ℝ → ℝ`,
$$\int_{z : \mathbb{C}} g(\|z\|^2)\,\mathrm{d}z
  = \pi \int_{\eta \in (0, \infty)} g(\eta)\,\mathrm{d}\eta.$$ -/
theorem integral_complex_comp_norm_sq (g : ℝ → ℝ) :
    ∫ z : ℂ, g (‖z‖ ^ 2) = Real.pi * ∫ η in Set.Ioi (0 : ℝ), g η := by
  have hpol := Complex.integral_comp_polarCoord_symm (fun z : ℂ ↦ g (‖z‖ ^ 2))
  rw [← hpol]
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • g (‖Complex.polarCoord.symm p‖ ^ 2) = _
  have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • g (‖Complex.polarCoord.symm p‖ ^ 2) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, (p.1 * g (p.1 ^ 2)) * (1 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ ↦ ?_)
    rw [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, mul_one]
  have hprod : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (p.1 * g (p.1 ^ 2)) * (1 : ℝ) =
      (∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2)) * ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) :=
    setIntegral_prod_mul (fun r ↦ r * g (r ^ 2)) (fun _ ↦ (1 : ℝ))
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
  rw [hcongr, hprod]
  have hangle : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hsubst : ∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2) =
      (1 / 2 : ℝ) * ∫ η in Set.Ioi (0 : ℝ), g η := by
    have hpow := integral_comp_rpow_Ioi_of_pos (g := g) zero_lt_two
    have hpow' : ∫ r in Set.Ioi (0 : ℝ), (2 * r) * g (r ^ 2) = ∫ η in Set.Ioi (0 : ℝ), g η := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_).trans hpow
      simp [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num]
    have hmul2 : ∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2) =
        (1 / 2 : ℝ) * ∫ r in Set.Ioi (0 : ℝ), (2 * r) * g (r ^ 2) := by
      rw [← integral_const_mul]; congr 1; ext r; ring
    rw [hmul2, hpow']
  rw [hangle, hsubst]; ring

/-- Integrability on `ℂ` for radial functions `z ↦ g (‖z‖ ^ 2)` that are continuous on `[0, ∞)` and
integrable on `(0, ∞)`. -/
theorem integrable_complex_comp_norm_sq {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_int : IntegrableOn g (Set.Ioi 0)) :
    Integrable (fun z : ℂ ↦ g (‖z‖ ^ 2)) := by
  refine ⟨(hg_cont.comp (continuous_norm.pow 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ z : ℂ, ‖g (‖z‖ ^ 2)‖ₑ =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖g (‖Complex.polarCoord.symm p‖ ^ 2)‖ₑ :=
    (Complex.lintegral_comp_polarCoord_symm (fun z : ℂ ↦ ‖g (‖z‖ ^ 2)‖ₑ)).symm
  rw [heq]
  have hcongr : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ‖g (‖Complex.polarCoord.symm p‖ ^ 2)‖ₑ =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal p.1 * ‖g (p.1 ^ 2)‖ₑ) * (1 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ ↦ ?_)
    rw [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, mul_one]
  change ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ‖g (‖Complex.polarCoord.symm p‖ ^ 2)‖ₑ < ∞
  rw [hcongr]
  change ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (ENNReal.ofReal p.1 * ‖g (p.1 ^ 2)‖ₑ) * (1 : ℝ≥0∞) ∂(volume.prod volume) < ∞
  rw [← Measure.prod_restrict]
  have hm1 : Measurable (fun r : ℝ ↦ ENNReal.ofReal r * ‖g (r ^ 2)‖ₑ) :=
    (ENNReal.measurable_ofReal).mul ((hg_cont.comp (continuous_pow 2)).measurable.eNorm)
  rw [lintegral_prod_mul hm1.aemeasurable aemeasurable_const]
  have hangle : ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) < ∞ := by
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.one_lt_top measure_Ioo_lt_top
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r * g (r ^ 2)) (Set.Ioi 0) := by
    refine ((integrableOn_Ioi_comp_rpow_iff' g two_ne_zero).mpr hg_int).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num]
  have hrad : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ‖g (r ^ 2)‖ₑ < ∞ := by
    have hfin := hasFiniteIntegral_iff_eNorm.mp hrad_int.hasFiniteIntegral
    have hle : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ‖g (r ^ 2)‖ₑ =
        ∫⁻ r in Set.Ioi (0 : ℝ), ‖r * g (r ^ 2)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ ?_)
      rw [eNorm_mul, Real.eNorm_of_nonneg (le_of_lt hr)]
    rwa [hle]
  exact ENNReal.mul_lt_top hrad hangle

/-- Complex partition integral
$Z_0(a, c) = \int_{z : \mathbb{C}} \exp(-c\|z\|^4 + a\|z\|^2)\,\mathrm{d}z$
(Section 4.1 eq. (27), Appendix B eq. (34a)). -/
noncomputable def quarticComplexPartition (a c : ℝ) : ℝ :=
  ∫ z : ℂ, Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)

/-- Definitional unfolding of `quarticComplexPartition`. -/
theorem quarticComplexPartition_def (a c : ℝ) :
    quarticComplexPartition a c = ∫ z : ℂ, Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2) := by rfl

/-- Complex polar reduction of the partition function: $Z_0(a, c) = \pi Z_1(a, c)$
(Appendix B eqs. (34a)–(34d)). -/
theorem quarticComplexPartition_eq_pi_mul (a c : ℝ) :
    quarticComplexPartition a c = Real.pi * quarticRadialPartition a c := by
  have heq : (fun z : ℂ ↦ Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) =
      fun z : ℂ ↦ Real.exp (-c * (‖z‖ ^ 2) ^ 2 + a * ‖z‖ ^ 2) := by
    ext z; congr 1; ring
  rw [quarticComplexPartition_def, heq,
    integral_complex_comp_norm_sq (fun η : ℝ ↦ Real.exp (-c * η ^ 2 + a * η)),
    quarticRadialPartition_def]

/-- Strict positivity of the complex partition function $Z_0(a, c)$ for $c > 0$. -/
theorem quarticComplexPartition_pos (a : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < quarticComplexPartition a c := by
  rw [quarticComplexPartition_eq_pi_mul a c]
  exact mul_pos Real.pi_pos (quarticRadialPartition_pos a hc)

/-- Integrability of $z \mapsto \|z\|^{2k} \exp(-c\|z\|^4 + a\|z\|^2)$ on $\mathbb{C}$
for $k \in \mathbb{N}$ and $c > 0$. -/
theorem integrable_complex_pow_mul_quarticExp (k : ℕ) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) := by
  have heq : (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) =
      fun z : ℂ ↦ (‖z‖ ^ 2) ^ k * Real.exp (-c * (‖z‖ ^ 2) ^ 2 + a * ‖z‖ ^ 2) := by
    ext z; congr 2; ring
  rw [heq]
  exact integrable_complex_comp_norm_sq (by fun_prop) (integrableOn_Ioi_pow_mul_quarticExp k a hc)

private lemma integrable_complex_quarticExp (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ ↦ Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) := by
  simpa using integrable_complex_pow_mul_quarticExp 0 a hc

/-- Even-power polar moment reduction (Appendix B eqs. (34)–(35)):
$$\int_{z : \mathbb{C}} \|z\|^{2k} \exp(-c\|z\|^4 + a\|z\|^2)\,\mathrm{d}z
  = \pi \int_{\eta \in (0, \infty)} \eta^k \exp(-c\eta^2 + a\eta)\,\mathrm{d}\eta.$$ -/
theorem integral_complex_pow_mul_quarticExp (k : ℕ) (a c : ℝ) :
    ∫ z : ℂ, (‖z‖ ^ 2) ^ k * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2) =
      Real.pi * ∫ η in Set.Ioi (0 : ℝ), η ^ k * Real.exp (-c * η ^ 2 + a * η) := by
  have heq : (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) =
      fun z : ℂ ↦ (‖z‖ ^ 2) ^ k * Real.exp (-c * (‖z‖ ^ 2) ^ 2 + a * ‖z‖ ^ 2) := by
    ext z; congr 2; ring
  rw [heq]
  exact integral_complex_comp_norm_sq (fun η : ℝ ↦ η ^ k * Real.exp (-c * η ^ 2 + a * η))

/-- The complex quartic-exponential probability density
$p_{\rv{z}}(z) = \frac{1}{Z_0(a,c)} \exp(-c\|z\|^4 + a\|z\|^2)$ (Section 4.1 eq. (27),
). -/
noncomputable def quarticComplexPDF (a c : ℝ) (z : ℂ) : ℝ :=
  (quarticComplexPartition a c)⁻¹ * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)

/-- Definitional unfolding of `quarticComplexPDF`. -/
theorem quarticComplexPDF_def (a c : ℝ) (z : ℂ) :
    quarticComplexPDF a c z =
      (quarticComplexPartition a c)⁻¹ * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2) := by rfl

/-- The radial quartic-exponential probability density on $(0, \infty)$:
$p(\eta) = \frac{1}{Z_1(a, c)} \exp(-c\eta^2 + a\eta)$ for $\eta > 0$, and $0$ otherwise
(Appendix B line 597). -/
noncomputable def quarticRadialPDF (a c : ℝ) (η : ℝ) : ℝ :=
  if 0 < η then (quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η) else 0

/-- Definitional unfolding of `quarticRadialPDF`. -/
theorem quarticRadialPDF_def (a c : ℝ) (η : ℝ) :
    quarticRadialPDF a c η =
      if 0 < η then (quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η) else 0 := by rfl

/-- Strict positivity of `quarticComplexPDF a c z` for all $z \in \mathbb{C}$ when $c > 0$. -/
theorem quarticComplexPDF_pos (a : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    0 < quarticComplexPDF a c z :=
  mul_pos (inv_pos.mpr (quarticComplexPartition_pos a hc)) (Real.exp_pos _)

/-- Non-negativity of `quarticComplexPDF a c z` when $c > 0$. -/
theorem quarticComplexPDF_nonneg (a : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    0 ≤ quarticComplexPDF a c z :=
  (quarticComplexPDF_pos a hc z).le

/-- Continuity of `quarticComplexPDF a c` on `ℂ`. -/
theorem continuous_quarticComplexPDF (a c : ℝ) : Continuous (quarticComplexPDF a c) := by
  unfold quarticComplexPDF; fun_prop

/-- Integrability of `quarticComplexPDF a c` on `ℂ` for $c > 0$. -/
theorem integrable_quarticComplexPDF (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (quarticComplexPDF a c) :=
  (integrable_complex_quarticExp a hc).const_mul _

/-- Normalization of the complex quartic-exponential PDF:
$\int_{\mathbb{C}} p_{\rv{z}}(z)\,\mathrm{d}z = 1$. -/
theorem integral_quarticComplexPDF (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ z : ℂ, quarticComplexPDF a c z = 1 := by
  rw [show (fun z ↦ quarticComplexPDF a c z) =
      fun z ↦ (quarticComplexPartition a c)⁻¹ * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2) from rfl,
    integral_const_mul, ← quarticComplexPartition_def,
    inv_mul_cancel₀ (quarticComplexPartition_pos a hc).ne']

/-- Integrability of `quarticRadialPDF a c` on `ℝ` for $c > 0$. -/
theorem integrable_quarticRadialPDF (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (quarticRadialPDF a c) := by
  have heq : quarticRadialPDF a c =
      (Set.Ioi (0 : ℝ)).indicator
        (fun η : ℝ ↦ (quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η)) := by
    ext η
    by_cases hη : η ∈ Set.Ioi (0 : ℝ)
    · simp [quarticRadialPDF_def, Set.mem_Ioi.mp hη]
    · simp [quarticRadialPDF_def, Set.mem_Ioi.not.mp hη]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_Ioi_quarticExp a hc).const_mul _

/-- Normalization of the radial quartic-exponential PDF:
$\int_{\mathbb{R}} p(\eta)\,\mathrm{d}\eta = 1$. -/
theorem integral_quarticRadialPDF (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ η : ℝ, quarticRadialPDF a c η = 1 := by
  have heq : quarticRadialPDF a c =
      (Set.Ioi (0 : ℝ)).indicator
        (fun η : ℝ ↦ (quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η)) := by
    ext η
    by_cases hη : η ∈ Set.Ioi (0 : ℝ)
    · simp [quarticRadialPDF_def, Set.mem_Ioi.mp hη]
    · simp [quarticRadialPDF_def, Set.mem_Ioi.not.mp hη]
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
    ← quarticRadialPartition_def, inv_mul_cancel₀ (quarticRadialPartition_pos a hc).ne']

/-- Reduction of the second-moment integral to the radial half-line integral
(Appendix B eqs. (35a)–(35d)):
$$\int_{z : \mathbb{C}} \|z\|^2 p_{\rv{z}}(z)\,\mathrm{d}z
  = \int_{\eta \in (0, \infty)} \eta \cdot
    \left(Z_1(a, c)^{-1} e^{-c\eta^2 + a\eta}\right)\,\mathrm{d}\eta.$$ -/
theorem integral_norm_sq_mul_quarticComplexPDF (a : ℝ) {c : ℝ} (_hc : 0 < c) :
    ∫ z : ℂ, ‖z‖ ^ 2 * quarticComplexPDF a c z =
      ∫ η in Set.Ioi (0 : ℝ),
        η * ((quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η)) := by
  have heq1 : (fun z : ℂ ↦ ‖z‖ ^ 2 * quarticComplexPDF a c z) =
      fun z : ℂ ↦ (quarticComplexPartition a c)⁻¹ *
        ((‖z‖ ^ 2) ^ 1 * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) := by
    ext z; simp [quarticComplexPDF_def]; ring
  have heq2 : (fun η : ℝ ↦ η * ((quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η))) =
      fun η : ℝ ↦ (quarticRadialPartition a c)⁻¹ *
        (η ^ 1 * Real.exp (-c * η ^ 2 + a * η)) := by
    ext η; simp; ring
  rw [heq1, heq2, integral_const_mul, integral_const_mul,
    integral_complex_pow_mul_quarticExp 1 a c, quarticComplexPartition_eq_pi_mul a c, mul_inv]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc Real.pi⁻¹ * (quarticRadialPartition a c)⁻¹ *
        (Real.pi * ∫ η in Set.Ioi (0 : ℝ), η ^ 1 * Real.exp (-c * η ^ 2 + a * η))
      = (quarticRadialPartition a c)⁻¹ * (Real.pi⁻¹ * Real.pi) *
          ∫ η in Set.Ioi (0 : ℝ), η ^ 1 * Real.exp (-c * η ^ 2 + a * η) := by ring
    _ = (quarticRadialPartition a c)⁻¹ *
          ∫ η in Set.Ioi (0 : ℝ), η ^ 1 * Real.exp (-c * η ^ 2 + a * η) := by
          rw [inv_mul_cancel₀ hpi, mul_one]

/-- Reduction of the fourth-moment integral to the radial half-line integral
(Appendix B line 608):
$$\int_{z : \mathbb{C}} \|z\|^4 p_{\rv{z}}(z)\,\mathrm{d}z
  = \int_{\eta \in (0, \infty)} \eta^2 \cdot
    \left(Z_1(a, c)^{-1} e^{-c\eta^2 + a\eta}\right)\,\mathrm{d}\eta.$$ -/
theorem integral_norm_pow_four_mul_quarticComplexPDF (a : ℝ) {c : ℝ} (_hc : 0 < c) :
    ∫ z : ℂ, ‖z‖ ^ 4 * quarticComplexPDF a c z =
      ∫ η in Set.Ioi (0 : ℝ),
        η ^ 2 * ((quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η)) := by
  have heq1 : (fun z : ℂ ↦ ‖z‖ ^ 4 * quarticComplexPDF a c z) =
      fun z : ℂ ↦ (quarticComplexPartition a c)⁻¹ *
        ((‖z‖ ^ 2) ^ 2 * Real.exp (-c * ‖z‖ ^ 4 + a * ‖z‖ ^ 2)) := by
    ext z; simp [quarticComplexPDF_def]; ring
  have heq2 : (fun η : ℝ ↦ η ^ 2 *
        ((quarticRadialPartition a c)⁻¹ * Real.exp (-c * η ^ 2 + a * η))) =
      fun η : ℝ ↦ (quarticRadialPartition a c)⁻¹ *
        (η ^ 2 * Real.exp (-c * η ^ 2 + a * η)) := by
    ext η; ring
  rw [heq1, heq2, integral_const_mul, integral_const_mul,
    integral_complex_pow_mul_quarticExp 2 a c, quarticComplexPartition_eq_pi_mul a c, mul_inv]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc Real.pi⁻¹ * (quarticRadialPartition a c)⁻¹ *
        (Real.pi * ∫ η in Set.Ioi (0 : ℝ), η ^ 2 * Real.exp (-c * η ^ 2 + a * η))
      = (quarticRadialPartition a c)⁻¹ * (Real.pi⁻¹ * Real.pi) *
          ∫ η in Set.Ioi (0 : ℝ), η ^ 2 * Real.exp (-c * η ^ 2 + a * η) := by ring
    _ = (quarticRadialPartition a c)⁻¹ *
          ∫ η in Set.Ioi (0 : ℝ), η ^ 2 * Real.exp (-c * η ^ 2 + a * η) := by
          rw [inv_mul_cancel₀ hpi, mul_one]

end PolarReductionAndPDF

end Papers.arxiv_2604_26778
