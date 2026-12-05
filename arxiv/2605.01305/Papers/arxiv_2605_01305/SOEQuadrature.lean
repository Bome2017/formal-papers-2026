module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_01305.AlikhanovKernels

import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
import PaperLib.NumericalAnalysis.Approximation.PositiveQuadrature
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Laplace Representations and Positive Quadrature for the Fractional Kernel

Laplace integral representations of the Riemann–Liouville fractional kernel
`Papers.«arxiv-2605.01305».rlKernel`, positive weighted quadrature rules on compact intervals,
error estimates on the initial interval $(0, 1/T]$ and dyadic intervals $[A_j, 2A_j]$, and the
upper Laplace tail bound supporting the sum-of-exponentials (SOE) approximation in
Section 2.2.3 (`\label{SOE_lemma}`) of Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev,
*Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on Nonuniform
Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».integral_rlKernel`,
  `Papers.«arxiv-2605.01305».one_third_lt_gamma_two_sub`,
  `Papers.«arxiv-2605.01305».rlKernel_two_sub_le`,
  `Papers.«arxiv-2605.01305».rlKernel_two_sub_add_mul_le`, and
  `Papers.«arxiv-2605.01305».rlKernel_two_sub_add_mul_le_of_le_one`: primitive identity and
  short-time bounds for $\omega_{2-\alpha}(\Delta t)$.
* `Papers.«arxiv-2605.01305».rlKernel_one_sub_eq_inv_gamma_mul_integral`,
  `Papers.«arxiv-2605.01305».rlKernel_one_sub_eq_sin_div_pi_mul_integral`,
  `Papers.«arxiv-2605.01305».integratedExpKernel`, and
  `Papers.«arxiv-2605.01305».rlKernel_two_sub_eq_sin_div_pi_mul_integral`: Laplace and
  Fubini–Laplace integral representations of $\omega_{1-\alpha}(t)$ and
  $\omega_{2-\alpha}(\Delta t)$.
* `Papers.«arxiv-2605.01305».exists_pos_weightedQuadrature_Icc`,
  `Papers.«arxiv-2605.01305».exists_pos_quadrature_init_interval`,
  `Papers.«arxiv-2605.01305».exists_pos_quadrature_dyadic_interval`,
  `Papers.«arxiv-2605.01305».integral_Ioi_rpow_mul_exp_neg_mul_le`,
  `Papers.«arxiv-2605.01305».geom_seq_pow`,
  `Papers.«arxiv-2605.01305».sin_div_pi_mul_sum_le_of_le_one`,
  `Papers.«arxiv-2605.01305».sin_div_pi_mul_sum_rpow_sub_one_le_of_one_lt`,
  `Papers.«arxiv-2605.01305».sin_div_pi_mul_sum_exp_le`, and
  `Papers.«arxiv-2605.01305».integral_Ioi_split_dyadic`: positive Tchakaloff quadrature rules on
  $(0, 1/T]$ and $[A, 2A]$, upper Laplace tail bound, and dyadic geometric-series bounds.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3 (`\label{SOE_lemma}`).
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open MeasureTheory Set Filter
open scoped Polynomial ENNReal Topology

/-! ### 1. Fractional Kernel Estimates and Laplace Representations -/

/-- Exact primitive identity $\int_0^{\Delta t} \omega_{1-\alpha}(t)\,\mathrm{d}t =
\omega_{2-\alpha}(\Delta t)$ for $\alpha < 1$ and $\Delta t \ge 0$. -/
theorem integral_rlKernel {α Δt : ℝ} (hα : α < 1) (_hΔt : 0 ≤ Δt) :
    ∫ t in (0 : ℝ)..Δt, rlKernel (1 - α) t = rlKernel (2 - α) Δt := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  simp only [rlKernel_def]
  rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
    show (1 - α - 1 + 1 : ℝ) = 1 - α by ring, show (2 - α - 1 : ℝ) = 1 - α by ring,
    Real.zero_rpow h1α.ne', sub_zero, div_div, show (2 - α : ℝ) = (1 - α) + 1 by ring,
    Real.Gamma_add_one h1α.ne']

private lemma exp_one_lt_three : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- Uniform lower bound $\Gamma(2 - \alpha) > 1 / 3$ for $\alpha \in (0, 1)$. -/
theorem one_third_lt_gamma_two_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (1 : ℝ) / 3 < Real.Gamma (2 - α) := by
  have h2α : 0 < 2 - α := by linarith
  rw [Real.Gamma_eq_integral h2α]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) :=
    (integrableOn_exp_mul_complex_Ioi (a := -1) (by norm_num) 1).re.congr_fun
      (fun t _ ↦ by
        change (Complex.exp ((-1 : ℂ) * (t : ℂ))).re = Real.exp (-t)
        rw [neg_one_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_re]) measurableSet_Ioi
  have hint_gam : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (2 - α - 1)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h2α zero_lt_one).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hmono1 := setIntegral_mono_on hint_exp (hint_gam.mono_set (Ioi_subset_Ioi zero_le_one))
    measurableSet_Ioi fun t (ht : 1 < t) ↦
      by nlinarith [Real.exp_pos (-t), Real.one_le_rpow ht.le (by linarith : 0 ≤ 2 - α - 1)]
  have hmono2 := setIntegral_mono_set (s := Ioi (1 : ℝ)) hint_gam (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
    (ae_of_all _ fun _ (ht : 1 < _) ↦ zero_lt_one.trans ht)
  rw [integral_exp_neg_Ioi 1] at hmono1
  have hthird : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) exp_one_lt_three
  linarith

/-- Uniform bound $\omega_{2-\alpha}(\Delta t) \le 3 \Delta t^{1-\alpha}$ for $\alpha \in (0, 1)$
and $\Delta t \ge 0$. -/
theorem rlKernel_two_sub_le {α Δt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 ≤ Δt) :
    rlKernel (2 - α) Δt ≤ 3 * Δt ^ (1 - α) := by
  rw [rlKernel_def, show (2 - α - 1 : ℝ) = 1 - α by ring, div_eq_mul_inv, mul_comm]
  have hG := one_third_lt_gamma_two_sub hα0 hα1
  exact mul_le_mul_of_nonneg_right
    (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith) (Real.rpow_nonneg hΔt _)

/-- Combined short-time bound $\omega_{2-\alpha}(\Delta t) + \Delta t \cdot \epsilon \le
4 \Delta t^{1-\alpha}$ whenever $\Delta t^\alpha \epsilon \le 1$. -/
theorem rlKernel_two_sub_add_mul_le {α ε Δt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt) (hsmall : Δt ^ α * ε ≤ 1) :
    rlKernel (2 - α) Δt + Δt * ε ≤ 4 * Δt ^ (1 - α) := by
  have hk := rlKernel_two_sub_le hα0 hα1 hΔt.le
  have hterm : Δt * ε ≤ Δt ^ (1 - α) :=
    (by rw [← mul_assoc, ← Real.rpow_add hΔt, sub_add_cancel, Real.rpow_one] :
      Δt * ε = Δt ^ (1 - α) * (Δt ^ α * ε)).trans_le
      ((mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hΔt.le _)).trans_eq (mul_one _))
  linarith

/-- Specialization of `rlKernel_two_sub_add_mul_le` to $\Delta t \le 1$ and $\epsilon \le 1$. -/
theorem rlKernel_two_sub_add_mul_le_of_le_one {α ε Δt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hΔt0 : 0 < Δt) (hΔt1 : Δt ≤ 1) :
    rlKernel (2 - α) Δt + Δt * ε ≤ 4 * Δt ^ (1 - α) :=
  rlKernel_two_sub_add_mul_le hα0 hα1 hΔt0
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_one hΔt0.le hΔt1 hα0.le) hε0).trans (by linarith))

/-- Integrability of $s \mapsto s^{\alpha - 1} e^{-s t}$ on $(0, \infty)$ for $\alpha > 0$ and
$t > 0$. -/
theorem integrableOn_rpow_sub_one_mul_exp_neg_mul {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-s * t)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα ht).congr_fun
    (fun s _ ↦ by ring_nf) measurableSet_Ioi

/-- Gamma–Laplace integral representation of $\omega_{1-\alpha}(t)$ for $\alpha \in (0, 1)$ and
$t > 0$. -/
theorem rlKernel_one_sub_eq_inv_gamma_mul_integral {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    rlKernel (1 - α) t =
      (1 / (Real.Gamma (1 - α) * Real.Gamma α)) *
        ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t) := by
  have hint : ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t) =
      (1 / t) ^ α * Real.Gamma α := by
    simpa [mul_comm t] using Real.integral_rpow_mul_exp_neg_mul_Ioi hα0 ht
  have hrpow : (1 / t) ^ α = t ^ (1 - α - 1) := by
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, show (1 - α - 1 : ℝ) = -α by ring]
  rw [hint, hrpow, rlKernel_def]
  have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  have hG2 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  field_simp

private lemma inv_gamma_mul_gamma_one_sub_eq_sin_div_pi (α : ℝ) :
    1 / (Real.Gamma (1 - α) * Real.Gamma α) = Real.sin (Real.pi * α) / Real.pi := by
  rw [mul_comm (Real.Gamma (1 - α)), Real.Gamma_mul_Gamma_one_sub α, one_div_div]

/-- Sine–Laplace integral representation of $\omega_{1-\alpha}(t)$ for $\alpha \in (0, 1)$ and
$t > 0$. -/
theorem rlKernel_one_sub_eq_sin_div_pi_mul_integral {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    rlKernel (1 - α) t =
      (Real.sin (Real.pi * α) / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t) := by
  rw [rlKernel_one_sub_eq_inv_gamma_mul_integral hα0 hα1 ht,
    inv_gamma_mul_gamma_one_sub_eq_sin_div_pi]

/-- Integrated exponential kernel $\psi_{\Delta t}(s) = \int_0^{\Delta t} e^{-s t}\,\mathrm{d}t$,
extending $(1 - e^{-s \Delta t}) / s$ continuously to $s = 0$. -/
noncomputable def integratedExpKernel (Δt s : ℝ) : ℝ := ∫ t in (0 : ℝ)..Δt, Real.exp (-s * t)

/-- Definitional unfolding of `integratedExpKernel`. -/
theorem integratedExpKernel_def (Δt s : ℝ) :
    integratedExpKernel Δt s = ∫ t in (0 : ℝ)..Δt, Real.exp (-s * t) := rfl

/-- Closed form of `integratedExpKernel` for nonzero frequencies $s \neq 0$. -/
@[simp, grind =]
theorem integratedExpKernel_eq_div (Δt : ℝ) {s : ℝ} (hs : s ≠ 0) :
    integratedExpKernel Δt s = (1 - Real.exp (-s * Δt)) / s := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -(Real.exp (-s * x) / s))
      (Real.exp (-s * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    convert (h1.exp.div_const s).neg using 1; field_simp
  rw [integratedExpKernel_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t)).intervalIntegrable 0 Δt)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma abs_exp_sub_exp_le_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  have hle : ∀ a b : ℝ, a ≤ b → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := fun a b hab hb0 ↦ by
    rw [abs_sub_comm a b, abs_sub_comm (Real.exp a) (Real.exp b),
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ Real.hasDerivAt_exp u)
        (Real.continuous_exp.intervalIntegrable a b), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans_eq (one_mul _)
    rw [uIoc_of_le hab] at hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u), Real.exp_le_one_iff]
    exact hu.2.trans hb0
  rcases le_total x y with hxy | hyx
  · exact hle x y hxy hy
  · rw [abs_sub_comm, abs_sub_comm x y]; exact hle y x hyx hx

private lemma abs_integratedExpKernel_sub_le {Δt u v : ℝ} (hΔt : 0 < Δt) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |integratedExpKernel Δt u - integratedExpKernel Δt v| ≤ Δt ^ 2 * |u - v| := by
  simp only [integratedExpKernel_def]
  rw [← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-u * t)).intervalIntegrable 0 Δt)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-v * t)).intervalIntegrable 0 Δt),
    ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..Δt, (Real.exp (-u * t) - Real.exp (-v * t))‖
      ≤ (Δt * |u - v|) * |Δt - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [uIoc_of_le hΔt.le] at ht; rw [Real.norm_eq_abs]
          refine (abs_exp_sub_exp_le_of_nonpos
            (by nlinarith [ht.1]) (by nlinarith [ht.1])).trans ?_
          rw [show (-u * t) - (-v * t) = -t * (u - v) by ring, abs_mul, abs_neg,
            abs_of_nonneg ht.1.le]
          exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    _ = Δt ^ 2 * |u - v| := by rw [sub_zero, abs_of_pos hΔt]; ring

private lemma continuousOn_integratedExpKernel_Icc {Δt b : ℝ} (hΔt : 0 < Δt) :
    ContinuousOn (integratedExpKernel Δt) (Icc 0 b) := by
  rw [Metric.continuousOn_iff]; intro s hs ε hε
  refine ⟨ε / (Δt ^ 2 + 1), div_pos hε (by positivity), fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |integratedExpKernel Δt u - integratedExpKernel Δt s|
      ≤ Δt ^ 2 * |u - s| := abs_integratedExpKernel_sub_le hΔt hu.1 hs.1
    _ ≤ Δt ^ 2 * (ε / (Δt ^ 2 + 1)) := by gcongr
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

private lemma integrable_prod_rpow_mul_exp_neg_mul {α Δt : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΔt : 0 < Δt) :
    Integrable (Function.uncurry fun t s : ℝ ↦ s ^ (α - 1) * Real.exp (-s * t))
      ((volume.restrict (Ioo 0 Δt)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t s : ℝ ↦ s ^ (α - 1) * Real.exp (-s * t))
      ((volume.restrict (Ioo 0 Δt)).prod (volume.restrict (Ioi 0))) :=
    (by fun_prop : Measurable
      (Function.uncurry fun t s : ℝ ↦ s ^ (α - 1) * Real.exp (-s * t))).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact integrableOn_rpow_sub_one_mul_exp_neg_mul hα0 ht.1
  · have hint_t : IntegrableOn (fun t : ℝ ↦ Real.Gamma α * t ^ (-α)) (Ioo 0 Δt) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hΔt.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (Real.Gamma α)
    refine hint_t.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hint_s : ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t) =
        (1 / t) ^ α * Real.Gamma α := by
      simpa [mul_comm t] using Real.integral_rpow_mul_exp_neg_mul_Ioi hα0 ht.1
    have hnorm : (∫ s in Ioi (0 : ℝ),
        ‖Function.uncurry (fun t s : ℝ ↦ s ^ (α - 1) * Real.exp (-s * t)) (t, s)‖) =
        ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hs.le _)]
    rw [hnorm, hint_s, one_div, Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le, mul_comm]

/-- Integrability of $s \mapsto s^{\alpha - 1} \psi_{\Delta t}(s)$ on $(0, \infty)$. -/
theorem integrableOn_rpow_sub_one_mul_integratedExpKernel {α Δt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * integratedExpKernel Δt s) (Ioi 0) := by
  refine (integrable_prod_rpow_mul_exp_neg_mul hα0 hα1 hΔt).integral_prod_right.congr ?_
  filter_upwards with s
  change (∫ t in Ioo (0 : ℝ) Δt, s ^ (α - 1) * Real.exp (-s * t)) =
    s ^ (α - 1) * integratedExpKernel Δt s
  rw [integral_const_mul, integratedExpKernel_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hΔt.le]

/-- Fubini–Laplace representation of $\omega_{2-\alpha}(\Delta t)$ for $\alpha \in (0, 1)$ and
$\Delta t > 0$. -/
theorem rlKernel_two_sub_eq_sin_div_pi_mul_integral {α Δt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt) :
    rlKernel (2 - α) Δt =
      (Real.sin (Real.pi * α) / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * integratedExpKernel Δt s := by
  have hprod := integrable_prod_rpow_mul_exp_neg_mul hα0 hα1 hΔt
  have hswap : (∫ t in Ioo (0 : ℝ) Δt, ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t)) =
      ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * integratedExpKernel Δt s := by
    rw [integral_integral_swap hprod]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    change (∫ t in Ioo (0 : ℝ) Δt, s ^ (α - 1) * Real.exp (-s * t)) =
      s ^ (α - 1) * integratedExpKernel Δt s
    rw [integral_const_mul, integratedExpKernel_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hΔt.le]
  have hinner : ∀ t ∈ Ioo (0 : ℝ) Δt,
      (∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t)) =
        Real.Gamma α * t ^ (-α) := fun t ht ↦ by
    have h' : ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * Real.exp (-s * t) =
        (1 / t) ^ α * Real.Gamma α := by
      simpa [mul_comm t] using Real.integral_rpow_mul_exp_neg_mul_Ioi hα0 ht.1
    rw [h', one_div, Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le, mul_comm]
  rw [← hswap, setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΔt.le,
    integral_rpow (Or.inl (by linarith)), show (-α + 1 : ℝ) = 1 - α by ring,
    Real.zero_rpow (sub_pos.mpr hα1).ne', sub_zero,
    ← inv_gamma_mul_gamma_one_sub_eq_sin_div_pi, rlKernel_def,
    show (2 - α - 1 : ℝ) = 1 - α by ring]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
  have hG2 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  rw [show (2 - α : ℝ) = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']; field_simp

/-! ### 2. Positive Weighted Quadrature on Compact Intervals -/

private lemma integral_rpow_sub_one_Icc {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ∫ s in Icc a b, s ^ (α - 1) = (b ^ α - a ^ α) / α := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel]

private lemma integrableOn_rpow_sub_one_Icc {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Icc a b) :=
  (integrableOn_Icc_iff_integrableOn_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)))

/-- Existence of a positive quadrature rule on $[a, b]$ with $1 \le N \le n + 1$ nodes and
positive weights integrating $s^{\alpha - 1} p(s)$ exactly for all polynomials $p$ of degree
at most $n$. -/
theorem exists_pos_weightedQuadrature_Icc {α a b : ℝ}
    (hα0 : 0 < α) (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    ∃ (N : ℕ) (nodes weights : Fin N → ℝ),
      1 ≤ N ∧ N ≤ n + 1 ∧
      (∀ i, nodes i ∈ Icc a b) ∧
      (∀ i, 0 < weights i) ∧
      ∑ i, weights i = (b ^ α - a ^ α) / α ∧
      ∀ p : ℝ[X], p ∈ Polynomial.degreeLE ℝ n →
        ∑ i, weights i * p.eval (nodes i) = ∫ s in (a : ℝ)..b, s ^ (α - 1) * p.eval s := by
  let M : ℝ := (b ^ α - a ^ α) / α
  have hM_pos : 0 < M := div_pos (sub_pos.mpr (Real.rpow_lt_rpow ha hab hα0)) hα0
  let base : Measure (Icc a b) := Measure.comap Subtype.val volume
  let densFun : ℝ → ℝ := fun s ↦ s ^ (α - 1) / M
  let dens : Icc a b → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (densFun x.1)
  have hdens_meas : Measurable dens :=
    ((continuous_subtype_val.measurable.pow_const _).div_const M).ennreal_ofReal
  have hdens_int : IntegrableOn densFun (Icc a b) :=
    (integrableOn_rpow_sub_one_Icc hα0 hab.le).div_const M
  have hdens_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] densFun := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact div_nonneg (Real.rpow_nonneg (ha.trans hs.1) _) hM_pos.le
  have hdens_eq1 : ∫ s in Icc a b, densFun s = 1 := by
    simp only [densFun, integral_div, integral_rpow_sub_one_Icc hα0 hab.le]
    exact div_self hM_pos.ne'
  let μ : Measure (Icc a b) := base.withDensity dens
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h1 : (∫⁻ x : Icc a b, ENNReal.ofReal (densFun x.1) ∂base) =
        ∫⁻ s in Icc a b, ENNReal.ofReal (densFun s) := by
      simpa [base] using
        lintegral_subtype_comap measurableSet_Icc (fun s ↦ ENNReal.ofReal (densFun s))
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hdens_int hdens_nn, hdens_eq1,
      ENNReal.ofReal_one]⟩
  let gen : Fin (n + 1) → C(Icc a b, ℝ) := fun k ↦
    (Polynomial.X ^ (k : ℕ)).toContinuousMapOn (Icc a b)
  let V : Submodule ℝ C(Icc a b, ℝ) := Submodule.span ℝ (Set.range gen)
  have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range gen)
  have h1_mem : (1 : C(Icc a b, ℝ)) ∈ V := by
    have h0 : (1 : C(Icc a b, ℝ)) = gen 0 := by ext x; simp [gen]
    rw [h0]; exact Submodule.subset_span (Set.mem_range_self 0)
  obtain ⟨N, nodesSub, w0, hN1, hN_le, hw0_pos, hw0_sum, hexact⟩ :=
    Quadrature.exists_pos_exactQuadrature_of_one_mem (μ := μ) V h1_mem
  have hdim_le : Module.finrank ℝ V ≤ n + 1 := (finrank_range_le_card gen).trans (by simp)
  refine ⟨N, fun i ↦ (nodesSub i).1, fun i ↦ M * w0 i, hN1, hN_le.trans hdim_le,
    fun i ↦ (nodesSub i).2, fun i ↦ mul_pos hM_pos (hw0_pos i),
    by rw [← Finset.mul_sum, hw0_sum, mul_one], fun p hp ↦ ?_⟩
  have hp_mem : p.toContinuousMapOn (Icc a b) ∈ V := by
    have hp_deg := Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hp)
    have hmap : p.toContinuousMapOn (Icc a b) = ∑ k : Fin (n + 1), p.coeff k • gen k := by
      ext x
      simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, gen, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg),
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ p.coeff k * x.1 ^ k)]
    rw [hmap]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  have hq : ∑ i, w0 i * p.eval (nodesSub i).1 = ∫ x : Icc a b, p.eval x.1 ∂μ := by
    simpa [RCLike.ofReal_real_eq_id, Polynomial.toContinuousMapOn_apply] using
      hexact (p.toContinuousMapOn (Icc a b)) hp_mem
  have hlt_top : ∀ᵐ x ∂base, dens x < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_eq : (∫ x : Icc a b, p.eval x.1 ∂μ) =
      (∫ s in (a : ℝ)..b, s ^ (α - 1) * p.eval s) / M := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hlt_top]
    simp_rw [smul_eq_mul]; dsimp only [dens]
    have hcomap : (∫ x : Icc a b, (ENNReal.ofReal (densFun x.1)).toReal * p.eval x.1 ∂base) =
        ∫ s in Icc a b, (ENNReal.ofReal (densFun s)).toReal * p.eval s :=
      integral_subtype_comap measurableSet_Icc
        (fun s ↦ (ENNReal.ofReal (densFun s)).toReal * p.eval s)
    have hsub : (∫ x : Icc a b, (ENNReal.ofReal (densFun x.1)).toReal * p.eval x.1 ∂base) =
        ∫ s in Icc a b, densFun s * p.eval s :=
      hcomap.trans (setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (ha.trans hs.1) _) hM_pos.le)])
    rw [hsub]
    simp_rw [densFun, div_mul_eq_mul_div, integral_div, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
  calc ∑ i, M * w0 i * p.eval (nodesSub i).1
      = M * ∑ i, w0 i * p.eval (nodesSub i).1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = M * ((∫ s in (a : ℝ)..b, s ^ (α - 1) * p.eval s) / M) := by rw [hq, hint_eq]
    _ = ∫ s in (a : ℝ)..b, s ^ (α - 1) * p.eval s := mul_div_cancel₀ _ hM_pos.ne'

private lemma intervalIntegrable_rpow_mul_continuousOn {α a b : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1) * g s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas1 : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (α - 1)) (volume.restrict (Ioc a b)) :=
    ((integrableOn_rpow_sub_one_Icc hα hab).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable g (volume.restrict (Ioc a b)) :=
    (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (((integrableOn_rpow_sub_one_Icc hα hab).mono_set Ioc_subset_Icc_self).const_mul
    (max C 0)).mono' (hmeas1.mul hmeas2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs0 : 0 ≤ s := ha.trans hs.1.le
  have hbound : ‖g s‖ ≤ max C 0 := (hC s (Ioc_subset_Icc_self hs)).trans (le_max_left C 0)
  rw [Real.norm_eq_abs] at hbound ⊢
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0 _), mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hs0 _)

private lemma abs_sum_sub_integral_le_of_weightedQuadrature {α a b δ : ℝ} {N : ℕ}
    {nodes weights : Fin N → ℝ} {n : ℕ} {g : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (_hδ : 0 ≤ δ)
    (hnodes : ∀ i, nodes i ∈ Icc a b) (hw : ∀ i, 0 ≤ weights i)
    (hsum : ∑ i, weights i = (b ^ α - a ^ α) / α) (hα : 0 < α)
    (hexact : ∀ p : ℝ[X], p ∈ Polynomial.degreeLE ℝ n →
      ∑ i, weights i * p.eval (nodes i) = ∫ s in (a : ℝ)..b, s ^ (α - 1) * p.eval s)
    (hg_cont : ContinuousOn g (Icc a b)) {P : ℝ[X]} (hP_deg : P ∈ Polynomial.degreeLE ℝ n)
    (hP_err : ∀ s ∈ Icc a b, |g s - P.eval s| ≤ δ) :
    |∑ i, weights i * g (nodes i) - ∫ s in (a : ℝ)..b, s ^ (α - 1) * g s| ≤
      2 * ((b ^ α - a ^ α) / α) * δ := by
  let M : ℝ := (b ^ α - a ^ α) / α
  have hint_g := intervalIntegrable_rpow_mul_continuousOn hα ha hab hg_cont
  have hint_P := intervalIntegrable_rpow_mul_continuousOn hα ha hab P.continuous.continuousOn
  have hsplit : ∑ i, weights i * g (nodes i) - ∫ s in (a : ℝ)..b, s ^ (α - 1) * g s =
      (∑ i, weights i * (g (nodes i) - P.eval (nodes i))) -
        ∫ s in (a : ℝ)..b, s ^ (α - 1) * (g s - P.eval s) := by
    have hP_eq := hexact P hP_deg
    simp_rw [mul_sub, Finset.sum_sub_distrib, intervalIntegral.integral_sub hint_g hint_P]; linarith
  rw [hsplit]
  have hterm1 : |∑ i, weights i * (g (nodes i) - P.eval (nodes i))| ≤ M * δ := by
    calc |∑ i, weights i * (g (nodes i) - P.eval (nodes i))|
        ≤ ∑ i, |weights i * (g (nodes i) - P.eval (nodes i))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, weights i * |g (nodes i) - P.eval (nodes i)| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw i)]
      _ ≤ ∑ i, weights i * δ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hP_err (nodes i) (hnodes i)) (hw i)
      _ = M * δ := by rw [← Finset.sum_mul, hsum]
  have hterm2 : |∫ s in (a : ℝ)..b, s ^ (α - 1) * (g s - P.eval s)| ≤ M * δ := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ s in (a : ℝ)..b, s ^ (α - 1) * (g s - P.eval s)‖
        ≤ ∫ s in (a : ℝ)..b, s ^ (α - 1) * δ :=
          intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun s hs ↦ by
            have hs_mem : s ∈ Icc a b := Ioc_subset_Icc_self hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (ha.trans hs_mem.1) _)]
            exact mul_le_mul_of_nonneg_left (hP_err s hs_mem)
              (Real.rpow_nonneg (ha.trans hs_mem.1) _))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
              ((integrableOn_rpow_sub_one_Icc hα hab).mono_set Ioc_subset_Icc_self |>.mul_const δ))
      _ = M * δ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hab,
            ← integral_Icc_eq_integral_Ioc, integral_rpow_sub_one_Icc hα hab]
  calc |(∑ i, weights i * (g (nodes i) - P.eval (nodes i))) -
          ∫ s in (a : ℝ)..b, s ^ (α - 1) * (g s - P.eval s)|
      ≤ |∑ i, weights i * (g (nodes i) - P.eval (nodes i))| +
          |∫ s in (a : ℝ)..b, s ^ (α - 1) * (g s - P.eval s)| := abs_sub _ _
    _ ≤ M * δ + M * δ := add_le_add hterm1 hterm2
    _ = 2 * M * δ := by ring

/-! ### 3. Initial Interval $[0, 1/T]$, Dyadic Intervals $[A_j, 2A_j]$, and Upper Tail -/

private lemma two_pow_pred_le_factorial (n : ℕ) : 2 ^ (n - 1) ≤ n.factorial := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      rw [Nat.succ_sub_one, pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih

private lemma exp_neg_taylor_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |Real.exp (-x) - ∑ m ∈ Finset.range n, (-x) ^ m / (m.factorial : ℝ)| ≤
      4 * (2 : ℝ) ^ (-(n : ℤ)) := by
  have habs : |-x| ≤ 1 := by rw [abs_neg, abs_of_nonneg hx0]; exact hx1
  have hfac : ((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * n) ≤ 4 * (2 : ℝ) ^ (-(n : ℤ)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h2n : ((n.succ : ℕ) : ℝ) ≤ 2 * n := by
      push_cast; have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
    have h2pow : (2 : ℝ) ^ (n - 1) ≤ (n.factorial : ℝ) := by
      exact_mod_cast two_pow_pred_le_factorial n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc ((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * n)
        ≤ (2 * n) / ((n.factorial : ℝ) * n) := by gcongr
      _ = 2 / (n.factorial : ℝ) := by field_simp
      _ ≤ 2 / (2 : ℝ) ^ (n - 1) := by gcongr
      _ = 4 * (2 : ℝ) ^ (-(n : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          have hpow_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
          rw [hpow_eq]; field_simp; ring
  calc |Real.exp (-x) - ∑ m ∈ Finset.range n, (-x) ^ m / (m.factorial : ℝ)|
      ≤ |-x| ^ n * (((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * n)) := Real.exp_bound habs hn
    _ ≤ 1 * (4 * (2 : ℝ) ^ (-(n : ℤ))) :=
        mul_le_mul (pow_le_one₀ (abs_nonneg _) habs) hfac (by positivity) zero_le_one
    _ = 4 * (2 : ℝ) ^ (-(n : ℤ)) := one_mul _

private noncomputable def expTaylorPoly (t : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range n, Polynomial.C ((-t) ^ m / (m.factorial : ℝ)) * Polynomial.X ^ m

private lemma expTaylorPoly_mem_degreeLE (t : ℝ) (n : ℕ) :
    expTaylorPoly t n ∈ Polynomial.degreeLE ℝ n := by
  rw [expTaylorPoly, Polynomial.mem_degreeLE]
  exact (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦
    (Polynomial.degree_C_mul_X_pow_le _ _).trans
      ((Nat.cast_le (α := WithBot ℕ)).mpr (Finset.mem_range.mp hm).le))

private lemma eval_expTaylorPoly (t s : ℝ) (n : ℕ) :
    (expTaylorPoly t n).eval s = ∑ m ∈ Finset.range n, (-t * s) ^ m / (m.factorial : ℝ) := by
  simp only [expTaylorPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, div_mul_eq_mul_div]

private noncomputable def integratedExpTaylorPoly (Δt : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range n,
    Polynomial.C ((-1 : ℝ) ^ m * Δt ^ (m + 1) / ((m + 1).factorial : ℝ)) * Polynomial.X ^ m

private lemma integratedExpTaylorPoly_mem_degreeLE (Δt : ℝ) (n : ℕ) :
    integratedExpTaylorPoly Δt n ∈ Polynomial.degreeLE ℝ n := by
  rw [integratedExpTaylorPoly, Polynomial.mem_degreeLE]
  exact (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦
    (Polynomial.degree_C_mul_X_pow_le _ _).trans
      ((Nat.cast_le (α := WithBot ℕ)).mpr (Finset.mem_range.mp hm).le))

private lemma eval_integratedExpTaylorPoly (Δt s : ℝ) (n : ℕ) :
    (integratedExpTaylorPoly Δt n).eval s = ∫ t in (0 : ℝ)..Δt, (expTaylorPoly t n).eval s := by
  simp only [integratedExpTaylorPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eval_expTaylorPoly]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    (by fun_prop : Continuous fun t : ℝ ↦ (-t * s) ^ m / (m.factorial : ℝ)).intervalIntegrable 0 Δt]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfun : (fun t : ℝ ↦ (-t * s) ^ m / (m.factorial : ℝ)) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ m * s ^ m / (m.factorial : ℝ)) * t ^ m := funext fun t ↦ by
    rw [show (-t * s : ℝ) = (-1) * s * t by ring, mul_pow, mul_pow]; ring
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m : ℝ) + 1)) (t ^ m) t :=
    fun t ↦ by
      convert (hasDerivAt_pow (m + 1) t).div_const ((m : ℝ) + 1) using 1
      rw [Nat.add_sub_cancel]; push_cast; field_simp
  have hint : ∫ t in (0 : ℝ)..Δt, t ^ m = Δt ^ (m + 1) / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((continuous_pow m).intervalIntegrable 0 Δt)]
    simp [zero_pow (Nat.succ_ne_zero m)]
  rw [hfun, intervalIntegral.integral_const_mul, hint, Nat.factorial_succ]; push_cast
  field_simp

private lemma nudge_quad_bound {N : ℕ} {w nodes x0 : Fin N → ℝ} {f : ℝ → ℝ}
    {I E0 L_f η η_tol : ℝ} (hw : ∀ i, 0 < w i) (hpre : |∑ i, w i * f (x0 i) - I| ≤ E0)
    (hlip : ∀ i, |f (nodes i) - f (x0 i)| ≤ L_f * η) (hη : (∑ i, w i) * (L_f * η) ≤ η_tol) :
    |∑ i, w i * f (nodes i) - I| ≤ E0 + η_tol := by
  have hnudge : |∑ i, w i * f (nodes i) - ∑ i, w i * f (x0 i)| ≤ η_tol := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (w i * f (nodes i) - w i * f (x0 i))|
        ≤ ∑ i, |w i * f (nodes i) - w i * f (x0 i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, w i * |f (nodes i) - f (x0 i)| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, abs_mul, abs_of_pos (hw i)]
      _ ≤ ∑ i, w i * (L_f * η) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlip i) (hw i).le
      _ = (∑ i, w i) * (L_f * η) := (Finset.sum_mul _ _ _).symm
      _ ≤ η_tol := hη
  have htri := abs_add_le
    (∑ i, w i * f (nodes i) - ∑ i, w i * f (x0 i)) (∑ i, w i * f (x0 i) - I)
  rw [show (∑ i, w i * f (nodes i) - ∑ i, w i * f (x0 i)) + (∑ i, w i * f (x0 i) - I) =
    ∑ i, w i * f (nodes i) - I by ring] at htri
  linarith

/-- Positive quadrature on the initial interval $(0, 1/T]$ (with nodes nudged away from $0$),
approximating both $e^{-s t}$ uniformly for $t \in [0, T]$ and $\psi_{\Delta t}(s)$ up to
$O(2^{-n})$. -/
theorem exists_pos_quadrature_init_interval {α Δt T η_tol : ℝ}
    (hα0 : 0 < α) (hΔt : 0 < Δt) (hΔT : Δt ≤ T) (hη : 0 < η_tol) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : ℕ) (nodes weights : Fin N → ℝ),
      1 ≤ N ∧ N ≤ n + 1 ∧
      (∀ i, 0 < nodes i ∧ nodes i ≤ 1 / T) ∧
      (∀ i, 0 < weights i) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        |∑ i, weights i * Real.exp (-nodes i * t) -
          ∫ s in (0 : ℝ)..(1 / T), s ^ (α - 1) * Real.exp (-s * t)| ≤
          8 * ((1 / T) ^ α / α) * (2 : ℝ) ^ (-(n : ℤ)) + η_tol) ∧
      |∑ i, weights i * integratedExpKernel Δt (nodes i) -
        ∫ s in (0 : ℝ)..(1 / T), s ^ (α - 1) * integratedExpKernel Δt s| ≤
        8 * ((1 / T) ^ α / α) * Δt * (2 : ℝ) ^ (-(n : ℤ)) + η_tol := by
  have hT : 0 < T := hΔt.trans_le hΔT
  have h1T : 0 < 1 / T := one_div_pos.mpr hT
  obtain ⟨N, x0, w, hN1, hN_le, hx0_mem, hw_pos, hw_sum, hexact⟩ :=
    exists_pos_weightedQuadrature_Icc hα0 le_rfl h1T n
  let M : ℝ := (1 / T) ^ α / α
  have hw_sum_M : ∑ i, w i = M := by simpa [M, Real.zero_rpow hα0.ne'] using hw_sum
  have hM_pos : 0 < M := div_pos (Real.rpow_pos_of_pos h1T _) hα0
  let η : ℝ := min (1 / T) (min (η_tol / (M * T + 1)) (η_tol / (M * Δt ^ 2 + 1)))
  have hη_pos : 0 < η :=
    lt_min h1T (lt_min (div_pos hη (by positivity)) (div_pos hη (by positivity)))
  let nodes : Fin N → ℝ := fun i ↦ max (x0 i) η
  have hni_bound : ∀ i, 0 ≤ nodes i - x0 i ∧ nodes i - x0 i ≤ η := fun i ↦
    ⟨sub_nonneg.mpr (le_max_left _ _), sub_le_iff_le_add'.mpr
      (max_le (le_add_of_nonneg_right hη_pos.le) (le_add_of_nonneg_left (hx0_mem i).1))⟩
  have hη_mul : ∀ Z : ℝ, 0 ≤ Z → η ≤ η_tol / (M * Z + 1) → (∑ i, w i) * (Z * η) ≤ η_tol :=
    fun Z hZ hle ↦ by
      rw [hw_sum_M, ← mul_assoc]
      calc M * Z * η ≤ M * Z * (η_tol / (M * Z + 1)) := by gcongr
        _ = (M * Z * η_tol) / (M * Z + 1) := by ring
        _ ≤ η_tol := by rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨N, nodes, w, hN1, hN_le, fun i ↦ ⟨lt_of_lt_of_le hη_pos (le_max_right _ _),
    max_le (hx0_mem i).2 (min_le_left _ _)⟩, hw_pos, ?_, ?_⟩
  · intro t ht
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-s * t)) (Icc 0 (1 / T)) := by fun_prop
    refine nudge_quad_bound (f := fun s : ℝ ↦ Real.exp (-s * t)) (x0 := x0)
      hw_pos (L_f := T) (η := η) ?_ (fun i ↦ ?_)
      (hη_mul T hT.le ((min_le_right _ _).trans (min_le_left _ _)))
    · have h1 := abs_sum_sub_integral_le_of_weightedQuadrature (δ := 4 * (2 : ℝ) ^ (-(n : ℤ)))
        le_rfl h1T.le (by positivity) hx0_mem (fun i ↦ (hw_pos i).le) hw_sum hα0 hexact
        hcont (expTaylorPoly_mem_degreeLE t n) fun s hs ↦ by
          rw [eval_expTaylorPoly]
          simpa [mul_comm s t, neg_mul] using exp_neg_taylor_bound (mul_nonneg ht.1 hs.1)
            ((mul_le_mul ht.2 hs.2 hs.1 hT.le).trans_eq (mul_one_div_cancel hT.ne')) hn
      rw [Real.zero_rpow hα0.ne', sub_zero] at h1; exact h1.trans_eq (by ring)
    · refine (abs_exp_sub_exp_le_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hη_pos.le.trans (le_max_right (x0 i) η)))
          ht.1)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hx0_mem i).1) ht.1)).trans ?_
      rw [show (-nodes i * t) - (-x0 i * t) = -t * (nodes i - x0 i) by ring,
        abs_mul, abs_neg, abs_of_nonneg ht.1, abs_of_nonneg (hni_bound i).1]
      exact mul_le_mul ht.2 (hni_bound i).2 (hni_bound i).1 hT.le
  · refine nudge_quad_bound (f := integratedExpKernel Δt) (x0 := x0)
      hw_pos (L_f := Δt ^ 2) (η := η) ?_ (fun i ↦ ?_)
      (hη_mul (Δt ^ 2) (sq_nonneg Δt) ((min_le_right _ _).trans (min_le_right _ _)))
    · have h1 := abs_sum_sub_integral_le_of_weightedQuadrature
        (δ := 4 * Δt * (2 : ℝ) ^ (-(n : ℤ))) le_rfl h1T.le (by positivity) hx0_mem
        (fun i ↦ (hw_pos i).le) hw_sum hα0 hexact (continuousOn_integratedExpKernel_Icc hΔt)
        (integratedExpTaylorPoly_mem_degreeLE Δt n) fun s hs ↦ by
          rw [integratedExpKernel_def, eval_integratedExpTaylorPoly]; simp_rw [eval_expTaylorPoly]
          rw [← intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t)).intervalIntegrable 0 Δt)
            ((by fun_prop : Continuous fun t : ℝ ↦
              ∑ m ∈ Finset.range n, (-t * s) ^ m / (m.factorial : ℝ)).intervalIntegrable 0 Δt),
            ← Real.norm_eq_abs]
          calc ‖∫ t in (0 : ℝ)..Δt, (Real.exp (-s * t) -
                ∑ m ∈ Finset.range n, (-t * s) ^ m / (m.factorial : ℝ))‖
              ≤ (4 * (2 : ℝ) ^ (-(n : ℤ))) * |Δt - 0| :=
                intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
                  rw [uIoc_of_le hΔt.le] at ht; rw [Real.norm_eq_abs]
                  simpa [mul_comm s t, neg_mul] using exp_neg_taylor_bound (mul_nonneg ht.1.le hs.1)
                    ((mul_le_mul (ht.2.trans hΔT) hs.2 hs.1 hT.le).trans_eq
                      (mul_one_div_cancel hT.ne')) hn
            _ = 4 * Δt * (2 : ℝ) ^ (-(n : ℤ)) := by rw [sub_zero, abs_of_pos hΔt]; ring
      rw [Real.zero_rpow hα0.ne', sub_zero] at h1; exact h1.trans_eq (by ring)
    · have habs : |nodes i - x0 i| ≤ η := by
        rw [abs_of_nonneg (hni_bound i).1]; exact (hni_bound i).2
      exact (abs_integratedExpKernel_sub_le hΔt (hη_pos.le.trans (le_max_right (x0 i) η))
        (hx0_mem i).1).trans (mul_le_mul_of_nonneg_left habs (sq_nonneg Δt))

private lemma bernstein_dyadic_poly_approx {A M : ℝ} (hA : 0 < A) (n : ℕ)
    (g : ℝ → ℝ) (F : ℂ → ℂ)
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2))
    (hF_ext : ∀ x : Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (g (A * (3 + x.1) / 2) : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse 2, ‖F w‖ ≤ M) :
    ∃ Q : ℝ[X], Q ∈ Polynomial.degreeLE ℝ n ∧
      ∀ s ∈ Icc A (2 * A), |g s - Q.eval s| ≤ 2 * M * (2 : ℝ) ^ (-(n : ℤ)) := by
  have hcont : Continuous (fun x : Icc (-1 : ℝ) 1 ↦ g (A * (3 + x.1) / 2)) := by
    have hcomp : Continuous (fun x : Icc (-1 : ℝ) 1 ↦ (g (A * (3 + x.1) / 2) : ℂ)) := by
      have : (fun x : Icc (-1 : ℝ) 1 ↦ (g (A * (3 + x.1) / 2) : ℂ)) =
          fun x : Icc (-1 : ℝ) 1 ↦ F (x.1 : ℂ) := funext fun x ↦ (hF_ext x).symm
      rw [this]
      exact hF_diff.continuousOn.comp_continuous
        (Complex.continuous_ofReal.comp continuous_subtype_val) fun x ↦
          Complex.ofReal_Icc_subset_bernsteinEllipse (by norm_num : (1 : ℝ) < 2) ⟨x.1, x.2, rfl⟩
    exact Complex.continuous_re.comp hcomp
  let f : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ g (A * (3 + x.1) / 2), hcont⟩
  have hrate := Polynomial.Chebyshev.norm_sub_bernsteinChebyshevPartialSum_le
    (by norm_num : (1 : ℝ) < 2) f hF_diff hF_ext hF_bound n
  rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hrate
  let P : ℝ[X] := Polynomial.Chebyshev.bernsteinChebyshevPartialSum F n
  let aff : ℝ[X] := Polynomial.C (2 / A) * Polynomial.X - Polynomial.C 3
  refine ⟨P.comp aff, ?_, fun s hs ↦ ?_⟩
  · rw [Polynomial.mem_degreeLE]
    have haff_deg : aff.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by
        calc (Polynomial.C (2 / A) * Polynomial.X).natDegree
            ≤ (Polynomial.C (2 / A)).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 := by simp) (by simp))
    have hP_nat : P.natDegree ≤ n := Polynomial.natDegree_le_iff_degree_le.mpr
      (Polynomial.mem_degreeLE.mp
        (Polynomial.Chebyshev.bernsteinChebyshevPartialSum_mem_degreeLE F n))
    exact Polynomial.degree_le_of_natDegree_le
      ((Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hP_nat haff_deg)).trans (mul_one n).le)
  · let x : ℝ := 2 * s / A - 3
    have hx_mem : x ∈ Icc (-1 : ℝ) 1 := ⟨by rw [le_sub_iff_add_le, le_div_iff₀ hA]; linarith [hs.1],
      by rw [sub_le_iff_le_add, div_le_iff₀ hA]; linarith [hs.2]⟩
    have hQ_eq : (P.comp aff).eval s = P.eval x := by
      simp only [Polynomial.eval_comp, aff, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; congr 1; dsimp [x]; ring
    have hfx : f ⟨x, hx_mem⟩ = g s := by
      simp [f, show A * (3 + x) / 2 = s by dsimp [x]; field_simp; ring]
    rw [hQ_eq, ← hfx, ← Real.norm_eq_abs]
    have hpt := ContinuousMap.norm_coe_le_norm
      (f - P.toContinuousMapOn (Icc (-1 : ℝ) 1)) ⟨x, hx_mem⟩
    simp only [ContinuousMap.coe_sub, Pi.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply] at hpt
    exact hpt.trans hrate

private lemma re_mem_bernsteinEllipse_two {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse 2) :
    -(5 : ℝ) / 4 ≤ w.re := by
  rw [Complex.mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 2)] at hw
  have hsq : (w.re / Complex.bernsteinSemiMajor 2) ^ 2 < 1 := by
    nlinarith [sq_nonneg (w.im / Complex.bernsteinSemiMinor 2)]
  have habs : |w.re / Complex.bernsteinSemiMajor 2| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  rw [Complex.bernsteinSemiMajor_def] at habs; norm_num at habs; linarith [(abs_lt.mp habs).1]

private lemma dyadic_quad_from_ellipse {α A M : ℝ} {N : ℕ} {nodes weights : Fin N → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hA : 0 < A) (hM : 0 ≤ M)
    (hnodes : ∀ i, nodes i ∈ Icc A (2 * A)) (hw : ∀ i, 0 < weights i)
    (hw_sum : ∑ i, weights i = ((2 * A) ^ α - A ^ α) / α)
    (hM_le : ((2 * A) ^ α - A ^ α) / α ≤ A ^ α)
    (hexact : ∀ p : ℝ[X], p ∈ Polynomial.degreeLE ℝ n →
      ∑ i, weights i * p.eval (nodes i) = ∫ s in A..(2 * A), s ^ (α - 1) * p.eval s)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc A (2 * A))) (F : ℂ → ℂ)
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2))
    (hF_ext : ∀ x : Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (g (A * (3 + x.1) / 2) : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse 2, ‖F w‖ ≤ M) :
    |∑ i, weights i * g (nodes i) - ∫ s in A..(2 * A), s ^ (α - 1) * g s| ≤
      4 * A ^ α * M * (2 : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨Q, hQ_deg, hQ_err⟩ := bernstein_dyadic_poly_approx hA n g F hF_diff hF_ext hF_bound
  have herr := abs_sum_sub_integral_le_of_weightedQuadrature
    (δ := 2 * M * (2 : ℝ) ^ (-(n : ℤ))) hA.le (by linarith) (by positivity)
    hnodes (fun i ↦ (hw i).le) hw_sum hα0 hexact hg hQ_deg hQ_err
  calc |∑ i, weights i * g (nodes i) - ∫ s in A..(2 * A), s ^ (α - 1) * g s|
      ≤ 2 * (((2 * A) ^ α - A ^ α) / α) * (2 * M * (2 : ℝ) ^ (-(n : ℤ))) := herr
    _ ≤ 2 * A ^ α * (2 * M * (2 : ℝ) ^ (-(n : ℤ))) := by gcongr
    _ = 4 * A ^ α * M * (2 : ℝ) ^ (-(n : ℤ)) := by ring

/-- Positive quadrature on a dyadic interval $[A, 2A]$ ($A > 0$) via Bernstein-ellipse Chebyshev
approximation on $\mathcal{E}_2$ and Tchakaloff's theorem, approximating both $e^{-s t}$
($t \ge \Delta t$) and $\psi_{\Delta t}(s)$. -/
theorem exists_pos_quadrature_dyadic_interval {α A Δt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hΔt : 0 < Δt) (n : ℕ) :
    ∃ (N : ℕ) (nodes weights : Fin N → ℝ),
      1 ≤ N ∧ N ≤ n + 1 ∧
      (∀ i, nodes i ∈ Icc A (2 * A)) ∧
      (∀ i, 0 < weights i) ∧
      (∀ {t : ℝ}, Δt ≤ t →
        |∑ i, weights i * Real.exp (-nodes i * t) -
          ∫ s in A..(2 * A), s ^ (α - 1) * Real.exp (-s * t)| ≤
          4 * A ^ α * Real.exp (-(7 / 8 * A * Δt)) * (2 : ℝ) ^ (-(n : ℤ))) ∧
      |∑ i, weights i * integratedExpKernel Δt (nodes i) -
        ∫ s in A..(2 * A), s ^ (α - 1) * integratedExpKernel Δt s| ≤
        4 * A ^ α * min Δt (3 / A) * (2 : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨N, nodes, weights, hN1, hN_le, hnodes, hw_pos, hw_sum, hexact⟩ :=
    exists_pos_weightedQuadrature_Icc hα0 hA.le (by linarith : A < 2 * A) n
  have hM_le : ((2 * A) ^ α - A ^ α) / α ≤ A ^ α := by
    rw [← integral_rpow_sub_one_Icc hα0 (by linarith : A ≤ 2 * A)]
    have hα_neg : α - 1 ≤ 0 := sub_nonpos.mpr hα1.le
    calc ∫ s in Icc A (2 * A), s ^ (α - 1)
        ≤ ∫ _ in Icc A (2 * A), A ^ (α - 1) :=
          setIntegral_mono_on (integrableOn_rpow_sub_one_Icc hα0 (by linarith))
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
            fun s hs ↦ Real.rpow_le_rpow_of_nonpos hA hs.1 hα_neg
      _ = A ^ (α - 1) * (2 * A - A) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
      _ = A ^ α := by
          rw [show (2 * A - A : ℝ) = A by ring, ← Real.rpow_add_one hA.ne', sub_add_cancel]
  refine ⟨N, nodes, weights, hN1, hN_le, hnodes, hw_pos, ?_, ?_⟩
  · intro t ht
    let F : ℂ → ℂ := fun w ↦ Complex.exp (-((A : ℂ) * (3 + w) / 2 * (t : ℂ)))
    have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse 2) :=
      (by fun_prop : Differentiable ℂ F).differentiableOn
    have hg : ContinuousOn (fun s : ℝ ↦ Real.exp (-s * t)) (Icc A (2 * A)) := by fun_prop
    refine dyadic_quad_from_ellipse hα0 hA (Real.exp_pos _).le hnodes hw_pos hw_sum hM_le hexact
      (fun s ↦ Real.exp (-s * t)) hg F hF_diff
      (fun x ↦ by simp only [F]; push_cast; ring_nf)
      fun w hw ↦ by
        have hw_re := re_mem_bernsteinEllipse_two hw
        rw [Complex.norm_exp, Real.exp_le_exp,
          show (-((A : ℂ) * (3 + w) / 2 * (t : ℂ))).re = -(A * (3 + w.re) / 2) * t by
            simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]]
        have ht0 : 0 < t := hΔt.trans_le ht
        have h1 : 7 / 8 * A ≤ A * (3 + w.re) / 2 := by nlinarith
        nlinarith
  · let G : ℂ → ℂ := fun w ↦
      (1 - Complex.exp (-((A : ℂ) * (3 + w) / 2) * (Δt : ℂ))) / ((A : ℂ) * (3 + w) / 2)
    have hre_pos : ∀ w ∈ Complex.bernsteinEllipse 2, 7 / 8 * A ≤ ((A : ℂ) * (3 + w) / 2).re :=
      fun w hw ↦ by
        have hw_re := re_mem_bernsteinEllipse_two hw
        rw [show ((A : ℂ) * (3 + w) / 2).re = A * (3 + w.re) / 2 by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]]; nlinarith
    refine dyadic_quad_from_ellipse hα0 hA (le_min hΔt.le (by positivity))
      hnodes hw_pos hw_sum hM_le hexact (integratedExpKernel Δt)
      ((continuousOn_integratedExpKernel_Icc (b := 2 * A) hΔt).mono (Icc_subset_Icc_left hA.le)) G
      (DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw h0 ↦ by
        have hre := hre_pos w hw; rw [h0, Complex.zero_re] at hre; linarith)
      (fun x ↦ by
        rw [integratedExpKernel_eq_div Δt (by nlinarith [x.2.1] : A * (3 + x.1) / 2 ≠ 0)]
        simp only [G]; push_cast; ring)
      fun w hw ↦ by
        let z : ℂ := (A : ℂ) * (3 + w) / 2
        have hz_re : 7 / 8 * A ≤ z.re := hre_pos w hw
        have hz0 : 0 ≤ z.re := by linarith
        have hz_norm : 7 / 8 * A ≤ ‖z‖ :=
          hz_re.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_norm
        refine le_min ?_ ?_
        · have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -Complex.exp (-z * x))
              (z * Complex.exp (-z * t)) t := fun t ↦ by
            have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
            convert h1.cexp.neg using 1; ring
          have hint_eq : 1 - Complex.exp (-z * (Δt : ℂ)) =
              ∫ t in (0 : ℝ)..Δt, z * Complex.exp (-z * t) := by
            have hcont_z : Continuous fun t : ℝ ↦ z * Complex.exp (-z * t) := by fun_prop
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
              (hcont_z.intervalIntegrable 0 Δt)]
            simp; ring
          have hnum : ‖1 - Complex.exp (-z * (Δt : ℂ))‖ ≤ ‖z‖ * Δt := by
            rw [hint_eq]
            calc ‖∫ t in (0 : ℝ)..Δt, z * Complex.exp (-z * t)‖
                ≤ ‖z‖ * |Δt - 0| :=
                  intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
                    rw [uIoc_of_le hΔt.le] at ht; rw [norm_mul, Complex.norm_exp]
                    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
                    rw [show (-z * (t : ℂ)).re = -z.re * t by
                      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]]
                    nlinarith [ht.1]
              _ = ‖z‖ * Δt := by rw [sub_zero, abs_of_pos hΔt]
          change ‖(1 - Complex.exp (-z * (Δt : ℂ))) / z‖ ≤ Δt
          rw [norm_div, div_le_iff₀ hz_pos]; simpa [mul_comm] using hnum
        · have hnum : ‖1 - Complex.exp (-z * (Δt : ℂ))‖ ≤ 2 := by
            calc ‖1 - Complex.exp (-z * (Δt : ℂ))‖
                ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z * (Δt : ℂ))‖ := norm_sub_le _ _
              _ = 1 + Real.exp ((-z * (Δt : ℂ)).re) := by rw [norm_one, Complex.norm_exp]
              _ ≤ 1 + 1 := by
                  gcongr; rw [Real.exp_le_one_iff]
                  rw [show (-z * (Δt : ℂ)).re = -z.re * Δt by
                    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]]; nlinarith
              _ = 2 := by norm_num
          change ‖(1 - Complex.exp (-z * (Δt : ℂ))) / z‖ ≤ 3 / A
          rw [norm_div]
          calc ‖1 - Complex.exp (-z * (Δt : ℂ))‖ / ‖z‖ ≤ 2 / (7 / 8 * A) :=
                div_le_div₀ (by norm_num) hnum (by positivity) hz_norm
            _ ≤ 3 / A := by rw [div_le_div_iff₀ (by positivity) hA]; linarith

/-- Upper tail bound $\int_{S_{\max}}^\infty s^{\alpha - 1} e^{-s t}\,\mathrm{d}s \le
\Delta t^{-\alpha} e^{-S_{\max} \Delta t}$ for $\alpha \in (0, 1)$, $0 < \Delta t \le t$, and
$1 / \Delta t \le S_{\max}$. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul_le {α Δt t Smax : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt) (ht : Δt ≤ t) (hS : 1 / Δt ≤ Smax) :
    ∫ s in Ioi Smax, s ^ (α - 1) * Real.exp (-s * t) ≤
      Δt ^ (-α) * Real.exp (-Smax * Δt) := by
  have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-s * t)) (Ioi Smax) :=
    (integrableOn_rpow_sub_one_mul_exp_neg_mul hα0 (hΔt.trans_le ht)).mono_set
      (Ioi_subset_Ioi (le_trans (by positivity) hS))
  have hint2 : IntegrableOn (fun s : ℝ ↦ Δt ^ (1 - α) * Real.exp (-Δt * s)) (Ioi Smax) :=
    ((integrableOn_exp_mul_complex_Ioi (a := -Δt) (by simpa using hΔt) Smax).re.congr_fun
      (fun s _ ↦ by
        change (Complex.exp ((-↑Δt : ℂ) * (s : ℂ))).re = Real.exp (-Δt * s)
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_re])
      measurableSet_Ioi).const_mul _
  have hpt : ∀ s ∈ Ioi Smax,
      s ^ (α - 1) * Real.exp (-s * t) ≤ Δt ^ (1 - α) * Real.exp (-Δt * s) :=
    fun s (hs : Smax < s) ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity) (hS.trans hs.le)
      have hpow : s ^ (α - 1) ≤ Δt ^ (1 - α) := by
        rw [show Δt ^ (1 - α) = (1 / Δt) ^ (α - 1) by
          rw [one_div, Real.inv_rpow hΔt.le, ← Real.rpow_neg hΔt.le,
            show -(α - 1 : ℝ) = 1 - α by ring]]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (hS.trans hs.le) (by linarith)
      exact mul_le_mul hpow (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
        (Real.rpow_nonneg hΔt.le _)
  calc ∫ s in Ioi Smax, s ^ (α - 1) * Real.exp (-s * t)
      ≤ ∫ s in Ioi Smax, Δt ^ (1 - α) * Real.exp (-Δt * s) :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioi hpt
    _ = Δt ^ (1 - α) * (-Real.exp (-Δt * Smax) / (-Δt)) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hΔt) Smax]
    _ = (Δt ^ (1 - α) * Δt⁻¹) * Real.exp (-Smax * Δt) := by ring_nf
    _ = Δt ^ (-α) * Real.exp (-Smax * Δt) := by
        rw [← Real.rpow_neg_one Δt, ← Real.rpow_add hΔt, show (1 - α) + (-1 : ℝ) = -α by ring]

/-! ### 4. Geometric Series and Dyadic Sum Bounds -/

/-- Doubling recurrence identity $x_{j+k} = 2^k x_j$ for a dyadic sequence. -/
theorem geom_seq_pow {x : ℕ → ℝ} (hx : ∀ j, x (j + 1) = 2 * x j) (j k : ℕ) :
    x (j + k) = 2 ^ k * x j := by
  induction k with | zero => simp | succ m ih => rw [← add_assoc, hx, ih]; ring

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]

private lemma sin_pi_mul_div_pi_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (Real.pi * α) / Real.pi :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
    (mul_lt_of_lt_one_right Real.pi_pos hα1)) Real.pi_pos

private lemma sin_pi_mul_div_pi_le_alpha {α : ℝ} (hα0 : 0 < α) :
    Real.sin (Real.pi * α) / Real.pi ≤ α := by
  rw [div_le_iff₀ Real.pi_pos, mul_comm α Real.pi]; exact Real.sin_le (mul_pos Real.pi_pos hα0).le

private lemma sin_pi_mul_div_pi_le_one_sub {α : ℝ} (hα1 : α < 1) :
    Real.sin (Real.pi * α) / Real.pi ≤ 1 - α := by
  rw [show Real.sin (Real.pi * α) = Real.sin (Real.pi * (1 - α)) by
    rw [mul_sub, mul_one, Real.sin_pi_sub], div_le_iff₀ Real.pi_pos, mul_comm (1 - α) Real.pi]
  exact Real.sin_le (mul_pos Real.pi_pos (sub_pos.mpr hα1)).le

private lemma sin_div_pi_mul_geom_sum_le {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsin : Real.sin (Real.pi * α) / Real.pi ≤ β)
    {F : Finset ℕ} {f : ℕ → ℝ} {φ : ℕ → ℕ} {M : ℕ}
    (hf0 : ∀ j ∈ F, 0 ≤ f j) (hf : ∀ j ∈ F, f j ≤ ((2 : ℝ) ^ (-β)) ^ (φ j))
    (hinj : Set.InjOn φ (F : Set ℕ)) (hM : ∀ j ∈ F, φ j < M) :
    (Real.sin (Real.pi * α) / Real.pi) * ∑ j ∈ F, f j ≤ 4 := by
  have hr_lt : (2 : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hβ0)
  have hgeom : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ (-β)) ^ k ≤ (1 - (2 : ℝ) ^ (-β))⁻¹ := by
    rw [geom_sum_eq hr_lt.ne M]
    have h1 : ((2 : ℝ) ^ (-β)) ^ M - 1 = -(1 - ((2 : ℝ) ^ (-β)) ^ M) := by ring
    have h2 : (2 : ℝ) ^ (-β) - 1 = -(1 - (2 : ℝ) ^ (-β)) := by ring
    rw [h1, h2, neg_div_neg_eq, ← one_div]
    exact div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-β)) M])
      (sub_pos.mpr hr_lt).le
  have hsum : ∑ j ∈ F, f j ≤ (1 - (2 : ℝ) ^ (-β))⁻¹ := by
    calc ∑ j ∈ F, f j ≤ ∑ j ∈ F, ((2 : ℝ) ^ (-β)) ^ (φ j) := Finset.sum_le_sum hf
      _ ≤ ∑ k ∈ Finset.range M, ((2 : ℝ) ^ (-β)) ^ k := by
          rw [← Finset.sum_image (fun a ha b hb ↦ hinj ha hb)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr (hM j hj)
      _ ≤ (1 - (2 : ℝ) ^ (-β))⁻¹ := hgeom
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ β := by positivity
  have hden : β * (1 / 4) ≤ 1 - (2 : ℝ) ^ (-β) := by
    have hlog2 := half_lt_log_two
    have hexp : β / 2 + 1 ≤ (2 : ℝ) ^ β := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by nlinarith))
    have h2le : (2 : ℝ) ^ β ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1.le
    rw [Real.rpow_neg (by norm_num), ← one_div, one_sub_div h2pos.ne', le_div_iff₀ h2pos]
    nlinarith [mul_nonneg hβ0.le (sub_nonneg.mpr h2le)]
  calc (Real.sin (Real.pi * α) / Real.pi) * ∑ j ∈ F, f j
      ≤ β * (1 - (2 : ℝ) ^ (-β))⁻¹ := mul_le_mul hsin hsum (Finset.sum_nonneg hf0) hβ0.le
    _ ≤ β * (β * (1 / 4))⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) hβ0.le
    _ = 4 := by field_simp

/-- Uniform bound $(\sin(\pi\alpha)/\pi) \sum_{j \in F} x_j^\alpha \le 4$ on dyadic points
$x_j \le 1$. -/
theorem sin_div_pi_mul_sum_le_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℕ → ℝ} (hx_pos : ∀ j, 0 < x j) (hx_step : ∀ j, x (j + 1) = 2 * x j)
    (F : Finset ℕ) (hF : ∀ j ∈ F, x j ≤ 1) :
    (Real.sin (Real.pi * α) / Real.pi) * ∑ j ∈ F, x j ^ α ≤ 4 := by
  by_cases hne : F.Nonempty
  swap; · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  let j0 : ℕ := F.max' hne
  have hj0_le : x j0 ≤ 1 := hF j0 (F.max'_mem hne)
  refine sin_div_pi_mul_geom_sum_le hα0 hα1 (sin_pi_mul_div_pi_le_alpha hα0)
    (φ := fun j ↦ j0 - j) (M := j0 + 1)
    (fun j _ ↦ Real.rpow_nonneg (hx_pos j).le _) (fun j hj ↦ ?_)
    (fun a ha b hb hab ↦ by
      have ha' := Finset.le_max' F a ha; have hb' := Finset.le_max' F b hb
      have hab' : j0 - a = j0 - b := hab; omega)
    (fun j _ ↦ Nat.lt_succ_of_le (Nat.sub_le j0 j))
  have hj_le := Finset.le_max' F j hj
  have hj_eq : j0 = j + (j0 - j) := (Nat.add_sub_cancel' hj_le).symm
  have hxj0 : x j0 = 2 ^ (j0 - j) * x j := by
    nth_rw 1 [hj_eq]; exact geom_seq_pow hx_step j (j0 - j)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j0 - j) := by positivity
  have hxj_le : x j ≤ ((2 : ℝ) ^ (j0 - j))⁻¹ := by
    rw [le_inv_comm₀ (hx_pos j) h2pos]
    exact (le_inv_comm₀ h2pos (hx_pos j)).mpr (by rw [inv_eq_one_div, le_div_iff₀' h2pos]; linarith)
  calc x j ^ α ≤ (((2 : ℝ) ^ (j0 - j))⁻¹) ^ α := Real.rpow_le_rpow (hx_pos j).le hxj_le hα0.le
    _ = ((2 : ℝ) ^ (-α)) ^ (j0 - j) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_comm (-α)]

/-- Uniform bound $(\sin(\pi\alpha)/\pi) \sum_{j \in F} x_j^{\alpha - 1} \le 4$ on dyadic points
$x_j > 1$. -/
theorem sin_div_pi_mul_sum_rpow_sub_one_le_of_one_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℕ → ℝ} (hx_step : ∀ j, x (j + 1) = 2 * x j) (F : Finset ℕ) (hF : ∀ j ∈ F, 1 < x j) :
    (Real.sin (Real.pi * α) / Real.pi) * ∑ j ∈ F, x j ^ (α - 1) ≤ 4 := by
  by_cases hne : F.Nonempty
  swap; · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  let j0 : ℕ := F.min' hne
  have hj0_gt : 1 < x j0 := hF j0 (F.min'_mem hne)
  refine sin_div_pi_mul_geom_sum_le (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
    (sin_pi_mul_div_pi_le_one_sub hα1) (φ := fun j ↦ j - j0) (M := F.max' hne - j0 + 1)
    (fun j hj ↦ Real.rpow_nonneg (zero_lt_one.trans (hF j hj)).le _) (fun j hj ↦ ?_)
    (fun a ha b hb hab ↦ by
      have ha' := Finset.min'_le F a ha; have hb' := Finset.min'_le F b hb
      have hab' : a - j0 = b - j0 := hab; omega)
    (fun j hj ↦ Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.le_max' F j hj) j0))
  have hj_ge := Finset.min'_le F j hj
  have hj_eq : j = j0 + (j - j0) := (Nat.add_sub_cancel' hj_ge).symm
  have hxj : x j = 2 ^ (j - j0) * x j0 := by
    nth_rw 1 [hj_eq]; exact geom_seq_pow hx_step j0 (j - j0)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j - j0) := by positivity
  have hle : (2 : ℝ) ^ (j - j0) ≤ x j := by nlinarith
  calc x j ^ (α - 1) ≤ ((2 : ℝ) ^ (j - j0)) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos h2pos hle (by linarith)
    _ = ((2 : ℝ) ^ (-(1 - α))) ^ (j - j0) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf

/-- Uniform bound $(\sin(\pi\alpha)/\pi) \sum_{j < J} x_j^\alpha e^{-(7/8) x_j} \le 12$ for any
positive doubling sequence $(x_j)$. -/
theorem sin_div_pi_mul_sum_exp_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℕ → ℝ} (hx_pos : ∀ j, 0 < x j) (hx_step : ∀ j, x (j + 1) = 2 * x j) (J : ℕ) :
    (Real.sin (Real.pi * α) / Real.pi) *
      ∑ j ∈ Finset.range J, x j ^ α * Real.exp (-(7 / 8 * x j)) ≤ 12 := by
  let F1 := (Finset.range J).filter (fun j ↦ x j ≤ 1)
  let F2 := (Finset.range J).filter (fun j ↦ ¬ x j ≤ 1)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j ↦ x j ≤ 1)
    (fun j ↦ x j ^ α * Real.exp (-(7 / 8 * x j)))).symm
  have hs1 : (Real.sin (Real.pi * α) / Real.pi) *
      ∑ j ∈ F1, x j ^ α * Real.exp (-(7 / 8 * x j)) ≤ 4 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (Real.rpow_nonneg (hx_pos j).le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hx_pos j])))
      (sin_pi_mul_div_pi_pos hα0 hα1).le).trans
      (sin_div_pi_mul_sum_le_of_le_one hα0 hα1 hx_pos hx_step F1
        (fun j hj ↦ (Finset.mem_filter.mp hj).2))
  have hs2 : (Real.sin (Real.pi * α) / Real.pi) *
      ∑ j ∈ F2, x j ^ α * Real.exp (-(7 / 8 * x j)) ≤ 8 := by
    have hle : ∑ j ∈ F2, x j ^ α * Real.exp (-(7 / 8 * x j)) ≤ 2 * ∑ j ∈ F2, x j ^ (α - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hxj : 0 < x j := hx_pos j
      have hexp : x j * Real.exp (-(7 / 8 * x j)) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (7 / 8 * x j)]
      rw [show x j ^ α = x j ^ (α - 1) * x j by rw [← Real.rpow_add_one hxj.ne', sub_add_cancel],
        mul_assoc, mul_comm 2 (x j ^ (α - 1))]
      exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hxj.le _)
    have hmul := mul_le_mul_of_nonneg_left hle (sin_pi_mul_div_pi_pos hα0 hα1).le
    have hsin2 := sin_div_pi_mul_sum_rpow_sub_one_le_of_one_lt hα0 hα1 hx_step F2
      (fun j hj ↦ lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have h2pos : (0 : ℝ) ≤ 2 := by norm_num
    have hmul2 := mul_le_mul_of_nonneg_left hsin2 h2pos
    linarith
  rw [hsplit, mul_add]
  exact (add_le_add hs1 hs2).trans (by norm_num)

/-- Dyadic decomposition of $\int_0^\infty h(s)\,\mathrm{d}s$ into $(0, 1/T]$, $J$ dyadic shells
$[2^j/T, 2^{j+1}/T]$, and the tail $(2^J/T, \infty)$. -/
theorem integral_Ioi_split_dyadic (h : ℝ → ℝ) (hint : IntegrableOn h (Ioi 0))
    {T : ℝ} (hT : 0 < T) (J : ℕ) :
    ∫ s in Ioi (0 : ℝ), h s =
      (∫ s in (0 : ℝ)..(1 / T), h s) +
        (∑ j ∈ Finset.range J, ∫ s in ((2 : ℝ) ^ j / T)..(2 * ((2 : ℝ) ^ j / T)), h s) +
        ∫ s in Ioi ((2 : ℝ) ^ J / T), h s := by
  let A : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k / T
  have hA_pos : ∀ k, 0 < A k := fun k ↦ by positivity
  have hA_step : ∀ k, A (k + 1) = 2 * A k := fun k ↦ by dsimp [A]; rw [pow_succ']; ring
  have hint_Ioc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable h volume a b := fun ha hab ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))
  have hdyadic : ∀ k : ℕ, ∫ s in (0 : ℝ)..(A k), h s =
      (∫ s in (0 : ℝ)..(1 / T), h s) + ∑ j ∈ Finset.range k, ∫ s in (A j)..(2 * A j), h s := by
    intro k; induction k with
    | zero => simp [A]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, hA_step m]
      exact (intervalIntegral.integral_add_adjacent_intervals (hint_Ioc le_rfl (hA_pos m).le)
        (hint_Ioc (hA_pos m).le (by linarith [hA_pos m]))).symm
  have hunion : Ioc (0 : ℝ) (A J) ∪ Ioi (A J) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi (hA_pos J).le
  conv_lhs => rw [← hunion]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set (hunion ▸ subset_union_left)) (hint.mono_set (hunion ▸ subset_union_right)),
    ← intervalIntegral.integral_of_le (hA_pos J).le, hdyadic J]

end

end Papers.arxiv_2605_01305
