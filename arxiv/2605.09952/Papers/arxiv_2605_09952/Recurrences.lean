module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Fast Evaluation of the
   Azimuthal Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives",
   arXiv:2605.09952, https://arxiv.org/abs/2605.09952, DOI:
   https://doi.org/10.1016/j.jcp.2026.115464. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09952.Derivatives
public import Papers.arxiv_2605_09952.Pentadiagonal

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Recurrence Relations for Modal Green's Functions and Their Derivatives

This module formalizes Section 3.2 of *Fast Evaluation of the Azimuthal
Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives* (`arXiv:2605.09952`)
under standard Lean axioms:
1. Derivative recurrences and local pointwise identities (Section 3.2.2):
   two-term recurrences for `modalGreenABDa` and `modalGreenABD2a`, three-term recurrences for the
   cancellation-free sums `modalGreenABDaAddDb` and `modalGreenABD2aAddDab`, and local recovery
   identities for `modalGreenABDb`, `modalGreenABDab`, and `modalGreenABDabAddD2b`, together with
   their $m = 0$ boundary specializations.
2. Five-term recurrences (Section 3.2.1): analytic proofs of the
   homogeneous five-term recurrence for `modalGreenAB`, `modalGreenDimless`, and `modalGreen`, the
   forced five-term recurrence for `modalGreenABDa` with right-hand side $-G_m / a$, and the
   linear-system bridges to `pentaMatrix`, `pentaRHS`, and `pentaRHSForced`.

## Main declarations

* `Papers.arxiv_2605_09952.modalGreenABDa_add_one_sub_sub_one`,
  `Papers.arxiv_2605_09952.modalGreenABD2a_add_one_sub_sub_one`
* `Papers.arxiv_2605_09952.modalGreenABDb_zero`, `Papers.arxiv_2605_09952.modalGreenABDab_zero`,
  `Papers.arxiv_2605_09952.modalGreenABDabAddD2b_zero`
* `Papers.arxiv_2605_09952.modalGreenABDb_eq_neg_half_add`,
  `Papers.arxiv_2605_09952.modalGreenABDab_eq_neg_half_add`,
  `Papers.arxiv_2605_09952.modalGreenABDabAddD2b_eq_neg_half_add`
* `Papers.arxiv_2605_09952.modalGreenABDaAddDb_add_one`,
  `Papers.arxiv_2605_09952.modalGreenABD2aAddDab_add_one`
* `Papers.arxiv_2605_09952.modalGreenAB_fiveTerm_recurrence`,
  `Papers.arxiv_2605_09952.modalGreenDimless_fiveTerm_recurrence`,
  `Papers.arxiv_2605_09952.modalGreen_fiveTerm_recurrence`,
  `Papers.arxiv_2605_09952.modalGreenABDa_fiveTerm_recurrence`
* `Papers.arxiv_2605_09952.pentaMatrix_mulVec_modalGreenAB`,
  `Papers.arxiv_2605_09952.inv_mulVec_pentaRHS_modalGreenAB`,
  `Papers.arxiv_2605_09952.pentaMatrix_mulVec_modalGreenABDa`,
  `Papers.arxiv_2605_09952.inv_mulVec_pentaRHSForced_modalGreenABDa`

## Source correspondence

`main1.tex`, Section 3.2:
* `\label{eq:fiveterm}`: `modalGreenAB_fiveTerm_recurrence`,
  `modalGreenDimless_fiveTerm_recurrence`, `modalGreen_fiveTerm_recurrence`,
  `pentaMatrix_mulVec_modalGreenAB`, `inv_mulVec_pentaRHS_modalGreenAB`.
* `\label{eq:fiveterm_da}`: `modalGreenABDa_fiveTerm_recurrence`,
  `pentaMatrix_mulVec_modalGreenABDa`, `inv_mulVec_pentaRHSForced_modalGreenABDa`.
* `\label{eq:dgda_recurrence}`..`\label{eq:d2gdbpbb_recurrence}`:
  `modalGreenABDa_add_one_sub_sub_one`, `modalGreenABDb_eq_neg_half_add` (`modalGreenABDb_zero`),
  `modalGreenABD2a_add_one_sub_sub_one`, `modalGreenABDab_eq_neg_half_add`
  (`modalGreenABDab_zero`), `modalGreenABDaAddDb_add_one`, `modalGreenABD2aAddDab_add_one`,
  `modalGreenABDabAddD2b_eq_neg_half_add` (`modalGreenABDabAddD2b_zero`).

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology Real Interval Matrix

namespace Papers.arxiv_2605_09952

/-! ### Kernel helpers and trigonometric product-to-sum identities -/

private lemma pos_of_abs_lt {a b : ℝ} (hab : |b| < a) : 0 < a :=
  lt_of_le_of_lt (abs_nonneg b) hab

private lemma sub_mul_cos_pos {a b : ℝ} (hab : |b| < a) (θ : ℝ) :
    0 < a - b * Real.cos θ := by
  have h1 : |b * Real.cos θ| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one θ)
  linarith [(abs_le.mp h1).2]

private noncomputable def kernel0 (k w : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) / (Real.sqrt w : ℂ)

private noncomputable def kernel1 (k w : ℝ) : ℂ :=
  ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) / (w : ℂ))) *
    (Complex.I * (k : ℂ) - 1 / (Real.sqrt w : ℂ))

private noncomputable def kernel2 (k w : ℝ) : ℂ :=
  ((4 : ℂ)⁻¹ * (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) / (w : ℂ))) *
    (-((k : ℂ) ^ 2 / (Real.sqrt w : ℂ)) - (3 * Complex.I * (k : ℂ)) / (w : ℂ) +
      3 / (Real.sqrt w : ℂ) ^ 3)

private lemma continuous_w_ab (a b : ℝ) : Continuous fun θ : ℝ ↦ ((a - b * Real.cos θ : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))

private lemma continuous_sqrt_ab (a b : ℝ) :
    Continuous fun θ : ℝ ↦ (Real.sqrt (a - b * Real.cos θ) : ℂ) :=
  Complex.continuous_ofReal.comp
    (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sqrt

private lemma continuous_kernel0_ab (k : ℝ) {a b : ℝ} (hab : |b| < a) :
    Continuous fun θ : ℝ ↦ kernel0 k (a - b * Real.cos θ) :=
  Continuous.div (continuous_const.mul (continuous_sqrt_ab a b)).cexp (continuous_sqrt_ab a b)
    fun θ ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_mul_cos_pos hab θ)).ne'

private lemma continuous_kernel1_ab (k : ℝ) {a b : ℝ} (hab : |b| < a) :
    Continuous fun θ : ℝ ↦ kernel1 k (a - b * Real.cos θ) :=
  (continuous_const.mul (Continuous.div (continuous_const.mul (continuous_sqrt_ab a b)).cexp
    (continuous_w_ab a b) fun θ ↦ Complex.ofReal_ne_zero.mpr (sub_mul_cos_pos hab θ).ne')).mul
    (continuous_const.sub (Continuous.div continuous_const (continuous_sqrt_ab a b) fun θ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_mul_cos_pos hab θ)).ne'))

private lemma continuous_kernel2_ab (k : ℝ) {a b : ℝ} (hab : |b| < a) :
    Continuous fun θ : ℝ ↦ kernel2 k (a - b * Real.cos θ) := by
  have hw_ne : ∀ θ : ℝ, ((a - b * Real.cos θ : ℝ) : ℂ) ≠ 0 := fun θ ↦
    Complex.ofReal_ne_zero.mpr (sub_mul_cos_pos hab θ).ne'
  have hs_ne : ∀ θ : ℝ, (Real.sqrt (a - b * Real.cos θ) : ℂ) ≠ 0 := fun θ ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_mul_cos_pos hab θ)).ne'
  refine (continuous_const.mul (Continuous.div
    (continuous_const.mul (continuous_sqrt_ab a b)).cexp (continuous_w_ab a b) hw_ne)).mul ?_
  exact ((Continuous.div continuous_const (continuous_sqrt_ab a b) hs_ne).neg.sub
    (Continuous.div continuous_const (continuous_w_ab a b) hw_ne)).add
      (Continuous.div continuous_const ((continuous_sqrt_ab a b).pow 3)
        fun θ ↦ pow_ne_zero 3 (hs_ne θ))

private lemma continuous_cos_mul (m : ℕ) :
    Continuous fun θ : ℝ ↦ (Real.cos ((m : ℝ) * θ) : ℂ) :=
  Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma scale_pi_sq {c : ℝ} (hc : (c : ℂ) ≠ 0) {f g : ℝ → ℂ}
    (h : ∀ θ : ℝ, (c : ℂ)⁻¹ * f θ = g θ) :
    ((4 * c * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f θ =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : ((4 * c * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (c : ℂ)⁻¹ := by
    push_cast; field_simp [hc, hpi]
  rw [hinv, mul_assoc]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ h θ

private lemma modalGreenAB_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenAB k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel0 k (a - b * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ) := by
  rw [modalGreenAB_def]; rfl

private lemma modalGreenABDa_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDa k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel1 k (a - b * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ) := by
  rw [modalGreenABDa_def, show (8 : ℝ) = 4 * 2 by norm_num]
  exact scale_pi_sq (c := 2) (by norm_num) fun _ ↦ by dsimp only [kernel1]; push_cast; ring

private lemma modalGreenABDb_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDb k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel1 k (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) := by
  rw [modalGreenABDb_def, ← mul_neg, ← intervalIntegral.integral_neg,
    show (8 : ℝ) = 4 * 2 by norm_num]
  exact scale_pi_sq (c := 2) (by norm_num) fun _ ↦ by dsimp only [kernel1]; push_cast; ring

private lemma modalGreenABD2a_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABD2a k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel2 k (a - b * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ) := by
  rw [modalGreenABD2a_def, show (16 : ℝ) = 4 * 4 by norm_num]
  exact scale_pi_sq (c := 4) (by norm_num) fun _ ↦ by dsimp only [kernel2]; push_cast; ring

private lemma modalGreenABDab_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDab k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel2 k (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) := by
  rw [modalGreenABDab_def, ← mul_neg, ← intervalIntegral.integral_neg,
    show (16 : ℝ) = 4 * 4 by norm_num]
  exact scale_pi_sq (c := 4) (by norm_num) fun _ ↦ by dsimp only [kernel2]; push_cast; ring

private lemma hasDerivAt_kernel0 (k : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (kernel0 k) (kernel1 k w) w := by
  have hs_ne : (Real.sqrt w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hsc : HasDerivAt (fun x : ℝ ↦ (Real.sqrt x : ℂ)) ((1 / (2 * Real.sqrt w) : ℝ) : ℂ) w :=
    (Real.hasDerivAt_sqrt hw.ne').ofReal_comp
  have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt x : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) *
        (Complex.I * (k : ℂ) * ((1 / (2 * Real.sqrt w) : ℝ) : ℂ))) w :=
    (hsc.const_mul (Complex.I * (k : ℂ))).cexp
  have hdiv : HasDerivAt (kernel0 k) _ w := he.fun_div hsc hs_ne
  convert hdiv using 1
  have hsq : (Real.sqrt w : ℂ) ^ 2 = (w : ℂ) := by exact_mod_cast Real.sq_sqrt hw.le
  dsimp only [kernel1]; push_cast; field_simp [hs_ne, hw_ne]; rw [← hsq]

private lemma hasDerivAt_kernel0_theta (k : ℝ) {a b : ℝ} (hab : |b| < a) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ kernel0 k (a - b * Real.cos t))
      (kernel1 k (a - b * Real.cos θ) * ((b * Real.sin θ : ℝ) : ℂ)) θ := by
  have hw_deriv : HasDerivAt (fun t : ℝ ↦ a - b * Real.cos t) (b * Real.sin θ) θ :=
    ((hasDerivAt_const θ a).fun_sub ((Real.hasDerivAt_cos θ).const_mul b)).congr_deriv (by ring)
  have hd := (hasDerivAt_kernel0 k (sub_mul_cos_pos hab θ)).scomp θ hw_deriv
  rw [Function.comp_def, Complex.real_smul] at hd
  exact hd.congr_deriv (by ring)

private lemma neg_sin_mul_sin {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    -(Real.sin θ * Real.sin ((m : ℝ) * θ)) =
      (Real.cos (((m + 1 : ℕ) : ℝ) * θ) - Real.cos (((m - 1 : ℕ) : ℝ) * θ)) / 2 := by
  rw [show (((m + 1 : ℕ) : ℝ) * θ) = (m : ℝ) * θ + θ by push_cast; ring,
    show (((m - 1 : ℕ) : ℝ) * θ) = (m : ℝ) * θ - θ by rw [Nat.cast_sub hm]; push_cast; ring,
    Real.cos_add, Real.cos_sub]; ring

private lemma neg_cos_mul_cos {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    -(Real.cos θ * Real.cos ((m : ℝ) * θ)) =
      -(Real.cos (((m + 1 : ℕ) : ℝ) * θ) + Real.cos (((m - 1 : ℕ) : ℝ) * θ)) / 2 := by
  rw [show (((m + 1 : ℕ) : ℝ) * θ) = (m : ℝ) * θ + θ by push_cast; ring,
    show (((m - 1 : ℕ) : ℝ) * θ) = (m : ℝ) * θ - θ by rw [Nat.cast_sub hm]; push_cast; ring,
    Real.cos_add, Real.cos_sub]; ring

/-! ### Section 3.2.2: Derivative recurrences and local identities -/

private lemma mul_modalGreenABDa_add_one_sub_sub_one (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : |b| < a) :
    (b : ℂ) * (modalGreenABDa k (m + 1) a b - modalGreenABDa k (m - 1) a b) =
      ((2 * (m : ℝ) : ℝ) : ℂ) * modalGreenAB k m a b := by
  let u : ℝ → ℂ := fun θ ↦ kernel0 k (a - b * Real.cos θ)
  let u' : ℝ → ℂ := fun θ ↦ kernel1 k (a - b * Real.cos θ) * ((b * Real.sin θ : ℝ) : ℂ)
  let v : ℝ → ℂ := fun θ ↦ (Real.sin ((m : ℝ) * θ) : ℂ)
  let v' : ℝ → ℂ := fun θ ↦ (((m : ℝ) * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ)
  have hu : ∀ θ ∈ [[(0 : ℝ), Real.pi]], HasDerivAt u (u' θ) θ :=
    fun θ _ ↦ hasDerivAt_kernel0_theta k hab θ
  have hv : ∀ θ ∈ [[(0 : ℝ), Real.pi]], HasDerivAt v (v' θ) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    exact (((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ hlin).congr_deriv (by ring)).ofReal_comp
  have hu' : IntervalIntegrable u' volume 0 Real.pi :=
    ((continuous_kernel1_ab k hab).mul (Complex.continuous_ofReal.comp
      (continuous_const.mul Real.continuous_sin))).intervalIntegrable 0 Real.pi
  have hv' : IntervalIntegrable v' volume 0 Real.pi :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 Real.pi
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hv0 : v 0 = 0 := by simp [v]
  have hvpi : v Real.pi = 0 := by dsimp only [v]; rw [Real.sin_nat_mul_pi, Complex.ofReal_zero]
  rw [hv0, hvpi, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hL : ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ = (m : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
        kernel0 k (a - b * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [u, v']; push_cast; ring
  have hc1 := continuous_kernel1_ab k hab
  have hint_p : IntervalIntegrable
      (fun θ : ℝ ↦ kernel1 k (a - b * Real.cos θ) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℂ))
      volume 0 Real.pi := (hc1.mul (continuous_cos_mul (m + 1))).intervalIntegrable 0 Real.pi
  have hint_n : IntervalIntegrable
      (fun θ : ℝ ↦ kernel1 k (a - b * Real.cos θ) * (Real.cos (((m - 1 : ℕ) : ℝ) * θ) : ℂ))
      volume 0 Real.pi := (hc1.mul (continuous_cos_mul (m - 1))).intervalIntegrable 0 Real.pi
  have hR : -(∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ) =
      ((b : ℂ) / 2) * ((∫ θ in (0 : ℝ)..Real.pi,
          kernel1 k (a - b * Real.cos θ) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℂ)) -
        (∫ θ in (0 : ℝ)..Real.pi,
          kernel1 k (a - b * Real.cos θ) * (Real.cos (((m - 1 : ℕ) : ℝ) * θ) : ℂ))) := by
    rw [← intervalIntegral.integral_sub hint_p hint_n, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have htrig : (-(Real.sin θ * Real.sin ((m : ℝ) * θ)) : ℂ) =
        (((Real.cos (((m + 1 : ℕ) : ℝ) * θ) - Real.cos (((m - 1 : ℕ) : ℝ) * θ)) / 2 : ℝ) : ℂ) := by
      exact_mod_cast neg_sin_mul_sin hm θ
    dsimp only [u', v]
    rw [show -(kernel1 k (a - b * Real.cos θ) * ((b * Real.sin θ : ℝ) : ℂ) *
          (Real.sin ((m : ℝ) * θ) : ℂ)) = (b : ℂ) * kernel1 k (a - b * Real.cos θ) *
          (-(Real.sin θ * Real.sin ((m : ℝ) * θ)) : ℂ) by push_cast; ring, htrig]
    push_cast; ring
  rw [hL, hR] at hibp
  rw [modalGreenAB_eq_abIntegral, modalGreenABDa_eq_abIntegral, modalGreenABDa_eq_abIntegral,
    show (((2 * (m : ℝ) : ℝ) : ℂ)) = 2 * (m : ℂ) by push_cast; ring]
  linear_combination -2 * ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * hibp

/-- Two-term recurrence for $\frac{\partial G_m}{\partial a}$: for $|b| < a$, $b \neq 0$, and
$m \ge 1$, $\frac{\partial G_{m+1}}{\partial a} - \frac{\partial G_{m-1}}{\partial a} =
\frac{2m}{b} G_m$. -/
theorem modalGreenABDa_add_one_sub_sub_one (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : |b| < a) (hb : b ≠ 0) :
    modalGreenABDa k (m + 1) a b - modalGreenABDa k (m - 1) a b =
      ((2 * (m : ℝ) / b : ℝ) : ℂ) * modalGreenAB k m a b := by
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  apply mul_left_cancel₀ hbc
  rw [mul_modalGreenABDa_add_one_sub_sub_one k hm hab]; push_cast; field_simp [hbc]

/-- At mode $m = 0$, $\frac{\partial G_0}{\partial b} = -\frac{\partial G_1}{\partial a}$. -/
theorem modalGreenABDb_zero (k a b : ℝ) :
    modalGreenABDb k 0 a b = -modalGreenABDa k 1 a b := by
  rw [modalGreenABDb_def, modalGreenABDa_def]
  exact congr_arg _ (congr_arg _ (intervalIntegral.integral_congr fun _ _ ↦ by simp))

/-- Local identity for $\frac{\partial G_m}{\partial b}$: for $|b| < a$ and $m \ge 1$,
$\frac{\partial G_m}{\partial b} = -\frac{1}{2}\left(\frac{\partial G_{m+1}}{\partial a} +
\frac{\partial G_{m-1}}{\partial a}\right)$. -/
theorem modalGreenABDb_eq_neg_half_add (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : |b| < a) :
    modalGreenABDb k m a b =
      -(1 / 2 : ℂ) * (modalGreenABDa k (m + 1) a b + modalGreenABDa k (m - 1) a b) := by
  rw [modalGreenABDb_eq_abIntegral, modalGreenABDa_eq_abIntegral, modalGreenABDa_eq_abIntegral]
  have hc1 := continuous_kernel1_ab k hab
  have hint_p : IntervalIntegrable
      (fun θ : ℝ ↦ kernel1 k (a - b * Real.cos θ) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℂ))
      volume 0 Real.pi := (hc1.mul (continuous_cos_mul (m + 1))).intervalIntegrable 0 Real.pi
  have hint_n : IntervalIntegrable
      (fun θ : ℝ ↦ kernel1 k (a - b * Real.cos θ) * (Real.cos (((m - 1 : ℕ) : ℝ) * θ) : ℂ))
      volume 0 Real.pi := (hc1.mul (continuous_cos_mul (m - 1))).intervalIntegrable 0 Real.pi
  have hsum : ∫ θ in (0 : ℝ)..Real.pi,
        kernel1 k (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) =
      -(1 / 2 : ℂ) * ((∫ θ in (0 : ℝ)..Real.pi,
          kernel1 k (a - b * Real.cos θ) * (Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℂ)) +
        (∫ θ in (0 : ℝ)..Real.pi,
          kernel1 k (a - b * Real.cos θ) * (Real.cos (((m - 1 : ℕ) : ℝ) * θ) : ℂ))) := by
    rw [← intervalIntegral.integral_add hint_p hint_n, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have htrig : (-(Real.cos θ * Real.cos ((m : ℝ) * θ)) : ℂ) =
        ((-(Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
          Real.cos (((m - 1 : ℕ) : ℝ) * θ)) / 2 : ℝ) : ℂ) := by
      exact_mod_cast neg_cos_mul_cos hm θ
    rw [show kernel1 k (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) =
          kernel1 k (a - b * Real.cos θ) * (-(Real.cos θ * Real.cos ((m : ℝ) * θ)) : ℂ)
        by push_cast; ring, htrig]; push_cast; ring
  rw [hsum]; ring

private lemma mul_modalGreenABD2a_add_one_sub_sub_one (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : |b| < a) :
    (b : ℂ) * (modalGreenABD2a k (m + 1) a b - modalGreenABD2a k (m - 1) a b) =
      ((2 * (m : ℝ) : ℝ) : ℂ) * modalGreenABDa k m a b := by
  have hev : (fun x : ℝ ↦ (b : ℂ) *
        (modalGreenABDa k (m + 1) x b - modalGreenABDa k (m - 1) x b)) =ᶠ[𝓝 a]
      fun x : ℝ ↦ ((2 * (m : ℝ) : ℝ) : ℂ) * modalGreenAB k m x b := by
    filter_upwards [isOpen_Ioi.mem_nhds hab] with x hx
    exact mul_modalGreenABDa_add_one_sub_sub_one k hm hx
  have hd1 := ((hasDerivAt_modalGreenABDa_a k (m + 1) hab).fun_sub
    (hasDerivAt_modalGreenABDa_a k (m - 1) hab)).const_mul (b : ℂ)
  have hd2 := (hasDerivAt_modalGreenAB_a k m hab).const_mul (((2 * (m : ℝ) : ℝ) : ℂ))
  exact hd1.unique (hd2.congr_of_eventuallyEq hev)

/-- Two-term recurrence for $\frac{\partial^2 G_m}{\partial a^2}$: for $|b| < a$, $b \neq 0$, and
$m \ge 1$, $\frac{\partial^2 G_{m+1}}{\partial a^2} - \frac{\partial^2 G_{m-1}}{\partial a^2} =
\frac{2m}{b} \frac{\partial G_m}{\partial a}$. -/
theorem modalGreenABD2a_add_one_sub_sub_one (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : |b| < a) (hb : b ≠ 0) :
    modalGreenABD2a k (m + 1) a b - modalGreenABD2a k (m - 1) a b =
      ((2 * (m : ℝ) / b : ℝ) : ℂ) * modalGreenABDa k m a b := by
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  apply mul_left_cancel₀ hbc
  rw [mul_modalGreenABD2a_add_one_sub_sub_one k hm hab]; push_cast; field_simp [hbc]

/-- At mode $m = 0$, $\frac{\partial^2 G_0}{\partial a \partial b} =
-\frac{\partial^2 G_1}{\partial a^2}$. -/
theorem modalGreenABDab_zero (k a b : ℝ) :
    modalGreenABDab k 0 a b = -modalGreenABD2a k 1 a b := by
  rw [modalGreenABDab_def, modalGreenABD2a_def]
  exact congr_arg _ (congr_arg _ (intervalIntegral.integral_congr fun _ _ ↦ by simp))

/-- Local identity for $\frac{\partial^2 G_m}{\partial a \partial b}$: for $|b| < a$ and $m \ge 1$,
$\frac{\partial^2 G_m}{\partial a \partial b} = -\frac{1}{2}\left(
\frac{\partial^2 G_{m+1}}{\partial a^2} + \frac{\partial^2 G_{m-1}}{\partial a^2}\right)$. -/
theorem modalGreenABDab_eq_neg_half_add (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : |b| < a) :
    modalGreenABDab k m a b =
      -(1 / 2 : ℂ) * (modalGreenABD2a k (m + 1) a b + modalGreenABD2a k (m - 1) a b) := by
  have hev : (fun x : ℝ ↦ modalGreenABDb k m x b) =ᶠ[𝓝 a]
      fun x : ℝ ↦ -(1 / 2 : ℂ) *
        (modalGreenABDa k (m + 1) x b + modalGreenABDa k (m - 1) x b) := by
    filter_upwards [isOpen_Ioi.mem_nhds hab] with x hx
    exact modalGreenABDb_eq_neg_half_add k hm hx
  have hd2 := ((hasDerivAt_modalGreenABDa_a k (m + 1) hab).fun_add
    (hasDerivAt_modalGreenABDa_a k (m - 1) hab)).const_mul (-(1 / 2 : ℂ))
  exact (hasDerivAt_modalGreenABDb_a k m hab).unique (hd2.congr_of_eventuallyEq hev)

/-- Three-term recurrence for the cancellation-free first-derivative sum
$\frac{\partial G_m}{\partial a} + \frac{\partial G_m}{\partial b}$ for $|b| < a$, $b \neq 0$,
and $m \ge 1$. -/
theorem modalGreenABDaAddDb_add_one (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : |b| < a) (hb : b ≠ 0) :
    modalGreenABDaAddDb k (m + 1) a b =
      modalGreenABDaAddDb k (m - 1) a b + (b : ℂ)⁻¹ *
        (-(((m + 1 : ℕ) : ℝ) : ℂ) * modalGreenAB k (m + 1) a b +
          ((2 * (m : ℝ) : ℝ) : ℂ) * modalGreenAB k m a b -
          (((m - 1 : ℕ) : ℝ) : ℂ) * modalGreenAB k (m - 1) a b) := by
  rw [modalGreenABDaAddDb_eq k (m + 1) hab, modalGreenABDaAddDb_eq k (m - 1) hab]
  have hda := mul_modalGreenABDa_add_one_sub_sub_one k hm hab
  have hdb_p := modalGreenABDb_eq_neg_half_add k (by omega : 1 ≤ m + 1) hab
  have hda_p := mul_modalGreenABDa_add_one_sub_sub_one k (by omega : 1 ≤ m + 1) hab
  simp only [Nat.add_sub_cancel] at hdb_p hda_p
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  apply mul_left_cancel₀ hbc
  simp only [mul_add, mul_inv_cancel_left₀ hbc]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.sub_self, Nat.reduceAdd, Nat.cast_zero, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [modalGreenABDb_zero]; simp only [Nat.sub_self, Nat.reduceAdd] at hda hdb_p hda_p
    push_cast at hda hda_p ⊢; linear_combination hda + (b : ℂ) * hdb_p - (1 / 2 : ℂ) * hda_p
  · have hm1 : 1 ≤ m - 1 := by omega
    have hdb_n := modalGreenABDb_eq_neg_half_add k hm1 hab
    have hda_n := mul_modalGreenABDa_add_one_sub_sub_one k hm1 hab
    rw [show m - 1 + 1 = m by omega] at hdb_n hda_n
    push_cast at hda hda_p hda_n ⊢
    linear_combination hda + (b : ℂ) * hdb_p - (b : ℂ) * hdb_n -
      (1 / 2 : ℂ) * hda_p - (1 / 2 : ℂ) * hda_n

/-- Three-term recurrence for the cancellation-free second-derivative sum
$\frac{\partial^2 G_m}{\partial a^2} + \frac{\partial^2 G_m}{\partial a \partial b}$ for $|b| < a$,
$b \neq 0$, and $m \ge 1$. -/
theorem modalGreenABD2aAddDab_add_one (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : |b| < a) (hb : b ≠ 0) :
    modalGreenABD2aAddDab k (m + 1) a b =
      modalGreenABD2aAddDab k (m - 1) a b + (b : ℂ)⁻¹ *
        (-(((m + 1 : ℕ) : ℝ) : ℂ) * modalGreenABDa k (m + 1) a b +
          ((2 * (m : ℝ) : ℝ) : ℂ) * modalGreenABDa k m a b -
          (((m - 1 : ℕ) : ℝ) : ℂ) * modalGreenABDa k (m - 1) a b) := by
  have hev : (fun x : ℝ ↦ modalGreenABDaAddDb k (m + 1) x b) =ᶠ[𝓝 a]
      fun x : ℝ ↦ modalGreenABDaAddDb k (m - 1) x b + (b : ℂ)⁻¹ *
        (-(((m + 1 : ℕ) : ℝ) : ℂ) * modalGreenAB k (m + 1) x b +
          ((2 * (m : ℝ) : ℝ) : ℂ) * modalGreenAB k m x b -
          (((m - 1 : ℕ) : ℝ) : ℂ) * modalGreenAB k (m - 1) x b) := by
    filter_upwards [isOpen_Ioi.mem_nhds hab] with x hx
    exact modalGreenABDaAddDb_add_one k hm hx hb
  have hd2 := (hasDerivAt_modalGreenABDaAddDb_a k (m - 1) hab).fun_add
    (((((hasDerivAt_modalGreenAB_a k (m + 1) hab).const_mul
      (-(((m + 1 : ℕ) : ℝ) : ℂ))).fun_add
      ((hasDerivAt_modalGreenAB_a k m hab).const_mul (((2 * (m : ℝ) : ℝ) : ℂ)))).fun_sub
        ((hasDerivAt_modalGreenAB_a k (m - 1) hab).const_mul
          ((((m - 1 : ℕ) : ℝ) : ℂ)))).const_mul (b : ℂ)⁻¹)
  exact (hasDerivAt_modalGreenABDaAddDb_a k (m + 1) hab).unique (hd2.congr_of_eventuallyEq hev)

/-- At mode $m = 0$, $\frac{\partial^2 G_0}{\partial a \partial b} +
\frac{\partial^2 G_0}{\partial b^2} = -\left(\frac{\partial^2 G_1}{\partial a^2} +
\frac{\partial^2 G_1}{\partial a \partial b}\right)$. -/
theorem modalGreenABDabAddD2b_zero (k a b : ℝ) :
    modalGreenABDabAddD2b k 0 a b = -modalGreenABD2aAddDab k 1 a b := by
  rw [modalGreenABDabAddD2b_def, modalGreenABD2aAddDab_def]
  exact congr_arg _ (congr_arg _ (intervalIntegral.integral_congr fun _ _ ↦ by simp))

/-- Local identity for $\frac{\partial^2 G_m}{\partial a \partial b} +
\frac{\partial^2 G_m}{\partial b^2}$ for $|b| < a$ and $m \ge 1$. -/
theorem modalGreenABDabAddD2b_eq_neg_half_add (k : ℝ) {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hab : |b| < a) :
    modalGreenABDabAddD2b k m a b =
      -(1 / 2 : ℂ) *
        (modalGreenABD2aAddDab k (m + 1) a b + modalGreenABD2aAddDab k (m - 1) a b) := by
  have hev : (fun y : ℝ ↦ modalGreenABDb k m a y) =ᶠ[𝓝 b]
      fun y : ℝ ↦ -(1 / 2 : ℂ) *
        (modalGreenABDa k (m + 1) a y + modalGreenABDa k (m - 1) a y) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hab] with y hy
    exact modalGreenABDb_eq_neg_half_add k hm hy
  have hd2b : modalGreenABD2b k m a b =
      -(1 / 2 : ℂ) * (modalGreenABDab k (m + 1) a b + modalGreenABDab k (m - 1) a b) :=
    (hasDerivAt_modalGreenABDb_b k m hab).unique
      ((((hasDerivAt_modalGreenABDa_b k (m + 1) hab).fun_add
        (hasDerivAt_modalGreenABDa_b k (m - 1) hab)).const_mul
          (-(1 / 2 : ℂ))).congr_of_eventuallyEq hev)
  rw [modalGreenABDabAddD2b_eq k m hab, modalGreenABD2aAddDab_eq k (m + 1) hab,
    modalGreenABD2aAddDab_eq k (m - 1) hab, hd2b, modalGreenABDab_eq_neg_half_add k hm hab]
  ring

/-! ### Section 3.2.1: Five-term recurrences and pentadiagonal bridges -/

private lemma kernel_ode_identity (k : ℝ) {w : ℝ} (hw : 0 < w) :
    4 * (w : ℂ) * kernel2 k w + 6 * kernel1 k w + ((k ^ 2 : ℝ) : ℂ) * kernel0 k w = 0 := by
  have hs_ne : (Real.sqrt w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hsq : (Real.sqrt w : ℂ) ^ 2 = (w : ℂ) := by exact_mod_cast Real.sq_sqrt hw.le
  dsimp only [kernel0, kernel1, kernel2]
  push_cast; field_simp [hs_ne, hw_ne]; rw [← hsq]; ring

private lemma modalGreenAB_pde_identity (k : ℝ) (n : ℕ) {a b : ℝ} (hab : |b| < a) :
    4 * (a : ℂ) * modalGreenABD2a k n a b + 4 * (b : ℂ) * modalGreenABDab k n a b +
      6 * modalGreenABDa k n a b + ((k ^ 2 : ℝ) : ℂ) * modalGreenAB k n a b = 0 := by
  rw [modalGreenABD2a_eq_abIntegral, modalGreenABDab_eq_abIntegral,
    modalGreenABDa_eq_abIntegral, modalGreenAB_eq_abIntegral]
  have hc0 := continuous_kernel0_ab k hab; have hc1 := continuous_kernel1_ab k hab
  have hc2 := continuous_kernel2_ab k hab; have hcn := continuous_cos_mul n
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ 4 * (a : ℂ) * (kernel2 k (a - b * Real.cos θ) * (Real.cos ((n : ℝ) * θ) : ℂ)))
      volume 0 Real.pi := (continuous_const.mul (hc2.mul hcn)).intervalIntegrable 0 Real.pi
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ 4 * (b : ℂ) * (kernel2 k (a - b * Real.cos θ) *
        (-(Real.cos θ : ℂ) * (Real.cos ((n : ℝ) * θ) : ℂ)))) volume 0 Real.pi :=
    (continuous_const.mul (hc2.mul
      ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.mul
        hcn))).intervalIntegrable 0 Real.pi
  have hi3 : IntervalIntegrable
      (fun θ : ℝ ↦ 6 * (kernel1 k (a - b * Real.cos θ) * (Real.cos ((n : ℝ) * θ) : ℂ)))
      volume 0 Real.pi := (continuous_const.mul (hc1.mul hcn)).intervalIntegrable 0 Real.pi
  have hi4 : IntervalIntegrable
      (fun θ : ℝ ↦ ((k ^ 2 : ℝ) : ℂ) *
        (kernel0 k (a - b * Real.cos θ) * (Real.cos ((n : ℝ) * θ) : ℂ))) volume 0 Real.pi :=
    (continuous_const.mul (hc0.mul hcn)).intervalIntegrable 0 Real.pi
  have hint : 4 * (a : ℂ) * (∫ θ in (0 : ℝ)..Real.pi,
        kernel2 k (a - b * Real.cos θ) * (Real.cos ((n : ℝ) * θ) : ℂ)) +
      4 * (b : ℂ) * (∫ θ in (0 : ℝ)..Real.pi,
        kernel2 k (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * (Real.cos ((n : ℝ) * θ) : ℂ))) +
      6 * (∫ θ in (0 : ℝ)..Real.pi,
        kernel1 k (a - b * Real.cos θ) * (Real.cos ((n : ℝ) * θ) : ℂ)) +
      ((k ^ 2 : ℝ) : ℂ) * (∫ θ in (0 : ℝ)..Real.pi,
        kernel0 k (a - b * Real.cos θ) * (Real.cos ((n : ℝ) * θ) : ℂ)) = 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3,
      ← intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun θ _ ↦ by
      have hode := kernel_ode_identity k (sub_mul_cos_pos hab θ)
      push_cast at hode ⊢; linear_combination Complex.cos ((n : ℂ) * (θ : ℂ)) * hode]
    exact intervalIntegral.integral_zero
  linear_combination ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * hint

private lemma int_two_term_recurrence (G D : ℕ → ℂ) {b : ℝ}
    (hrec : ∀ m : ℕ, 1 ≤ m → (b : ℂ) * (D (m + 1) - D (m - 1)) = ((2 * (m : ℝ) : ℝ) : ℂ) * G m)
    (z : ℤ) :
    (b : ℂ) * (D (z + 1).natAbs - D (z - 1).natAbs) - 2 * (z : ℂ) * G z.natAbs = 0 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 1 ≤ n ∧ z = -(n : ℤ) := ⟨(-z).toNat, by omega, by omega⟩
    rw [show (-(n : ℤ) + 1).natAbs = n - 1 by omega,
      show (-(n : ℤ) - 1).natAbs = n + 1 by omega, show (-(n : ℤ)).natAbs = n by simp]
    have hn_rec := hrec n hn; push_cast at hn_rec ⊢; linear_combination -hn_rec
  · simp
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℤ) := ⟨z.toNat, by omega, by omega⟩
    rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega,
      show ((n : ℤ) - 1).natAbs = n - 1 by omega, Int.natAbs_natCast]
    have hn_rec := hrec n hn; push_cast at hn_rec ⊢; linear_combination hn_rec

private lemma modalGreenABDab_int_eq (k : ℝ) {a b : ℝ} (hab : |b| < a) (z : ℤ) :
    modalGreenABDab k z.natAbs a b =
      -(1 / 2 : ℂ) *
        (modalGreenABD2a k (z + 1).natAbs a b + modalGreenABD2a k (z - 1).natAbs a b) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 1 ≤ n ∧ z = -(n : ℤ) := ⟨(-z).toNat, by omega, by omega⟩
    rw [show (-(n : ℤ)).natAbs = n by simp, show (-(n : ℤ) + 1).natAbs = n - 1 by omega,
      show (-(n : ℤ) - 1).natAbs = n + 1 by omega, add_comm]
    exact modalGreenABDab_eq_neg_half_add k hn hab
  · simp only [Int.natAbs_zero, zero_add, zero_sub, Int.natAbs_one, Int.natAbs_neg]
    rw [modalGreenABDab_zero]; ring
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℤ) := ⟨z.toNat, by omega, by omega⟩
    rw [Int.natAbs_natCast, show ((n : ℤ) + 1).natAbs = n + 1 by omega,
      show ((n : ℤ) - 1).natAbs = n - 1 by omega]
    exact modalGreenABDab_eq_neg_half_add k hn hab

private lemma mode_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    (m : ℂ) ≠ 0 ∧ (m : ℂ) + 1 ≠ 0 ∧ (m : ℂ) - 1 ≠ 0 ∧ (m : ℂ) ^ 2 - 1 ≠ 0 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show (m : ℝ) ≠ 0 by linarith)
  have hmp : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (m : ℝ) + 1 ≠ 0 by linarith)
  have hmm : (m : ℂ) - 1 ≠ 0 := by exact_mod_cast (show (m : ℝ) - 1 ≠ 0 by linarith)
  refine ⟨hm0, hmp, hmm, ?_⟩
  rw [show (m : ℂ) ^ 2 - 1 = ((m : ℂ) - 1) * ((m : ℂ) + 1) by ring]
  exact mul_ne_zero hmm hmp

/-- Homogeneous five-term recurrence for `modalGreenAB`: for all $|b| < a$ and $m \ge 2$,
$c_0^m G_m + c_{+1}^m G_{m+1} + c_{-1}^m G_{m-1} + c_{+2}^m G_{m+2} + c_{-2}^m G_{m-2} = 0$. -/
theorem modalGreenAB_fiveTerm_recurrence (k : ℝ) {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (hab : |b| < a) :
    recurCoeffZero k a b m * modalGreenAB k m a b +
      recurCoeffPosOne a b m * modalGreenAB k (m + 1) a b +
      recurCoeffNegOne a b m * modalGreenAB k (m - 1) a b +
      recurCoeffPosTwo k a b m * modalGreenAB k (m + 2) a b +
      recurCoeffNegTwo k a b m * modalGreenAB k (m - 2) a b = 0 := by
  let Gz : ℤ → ℂ := fun z ↦ modalGreenAB k z.natAbs a b
  let Dz : ℤ → ℂ := fun z ↦ modalGreenABDa k z.natAbs a b
  let D2z : ℤ → ℂ := fun z ↦ modalGreenABD2a k z.natAbs a b
  have hR1 : ∀ z : ℤ, (b : ℂ) * (Dz (z + 1) - Dz (z - 1)) - 2 * (z : ℂ) * Gz z = 0 :=
    int_two_term_recurrence (fun n ↦ modalGreenAB k n a b) (fun n ↦ modalGreenABDa k n a b)
      (fun n hn ↦ mul_modalGreenABDa_add_one_sub_sub_one k hn hab)
  have hR2 : ∀ z : ℤ, (b : ℂ) * (D2z (z + 1) - D2z (z - 1)) - 2 * (z : ℂ) * Dz z = 0 :=
    int_two_term_recurrence (fun n ↦ modalGreenABDa k n a b) (fun n ↦ modalGreenABD2a k n a b)
      (fun n hn ↦ mul_modalGreenABD2a_add_one_sub_sub_one k hn hab)
  have hP : ∀ z : ℤ, 4 * (a : ℂ) * D2z z - 2 * (b : ℂ) * (D2z (z + 1) + D2z (z - 1)) +
      6 * Dz z + ((k ^ 2 : ℝ) : ℂ) * Gz z = 0 := fun z ↦ by
    have hpde := modalGreenAB_pde_identity k z.natAbs hab
    rw [modalGreenABDab_int_eq k hab z] at hpde; dsimp only [Gz, Dz, D2z]; linear_combination hpde
  have hS : ∀ n : ℤ,
      8 * (a : ℂ) * (n : ℂ) * Dz n - 4 * (b : ℂ) * ((n : ℂ) + 1) * Dz (n + 1) -
        4 * (b : ℂ) * ((n : ℂ) - 1) * Dz (n - 1) + 12 * (n : ℂ) * Gz n +
        (b : ℂ) * ((k ^ 2 : ℝ) : ℂ) * (Gz (n + 1) - Gz (n - 1)) = 0 := fun n ↦ by
    have hp1 := hP (n + 1); have hm1 := hP (n - 1); have hr1_0 := hR1 n
    have hr2_0 := hR2 n; have hr2_p := hR2 (n + 1); have hr2_m := hR2 (n - 1)
    rw [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring] at hp1 hr2_p
    rw [show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring] at hm1 hr2_m
    push_cast at hp1 hm1 hr2_0 hr2_p hr2_m hr1_0 ⊢
    linear_combination (b : ℂ) * hp1 - (b : ℂ) * hm1 - 4 * (a : ℂ) * hr2_0 +
      2 * (b : ℂ) * hr2_p + 2 * (b : ℂ) * hr2_m - 6 * hr1_0
  let mz : ℤ := (m : ℤ)
  have hs_p := hS (mz + 1); have hs_m := hS (mz - 1)
  have hr1_0 := hR1 mz; have hr1_p := hR1 (mz + 1); have hr1_m := hR1 (mz - 1)
  rw [show mz + 1 + 1 = mz + 2 by ring, show mz + 1 - 1 = mz by ring] at hs_p hr1_p
  rw [show mz - 1 + 1 = mz by ring, show mz - 1 - 1 = mz - 2 by ring] at hs_m hr1_m
  have hpoly : (16 * (a : ℂ) * (m : ℂ) * ((m : ℂ) ^ 2 - 1) -
        2 * (m : ℂ) * ((k ^ 2 : ℝ) : ℂ) * (b : ℂ) ^ 2) * Gz mz -
      4 * (b : ℂ) * ((m : ℂ) ^ 2 - 1) * (2 * (m : ℂ) + 1) * Gz (mz + 1) -
      4 * (b : ℂ) * ((m : ℂ) ^ 2 - 1) * (2 * (m : ℂ) - 1) * Gz (mz - 1) +
      ((k ^ 2 : ℝ) : ℂ) * (b : ℂ) ^ 2 * ((m : ℂ) - 1) * Gz (mz + 2) +
      ((k ^ 2 : ℝ) : ℂ) * (b : ℂ) ^ 2 * ((m : ℂ) + 1) * Gz (mz - 2) = 0 := by
    dsimp only [mz] at hs_p hs_m hr1_0 hr1_p hr1_m ⊢
    push_cast at hs_p hs_m hr1_0 hr1_p hr1_m ⊢
    linear_combination (b : ℂ) * ((m : ℂ) - 1) * hs_p - (b : ℂ) * ((m : ℂ) + 1) * hs_m -
      8 * (a : ℂ) * ((m : ℂ) ^ 2 - 1) * hr1_0 +
      4 * (b : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) + 2) * hr1_p +
      4 * (b : ℂ) * ((m : ℂ) + 1) * ((m : ℂ) - 2) * hr1_m
  dsimp only [Gz, mz] at hpoly
  rw [Int.natAbs_natCast, show ((m : ℤ) + 1).natAbs = m + 1 by omega,
    show ((m : ℤ) - 1).natAbs = m - 1 by omega, show ((m : ℤ) + 2).natAbs = m + 2 by omega,
    show ((m : ℤ) - 2).natAbs = m - 2 by omega] at hpoly
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_of_abs_lt hab).ne'
  obtain ⟨hm_ne, hmp1_ne, hmm1_ne, hmsq_ne⟩ := mode_ne_zero hm
  let den : ℂ := 16 * (a : ℂ) * (m : ℂ) * ((m : ℂ) ^ 2 - 1)
  have hden : den ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hm_ne) hmsq_ne
  have hc0 : den * recurCoeffZero k a b m = den - 2 * (m : ℂ) * (k : ℂ) ^ 2 * (b : ℂ) ^ 2 := by
    rw [recurCoeffZero_def]; dsimp only [den]; push_cast; field_simp [ha_ne, hmsq_ne]; ring
  have hcp1 : den * recurCoeffPosOne a b m =
      -4 * (b : ℂ) * ((m : ℂ) ^ 2 - 1) * (2 * (m : ℂ) + 1) := by
    rw [recurCoeffPosOne_def]; dsimp only [den]; push_cast; field_simp [ha_ne, hm_ne]; ring
  have hcm1 : den * recurCoeffNegOne a b m =
      -4 * (b : ℂ) * ((m : ℂ) ^ 2 - 1) * (2 * (m : ℂ) - 1) := by
    rw [recurCoeffNegOne_def]; dsimp only [den]; push_cast; field_simp [ha_ne, hm_ne]; ring
  have hcp2 : den * recurCoeffPosTwo k a b m = (k : ℂ) ^ 2 * (b : ℂ) ^ 2 * ((m : ℂ) - 1) := by
    rw [recurCoeffPosTwo_def]; dsimp only [den]; push_cast; field_simp [ha_ne, hm_ne, hmp1_ne]; ring
  have hcm2 : den * recurCoeffNegTwo k a b m = (k : ℂ) ^ 2 * (b : ℂ) ^ 2 * ((m : ℂ) + 1) := by
    rw [recurCoeffNegTwo_def]; dsimp only [den]; push_cast; field_simp [ha_ne, hm_ne, hmm1_ne]; ring
  push_cast at hpoly; apply mul_left_cancel₀ hden
  dsimp only [den] at hc0 hcp1 hcm1 hcp2 hcm2 ⊢
  linear_combination hpoly + hc0 * modalGreenAB k m a b +
    hcp1 * modalGreenAB k (m + 1) a b + hcm1 * modalGreenAB k (m - 1) a b +
    hcp2 * modalGreenAB k (m + 2) a b + hcm2 * modalGreenAB k (m - 2) a b

/-- Dimensionless five-term recurrence for `modalGreenDimless` when $|\alpha| < 1$ and $m \ge 2$. -/
theorem modalGreenDimless_fiveTerm_recurrence (α κ : ℝ) {m : ℕ} (hm : 2 ≤ m) (hα : |α| < 1) :
    recurCoeffZero κ 1 α m * modalGreenDimless α κ m +
      recurCoeffPosOne 1 α m * modalGreenDimless α κ (m + 1) +
      recurCoeffNegOne 1 α m * modalGreenDimless α κ (m - 1) +
      recurCoeffPosTwo κ 1 α m * modalGreenDimless α κ (m + 2) +
      recurCoeffNegTwo κ 1 α m * modalGreenDimless α κ (m - 2) = 0 := by
  have heq : ∀ n : ℕ, modalGreenDimless α κ n = modalGreenAB κ n 1 α :=
    fun n ↦ by rw [modalGreenDimless_def, modalGreenAB_def]
  simp_rw [heq]; exact modalGreenAB_fiveTerm_recurrence κ hm hα

/-- Homogeneous five-term recurrence for cylindrical `modalGreen` when $r, r' \ge 0$,
$(r, z) \neq (r', z')$, and $m \ge 2$. -/
theorem modalGreen_fiveTerm_recurrence (k : ℝ) {m : ℕ} (hm : 2 ≤ m) {r z r' z' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hsep : (r, z) ≠ (r', z')) :
    let a := refRadius r z r' z' ^ 2
    let b := 2 * r * r'
    recurCoeffZero k a b m * modalGreen k (m : ℤ) r z r' z' +
      recurCoeffPosOne a b m * modalGreen k ((m : ℤ) + 1) r z r' z' +
      recurCoeffNegOne a b m * modalGreen k ((m : ℤ) - 1) r z r' z' +
      recurCoeffPosTwo k a b m * modalGreen k ((m : ℤ) + 2) r z r' z' +
      recurCoeffNegTwo k a b m * modalGreen k ((m : ℤ) - 2) r z r' z' = 0 := by
  dsimp only
  rw [refRadius_sq, modalGreen_eq_modalGreenAB k (m : ℤ) hr hr' hsep,
    modalGreen_eq_modalGreenAB k ((m : ℤ) + 1) hr hr' hsep,
    modalGreen_eq_modalGreenAB k ((m : ℤ) - 1) hr hr' hsep,
    modalGreen_eq_modalGreenAB k ((m : ℤ) + 2) hr hr' hsep,
    modalGreen_eq_modalGreenAB k ((m : ℤ) - 2) hr hr' hsep]
  simp only [Int.natAbs_natCast, show ((m : ℤ) + 1).natAbs = m + 1 by omega,
    show ((m : ℤ) - 1).natAbs = m - 1 by omega, show ((m : ℤ) + 2).natAbs = m + 2 by omega,
    show ((m : ℤ) - 2).natAbs = m - 2 by omega]
  exact modalGreenAB_fiveTerm_recurrence k hm (abs_two_mul_lt_refRadius_sq hr hr' hsep)

/-- Forced five-term recurrence for $\frac{\partial G_m}{\partial a}$: for all $|b| < a$ and
$m \ge 2$, $c_0^m \frac{\partial G_m}{\partial a} + c_{+1}^m \frac{\partial G_{m+1}}{\partial a} +
c_{-1}^m \frac{\partial G_{m-1}}{\partial a} + c_{+2}^m \frac{\partial G_{m+2}}{\partial a} +
c_{-2}^m \frac{\partial G_{m-2}}{\partial a} = -\frac{G_m}{a}$. -/
theorem modalGreenABDa_fiveTerm_recurrence (k : ℝ) {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (hab : |b| < a) :
    recurCoeffZero k a b m * modalGreenABDa k m a b +
      recurCoeffPosOne a b m * modalGreenABDa k (m + 1) a b +
      recurCoeffNegOne a b m * modalGreenABDa k (m - 1) a b +
      recurCoeffPosTwo k a b m * modalGreenABDa k (m + 2) a b +
      recurCoeffNegTwo k a b m * modalGreenABDa k (m - 2) a b =
      -modalGreenAB k m a b / (a : ℂ) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_of_abs_lt hab).ne'
  obtain ⟨hm_ne, hmp1_ne, hmm1_ne, hmsq_ne⟩ := mode_ne_zero hm
  let F : ℝ → ℂ := fun x ↦ ((x : ℂ) - (a : ℂ)) * modalGreenAB k m x b + (a : ℂ) *
    (recurCoeffZero k a b m * modalGreenAB k m x b +
      recurCoeffPosOne a b m * modalGreenAB k (m + 1) x b +
      recurCoeffNegOne a b m * modalGreenAB k (m - 1) x b +
      recurCoeffPosTwo k a b m * modalGreenAB k (m + 2) x b +
      recurCoeffNegTwo k a b m * modalGreenAB k (m - 2) x b)
  have hF_zero : F =ᶠ[𝓝 a] fun _ ↦ (0 : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hab] with x hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_of_abs_lt hx).ne'
    have hc0 : (x : ℂ) * recurCoeffZero k x b m =
        ((x : ℂ) - (a : ℂ)) + (a : ℂ) * recurCoeffZero k a b m := by
      rw [recurCoeffZero_def, recurCoeffZero_def]; push_cast; field_simp [hx_ne, ha_ne, hmsq_ne]
      ring
    have hcp1 : (x : ℂ) * recurCoeffPosOne x b m = (a : ℂ) * recurCoeffPosOne a b m := by
      rw [recurCoeffPosOne_def, recurCoeffPosOne_def]; push_cast; field_simp [hx_ne, ha_ne, hm_ne]
    have hcm1 : (x : ℂ) * recurCoeffNegOne x b m = (a : ℂ) * recurCoeffNegOne a b m := by
      rw [recurCoeffNegOne_def, recurCoeffNegOne_def]; push_cast; field_simp [hx_ne, ha_ne, hm_ne]
    have hcp2 : (x : ℂ) * recurCoeffPosTwo k x b m = (a : ℂ) * recurCoeffPosTwo k a b m := by
      rw [recurCoeffPosTwo_def, recurCoeffPosTwo_def]; push_cast
      field_simp [hx_ne, ha_ne, hm_ne, hmp1_ne]
    have hcm2 : (x : ℂ) * recurCoeffNegTwo k x b m = (a : ℂ) * recurCoeffNegTwo k a b m := by
      rw [recurCoeffNegTwo_def, recurCoeffNegTwo_def]; push_cast
      field_simp [hx_ne, ha_ne, hm_ne, hmm1_ne]
    have h5 := modalGreenAB_fiveTerm_recurrence k hm hx; dsimp only [F]
    linear_combination (x : ℂ) * h5 - hc0 * modalGreenAB k m x b -
      hcp1 * modalGreenAB k (m + 1) x b - hcm1 * modalGreenAB k (m - 1) x b -
      hcp2 * modalGreenAB k (m + 2) x b - hcm2 * modalGreenAB k (m - 2) x b
  have hxa : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - (a : ℂ)) (1 : ℂ) a := by
    simpa using ((hasDerivAt_id a).ofReal_comp).sub_const (a : ℂ)
  have hF_deriv := (hxa.fun_mul (hasDerivAt_modalGreenAB_a k m hab)).fun_add
    (((((((hasDerivAt_modalGreenAB_a k m hab).const_mul (recurCoeffZero k a b m)).fun_add
      ((hasDerivAt_modalGreenAB_a k (m + 1) hab).const_mul (recurCoeffPosOne a b m))).fun_add
      ((hasDerivAt_modalGreenAB_a k (m - 1) hab).const_mul (recurCoeffNegOne a b m))).fun_add
      ((hasDerivAt_modalGreenAB_a k (m + 2) hab).const_mul (recurCoeffPosTwo k a b m))).fun_add
      ((hasDerivAt_modalGreenAB_a k (m - 2) hab).const_mul
        (recurCoeffNegTwo k a b m))).const_mul (a : ℂ))
  have heq0 := hF_deriv.unique ((hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq hF_zero)
  apply mul_left_cancel₀ ha_ne
  rw [mul_div_cancel₀ _ ha_ne]; linear_combination heq0

/-- Pentadiagonal linear system satisfied by the interior modes `i ↦ modalGreenAB k (i.val + 2) a b`
for $|b| < a$ and any truncation mode $M \in \mathbb{N}$. -/
theorem pentaMatrix_mulVec_modalGreenAB (k : ℝ) {a b : ℝ} (hab : |b| < a) (M : ℕ) :
    pentaMatrix k a b M *ᵥ (fun i ↦ modalGreenAB k (i.val + 2) a b) =
      pentaRHS k a b M (modalGreenAB k 0 a b) (modalGreenAB k 1 a b)
        (modalGreenAB k (M - 1) a b) (modalGreenAB k M a b) :=
  (pentaMatrix_mulVec_eq_pentaRHS_iff k a b M (fun m ↦ modalGreenAB k m a b)).mpr
    fun _ hm _ ↦ modalGreenAB_fiveTerm_recurrence k hm hab

/-- Exact inverse recovery of interior `modalGreenAB` modes whenever `pentaMatrix k a b M` is
invertible and $|b| < a$. -/
theorem inv_mulVec_pentaRHS_modalGreenAB {k a b : ℝ} {M : ℕ} (hab : |b| < a)
    (hunit : IsUnit (pentaMatrix k a b M)) :
    (pentaMatrix k a b M)⁻¹ *ᵥ
        pentaRHS k a b M (modalGreenAB k 0 a b) (modalGreenAB k 1 a b)
          (modalGreenAB k (M - 1) a b) (modalGreenAB k M a b) =
      fun i ↦ modalGreenAB k (i.val + 2) a b :=
  inv_mulVec_pentaRHS_eq hunit (fun m ↦ modalGreenAB k m a b)
    fun _ hm _ ↦ modalGreenAB_fiveTerm_recurrence k hm hab

/-- Forced pentadiagonal linear system satisfied by the interior derivative modes
`i ↦ modalGreenABDa k (i.val + 2) a b` for $|b| < a$ and any truncation mode $M \in \mathbb{N}$. -/
theorem pentaMatrix_mulVec_modalGreenABDa (k : ℝ) {a b : ℝ} (hab : |b| < a) (M : ℕ) :
    pentaMatrix k a b M *ᵥ (fun i ↦ modalGreenABDa k (i.val + 2) a b) =
      pentaRHSForced k a b M (modalGreenABDa k 0 a b) (modalGreenABDa k 1 a b)
        (modalGreenABDa k (M - 1) a b) (modalGreenABDa k M a b)
        (fun m ↦ -modalGreenAB k m a b / (a : ℂ)) :=
  (pentaMatrix_mulVec_eq_pentaRHSForced_iff k a b M (fun m ↦ modalGreenABDa k m a b)
    (fun m ↦ -modalGreenAB k m a b / (a : ℂ))).mpr
    fun _ hm _ ↦ modalGreenABDa_fiveTerm_recurrence k hm hab

/-- Exact inverse recovery of interior `modalGreenABDa` modes whenever `pentaMatrix k a b M` is
invertible and $|b| < a$. -/
theorem inv_mulVec_pentaRHSForced_modalGreenABDa {k a b : ℝ} {M : ℕ} (hab : |b| < a)
    (hunit : IsUnit (pentaMatrix k a b M)) :
    (pentaMatrix k a b M)⁻¹ *ᵥ
        pentaRHSForced k a b M (modalGreenABDa k 0 a b) (modalGreenABDa k 1 a b)
          (modalGreenABDa k (M - 1) a b) (modalGreenABDa k M a b)
          (fun m ↦ -modalGreenAB k m a b / (a : ℂ)) =
      fun i ↦ modalGreenABDa k (i.val + 2) a b :=
  inv_mulVec_pentaRHSForced_eq hunit (fun m ↦ modalGreenABDa k m a b)
    (fun m ↦ -modalGreenAB k m a b / (a : ℂ))
    fun _ hm _ ↦ modalGreenABDa_fiveTerm_recurrence k hm hab

end Papers.arxiv_2605_09952
