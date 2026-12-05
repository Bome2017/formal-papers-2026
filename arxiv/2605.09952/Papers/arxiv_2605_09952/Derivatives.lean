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

public import Papers.arxiv_2605_09952.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives of Modal Green's Functions in Cylindrical Coordinates

This module formalizes Section 3.1 and Appendix A of *Fast Evaluation of the Azimuthal Fourier
Modes of the
3D Helmholtz Green's Function and Their Derivatives* (`arXiv:2605.09952`):
1. Auxiliary `(a, b)`-parametrization `modalGreenAB` ($a = R_0^2$, $b = 2rr'$),
   `abs_two_mul_lt_refRadius_sq`, and `modalGreen_eq_modalGreenAB`.
2. Derivative integrals (`modalGreenABDa`, `modalGreenABDb`, `modalGreenABDaAddDb`,
   `modalGreenABD2a`, `modalGreenABDab`, `modalGreenABD2b`, `modalGreenABD2aAddDab`,
   `modalGreenABDabAddD2b`) and linearity identities on `|b| < a`.
3. Differentiation under the integral sign (`hasFDerivAt_modalGreenAB`,
   `hasDerivAt_modalGreenAB_a`, `hasDerivAt_modalGreenAB_b`, `hasDerivAt_modalGreenABDa_a`,
   `hasDerivAt_modalGreenABDa_b`, `hasDerivAt_modalGreenABDb_a`, `hasDerivAt_modalGreenABDb_b`,
   `hasDerivAt_modalGreenABDaAddDb_a`) and `C²` regularity `contDiffOn_modalGreenAB`.
4. Cylindrical assembly helpers (`cylFirstDerivR`..`cylSecondDerivZ'Z'`) and all 14 first- and
   second-order partial derivatives (`HasDerivAt` and `deriv`) of `modalGreen` in both naive and
   cancellation-free Appendix A forms.

## Main declarations

* `Papers.arxiv_2605_09952.modalGreenAB`,
  `Papers.arxiv_2605_09952.abs_two_mul_lt_refRadius_sq`,
  `Papers.arxiv_2605_09952.modalGreen_eq_modalGreenAB`
* `Papers.arxiv_2605_09952.modalGreenABDa`, `Papers.arxiv_2605_09952.modalGreenABDb`,
  `Papers.arxiv_2605_09952.modalGreenABDaAddDb`, `Papers.arxiv_2605_09952.modalGreenABD2a`,
  `Papers.arxiv_2605_09952.modalGreenABDab`, `Papers.arxiv_2605_09952.modalGreenABD2b`,
  `Papers.arxiv_2605_09952.modalGreenABD2aAddDab`,
  `Papers.arxiv_2605_09952.modalGreenABDabAddD2b`
* `Papers.arxiv_2605_09952.contDiffOn_modalGreenAB`,
  `Papers.arxiv_2605_09952.hasDerivAt_modalGreenAB*`,
  `Papers.arxiv_2605_09952.hasDerivAt_modalGreen_comp`
* `Papers.arxiv_2605_09952.cylFirstDerivR`..`Papers.arxiv_2605_09952.cylSecondDerivZ'Z'`,
  `Papers.arxiv_2605_09952.hasDerivAt_modalGreen_r`..
  `Papers.arxiv_2605_09952.deriv_modalGreen_z'z'`

## Source correspondence

`main1.tex`, Section 3.1 and
Appendix A:
* `\label{eq:mgf3}`: `Papers.arxiv_2605_09952.modalGreenAB`,
  `Papers.arxiv_2605_09952.modalGreen_eq_modalGreenAB`,
  `Papers.arxiv_2605_09952.abs_two_mul_lt_refRadius_sq`.
* `\label{eq:dgdr_naive}`, `\label{eq:d2gdr2_naive}`:
  `Papers.arxiv_2605_09952.hasDerivAt_modalGreen_r_naive`,
  `Papers.arxiv_2605_09952.deriv_modalGreen_r_naive`,
  `Papers.arxiv_2605_09952.hasDerivAt_modalGreen_rr_naive`,
  `Papers.arxiv_2605_09952.deriv_modalGreen_rr_naive`.
* `\label{eq:ab_derivs_needed}`, `\label{eq:dgda}`..`\label{eq:d2gda2pab}`,
  `\label{eq:recquants}`: `modalGreenABDa`..
  `Papers.arxiv_2605_09952.modalGreenABDabAddD2b`, `*_eq`, and `hasDerivAt_modalGreenAB*`.
* `\label{eq:dgdr_stable}`, `\label{sec:appendix_derivatives}`:
  `Papers.arxiv_2605_09952.cylFirstDerivR`..`Papers.arxiv_2605_09952.cylSecondDerivZ'Z'`,
  `Papers.arxiv_2605_09952.hasDerivAt_modalGreen_r`..
  `Papers.arxiv_2605_09952.deriv_modalGreen_z'z'`, and `cyl*_eq_naive` identities.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology Real Interval

namespace Papers.arxiv_2605_09952

/-! ### Auxiliary `(a, b)` parametrization -/

/-- The modal Green's function in the auxiliary `(a, b)` parametrization ($a = R_0^2$,
$b = 2rr'$). -/
noncomputable def modalGreenAB (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
    (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (a - b * Real.cos θ) : ℂ)) /
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) * (Real.cos ((m : ℝ) * θ) : ℂ)

/-- Explicit formula for `modalGreenAB`. -/
theorem modalGreenAB_def (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenAB k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (a - b * Real.cos θ) : ℂ)) /
        (Real.sqrt (a - b * Real.cos θ) : ℂ)) * (Real.cos ((m : ℝ) * θ) : ℂ) := by rfl

private lemma sub_mul_cos_pos {a b : ℝ} (hab : |b| < a) (θ : ℝ) :
    0 < a - b * Real.cos θ := by
  have h1 : |b * Real.cos θ| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one θ)
  linarith [(abs_le.mp h1).2]

private lemma isOpen_abs_snd_lt_fst : IsOpen {p : ℝ × ℝ | |p.2| < p.1} :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst

/-- Strict inequality `|2 * r * r'| < r² + r'² + (z - z')²` when `r, r' ≥ 0` and
`(r, z) ≠ (r', z')`. -/
theorem abs_two_mul_lt_refRadius_sq {r z r' z' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hsep : (r, z) ≠ (r', z')) : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2 := by
  have hlt := singularityParam_lt_one hsep
  have hR2 : 0 < r ^ 2 + r' ^ 2 + (z - z') ^ 2 := by
    rw [← refRadius_sq]; exact sq_pos_of_pos (refRadius_pos (Or.inl hsep))
  rw [singularityParam_def, refRadius_sq, div_lt_one hR2] at hlt
  rwa [abs_of_nonneg (by positivity)]

/-- Equivalence between `modalGreen` and `modalGreenAB` on the open locus
`|2 * r * r'| < r² + r'² + (z - z')²`. -/
theorem modalGreen_eq_modalGreenAB_of_abs_lt (k : ℝ) (m : ℤ) {r z r' z' : ℝ}
    (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    modalGreen k m r z r' z' =
      modalGreenAB k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') := by
  let a : ℝ := r ^ 2 + r' ^ 2 + (z - z') ^ 2
  let b : ℝ := 2 * r * r'
  let F : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (a - b * Real.cos θ) : ℂ)) /
      (Real.sqrt (a - b * Real.cos θ) : ℂ)
  have hFcont : Continuous F := by
    refine Continuous.div (Continuous.cexp ?_) ?_ fun θ ↦
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_mul_cos_pos hab θ)).ne'
    · exact continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sqrt)
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sqrt
  have hcos_int : modalGreen k m r z r' z' = ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) := by
    rw [modalGreen_eq_cylindricalIntegral]; congr 1
    have hsplit : (fun θ : ℝ ↦ F θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) =
        fun θ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ) -
          Complex.I * (F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) := by
      ext θ
      have harg : -Complex.I * (m : ℂ) * (θ : ℂ) =
          (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have hexp : Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
          (Real.cos ((m : ℝ) * θ) : ℂ) - Complex.I * (Real.sin ((m : ℝ) * θ) : ℂ) := by
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul,
          Real.cos_neg, Real.sin_neg]; push_cast; ring
      rw [hexp]; ring
    have hc1 : Continuous fun θ : ℝ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ) :=
      hFcont.mul (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hc2 : Continuous fun θ : ℝ ↦ Complex.I * (F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) :=
      continuous_const.mul (hFcont.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
    rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)]
    have hodd : ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ) = 0 := by
      have hc := intervalIntegral.integral_comp_neg
        (f := fun θ : ℝ ↦ F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg] at hc
      have hneg : ∀ θ : ℝ, F (-θ) * (Real.sin ((m : ℝ) * (-θ)) : ℂ) =
          -(F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) := fun θ ↦ by simp [F, Real.cos_neg, Real.sin_neg]
      have hi : ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ) =
          -(∫ θ in (-Real.pi)..Real.pi, F θ * (Real.sin ((m : ℝ) * θ) : ℂ)) :=
        hc.symm.trans ((intervalIntegral.integral_congr fun θ _ ↦ hneg θ).trans
          intervalIntegral.integral_neg)
      linear_combination (1 / 2 : ℂ) * hi
    rw [intervalIntegral.integral_const_mul, hodd, mul_zero, sub_zero]
  have heven : ∫ θ in (-Real.pi)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) := by
    have hFcos : Continuous fun θ : ℝ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ) :=
      hFcont.mul (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := -Real.pi) (b := 0)
      (c := Real.pi) (μ := volume) (hFcos.intervalIntegrable _ _) (hFcos.intervalIntegrable _ _)
    have hleft : ∫ θ in (-Real.pi)..(0 : ℝ), F θ * (Real.cos ((m : ℝ) * θ) : ℂ) =
        ∫ θ in (0 : ℝ)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) := by
      have hc := intervalIntegral.integral_comp_neg
        (f := fun θ : ℝ ↦ F θ * (Real.cos ((m : ℝ) * θ) : ℂ)) (a := -Real.pi) (b := 0)
      simp only [neg_zero, neg_neg] at hc
      exact (intervalIntegral.integral_congr fun θ _ ↦ by simp [F, Real.cos_neg]).symm.trans hc
    rw [← hsplit, hleft, two_mul]
  have hnat : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := fun θ ↦ by
    rcases Int.natAbs_eq m with hm | hm <;> rw [hm] <;> simp [Real.cos_neg]
  rw [hcos_int, heven, modalGreenAB_def, (intervalIntegral.integral_congr fun θ _ ↦ by rw [hnat θ])]
  have hcoef : ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * 2 = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp; norm_num
  rw [← mul_assoc, hcoef]

/-- Equivalence between `modalGreen` and `modalGreenAB` for cylindrical coordinates `r, r' ≥ 0`
with `(r, z) ≠ (r', z')`. -/
theorem modalGreen_eq_modalGreenAB (k : ℝ) (m : ℤ) {r z r' z' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hsep : (r, z) ≠ (r', z')) :
    modalGreen k m r z r' z' =
      modalGreenAB k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') :=
  modalGreen_eq_modalGreenAB_of_abs_lt k m (abs_two_mul_lt_refRadius_sq hr hr' hsep)

/-! ### `(a, b)`-derivative integral definitions and linearity identities -/

/-- First partial derivative integral with respect to `a`: $\frac{\partial G_m}{\partial a}$. -/
noncomputable def modalGreenABDa (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (Complex.I *
    (k : ℂ) - 1 / (Real.sqrt (a - b * Real.cos θ) : ℂ)) * (Real.cos ((m : ℝ) * θ) : ℂ)

/-- Explicit formula for `modalGreenABDa`. -/
theorem modalGreenABDa_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABDa k m a b =
    ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (Complex.I *
      (k : ℂ) - 1 / (Real.sqrt (a - b * Real.cos θ) : ℂ)) * (Real.cos ((m : ℝ) * θ) : ℂ) := by
  rfl

/-- First partial derivative integral with respect to `b`: $\frac{\partial G_m}{\partial b}$. -/
noncomputable def modalGreenABDb (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  -(((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (Complex.I *
    (k : ℂ) - 1 / (Real.sqrt (a - b * Real.cos θ) : ℂ)) * (Real.cos θ : ℂ) *
    (Real.cos ((m : ℝ) * θ) : ℂ))

/-- Explicit formula for `modalGreenABDb`. -/
theorem modalGreenABDb_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABDb k m a b =
    -(((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (Complex.I *
      (k : ℂ) - 1 / (Real.sqrt (a - b * Real.cos θ) : ℂ)) * (Real.cos θ : ℂ) *
      (Real.cos ((m : ℝ) * θ) : ℂ)) := by rfl

/-- Cancellation-free combined first derivative integral
$\frac{\partial G_m}{\partial a} + \frac{\partial G_m}{\partial b}$. -/
noncomputable def modalGreenABDaAddDb (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (Complex.I *
    (k : ℂ) - 1 / (Real.sqrt (a - b * Real.cos θ) : ℂ)) * ((1 - Real.cos θ : ℝ) : ℂ) *
    (Real.cos ((m : ℝ) * θ) : ℂ)

/-- Explicit formula for `modalGreenABDaAddDb`. -/
theorem modalGreenABDaAddDb_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABDaAddDb k m a b =
    ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (Complex.I *
      (k : ℂ) - 1 / (Real.sqrt (a - b * Real.cos θ) : ℂ)) * ((1 - Real.cos θ : ℝ) : ℂ) *
      (Real.cos ((m : ℝ) * θ) : ℂ) := by rfl

/-- Second partial derivative integral $\frac{\partial^2 G_m}{\partial a^2}$. -/
noncomputable def modalGreenABD2a (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
    ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
    (Real.cos ((m : ℝ) * θ) : ℂ)

/-- Explicit formula for `modalGreenABD2a`. -/
theorem modalGreenABD2a_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABD2a k m a b =
    ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
      ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
      (Real.cos ((m : ℝ) * θ) : ℂ) := by rfl

/-- Mixed second partial derivative integral $\frac{\partial^2 G_m}{\partial a \partial b}$. -/
noncomputable def modalGreenABDab (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  -(((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
    ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
    (Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ))

/-- Explicit formula for `modalGreenABDab`. -/
theorem modalGreenABDab_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABDab k m a b =
    -(((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
      ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
      (Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) := by rfl

/-- Second partial derivative integral $\frac{\partial^2 G_m}{\partial b^2}$. -/
noncomputable def modalGreenABD2b (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
    ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
    (Real.cos θ : ℂ) ^ 2 * (Real.cos ((m : ℝ) * θ) : ℂ)

/-- Explicit formula for `modalGreenABD2b`. -/
theorem modalGreenABD2b_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABD2b k m a b =
    ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
      ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
      (Real.cos θ : ℂ) ^ 2 * (Real.cos ((m : ℝ) * θ) : ℂ) := by rfl

/-- Cancellation-free combined second derivative integral
$\frac{\partial^2 G_m}{\partial a^2} + \frac{\partial^2 G_m}{\partial a \partial b}$. -/
noncomputable def modalGreenABD2aAddDab (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
    ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
    ((1 - Real.cos θ : ℝ) : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)

/-- Explicit formula for `modalGreenABD2aAddDab`. -/
theorem modalGreenABD2aAddDab_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABD2aAddDab k m a b =
    ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
      ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
      ((1 - Real.cos θ : ℝ) : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ) := by rfl

/-- Cancellation-free combined second derivative integral
$\frac{\partial^2 G_m}{\partial a \partial b} + \frac{\partial^2 G_m}{\partial b^2}$. -/
noncomputable def modalGreenABDabAddD2b (k : ℝ) (m : ℕ) (a b : ℝ) : ℂ :=
  -(((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
    (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
    ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
    ((1 - Real.cos θ : ℝ) : ℂ) * (Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ))

/-- Explicit formula for `modalGreenABDabAddD2b`. -/
theorem modalGreenABDabAddD2b_def (k : ℝ) (m : ℕ) (a b : ℝ) : modalGreenABDabAddD2b k m a b =
    -(((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) / ((a - b * Real.cos θ : ℝ) : ℂ)) * (-((k : ℂ) ^ 2 /
      (Real.sqrt (a - b * Real.cos θ) : ℂ)) - (3 * Complex.I * (k : ℂ)) /
      ((a - b * Real.cos θ : ℝ) : ℂ) + 3 / (Real.sqrt (a - b * Real.cos θ) : ℂ) ^ 3) *
      ((1 - Real.cos θ : ℝ) : ℂ) * (Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) := by rfl

private noncomputable def kernel0 (k w : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) / (Real.sqrt w : ℂ)

private noncomputable def kernel1 (k w : ℝ) : ℂ :=
  ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) / (w : ℂ))) *
    (Complex.I * (k : ℂ) - 1 / (Real.sqrt w : ℂ))

private noncomputable def kernel2 (k w : ℝ) : ℂ :=
  ((4 : ℂ)⁻¹ * (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) / (w : ℂ))) *
    (-((k : ℂ) ^ 2 / (Real.sqrt w : ℂ)) - (3 * Complex.I * (k : ℂ)) / (w : ℂ) +
      3 / (Real.sqrt w : ℂ) ^ 3)

private lemma sqrt_ofReal_ne_zero {w : ℝ} (hw : 0 < w) : (Real.sqrt w : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'

private lemma contDiffOn_cdiv {f g : ℝ → ℂ} {s : Set ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (hg : ContDiffOn ℝ ⊤ g s) (h₀ : ∀ x ∈ s, g x ≠ 0) :
    ContDiffOn ℝ ⊤ (fun x ↦ f x / g x) s := by
  have hinv : ContDiffOn ℝ ⊤ (fun x ↦ (g x)⁻¹) s := fun x hx ↦ (hg x hx).fun_inv (h₀ x hx)
  exact (hf.mul hinv).congr fun _ _ ↦ div_eq_mul_inv _ _

private lemma contDiffOn_ofReal_sqrt_Ioi :
    ContDiffOn ℝ ⊤ (fun w : ℝ ↦ (Real.sqrt w : ℂ)) (Ioi (0 : ℝ)) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn fun _ hw ↦
    (Real.contDiffAt_sqrt (ne_of_gt hw)).contDiffWithinAt

private lemma contDiffOn_exp_sqrt_Ioi (k : ℝ) :
    ContDiffOn ℝ ⊤ (fun w : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)))
      (Ioi (0 : ℝ)) :=
  ((contDiffOn_const (𝕜 := ℝ)).mul contDiffOn_ofReal_sqrt_Ioi).cexp

private lemma contDiffOn_kernel0 (k : ℝ) : ContDiffOn ℝ ⊤ (kernel0 k) (Ioi (0 : ℝ)) :=
  contDiffOn_cdiv (contDiffOn_exp_sqrt_Ioi k) contDiffOn_ofReal_sqrt_Ioi
    fun _ hw ↦ sqrt_ofReal_ne_zero hw

private lemma contDiffOn_kernel1 (k : ℝ) : ContDiffOn ℝ ⊤ (kernel1 k) (Ioi (0 : ℝ)) := by
  have hofReal : ContDiffOn ℝ ⊤ (fun w : ℝ ↦ (w : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.contDiffOn
  have hc : ∀ c : ℂ, ContDiffOn ℝ ⊤ (fun _ : ℝ ↦ c) (Ioi (0 : ℝ)) := fun _ ↦ contDiffOn_const
  refine ((hc _).mul (contDiffOn_cdiv (contDiffOn_exp_sqrt_Ioi k) hofReal
    fun _ hw ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hw))).mul ?_
  exact (hc _).sub (contDiffOn_cdiv (hc _) contDiffOn_ofReal_sqrt_Ioi
    fun _ hw ↦ sqrt_ofReal_ne_zero hw)

private lemma contDiffOn_kernel2 (k : ℝ) : ContDiffOn ℝ ⊤ (kernel2 k) (Ioi (0 : ℝ)) := by
  have hofReal : ContDiffOn ℝ ⊤ (fun w : ℝ ↦ (w : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.contDiffOn
  have hc : ∀ c : ℂ, ContDiffOn ℝ ⊤ (fun _ : ℝ ↦ c) (Ioi (0 : ℝ)) := fun _ ↦ contDiffOn_const
  refine ((hc _).mul (contDiffOn_cdiv (contDiffOn_exp_sqrt_Ioi k) hofReal
    fun _ hw ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hw))).mul ?_
  refine (((contDiffOn_cdiv (hc _) contDiffOn_ofReal_sqrt_Ioi
    fun _ hw ↦ sqrt_ofReal_ne_zero hw).neg).sub
    (contDiffOn_cdiv (hc _) hofReal fun _ hw ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hw))).add ?_
  exact contDiffOn_cdiv (hc _) (contDiffOn_ofReal_sqrt_Ioi.pow 3)
    fun _ hw ↦ pow_ne_zero 3 (sqrt_ofReal_ne_zero hw)

private lemma continuous_abKernel {G : ℝ → ℂ} (hG : ContinuousOn G (Ioi (0 : ℝ)))
    {a b : ℝ} (hab : |b| < a) : Continuous fun θ : ℝ ↦ G (a - b * Real.cos θ) :=
  hG.comp_continuous (continuous_const.sub (continuous_const.mul Real.continuous_cos))
    (sub_mul_cos_pos hab)

private lemma inv_eight_pi_sq :
    ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp; norm_num

private lemma inv_sixteen_pi_sq :
    ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (4 : ℂ)⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp; norm_num

private lemma scale_eight_pi_sq {f g : ℝ → ℂ} (h : ∀ θ : ℝ, (2 : ℂ)⁻¹ * f θ = g θ) :
    ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f θ =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  rw [inv_eight_pi_sq, mul_assoc]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ h θ

private lemma scale_sixteen_pi_sq {f g : ℝ → ℂ} (h : ∀ θ : ℝ, (4 : ℂ)⁻¹ * f θ = g θ) :
    ((16 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f θ =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  rw [inv_sixteen_pi_sq, mul_assoc]; congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ h θ

private lemma modalGreenAB_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenAB k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel0 k (a - b * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ) := by rfl

private lemma modalGreenABDa_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDa k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel1 k (a - b * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ) :=
  scale_eight_pi_sq fun _ ↦ by dsimp only [kernel1]; ring

private lemma modalGreenABDb_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDb k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel1 k (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) := by
  rw [modalGreenABDb_def, ← mul_neg, ← intervalIntegral.integral_neg]
  exact scale_eight_pi_sq fun _ ↦ by dsimp only [kernel1]; ring

private lemma modalGreenABDaAddDb_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDaAddDb k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel1 k (a - b * Real.cos θ) *
        (((1 - Real.cos θ : ℝ) : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) :=
  scale_eight_pi_sq fun _ ↦ by dsimp only [kernel1]; ring

private lemma modalGreenABD2a_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABD2a k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel2 k (a - b * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ) :=
  scale_sixteen_pi_sq fun _ ↦ by dsimp only [kernel2]; ring

private lemma modalGreenABDab_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDab k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel2 k (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) := by
  rw [modalGreenABDab_def, ← mul_neg, ← intervalIntegral.integral_neg]
  exact scale_sixteen_pi_sq fun _ ↦ by dsimp only [kernel2]; ring

private lemma modalGreenABD2b_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABD2b k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel2 k (a - b * Real.cos θ) * ((Real.cos θ : ℂ) ^ 2 * (Real.cos ((m : ℝ) * θ) : ℂ)) :=
  scale_sixteen_pi_sq fun _ ↦ by dsimp only [kernel2]; ring

private lemma modalGreenABD2aAddDab_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABD2aAddDab k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel2 k (a - b * Real.cos θ) *
        (((1 - Real.cos θ : ℝ) : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) :=
  scale_sixteen_pi_sq fun _ ↦ by dsimp only [kernel2]; ring

private lemma modalGreenABDabAddD2b_eq_abIntegral (k : ℝ) (m : ℕ) (a b : ℝ) :
    modalGreenABDabAddD2b k m a b = ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      kernel2 k (a - b * Real.cos θ) *
        (-(((1 - Real.cos θ : ℝ) : ℂ) * (Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ))) := by
  rw [modalGreenABDabAddD2b_def, ← mul_neg, ← intervalIntegral.integral_neg]
  exact scale_sixteen_pi_sq fun _ ↦ by dsimp only [kernel2]; ring

private lemma abIntegral_add_eq {G : ℝ → ℂ} (hG : ContinuousOn G (Ioi (0 : ℝ)))
    {W1 W2 W12 : ℝ → ℂ} (hW1 : Continuous W1) (hW2 : Continuous W2)
    (hsum : ∀ θ : ℝ, W12 θ = W1 θ + W2 θ) {a b : ℝ} (hab : |b| < a) :
    ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, G (a - b * Real.cos θ) * W12 θ =
      (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, G (a - b * Real.cos θ) * W1 θ) +
      (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, G (a - b * Real.cos θ) * W2 θ) := by
  have hGc := continuous_abKernel hG hab
  have hint1 : IntervalIntegrable (fun θ ↦ G (a - b * Real.cos θ) * W1 θ) volume 0 Real.pi :=
    (hGc.mul hW1).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ G (a - b * Real.cos θ) * W2 θ) volume 0 Real.pi :=
    (hGc.mul hW2).intervalIntegrable _ _
  have hcongr : (fun θ : ℝ ↦ G (a - b * Real.cos θ) * W12 θ) =
      fun θ ↦ G (a - b * Real.cos θ) * W1 θ + G (a - b * Real.cos θ) * W2 θ := by
    ext θ; rw [hsum θ]; ring
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, mul_add]

private lemma continuous_cos_mul (m : ℕ) :
    Continuous fun θ : ℝ ↦ (Real.cos ((m : ℝ) * θ) : ℂ) :=
  Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Exact linearity identity
`modalGreenABDaAddDb k m a b = modalGreenABDa k m a b + modalGreenABDb k m a b`
on `|b| < a`. -/
theorem modalGreenABDaAddDb_eq (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    modalGreenABDaAddDb k m a b = modalGreenABDa k m a b + modalGreenABDb k m a b := by
  rw [modalGreenABDaAddDb_eq_abIntegral, modalGreenABDa_eq_abIntegral,
    modalGreenABDb_eq_abIntegral]
  refine abIntegral_add_eq (W1 := fun θ ↦ (Real.cos ((m : ℝ) * θ) : ℂ))
    (W2 := fun θ ↦ -(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ))
    (contDiffOn_kernel1 k).continuousOn (continuous_cos_mul m)
    ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.mul (continuous_cos_mul m))
    (fun θ ↦ by push_cast; ring) hab

/-- Exact linearity identity
`modalGreenABD2aAddDab k m a b = modalGreenABD2a k m a b + modalGreenABDab k m a b`
on `|b| < a`. -/
theorem modalGreenABD2aAddDab_eq (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    modalGreenABD2aAddDab k m a b = modalGreenABD2a k m a b + modalGreenABDab k m a b := by
  rw [modalGreenABD2aAddDab_eq_abIntegral, modalGreenABD2a_eq_abIntegral,
    modalGreenABDab_eq_abIntegral]
  refine abIntegral_add_eq (W1 := fun θ ↦ (Real.cos ((m : ℝ) * θ) : ℂ))
    (W2 := fun θ ↦ -(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ))
    (contDiffOn_kernel2 k).continuousOn (continuous_cos_mul m)
    ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.mul (continuous_cos_mul m))
    (fun θ ↦ by push_cast; ring) hab

/-- Exact linearity identity
`modalGreenABDabAddD2b k m a b = modalGreenABDab k m a b + modalGreenABD2b k m a b`
on `|b| < a`. -/
theorem modalGreenABDabAddD2b_eq (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    modalGreenABDabAddD2b k m a b = modalGreenABDab k m a b + modalGreenABD2b k m a b := by
  rw [modalGreenABDabAddD2b_eq_abIntegral, modalGreenABDab_eq_abIntegral,
    modalGreenABD2b_eq_abIntegral]
  refine abIntegral_add_eq
    (W1 := fun θ ↦ -(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ))
    (W2 := fun θ ↦ (Real.cos θ : ℂ) ^ 2 * (Real.cos ((m : ℝ) * θ) : ℂ))
    (contDiffOn_kernel2 k).continuousOn
    ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.mul (continuous_cos_mul m))
    (((Complex.continuous_ofReal.comp Real.continuous_cos).pow 2).mul (continuous_cos_mul m))
    (fun θ ↦ by push_cast; ring) hab

/-! ### Differentiation under the integral sign and `C²` regularity in `(a, b)` -/

private lemma hasDerivAt_id' (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x

private lemma hasDerivAt_kernel0 (k : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (kernel0 k) (kernel1 k w) w := by
  have hsc : HasDerivAt (fun x : ℝ ↦ (Real.sqrt x : ℂ)) ((1 / (2 * Real.sqrt w) : ℝ) : ℂ) w :=
    (Real.hasDerivAt_sqrt hw.ne').ofReal_comp
  have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt x : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) *
        (Complex.I * (k : ℂ) * ((1 / (2 * Real.sqrt w) : ℝ) : ℂ))) w :=
    (hsc.const_mul (Complex.I * (k : ℂ))).cexp
  have hdiv : HasDerivAt (kernel0 k) _ w := he.fun_div hsc (sqrt_ofReal_ne_zero hw)
  convert hdiv using 1
  have hsq : (Real.sqrt w : ℂ) ^ 2 = (w : ℂ) := by exact_mod_cast Real.sq_sqrt hw.le
  have hs_ne : (Real.sqrt w : ℂ) ≠ 0 := sqrt_ofReal_ne_zero hw
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  dsimp only [kernel1]; push_cast; field_simp [hs_ne, hw_ne]; rw [← hsq]

private lemma hasDerivAt_kernel1 (k : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (kernel1 k) (kernel2 k w) w := by
  have hsc : HasDerivAt (fun x : ℝ ↦ (Real.sqrt x : ℂ)) ((1 / (2 * Real.sqrt w) : ℝ) : ℂ) w :=
    (Real.hasDerivAt_sqrt hw.ne').ofReal_comp
  have hwc : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) w := (hasDerivAt_id' w).ofReal_comp
  have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt x : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt w : ℂ)) *
        (Complex.I * (k : ℂ) * ((1 / (2 * Real.sqrt w) : ℝ) : ℂ))) w :=
    (hsc.const_mul (Complex.I * (k : ℂ))).cexp
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hs_ne : (Real.sqrt w : ℂ) ≠ 0 := sqrt_ofReal_ne_zero hw
  have hq : HasDerivAt (fun x : ℝ ↦ (2 : ℂ)⁻¹ *
      (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt x : ℂ)) / (x : ℂ))) _ w :=
    (he.fun_div hwc hw_ne).const_mul _
  have hr : HasDerivAt (fun x : ℝ ↦ Complex.I * (k : ℂ) - 1 / (Real.sqrt x : ℂ)) _ w :=
    (hasDerivAt_const w (Complex.I * (k : ℂ))).fun_sub
      ((hasDerivAt_const w (1 : ℂ)).fun_div hsc hs_ne)
  have hmul : HasDerivAt (kernel1 k) _ w := hq.fun_mul hr
  convert hmul using 1
  have hsq : (Real.sqrt w : ℂ) ^ 2 = (w : ℂ) := by exact_mod_cast Real.sq_sqrt hw.le
  dsimp only [kernel2]; push_cast; field_simp [hs_ne, hw_ne]; rw [← hsq]; ring_nf
  rw [Complex.I_sq]; ring

private lemma hasFDerivAt_abIntegral {G G' : ℝ → ℂ} {W : ℝ → ℂ}
    (hG_cd : ContDiffOn ℝ 1 G (Ioi 0))
    (hG_deriv : ∀ w, 0 < w → HasDerivAt G (G' w) w)
    (hG'_cont : ContinuousOn G' (Ioi 0))
    (hW_cd : ContDiff ℝ 1 W)
    {a b : ℝ} (hab : |b| < a) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, G (p.1 - p.2 * Real.cos θ) * W θ)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..Real.pi, G' (a - b * Real.cos θ) * W θ) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..Real.pi, G' (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * W θ)))
      (a, b) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| < p.1}
  let arg : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1 - q.1.2 * Real.cos q.2
  have harg_cd : ContDiff ℝ 1 arg :=
    (contDiff_fst.comp contDiff_fst).sub
      ((contDiff_snd.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd))
  have hf_cd : ContDiffOn ℝ 1
      (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) ↦ G (p.1 - p.2 * Real.cos θ) * W θ)
      (U ×ˢ [[0, Real.pi]]) := by
    have hsub : ∀ q ∈ U ×ˢ [[0, Real.pi]], 0 < q.1.1 - q.1.2 * Real.cos q.2 :=
      fun _ hq ↦ sub_mul_cos_pos hq.1 _
    exact (hG_cd.comp harg_cd.contDiffOn hsub).mul (hW_cd.comp contDiff_snd).contDiffOn
  have hF := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (isOpen_abs_snd_lt_fst.mem_nhds (show (a, b) ∈ U from hab)) hf_cd
  have hFmul := hF.const_mul ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹
  let L : ℝ → (ℝ × ℝ →L[ℝ] ℂ) := fun θ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (G' (a - b * Real.cos θ) * W θ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (G' (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * W θ))
  have h_fderiv : ∀ θ : ℝ,
      fderiv ℝ (fun p : ℝ × ℝ ↦ G (p.1 - p.2 * Real.cos θ) * W θ) (a, b) = L θ := by
    intro θ
    have harg_pt : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 - p.2 * Real.cos θ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - (Real.cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (a, b) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const (Real.cos θ))
    have hG_pt : HasFDerivAt (fun p : ℝ × ℝ ↦ G (p.1 - p.2 * Real.cos θ) * W θ) (L θ) (a, b) := by
      have hh := ((hG_deriv _ (sub_mul_cos_pos hab θ)).hasFDerivAt.comp (a, b)
        harg_pt).mul_const (W θ)
      convert hh using 1
      · rfl
      · refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [L, smul_sub, Complex.real_smul]; ring
    exact hG_pt.fderiv
  have hGc : Continuous fun θ : ℝ ↦ G' (a - b * Real.cos θ) := continuous_abKernel hG'_cont hab
  have hL_cont : Continuous L :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (.fst ℝ ℝ ℝ)).continuous.comp
      (hGc.mul hW_cd.continuous)).add
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (.snd ℝ ℝ ℝ)).continuous.comp
        (hGc.mul ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.mul hW_cd.continuous)))
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ G' (a - b * Real.cos θ) * W θ) volume 0 Real.pi :=
    (hGc.mul hW_cd.continuous).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ G' (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * W θ)) volume 0 Real.pi :=
    (hGc.mul ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.mul
      hW_cd.continuous)).intervalIntegrable _ _
  convert hFmul using 1
  simp_rw [h_fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [ContinuousLinearMap.intervalIntegral_apply (hL_cont.intervalIntegrable _ _)]
  simp only [L, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hsm1 : IntervalIntegrable
      (fun θ : ℝ ↦ v.1 • (G' (a - b * Real.cos θ) * W θ)) volume 0 Real.pi := hint1.smul v.1
  have hsm2 : IntervalIntegrable
      (fun θ : ℝ ↦ v.2 • (G' (a - b * Real.cos θ) * (-(Real.cos θ : ℂ) * W θ)))
      volume 0 Real.pi := hint2.smul v.2
  rw [intervalIntegral.integral_add hsm1 hsm2, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, smul_eq_mul, Complex.real_smul, Complex.real_smul,
    Complex.real_smul, Complex.real_smul]
  ring

private lemma contDiff_cos_mul (m : ℕ) :
    ContDiff ℝ 2 (fun θ : ℝ ↦ (Real.cos ((m : ℝ) * θ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Fréchet derivative of `(a, b) ↦ modalGreenAB k m a b` on `|b| < a`. -/
theorem hasFDerivAt_modalGreenAB (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ modalGreenAB k m p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (modalGreenABDa k m a b) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (modalGreenABDb k m a b)) (a, b) := by
  have hf := hasFDerivAt_abIntegral ((contDiffOn_kernel0 k).of_le le_top)
    (fun _ hw ↦ hasDerivAt_kernel0 k hw) (contDiffOn_kernel1 k).continuousOn
    ((contDiff_cos_mul m).of_le (by simp)) hab
  simpa only [← modalGreenAB_eq_abIntegral, ← modalGreenABDa_eq_abIntegral,
    ← modalGreenABDb_eq_abIntegral] using hf

/-- Fréchet derivative of `(a, b) ↦ modalGreenABDa k m a b` on `|b| < a`. -/
theorem hasFDerivAt_modalGreenABDa (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ modalGreenABDa k m p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (modalGreenABD2a k m a b) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (modalGreenABDab k m a b)) (a, b) := by
  have hf := hasFDerivAt_abIntegral ((contDiffOn_kernel1 k).of_le le_top)
    (fun _ hw ↦ hasDerivAt_kernel1 k hw) (contDiffOn_kernel2 k).continuousOn
    ((contDiff_cos_mul m).of_le (by simp)) hab
  refine (hf.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · exact modalGreenABDa_eq_abIntegral k m p.1 p.2
  · rw [modalGreenABD2a_eq_abIntegral, modalGreenABDab_eq_abIntegral]

/-- Fréchet derivative of `(a, b) ↦ modalGreenABDb k m a b` on `|b| < a`. -/
theorem hasFDerivAt_modalGreenABDb (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ modalGreenABDb k m p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (modalGreenABDab k m a b) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (modalGreenABD2b k m a b)) (a, b) := by
  have hW : ContDiff ℝ 1 (fun θ : ℝ ↦ -(Real.cos θ : ℂ) * (Real.cos ((m : ℝ) * θ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).neg.mul
      ((contDiff_cos_mul m).of_le (by simp))
  have hf := hasFDerivAt_abIntegral ((contDiffOn_kernel1 k).of_le le_top)
    (fun _ hw ↦ hasDerivAt_kernel1 k hw) (contDiffOn_kernel2 k).continuousOn hW hab
  refine (hf.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · exact modalGreenABDb_eq_abIntegral k m p.1 p.2
  · rw [modalGreenABDab_eq_abIntegral, modalGreenABD2b_eq_abIntegral]
    refine congr_arg₂ (· + ·) rfl (congr_arg _ (congr_arg _
      (intervalIntegral.integral_congr fun θ _ ↦ ?_)))
    ring

/-- `C²` regularity of `(a, b) ↦ modalGreenAB k m a b` on `{p : ℝ × ℝ | |p.2| < p.1}`. -/
theorem contDiffOn_modalGreenAB (k : ℝ) (m : ℕ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ modalGreenAB k m p.1 p.2) {p : ℝ × ℝ | |p.2| < p.1} := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| < p.1}
  let arg : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1 - q.1.2 * Real.cos q.2
  have harg_cd : ContDiff ℝ 2 arg :=
    (contDiff_fst.comp contDiff_fst).sub
      ((contDiff_snd.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd))
  have hf_cd : ContDiffOn ℝ 2
      (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) ↦
        kernel0 k (p.1 - p.2 * Real.cos θ) * (Real.cos ((m : ℝ) * θ) : ℂ))
      (U ×ˢ [[0, Real.pi]]) := by
    have hsub : ∀ q ∈ U ×ˢ [[0, Real.pi]], 0 < q.1.1 - q.1.2 * Real.cos q.2 :=
      fun _ hq ↦ sub_mul_cos_pos hq.1 _
    exact (((contDiffOn_kernel0 k).of_le le_top).comp harg_cd.contDiffOn hsub).mul
      ((contDiff_cos_mul m).comp contDiff_snd).contDiffOn
  exact contDiffOn_const.mul (hf_cd.parametric_intervalIntegral isOpen_abs_snd_lt_fst)

/-- Derivative of `a ↦ modalGreenAB k m a b` when `|b| < a`. -/
theorem hasDerivAt_modalGreenAB_a (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasDerivAt (fun x ↦ modalGreenAB k m x b) (modalGreenABDa k m a b) a := by
  have hd := (hasFDerivAt_modalGreenAB k m hab).comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b)); exact hd.congr_deriv (by simp)

/-- Derivative of `b ↦ modalGreenAB k m a b` when `|b| < a`. -/
theorem hasDerivAt_modalGreenAB_b (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasDerivAt (fun y ↦ modalGreenAB k m a y) (modalGreenABDb k m a b) b := by
  have hd := (hasFDerivAt_modalGreenAB k m hab).comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b)); exact hd.congr_deriv (by simp)

/-- Derivative of `a ↦ modalGreenABDa k m a b` when `|b| < a`. -/
theorem hasDerivAt_modalGreenABDa_a (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasDerivAt (fun x ↦ modalGreenABDa k m x b) (modalGreenABD2a k m a b) a := by
  have hd := (hasFDerivAt_modalGreenABDa k m hab).comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b)); exact hd.congr_deriv (by simp)

/-- Derivative of `b ↦ modalGreenABDa k m a b` when `|b| < a`. -/
theorem hasDerivAt_modalGreenABDa_b (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasDerivAt (fun y ↦ modalGreenABDa k m a y) (modalGreenABDab k m a b) b := by
  have hd := (hasFDerivAt_modalGreenABDa k m hab).comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b)); exact hd.congr_deriv (by simp)

/-- Derivative of `a ↦ modalGreenABDb k m a b` when `|b| < a`. -/
theorem hasDerivAt_modalGreenABDb_a (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasDerivAt (fun x ↦ modalGreenABDb k m x b) (modalGreenABDab k m a b) a := by
  have hd := (hasFDerivAt_modalGreenABDb k m hab).comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b)); exact hd.congr_deriv (by simp)

/-- Derivative of `b ↦ modalGreenABDb k m a b` when `|b| < a`. -/
theorem hasDerivAt_modalGreenABDb_b (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasDerivAt (fun y ↦ modalGreenABDb k m a y) (modalGreenABD2b k m a b) b := by
  have hd := (hasFDerivAt_modalGreenABDb k m hab).comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b)); exact hd.congr_deriv (by simp)

/-- Derivative of `a ↦ modalGreenABDaAddDb k m a b` when `|b| < a`. -/
theorem hasDerivAt_modalGreenABDaAddDb_a (k : ℝ) (m : ℕ) {a b : ℝ} (hab : |b| < a) :
    HasDerivAt (fun x ↦ modalGreenABDaAddDb k m x b) (modalGreenABD2aAddDab k m a b) a := by
  have hev : (fun x ↦ modalGreenABDaAddDb k m x b) =ᶠ[𝓝 a]
      fun x ↦ modalGreenABDa k m x b + modalGreenABDb k m x b := by
    filter_upwards [isOpen_Ioi.mem_nhds hab] with x hx; exact modalGreenABDaAddDb_eq k m hx
  rw [modalGreenABD2aAddDab_eq k m hab]
  exact ((hasDerivAt_modalGreenABDa_a k m hab).add
    (hasDerivAt_modalGreenABDb_a k m hab)).congr_of_eventuallyEq hev

/-! ### Composition helpers and cylindrical assembly functions -/

/-- Chain rule for `t ↦ modalGreenAB k m (a t) (b t)` when `|b t₀| < a t₀`. -/
theorem hasDerivAt_modalGreenAB_comp (k : ℝ) (m : ℕ) {a b : ℝ → ℝ} {a' b' t₀ : ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) (hab : |b t₀| < a t₀) :
    HasDerivAt (fun t ↦ modalGreenAB k m (a t) (b t))
      ((a' : ℂ) * modalGreenABDa k m (a t₀) (b t₀) +
        (b' : ℂ) * modalGreenABDb k m (a t₀) (b t₀)) t₀ := by
  have hd := (hasFDerivAt_modalGreenAB k m hab).comp_hasDerivAt t₀ (ha.prodMk hb)
  exact hd.congr_deriv (by simp [Complex.real_smul])

/-- Chain rule for `t ↦ modalGreen k m (r t) (z t) (r' t) (z' t)` when
`|2 * r t₀ * r' t₀| < r t₀ ^ 2 + r' t₀ ^ 2 + (z t₀ - z' t₀) ^ 2`. -/
theorem hasDerivAt_modalGreen_comp (k : ℝ) (m : ℤ) {r z r' z' : ℝ → ℝ} {dr dz dr' dz' t₀ : ℝ}
    (hr : HasDerivAt r dr t₀) (hz : HasDerivAt z dz t₀) (hr' : HasDerivAt r' dr' t₀)
    (hz' : HasDerivAt z' dz' t₀)
    (hab : |2 * r t₀ * r' t₀| < r t₀ ^ 2 + r' t₀ ^ 2 + (z t₀ - z' t₀) ^ 2) :
    HasDerivAt (fun t ↦ modalGreen k m (r t) (z t) (r' t) (z' t))
      (((2 * (r t₀ * dr + r' t₀ * dr' + (z t₀ - z' t₀) * (dz - dz')) : ℝ) : ℂ) *
          modalGreenABDa k m.natAbs
            (r t₀ ^ 2 + r' t₀ ^ 2 + (z t₀ - z' t₀) ^ 2) (2 * r t₀ * r' t₀) +
        ((2 * (dr * r' t₀ + r t₀ * dr') : ℝ) : ℂ) *
          modalGreenABDb k m.natAbs
            (r t₀ ^ 2 + r' t₀ ^ 2 + (z t₀ - z' t₀) ^ 2) (2 * r t₀ * r' t₀)) t₀ := by
  let a : ℝ → ℝ := fun t ↦ r t ^ 2 + r' t ^ 2 + (z t - z' t) ^ 2
  let b : ℝ → ℝ := fun t ↦ 2 * r t * r' t
  have ha : HasDerivAt a (2 * (r t₀ * dr + r' t₀ * dr' + (z t₀ - z' t₀) * (dz - dz'))) t₀ :=
    (((hr.fun_pow 2).fun_add (hr'.fun_pow 2)).fun_add ((hz.fun_sub hz').fun_pow 2)).congr_deriv
      (by ring)
  have hb : HasDerivAt b (2 * (dr * r' t₀ + r t₀ * dr')) t₀ :=
    ((hr.const_mul 2).fun_mul hr').congr_deriv (by ring)
  have hev : (fun t ↦ modalGreen k m (r t) (z t) (r' t) (z' t)) =ᶠ[𝓝 t₀]
      fun t ↦ modalGreenAB k m.natAbs (a t) (b t) := by
    filter_upwards [(ha.continuousAt.prodMk hb.continuousAt).eventually
      (isOpen_abs_snd_lt_fst.mem_nhds hab)] with t ht
    exact modalGreen_eq_modalGreenAB_of_abs_lt k m ht
  exact (hasDerivAt_modalGreenAB_comp k m.natAbs ha hb hab).congr_of_eventuallyEq hev

/-- Second-order chain rule for a linear combination
`t ↦ (c₁ t : ℂ) * modalGreenABDa k m (a t) (b t) + (c₂ t : ℂ) * modalGreenABDb k m (a t) (b t)`
along smooth curves `(a, b)` with `|b t₀| < a t₀`. -/
theorem hasDerivAt_modalGreenAB_linComb (k : ℝ) (m : ℕ) {a b c₁ c₂ : ℝ → ℝ}
    {a' b' dc₁ dc₂ t₀ : ℝ} (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀)
    (hc₁ : HasDerivAt c₁ dc₁ t₀) (hc₂ : HasDerivAt c₂ dc₂ t₀) (hab : |b t₀| < a t₀) :
    HasDerivAt (fun t ↦ (c₁ t : ℂ) * modalGreenABDa k m (a t) (b t) +
        (c₂ t : ℂ) * modalGreenABDb k m (a t) (b t))
      ((dc₁ : ℂ) * modalGreenABDa k m (a t₀) (b t₀) +
        (dc₂ : ℂ) * modalGreenABDb k m (a t₀) (b t₀) +
        (c₁ t₀ : ℂ) * ((a' : ℂ) * modalGreenABD2a k m (a t₀) (b t₀) +
          (b' : ℂ) * modalGreenABDab k m (a t₀) (b t₀)) +
        (c₂ t₀ : ℂ) * ((a' : ℂ) * modalGreenABDab k m (a t₀) (b t₀) +
          (b' : ℂ) * modalGreenABD2b k m (a t₀) (b t₀))) t₀ := by
  have hda₀ := (hasFDerivAt_modalGreenABDa k m hab).comp_hasDerivAt t₀ (ha.prodMk hb)
  have hdb₀ := (hasFDerivAt_modalGreenABDb k m hab).comp_hasDerivAt t₀ (ha.prodMk hb)
  have hda : HasDerivAt (fun t ↦ modalGreenABDa k m (a t) (b t))
      ((a' : ℂ) * modalGreenABD2a k m (a t₀) (b t₀) +
        (b' : ℂ) * modalGreenABDab k m (a t₀) (b t₀)) t₀ :=
    hda₀.congr_deriv (by simp [Complex.real_smul])
  have hdb : HasDerivAt (fun t ↦ modalGreenABDb k m (a t) (b t))
      ((a' : ℂ) * modalGreenABDab k m (a t₀) (b t₀) +
        (b' : ℂ) * modalGreenABD2b k m (a t₀) (b t₀)) t₀ :=
    hdb₀.congr_deriv (by simp [Complex.real_smul])
  exact ((hc₁.ofReal_comp.fun_mul hda).fun_add (hc₂.ofReal_comp.fun_mul hdb)).congr_deriv
    (by ring)

/-- Numerically stable assembly for $\frac{\partial G_m}{\partial r}$. -/
noncomputable def cylFirstDerivR (r r' : ℝ) (da daAddDb : ℂ) : ℂ :=
  2 * ((r - r' : ℝ) : ℂ) * da + 2 * (r' : ℂ) * daAddDb

theorem cylFirstDerivR_def (r r' : ℝ) (da daAddDb : ℂ) : cylFirstDerivR r r' da daAddDb =
    2 * ((r - r' : ℝ) : ℂ) * da + 2 * (r' : ℂ) * daAddDb := by rfl

/-- Naive chain-rule form of `cylFirstDerivR`. -/
theorem cylFirstDerivR_eq_naive (r r' : ℝ) (da db : ℂ) :
    cylFirstDerivR r r' da (da + db) = 2 * (r : ℂ) * da + 2 * (r' : ℂ) * db := by
  rw [cylFirstDerivR_def]; push_cast; ring

/-- Numerically stable assembly for $\frac{\partial G_m}{\partial r'}$. -/
noncomputable def cylFirstDerivR' (r r' : ℝ) (da daAddDb : ℂ) : ℂ :=
  -2 * ((r - r' : ℝ) : ℂ) * da + 2 * (r : ℂ) * daAddDb

theorem cylFirstDerivR'_def (r r' : ℝ) (da daAddDb : ℂ) : cylFirstDerivR' r r' da daAddDb =
    -2 * ((r - r' : ℝ) : ℂ) * da + 2 * (r : ℂ) * daAddDb := by rfl

/-- Naive chain-rule form of `cylFirstDerivR'`. -/
theorem cylFirstDerivR'_eq_naive (r r' : ℝ) (da db : ℂ) :
    cylFirstDerivR' r r' da (da + db) = 2 * (r' : ℂ) * da + 2 * (r : ℂ) * db := by
  rw [cylFirstDerivR'_def]; push_cast; ring

/-- Assembly for $\frac{\partial G_m}{\partial z}$. -/
noncomputable def cylFirstDerivZ (z z' : ℝ) (da : ℂ) : ℂ := 2 * ((z - z' : ℝ) : ℂ) * da

theorem cylFirstDerivZ_def (z z' : ℝ) (da : ℂ) :
    cylFirstDerivZ z z' da = 2 * ((z - z' : ℝ) : ℂ) * da := by rfl

/-- Assembly for $\frac{\partial G_m}{\partial z'}$. -/
noncomputable def cylFirstDerivZ' (z z' : ℝ) (da : ℂ) : ℂ := -(2 * ((z - z' : ℝ) : ℂ) * da)

theorem cylFirstDerivZ'_def (z z' : ℝ) (da : ℂ) :
    cylFirstDerivZ' z z' da = -(2 * ((z - z' : ℝ) : ℂ) * da) := by rfl

/-- Negation identity `cylFirstDerivZ' z z' da = -cylFirstDerivZ z z' da`. -/
theorem cylFirstDerivZ'_eq_neg (z z' : ℝ) (da : ℂ) :
    cylFirstDerivZ' z z' da = -cylFirstDerivZ z z' da := by rfl

/-- Numerically stable assembly for $\frac{\partial^2 G_m}{\partial r^2}$. -/
noncomputable def cylSecondDerivRR (r r' : ℝ) (da dab s1 s2 : ℂ) : ℂ :=
  4 * (r : ℂ) ^ 2 * s1 + 4 * (r' : ℂ) ^ 2 * s2 - 4 * ((r - r' : ℝ) : ℂ) ^ 2 * dab + 2 * da

theorem cylSecondDerivRR_def (r r' : ℝ) (da dab s1 s2 : ℂ) : cylSecondDerivRR r r' da dab s1 s2 =
    4 * (r : ℂ) ^ 2 * s1 + 4 * (r' : ℂ) ^ 2 * s2 -
      4 * ((r - r' : ℝ) : ℂ) ^ 2 * dab + 2 * da := by rfl

/-- Naive chain-rule form of `cylSecondDerivRR`. -/
theorem cylSecondDerivRR_eq_naive (r r' : ℝ) (da d2a dab d2b : ℂ) :
    cylSecondDerivRR r r' da dab (d2a + dab) (dab + d2b) = 2 * da + 4 * (r : ℂ) ^ 2 * d2a +
      8 * (r : ℂ) * (r' : ℂ) * dab + 4 * (r' : ℂ) ^ 2 * d2b := by
  rw [cylSecondDerivRR_def]; push_cast; ring

/-- Numerically stable assembly for $\frac{\partial^2 G_m}{\partial r'^2}$. -/
noncomputable def cylSecondDerivR'R' (r r' : ℝ) (da dab s1 s2 : ℂ) : ℂ :=
  4 * (r' : ℂ) ^ 2 * s1 + 4 * (r : ℂ) ^ 2 * s2 - 4 * ((r - r' : ℝ) : ℂ) ^ 2 * dab + 2 * da

theorem cylSecondDerivR'R'_def (r r' : ℝ) (da dab s1 s2 : ℂ) :
    cylSecondDerivR'R' r r' da dab s1 s2 = 4 * (r' : ℂ) ^ 2 * s1 + 4 * (r : ℂ) ^ 2 * s2 -
      4 * ((r - r' : ℝ) : ℂ) ^ 2 * dab + 2 * da := by rfl

/-- Naive chain-rule form of `cylSecondDerivR'R'`. -/
theorem cylSecondDerivR'R'_eq_naive (r r' : ℝ) (da d2a dab d2b : ℂ) :
    cylSecondDerivR'R' r r' da dab (d2a + dab) (dab + d2b) = 2 * da + 4 * (r' : ℂ) ^ 2 * d2a +
      8 * (r : ℂ) * (r' : ℂ) * dab + 4 * (r : ℂ) ^ 2 * d2b := by
  rw [cylSecondDerivR'R'_def]; push_cast; ring

/-- Numerically stable assembly for $\frac{\partial^2 G_m}{\partial r \partial r'}$. -/
noncomputable def cylSecondDerivRR' (r r' : ℝ) (db dab s1 s2 : ℂ) : ℂ :=
  4 * (r : ℂ) * (r' : ℂ) * (s1 + s2) + 4 * ((r - r' : ℝ) : ℂ) ^ 2 * dab + 2 * db

theorem cylSecondDerivRR'_def (r r' : ℝ) (db dab s1 s2 : ℂ) : cylSecondDerivRR' r r' db dab s1 s2 =
    4 * (r : ℂ) * (r' : ℂ) * (s1 + s2) + 4 * ((r - r' : ℝ) : ℂ) ^ 2 * dab + 2 * db := by rfl

/-- Naive chain-rule form of `cylSecondDerivRR'`. -/
theorem cylSecondDerivRR'_eq_naive (r r' : ℝ) (db d2a dab d2b : ℂ) :
    cylSecondDerivRR' r r' db dab (d2a + dab) (dab + d2b) =
      2 * db + 4 * (r : ℂ) * (r' : ℂ) * d2a + 4 * ((r : ℂ) ^ 2 + (r' : ℂ) ^ 2) * dab +
        4 * (r : ℂ) * (r' : ℂ) * d2b := by
  rw [cylSecondDerivRR'_def]; push_cast; ring

/-- Numerically stable assembly for $\frac{\partial^2 G_m}{\partial r \partial z}$. -/
noncomputable def cylSecondDerivRZ (r z r' z' : ℝ) (dab s1 : ℂ) : ℂ :=
  4 * ((z - z' : ℝ) : ℂ) * ((r : ℂ) * s1 - ((r - r' : ℝ) : ℂ) * dab)

theorem cylSecondDerivRZ_def (r z r' z' : ℝ) (dab s1 : ℂ) : cylSecondDerivRZ r z r' z' dab s1 =
    4 * ((z - z' : ℝ) : ℂ) * ((r : ℂ) * s1 - ((r - r' : ℝ) : ℂ) * dab) := by rfl

/-- Naive chain-rule form of `cylSecondDerivRZ`. -/
theorem cylSecondDerivRZ_eq_naive (r z r' z' : ℝ) (d2a dab : ℂ) :
    cylSecondDerivRZ r z r' z' dab (d2a + dab) =
      4 * ((z - z' : ℝ) : ℂ) * ((r : ℂ) * d2a + (r' : ℂ) * dab) := by
  rw [cylSecondDerivRZ_def]; push_cast; ring

/-- Numerically stable assembly for $\frac{\partial^2 G_m}{\partial r' \partial z}$. -/
noncomputable def cylSecondDerivR'Z (r z r' z' : ℝ) (dab s1 : ℂ) : ℂ :=
  4 * ((z - z' : ℝ) : ℂ) * ((r' : ℂ) * s1 + ((r - r' : ℝ) : ℂ) * dab)

theorem cylSecondDerivR'Z_def (r z r' z' : ℝ) (dab s1 : ℂ) : cylSecondDerivR'Z r z r' z' dab s1 =
    4 * ((z - z' : ℝ) : ℂ) * ((r' : ℂ) * s1 + ((r - r' : ℝ) : ℂ) * dab) := by rfl

/-- Naive chain-rule form of `cylSecondDerivR'Z`. -/
theorem cylSecondDerivR'Z_eq_naive (r z r' z' : ℝ) (d2a dab : ℂ) :
    cylSecondDerivR'Z r z r' z' dab (d2a + dab) =
      4 * ((z - z' : ℝ) : ℂ) * ((r' : ℂ) * d2a + (r : ℂ) * dab) := by
  rw [cylSecondDerivR'Z_def]; push_cast; ring

/-- Assembly for $\frac{\partial^2 G_m}{\partial z^2}$. -/
noncomputable def cylSecondDerivZZ (z z' : ℝ) (da d2a : ℂ) : ℂ :=
  2 * da + 4 * ((z - z' : ℝ) : ℂ) ^ 2 * d2a

theorem cylSecondDerivZZ_def (z z' : ℝ) (da d2a : ℂ) :
    cylSecondDerivZZ z z' da d2a = 2 * da + 4 * ((z - z' : ℝ) : ℂ) ^ 2 * d2a := by rfl

/-- Numerically stable assembly for $\frac{\partial^2 G_m}{\partial r \partial z'}$. -/
noncomputable def cylSecondDerivRZ' (r z r' z' : ℝ) (dab s1 : ℂ) : ℂ :=
  -(4 * ((z - z' : ℝ) : ℂ) * ((r : ℂ) * s1 - ((r - r' : ℝ) : ℂ) * dab))

theorem cylSecondDerivRZ'_def (r z r' z' : ℝ) (dab s1 : ℂ) : cylSecondDerivRZ' r z r' z' dab s1 =
    -(4 * ((z - z' : ℝ) : ℂ) * ((r : ℂ) * s1 - ((r - r' : ℝ) : ℂ) * dab)) := by rfl

/-- Negation identity `cylSecondDerivRZ' = -cylSecondDerivRZ`. -/
theorem cylSecondDerivRZ'_eq_neg (r z r' z' : ℝ) (dab s1 : ℂ) :
    cylSecondDerivRZ' r z r' z' dab s1 = -cylSecondDerivRZ r z r' z' dab s1 := by rfl

/-- Numerically stable assembly for $\frac{\partial^2 G_m}{\partial r' \partial z'}$. -/
noncomputable def cylSecondDerivR'Z' (r z r' z' : ℝ) (dab s1 : ℂ) : ℂ :=
  -(4 * ((z - z' : ℝ) : ℂ) * ((r' : ℂ) * s1 + ((r - r' : ℝ) : ℂ) * dab))

theorem cylSecondDerivR'Z'_def (r z r' z' : ℝ) (dab s1 : ℂ) :
    cylSecondDerivR'Z' r z r' z' dab s1 =
      -(4 * ((z - z' : ℝ) : ℂ) * ((r' : ℂ) * s1 + ((r - r' : ℝ) : ℂ) * dab)) := by rfl

/-- Negation identity `cylSecondDerivR'Z' = -cylSecondDerivR'Z`. -/
theorem cylSecondDerivR'Z'_eq_neg (r z r' z' : ℝ) (dab s1 : ℂ) :
    cylSecondDerivR'Z' r z r' z' dab s1 = -cylSecondDerivR'Z r z r' z' dab s1 := by rfl

/-- Assembly for $\frac{\partial^2 G_m}{\partial z \partial z'}$. -/
noncomputable def cylSecondDerivZZ' (z z' : ℝ) (da d2a : ℂ) : ℂ :=
  -(2 * da + 4 * ((z - z' : ℝ) : ℂ) ^ 2 * d2a)

theorem cylSecondDerivZZ'_def (z z' : ℝ) (da d2a : ℂ) :
    cylSecondDerivZZ' z z' da d2a = -(2 * da + 4 * ((z - z' : ℝ) : ℂ) ^ 2 * d2a) := by rfl

/-- Negation identity `cylSecondDerivZZ' = -cylSecondDerivZZ`. -/
theorem cylSecondDerivZZ'_eq_neg (z z' : ℝ) (da d2a : ℂ) :
    cylSecondDerivZZ' z z' da d2a = -cylSecondDerivZZ z z' da d2a := by rfl

/-- Assembly for $\frac{\partial^2 G_m}{\partial z'^2}$. -/
noncomputable def cylSecondDerivZ'Z' (z z' : ℝ) (da d2a : ℂ) : ℂ :=
  2 * da + 4 * ((z - z' : ℝ) : ℂ) ^ 2 * d2a

theorem cylSecondDerivZ'Z'_def (z z' : ℝ) (da d2a : ℂ) :
    cylSecondDerivZ'Z' z z' da d2a = 2 * da + 4 * ((z - z' : ℝ) : ℂ) ^ 2 * d2a := by rfl

/-- Equality `cylSecondDerivZ'Z' = cylSecondDerivZZ`. -/
theorem cylSecondDerivZ'Z'_eq (z z' : ℝ) (da d2a : ℂ) :
    cylSecondDerivZ'Z' z z' da d2a = cylSecondDerivZZ z z' da d2a := by rfl

/-! ### Cylindrical first-order partial derivatives -/

section CylindricalFirstDerivatives

variable (k : ℝ) (m : ℤ) {r z r' z' : ℝ}

/-- First partial derivative of `modalGreen` with respect to `r` via the direct $(a, b)$ chain
rule. -/
theorem hasDerivAt_modalGreen_r_naive (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s ↦ modalGreen k m s z r' z')
      (2 * (r : ℂ) * modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        2 * (r' : ℂ) * modalGreenABDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      r :=
  (hasDerivAt_modalGreen_comp k m (hasDerivAt_id' r) (hasDerivAt_const r z)
    (hasDerivAt_const r r') (hasDerivAt_const r z') hab).congr_deriv (by push_cast; ring)

/-- `deriv` form of `hasDerivAt_modalGreen_r_naive`. -/
theorem deriv_modalGreen_r_naive (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ modalGreen k m s z r' z') r =
      2 * (r : ℂ) * modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        2 * (r' : ℂ) * modalGreenABDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') :=
  (hasDerivAt_modalGreen_r_naive k m hab).deriv

/-- Cancellation-free first partial derivative of `modalGreen` with respect to `r`. -/
theorem hasDerivAt_modalGreen_r (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s ↦ modalGreen k m s z r' z') (cylFirstDerivR r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDaAddDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r := by
  refine (hasDerivAt_modalGreen_r_naive k m hab).congr_deriv ?_
  rw [modalGreenABDaAddDb_eq k m.natAbs hab, cylFirstDerivR_eq_naive]

/-- `deriv` form of `hasDerivAt_modalGreen_r`. -/
theorem deriv_modalGreen_r (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ modalGreen k m s z r' z') r = cylFirstDerivR r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDaAddDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_r k m hab).deriv

/-- Cancellation-free first partial derivative of `modalGreen` with respect to `r'`. -/
theorem hasDerivAt_modalGreen_r' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s' ↦ modalGreen k m r z s' z') (cylFirstDerivR' r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDaAddDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r' := by
  refine (hasDerivAt_modalGreen_comp k m (hasDerivAt_const r' r) (hasDerivAt_const r' z)
    (hasDerivAt_id' r') (hasDerivAt_const r' z') hab).congr_deriv ?_
  rw [modalGreenABDaAddDb_eq k m.natAbs hab, cylFirstDerivR'_eq_naive]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_r'`. -/
theorem deriv_modalGreen_r' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s' ↦ modalGreen k m r z s' z') r' = cylFirstDerivR' r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDaAddDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_r' k m hab).deriv

/-- First partial derivative of `modalGreen` with respect to `z`. -/
theorem hasDerivAt_modalGreen_z (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun w ↦ modalGreen k m r w r' z') (cylFirstDerivZ z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) z := by
  refine (hasDerivAt_modalGreen_comp k m (hasDerivAt_const z r) (hasDerivAt_id' z)
    (hasDerivAt_const z r') (hasDerivAt_const z z') hab).congr_deriv ?_
  rw [cylFirstDerivZ_def]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_z`. -/
theorem deriv_modalGreen_z (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w ↦ modalGreen k m r w r' z') z = cylFirstDerivZ z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_z k m hab).deriv

/-- First partial derivative of `modalGreen` with respect to `z'`. -/
theorem hasDerivAt_modalGreen_z' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun w' ↦ modalGreen k m r z r' w') (cylFirstDerivZ' z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) z' := by
  refine (hasDerivAt_modalGreen_comp k m (hasDerivAt_const z' r) (hasDerivAt_const z' z)
    (hasDerivAt_const z' r') (hasDerivAt_id' z') hab).congr_deriv ?_
  rw [cylFirstDerivZ'_def]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_z'`. -/
theorem deriv_modalGreen_z' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w' ↦ modalGreen k m r z r' w') z' = cylFirstDerivZ' z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_z' k m hab).deriv

/-- Axial antisymmetry $\frac{\partial G_m}{\partial z'} = -\frac{\partial G_m}{\partial z}$. -/
theorem deriv_modalGreen_z'_eq_neg (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w' ↦ modalGreen k m r z r' w') z' = -deriv (fun w ↦ modalGreen k m r w r' z') z := by
  rw [deriv_modalGreen_z' k m hab, deriv_modalGreen_z k m hab, cylFirstDerivZ'_eq_neg]

end CylindricalFirstDerivatives

/-! ### Cylindrical second-order partial derivatives -/

private lemma eventually_abs_lt {a b : ℝ → ℝ} {t₀ : ℝ}
    (ha : ContinuousAt a t₀) (hb : ContinuousAt b t₀) (hab : |b t₀| < a t₀) :
    ∀ᶠ t in 𝓝 t₀, |b t| < a t :=
  (ha.prodMk hb).eventually (isOpen_abs_snd_lt_fst.mem_nhds hab)

private lemma hasDerivAt_second_along (k : ℝ) (m : ℤ) {a b c₁ c₂ : ℝ → ℝ} {F : ℝ → ℂ}
    {a' b' dc₁ dc₂ t₀ : ℝ} (hab : |b t₀| < a t₀)
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀)
    (hc₁ : HasDerivAt c₁ dc₁ t₀) (hc₂ : HasDerivAt c₂ dc₂ t₀)
    (hF : ∀ t, |b t| < a t → F t = ((c₁ t : ℝ) : ℂ) * modalGreenABDa k m.natAbs (a t) (b t) +
      ((c₂ t : ℝ) : ℂ) * modalGreenABDb k m.natAbs (a t) (b t)) :
    HasDerivAt F
      ((dc₁ : ℂ) * modalGreenABDa k m.natAbs (a t₀) (b t₀) +
        (dc₂ : ℂ) * modalGreenABDb k m.natAbs (a t₀) (b t₀) +
        (c₁ t₀ : ℂ) * ((a' : ℂ) * modalGreenABD2a k m.natAbs (a t₀) (b t₀) +
          (b' : ℂ) * modalGreenABDab k m.natAbs (a t₀) (b t₀)) +
        (c₂ t₀ : ℂ) * ((a' : ℂ) * modalGreenABDab k m.natAbs (a t₀) (b t₀) +
          (b' : ℂ) * modalGreenABD2b k m.natAbs (a t₀) (b t₀))) t₀ := by
  have hev : F =ᶠ[𝓝 t₀] fun t ↦ (c₁ t : ℂ) * modalGreenABDa k m.natAbs (a t) (b t) +
      (c₂ t : ℂ) * modalGreenABDb k m.natAbs (a t) (b t) := by
    filter_upwards [eventually_abs_lt ha.continuousAt hb.continuousAt hab] with t ht
    exact hF t ht
  exact (hasDerivAt_modalGreenAB_linComb k m.natAbs ha hb hc₁ hc₂ hab).congr_of_eventuallyEq hev

private lemma hasDerivAt_a_r (r z r' z' : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r) r :=
  ((((hasDerivAt_id' r).fun_pow 2).fun_add (hasDerivAt_const r (r' ^ 2))).fun_add
    (hasDerivAt_const r ((z - z') ^ 2))).congr_deriv (by ring)

private lemma hasDerivAt_b_r (r r' : ℝ) : HasDerivAt (fun s : ℝ ↦ 2 * s * r') (2 * r') r :=
  (((hasDerivAt_id' r).const_mul 2).mul_const r').congr_deriv (by ring)

private lemma hasDerivAt_a_r' (r z r' z' : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ r ^ 2 + s' ^ 2 + (z - z') ^ 2) (2 * r') r' :=
  (((hasDerivAt_const r' (r ^ 2)).fun_add ((hasDerivAt_id' r').fun_pow 2)).fun_add
    (hasDerivAt_const r' ((z - z') ^ 2))).congr_deriv (by ring)

private lemma hasDerivAt_b_r' (r r' : ℝ) : HasDerivAt (fun s' : ℝ ↦ 2 * r * s') (2 * r) r' :=
  ((hasDerivAt_id' r').const_mul (2 * r)).congr_deriv (by ring)

private lemma hasDerivAt_a_z (r z r' z' : ℝ) :
    HasDerivAt (fun w : ℝ ↦ r ^ 2 + r' ^ 2 + (w - z') ^ 2) (2 * (z - z')) z :=
  ((hasDerivAt_const z (r ^ 2 + r' ^ 2)).fun_add
    (((hasDerivAt_id' z).fun_sub (hasDerivAt_const z z')).fun_pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_a_z' (r z r' z' : ℝ) :
    HasDerivAt (fun w' : ℝ ↦ r ^ 2 + r' ^ 2 + (z - w') ^ 2) (-2 * (z - z')) z' :=
  ((hasDerivAt_const z' (r ^ 2 + r' ^ 2)).fun_add
    (((hasDerivAt_const z' z).fun_sub (hasDerivAt_id' z')).fun_pow 2)).congr_deriv (by ring)

section CylindricalSecondDerivatives

variable (k : ℝ) (m : ℤ) {r z r' z' : ℝ}

/-- Second partial derivative $\frac{\partial^2 G_m}{\partial r^2}$ via the direct $(a, b)$ chain
rule. -/
theorem hasDerivAt_modalGreen_rr_naive (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ modalGreen k m u z r' z') s)
      (2 * modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        4 * (r : ℂ) ^ 2 * modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        8 * (r : ℂ) * (r' : ℂ) *
          modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        4 * (r' : ℂ) ^ 2 *
          modalGreenABD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) r := by
  refine (hasDerivAt_second_along k m hab (hasDerivAt_a_r r z r' z') (hasDerivAt_b_r r r')
    ((hasDerivAt_id' r).const_mul 2) (hasDerivAt_const r (2 * r')) fun s hs ↦ ?_).congr_deriv
    (by push_cast; ring)
  rw [deriv_modalGreen_r_naive k m hs]; push_cast; rfl

/-- `deriv` form of `hasDerivAt_modalGreen_rr_naive`. -/
theorem deriv_modalGreen_rr_naive (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ deriv (fun u ↦ modalGreen k m u z r' z') s) r =
      2 * modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        4 * (r : ℂ) ^ 2 * modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        8 * (r : ℂ) * (r' : ℂ) *
          modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') +
        4 * (r' : ℂ) ^ 2 *
          modalGreenABD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r') :=
  (hasDerivAt_modalGreen_rr_naive k m hab).deriv

/-- Cancellation-free second partial derivative $\frac{\partial^2 G_m}{\partial r^2}$. -/
theorem hasDerivAt_modalGreen_rr (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ modalGreen k m u z r' z') s) (cylSecondDerivRR r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDabAddD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r := by
  refine (hasDerivAt_modalGreen_rr_naive k m hab).congr_deriv ?_
  rw [modalGreenABD2aAddDab_eq k m.natAbs hab, modalGreenABDabAddD2b_eq k m.natAbs hab,
    cylSecondDerivRR_eq_naive]

/-- `deriv` form of `hasDerivAt_modalGreen_rr`. -/
theorem deriv_modalGreen_rr (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ deriv (fun u ↦ modalGreen k m u z r' z') s) r = cylSecondDerivRR r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDabAddD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_rr k m hab).deriv

/-- Cancellation-free second partial derivative $\frac{\partial^2 G_m}{\partial r'^2}$. -/
theorem hasDerivAt_modalGreen_r'r' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s' ↦ deriv (fun u' ↦ modalGreen k m r z u' z') s') (cylSecondDerivR'R' r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDabAddD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r' := by
  refine (hasDerivAt_second_along k m hab (hasDerivAt_a_r' r z r' z') (hasDerivAt_b_r' r r')
    ((hasDerivAt_id' r').const_mul 2) (hasDerivAt_const r' (2 * r)) fun s' hs' ↦ ?_).congr_deriv
    ?_
  · rw [deriv_modalGreen_r' k m hs', modalGreenABDaAddDb_eq k m.natAbs hs',
      cylFirstDerivR'_eq_naive]; push_cast; rfl
  · rw [modalGreenABD2aAddDab_eq k m.natAbs hab, modalGreenABDabAddD2b_eq k m.natAbs hab,
      cylSecondDerivR'R'_eq_naive]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_r'r'`. -/
theorem deriv_modalGreen_r'r' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s' ↦ deriv (fun u' ↦ modalGreen k m r z u' z') s') r' = cylSecondDerivR'R' r r'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDabAddD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_r'r' k m hab).deriv

/-- Mixed second partial derivative $\frac{\partial^2 G_m}{\partial r \partial r'}$. -/
theorem hasDerivAt_modalGreen_rr' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s ↦ deriv (fun u' ↦ modalGreen k m s z u' z') r') (cylSecondDerivRR' r r'
      (modalGreenABDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDabAddD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r := by
  refine (hasDerivAt_second_along k m hab (hasDerivAt_a_r r z r' z') (hasDerivAt_b_r r r')
    (hasDerivAt_const r (2 * r')) ((hasDerivAt_id' r).const_mul 2) fun s hs ↦ ?_).congr_deriv ?_
  · rw [deriv_modalGreen_r' k m hs, modalGreenABDaAddDb_eq k m.natAbs hs,
      cylFirstDerivR'_eq_naive]; push_cast; rfl
  · rw [modalGreenABD2aAddDab_eq k m.natAbs hab, modalGreenABDabAddD2b_eq k m.natAbs hab,
      cylSecondDerivRR'_eq_naive]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_rr'`. -/
theorem deriv_modalGreen_rr' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ deriv (fun u' ↦ modalGreen k m s z u' z') r') r = cylSecondDerivRR' r r'
      (modalGreenABDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDabAddD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_rr' k m hab).deriv

/-- Mixed second partial derivative $\frac{\partial^2 G_m}{\partial r \partial z}$. -/
theorem hasDerivAt_modalGreen_rz (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s ↦ deriv (fun w ↦ modalGreen k m s w r' z') z) (cylSecondDerivRZ r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r := by
  refine (hasDerivAt_second_along k m hab (hasDerivAt_a_r r z r' z') (hasDerivAt_b_r r r')
    (hasDerivAt_const r (2 * (z - z'))) (hasDerivAt_const r 0) fun s hs ↦ ?_).congr_deriv ?_
  · rw [deriv_modalGreen_z k m hs, cylFirstDerivZ_def]; push_cast; ring
  · rw [modalGreenABD2aAddDab_eq k m.natAbs hab, cylSecondDerivRZ_eq_naive]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_rz`. -/
theorem deriv_modalGreen_rz (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ deriv (fun w ↦ modalGreen k m s w r' z') z) r = cylSecondDerivRZ r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_rz k m hab).deriv

/-- Mixed second partial derivative $\frac{\partial^2 G_m}{\partial r' \partial z}$. -/
theorem hasDerivAt_modalGreen_r'z (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s' ↦ deriv (fun w ↦ modalGreen k m r w s' z') z) (cylSecondDerivR'Z r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r' := by
  refine (hasDerivAt_second_along k m hab (hasDerivAt_a_r' r z r' z') (hasDerivAt_b_r' r r')
    (hasDerivAt_const r' (2 * (z - z'))) (hasDerivAt_const r' 0) fun s' hs' ↦ ?_).congr_deriv ?_
  · rw [deriv_modalGreen_z k m hs', cylFirstDerivZ_def]; push_cast; ring
  · rw [modalGreenABD2aAddDab_eq k m.natAbs hab, cylSecondDerivR'Z_eq_naive]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_r'z`. -/
theorem deriv_modalGreen_r'z (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s' ↦ deriv (fun w ↦ modalGreen k m r w s' z') z) r' = cylSecondDerivR'Z r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_r'z k m hab).deriv

/-- Second partial derivative $\frac{\partial^2 G_m}{\partial z^2}$. -/
theorem hasDerivAt_modalGreen_zz (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ modalGreen k m r u r' z') w) (cylSecondDerivZZ z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) z := by
  have hc1 : HasDerivAt (fun w : ℝ ↦ 2 * (w - z')) 2 z :=
    (((hasDerivAt_id' z).fun_sub (hasDerivAt_const z z')).const_mul 2).congr_deriv (by ring)
  refine (hasDerivAt_second_along k m hab (hasDerivAt_a_z r z r' z')
    (hasDerivAt_const z (2 * r * r')) hc1 (hasDerivAt_const z 0) fun w hw ↦ ?_).congr_deriv ?_
  · rw [deriv_modalGreen_z k m hw, cylFirstDerivZ_def]; push_cast; ring
  · rw [cylSecondDerivZZ_def]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_zz`. -/
theorem deriv_modalGreen_zz (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w ↦ deriv (fun u ↦ modalGreen k m r u r' z') w) z = cylSecondDerivZZ z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_zz k m hab).deriv

/-- Mixed second partial derivative $\frac{\partial^2 G_m}{\partial r \partial z'}$. -/
theorem hasDerivAt_modalGreen_rz' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s ↦ deriv (fun w' ↦ modalGreen k m s z r' w') z') (cylSecondDerivRZ' r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r := by
  rw [cylSecondDerivRZ'_eq_neg]
  refine (hasDerivAt_modalGreen_rz k m hab).neg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_abs_lt (hasDerivAt_a_r r z r' z').continuousAt
    (hasDerivAt_b_r r r').continuousAt hab] with s hs; exact deriv_modalGreen_z'_eq_neg k m hs

/-- `deriv` form of `hasDerivAt_modalGreen_rz'`. -/
theorem deriv_modalGreen_rz' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ deriv (fun w' ↦ modalGreen k m s z r' w') z') r = cylSecondDerivRZ' r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_rz' k m hab).deriv

/-- Axial antisymmetry $\frac{\partial^2 G_m}{\partial r \partial z'} =
-\frac{\partial^2 G_m}{\partial r \partial z}$. -/
theorem deriv_modalGreen_rz'_eq_neg (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s ↦ deriv (fun w' ↦ modalGreen k m s z r' w') z') r =
      -deriv (fun s ↦ deriv (fun w ↦ modalGreen k m s w r' z') z) r := by
  rw [deriv_modalGreen_rz' k m hab, deriv_modalGreen_rz k m hab, cylSecondDerivRZ'_eq_neg]

/-- Mixed second partial derivative $\frac{\partial^2 G_m}{\partial r' \partial z'}$. -/
theorem hasDerivAt_modalGreen_r'z' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun s' ↦ deriv (fun w' ↦ modalGreen k m r z s' w') z') (cylSecondDerivR'Z' r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) r' := by
  rw [cylSecondDerivR'Z'_eq_neg]
  refine (hasDerivAt_modalGreen_r'z k m hab).neg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_abs_lt (hasDerivAt_a_r' r z r' z').continuousAt
    (hasDerivAt_b_r' r r').continuousAt hab] with s' hs'; exact deriv_modalGreen_z'_eq_neg k m hs'

/-- `deriv` form of `hasDerivAt_modalGreen_r'z'`. -/
theorem deriv_modalGreen_r'z' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s' ↦ deriv (fun w' ↦ modalGreen k m r z s' w') z') r' = cylSecondDerivR'Z' r z r' z'
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_r'z' k m hab).deriv

/-- Axial antisymmetry $\frac{\partial^2 G_m}{\partial r' \partial z'} =
-\frac{\partial^2 G_m}{\partial r' \partial z}$. -/
theorem deriv_modalGreen_r'z'_eq_neg (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun s' ↦ deriv (fun w' ↦ modalGreen k m r z s' w') z') r' =
      -deriv (fun s' ↦ deriv (fun w ↦ modalGreen k m r w s' z') z) r' := by
  rw [deriv_modalGreen_r'z' k m hab, deriv_modalGreen_r'z k m hab, cylSecondDerivR'Z'_eq_neg]

/-- Mixed second partial derivative $\frac{\partial^2 G_m}{\partial z \partial z'}$. -/
theorem hasDerivAt_modalGreen_zz' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun w ↦ deriv (fun w' ↦ modalGreen k m r w r' w') z') (cylSecondDerivZZ' z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) z := by
  rw [cylSecondDerivZZ'_eq_neg]
  refine (hasDerivAt_modalGreen_zz k m hab).neg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_abs_lt (hasDerivAt_a_z r z r' z').continuousAt
    continuousAt_const hab] with w hw; exact deriv_modalGreen_z'_eq_neg k m hw

/-- `deriv` form of `hasDerivAt_modalGreen_zz'`. -/
theorem deriv_modalGreen_zz' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w ↦ deriv (fun w' ↦ modalGreen k m r w r' w') z') z = cylSecondDerivZZ' z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_zz' k m hab).deriv

/-- Axial antisymmetry $\frac{\partial^2 G_m}{\partial z \partial z'} =
-\frac{\partial^2 G_m}{\partial z^2}$. -/
theorem deriv_modalGreen_zz'_eq_neg (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w ↦ deriv (fun w' ↦ modalGreen k m r w r' w') z') z =
      -deriv (fun w ↦ deriv (fun u ↦ modalGreen k m r u r' z') w) z := by
  rw [deriv_modalGreen_zz' k m hab, deriv_modalGreen_zz k m hab, cylSecondDerivZZ'_eq_neg]

/-- Second partial derivative $\frac{\partial^2 G_m}{\partial z'^2}$. -/
theorem hasDerivAt_modalGreen_z'z' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    HasDerivAt (fun w' ↦ deriv (fun u' ↦ modalGreen k m r z r' u') w') (cylSecondDerivZ'Z' z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))) z' := by
  have hc1 : HasDerivAt (fun w' : ℝ ↦ 2 * (w' - z)) 2 z' :=
    (((hasDerivAt_id' z').fun_sub (hasDerivAt_const z' z)).const_mul 2).congr_deriv (by ring)
  refine (hasDerivAt_second_along k m hab (hasDerivAt_a_z' r z r' z')
    (hasDerivAt_const z' (2 * r * r')) hc1 (hasDerivAt_const z' 0) fun w' hw' ↦ ?_).congr_deriv ?_
  · rw [deriv_modalGreen_z' k m hw', cylFirstDerivZ'_def]; push_cast; ring
  · rw [cylSecondDerivZ'Z'_def]; push_cast; ring

/-- `deriv` form of `hasDerivAt_modalGreen_z'z'`. -/
theorem deriv_modalGreen_z'z' (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w' ↦ deriv (fun u' ↦ modalGreen k m r z r' u') w') z' = cylSecondDerivZ'Z' z z'
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) :=
  (hasDerivAt_modalGreen_z'z' k m hab).deriv

/-- Axial symmetry $\frac{\partial^2 G_m}{\partial z'^2} =
\frac{\partial^2 G_m}{\partial z^2}$. -/
theorem deriv_modalGreen_z'z'_eq (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    deriv (fun w' ↦ deriv (fun u' ↦ modalGreen k m r z r' u') w') z' =
      deriv (fun w ↦ deriv (fun u ↦ modalGreen k m r u r' z') w) z := by
  rw [deriv_modalGreen_z'z' k m hab, deriv_modalGreen_zz k m hab, cylSecondDerivZ'Z'_eq]

end CylindricalSecondDerivatives

end Papers.arxiv_2605_09952
