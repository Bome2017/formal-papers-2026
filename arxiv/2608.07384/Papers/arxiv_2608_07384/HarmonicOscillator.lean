module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Goldberg, Antoine Vinciguerra, "A
   Formalization of the Laplace Transform and Its Inversion in Lean 4", arXiv:2608.07384,
   https://arxiv.org/abs/2608.07384. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07384.Properties

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Laplace-Domain Solution of the Harmonic Oscillator

Formalizes the Laplace-transform solution of the initial-value problem
`y''(t) + ω² y(t) = 0`, `y(0) = 0`, `y'(0) = ω` on `(0, ∞)` from arXiv:2608.07384
(Sections 1, 2.4, and 3.8; eqs. `eq:oscillator` and `eq:oscillator-algebra`), identifying
`ℒ(y)(s)` on the right half-plane `Re s > 0` with `ω / (s² + ω²)` and with the Laplace transform
of `sin (ω t)` (both in exponential form and via `Complex.sin`).

## Main results

- `Papers.arxiv_2608_07384.harmonic_oscillator_algebra`: algebraic Laplace-domain equation
  `(s² + ω²) ℒ(y)(s) = ω`.
- `Papers.arxiv_2608_07384.harmonic_oscillator_laplace_value`: closed form
  `ℒ(y)(s) = ω / (s² + ω²)` for `Re s > 0`.
- `Papers.arxiv_2608_07384.harmonic_oscillator_laplace_eq`: identification of `ℒ(y)(s)` with
  the Laplace transform of `(e^{iωt} - e^{-iωt}) / (2i)`.
- `Papers.arxiv_2608_07384.harmonic_oscillator_laplace_eq_sin`: identification of `ℒ(y)(s)`
  with `ℒ(t ↦ sin (ω t))(s)`.
- `Papers.arxiv_2608_07384.harmonic_oscillator_witness_sin`: concrete joint-hypothesis witness
  showing `y(t) = sin (ω t)` satisfies every hypothesis of the harmonic-oscillator theorem.
-/

public section

namespace Papers.arxiv_2608_07384

open MeasureTheory Set Filter Topology

section HarmonicOscillator

/-- Algebraic Laplace-domain equation (`eq:oscillator-algebra`) for the harmonic oscillator
`y''(t) + ω² y(t) = 0`, `y(0) = 0`, `y'(0) = ω`: `(s² + ω²) ℒ(y)(s) = ω`. -/
theorem harmonic_oscillator_algebra {y : ℝ → ℂ} {ω : ℝ} {s : ℂ}
    (hy_smooth : ContDiff ℝ 2 y)
    (hy_ode : ∀ t ∈ Ioi (0 : ℝ), iteratedDeriv 2 y t + (ω : ℂ) ^ 2 * y t = 0)
    (hy0 : y 0 = 0)
    (hy1 : deriv y 0 = (ω : ℂ))
    (hy_int : IntegrableOn (fun t : ℝ ↦ y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy2_int : IntegrableOn
      (fun t : ℝ ↦ iteratedDeriv 2 y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy_lim : Tendsto
      (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * (s * y T + deriv y T)) atTop (𝓝 0)) :
    (s ^ 2 + (ω : ℂ) ^ 2) * laplaceTransform y s = (ω : ℂ) := by
  have hlim_sum : Tendsto
      (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) *
        ∑ k ∈ Finset.range 2, s ^ (2 - 1 - k) * iteratedDeriv k y T)
      atTop (𝓝 0) := by
    refine hy_lim.congr fun T ↦ ?_
    simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  have hderiv2 := laplaceTransform_iteratedDeriv 2 hy_smooth hy_int hy2_int hlim_sum
  have hinit : ∑ k ∈ Finset.range 2, s ^ (2 - 1 - k) * iteratedDeriv k y 0 = (ω : ℂ) := by
    simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, hy0, hy1]
  rw [hinit] at hderiv2
  have hode_zero :
      laplaceTransform (fun t : ℝ ↦ iteratedDeriv 2 y t + (ω : ℂ) ^ 2 * y t) s = 0 := by
    rw [laplaceTransform_congr_Ioi hy_ode, laplaceTransform_zero]
  have hscaled_int :
      IntegrableOn (fun t : ℝ ↦ (ω : ℂ) ^ 2 * y t * Complex.exp (-s * (t : ℂ))) (Ioi 0) := by
    have hrew : (fun t : ℝ ↦ (ω : ℂ) ^ 2 * y t * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ ↦ (ω : ℂ) ^ 2 * (y t * Complex.exp (-s * (t : ℂ))) := by
      funext t
      ring
    rw [hrew]
    exact hy_int.const_mul ((ω : ℂ) ^ 2)
  rw [laplaceTransform_add hy2_int hscaled_int, laplaceTransform_const_mul, hderiv2] at hode_zero
  linear_combination hode_zero

/-- Closed-form Laplace transform of any solution to the harmonic-oscillator IVP on `Re s > 0`:
`ℒ(y)(s) = ω / (s² + ω²)`. -/
theorem harmonic_oscillator_laplace_value {y : ℝ → ℂ} {ω : ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hy_smooth : ContDiff ℝ 2 y)
    (hy_ode : ∀ t ∈ Ioi (0 : ℝ), iteratedDeriv 2 y t + (ω : ℂ) ^ 2 * y t = 0)
    (hy0 : y 0 = 0)
    (hy1 : deriv y 0 = (ω : ℂ))
    (hy_int : IntegrableOn (fun t : ℝ ↦ y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy2_int : IntegrableOn
      (fun t : ℝ ↦ iteratedDeriv 2 y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy_lim : Tendsto
      (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * (s * y T + deriv y T)) atTop (𝓝 0)) :
    laplaceTransform y s = (ω : ℂ) / (s ^ 2 + (ω : ℂ) ^ 2) := by
  have halg := harmonic_oscillator_algebra hy_smooth hy_ode hy0 hy1 hy_int hy2_int hy_lim
  have hne : s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := sq_add_sq_ne_zero hs ω
  exact eq_div_of_mul_eq hne (by simpa [mul_comm] using halg)

/-- `harmonic_oscillator_laplace_eq` (Section 3.8 of arXiv:2608.07384): identifies the Laplace
transform of any solution to `y'' + ω² y = 0`, `y(0) = 0`, `y'(0) = ω` on `Re s > 0` with the
Laplace transform of `(e^{iωt} - e^{-iωt}) / (2i)`. -/
theorem harmonic_oscillator_laplace_eq {y : ℝ → ℂ} {ω : ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hy_smooth : ContDiff ℝ 2 y)
    (hy_ode : ∀ t ∈ Ioi (0 : ℝ), iteratedDeriv 2 y t + (ω : ℂ) ^ 2 * y t = 0)
    (hy0 : y 0 = 0)
    (hy1 : deriv y 0 = (ω : ℂ))
    (hy_int : IntegrableOn (fun t : ℝ ↦ y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy2_int : IntegrableOn
      (fun t : ℝ ↦ iteratedDeriv 2 y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy_lim : Tendsto
      (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * (s * y T + deriv y T)) atTop (𝓝 0)) :
    laplaceTransform y s =
      laplaceTransform
        (fun t : ℝ ↦
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) / (2 * Complex.I)) s := by
  rw [harmonic_oscillator_laplace_value hs hy_smooth hy_ode hy0 hy1 hy_int hy2_int hy_lim,
    laplaceTransform_sin_exp ω hs]

/-- Equivalent `Complex.sin` formulation of `harmonic_oscillator_laplace_eq`: identifies `ℒ(y)(s)`
with `ℒ(t ↦ sin (ω t))(s)` on `Re s > 0`. -/
theorem harmonic_oscillator_laplace_eq_sin {y : ℝ → ℂ} {ω : ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hy_smooth : ContDiff ℝ 2 y)
    (hy_ode : ∀ t ∈ Ioi (0 : ℝ), iteratedDeriv 2 y t + (ω : ℂ) ^ 2 * y t = 0)
    (hy0 : y 0 = 0)
    (hy1 : deriv y 0 = (ω : ℂ))
    (hy_int : IntegrableOn (fun t : ℝ ↦ y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy2_int : IntegrableOn
      (fun t : ℝ ↦ iteratedDeriv 2 y t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hy_lim : Tendsto
      (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * (s * y T + deriv y T)) atTop (𝓝 0)) :
    laplaceTransform y s = laplaceTransform (fun t : ℝ ↦ Complex.sin ((ω : ℂ) * (t : ℂ))) s := by
  rw [harmonic_oscillator_laplace_value hs hy_smooth hy_ode hy0 hy1 hy_int hy2_int hy_lim,
    laplaceTransform_sin ω hs]

/-- Non-degenerate joint-hypothesis witness for the harmonic-oscillator theorems: for every
`ω : ℝ` and `s : ℂ` with `Re s > 0`, `y(t) = sin (ω t)` satisfies every regularity, ODE,
initial-value, integrability, and boundary-decay hypothesis. -/
theorem harmonic_oscillator_witness_sin (ω : ℝ) {s : ℂ} (hs : 0 < s.re) :
    ContDiff ℝ 2 (fun t : ℝ ↦ Complex.sin ((ω : ℂ) * (t : ℂ))) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u : ℝ ↦ Complex.sin ((ω : ℂ) * (u : ℂ))) t +
          (ω : ℂ) ^ 2 * Complex.sin ((ω : ℂ) * (t : ℂ)) = 0) ∧
      Complex.sin ((ω : ℂ) * ((0 : ℝ) : ℂ)) = 0 ∧
      deriv (fun u : ℝ ↦ Complex.sin ((ω : ℂ) * (u : ℂ))) 0 = (ω : ℂ) ∧
      IntegrableOn
        (fun t : ℝ ↦ Complex.sin ((ω : ℂ) * (t : ℂ)) * Complex.exp (-s * (t : ℂ))) (Ioi 0) ∧
      IntegrableOn
        (fun t : ℝ ↦
          iteratedDeriv 2 (fun u : ℝ ↦ Complex.sin ((ω : ℂ) * (u : ℂ))) t *
            Complex.exp (-s * (t : ℂ))) (Ioi 0) ∧
      Tendsto
        (fun T : ℝ ↦
          Complex.exp (-s * (T : ℂ)) *
            (s * Complex.sin ((ω : ℂ) * (T : ℂ)) +
              deriv (fun u : ℝ ↦ Complex.sin ((ω : ℂ) * (u : ℂ))) T))
        atTop (𝓝 0) := by
  let y : ℝ → ℂ := fun t ↦ Complex.sin ((ω : ℂ) * (t : ℂ))
  have hsmooth : ContDiff ℝ 2 y := by
    have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ (ω : ℂ) * (t : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact (Complex.contDiff_sin.restrict_scalars ℝ).comp hlin
  have hderiv1 : deriv y = fun t : ℝ ↦ (ω : ℂ) * Complex.cos ((ω : ℂ) * (t : ℂ)) := by
    funext t
    have h1 : HasDerivAt (fun z : ℂ ↦ (ω : ℂ) * z) (ω : ℂ) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (ω : ℂ)
    have h2 : HasDerivAt y (Complex.cos ((ω : ℂ) * (t : ℂ)) * (ω : ℂ)) t :=
      ((Complex.hasDerivAt_sin ((ω : ℂ) * (t : ℂ))).comp (t : ℂ) h1).comp_ofReal
    simpa [mul_comm] using h2.deriv
  have hderiv2 : iteratedDeriv 2 y = fun t : ℝ ↦ -((ω : ℂ) ^ 2) * y t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    funext t
    have h1 : HasDerivAt (fun z : ℂ ↦ (ω : ℂ) * z) (ω : ℂ) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (ω : ℂ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.cos ((ω : ℂ) * (x : ℂ)))
        (-Complex.sin ((ω : ℂ) * (t : ℂ)) * (ω : ℂ)) t :=
      ((Complex.hasDerivAt_cos ((ω : ℂ) * (t : ℂ))).comp (t : ℂ) h1).comp_ofReal
    have h3 := h2.const_mul (ω : ℂ)
    have heq : (ω : ℂ) * (-Complex.sin ((ω : ℂ) * (t : ℂ)) * (ω : ℂ)) =
        -((ω : ℂ) ^ 2) * y t := by
      simp only [y]
      ring
    rw [heq] at h3
    exact h3.deriv
  have hode : ∀ t ∈ Ioi (0 : ℝ), iteratedDeriv 2 y t + (ω : ℂ) ^ 2 * y t = 0 := by
    intro t _
    rw [hderiv2]
    ring
  have hy0 : y 0 = 0 := by simp [y]
  have hy1 : deriv y 0 = (ω : ℂ) := by
    rw [hderiv1]
    simp
  have hbound_sin : ∀ t : ℝ, ‖y t‖ ≤ 1 := by
    intro t
    have hreal : y t = ((Real.sin (ω * t) : ℝ) : ℂ) := by
      simp [y, Complex.ofReal_sin]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one (ω * t)
  have hbound_cos : ∀ t : ℝ, ‖Complex.cos ((ω : ℂ) * (t : ℂ))‖ ≤ 1 := by
    intro t
    have hreal : Complex.cos ((ω : ℂ) * (t : ℂ)) = ((Real.cos (ω * t) : ℝ) : ℂ) := by
      simp [Complex.ofReal_cos]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one (ω * t)
  have hexp_int : IntegrableOn (fun t : ℝ ↦ ‖Complex.exp (-s * (t : ℂ))‖) (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ 0 * Complex.exp (-s * (t : ℂ))‖) (Ioi 0) :=
      (integrableOn_pow_mul_cexp_Ioi 0 hs).norm
    exact h0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  have hy_int : IntegrableOn (fun t : ℝ ↦ y t * Complex.exp (-s * (t : ℂ))) (Ioi 0) := by
    refine hexp_int.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    calc
      ‖y t‖ * ‖Complex.exp (-s * (t : ℂ))‖ ≤ 1 * ‖Complex.exp (-s * (t : ℂ))‖ :=
        mul_le_mul_of_nonneg_right (hbound_sin t) (norm_nonneg _)
      _ = ‖Complex.exp (-s * (t : ℂ))‖ := one_mul _
  have hy2_int :
      IntegrableOn (fun t : ℝ ↦ iteratedDeriv 2 y t * Complex.exp (-s * (t : ℂ))) (Ioi 0) := by
    rw [hderiv2]
    have hrew : (fun t : ℝ ↦ -((ω : ℂ) ^ 2) * y t * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ ↦ -((ω : ℂ) ^ 2) * (y t * Complex.exp (-s * (t : ℂ))) := by
      funext t
      ring
    rw [hrew]
    exact hy_int.const_mul (-((ω : ℂ) ^ 2))
  have hy_lim : Tendsto
      (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * (s * y T + deriv y T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp0 : Tendsto (fun T : ℝ ↦ ‖Complex.exp (-s * (T : ℂ))‖) atTop (𝓝 0) := by
      have h := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pow_mul_cexp_neg_atTop 0 hs)
      simpa using h
    have hdom : Tendsto (fun T : ℝ ↦ ‖Complex.exp (-s * (T : ℂ))‖ * (‖s‖ + ‖(ω : ℂ)‖))
        atTop (𝓝 0) := by
      simpa using hexp0.mul_const (‖s‖ + ‖(ω : ℂ)‖)
    refine squeeze_zero (fun T ↦ norm_nonneg _) (fun T ↦ ?_) hdom
    rw [norm_mul, hderiv1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      ‖s * y T + (ω : ℂ) * Complex.cos ((ω : ℂ) * (T : ℂ))‖
          ≤ ‖s * y T‖ + ‖(ω : ℂ) * Complex.cos ((ω : ℂ) * (T : ℂ))‖ := norm_add_le _ _
      _ = ‖s‖ * ‖y T‖ + ‖(ω : ℂ)‖ * ‖Complex.cos ((ω : ℂ) * (T : ℂ))‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ ‖s‖ * 1 + ‖(ω : ℂ)‖ * 1 := by
            gcongr
            · exact hbound_sin T
            · exact hbound_cos T
      _ = ‖s‖ + ‖(ω : ℂ)‖ := by ring
  exact ⟨hsmooth, hode, hy0, hy1, hy_int, hy2_int, hy_lim⟩

end HarmonicOscillator

end Papers.arxiv_2608_07384
