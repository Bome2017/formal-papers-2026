module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. I. Hurtado, G. Cortés-Guillén, "Taming
   nonlinear energy diffusion: The case of time-crystal energy condensates", arXiv:2607.07325
   (v1), https://arxiv.org/abs/2607.07325v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2607_07325.HydrodynamicCoefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Packing Driving Field and Time-Crystal Instability

Formalization of Section IV.B (`\subsection{Packing driving field and time crystals}`) of
P. I. Hurtado and G. Cortés-Guillén, *Taming nonlinear energy diffusion: The case of time-crystal
energy condensates*, `arXiv:2607.07325v1`.

## Main declarations

- `packingOrderParam`: the complex `m`th-order spatial packing order parameter `z_m[\rho]`
  (`\eqref{packingOPd}`), together with vanishing on homogeneous states, the unit-disk bound
  `‖z_m[\rho]‖ ≤ 1`, and spatial shift covariance.
- `packingField`, `singleModeField`, `modulatedMultiModeField`: the `m`th-order packing field
  `\mathcal{E}_x^{(m)}[\rho]` (`\eqref{packingfield}`), its polar amplitude-phase representation,
  spatial derivative, and dynamic multi-mode superpositions (`\eqref{Emodul}`).
- `criticalCouplingOfCoeffs`, `criticalCouplingOfCoeffs_of_einstein`: the critical coupling
  `\lambda_c^{(m)} = 4 \pi m D(\rho_0) \rho_0 / \sigma(\rho_0) = 2 \pi m \rho_0^{-1}`
  (`\eqref{criticalpoint}`).
- `fourierModePerturb`, `modeGrowthRate`, `linearTravelingWave`,
  `linearTravelingWave_satisfies_pde`: exact action of `z_m` and `\mathcal{E}_x^{(m)}` on `m`th
  Fourier modes, stability threshold across `\lambda_c^{(m)}`, and exact traveling-wave
  solutions of the linearized hydrodynamic PDE.

## Source correspondence

- `controlling-energy-diffusion-subm-v3.tex`, lines 349–403: packing driving field
  `\eqref{packingfield}`, complex packing order parameter `\eqref{packingOPd}`, critical
  coupling threshold `\eqref{criticalpoint}`, and time-modulated multi-mode field
  `\eqref{Emodul}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07325

open Complex Filter MeasureTheory Set
open scoped Interval

noncomputable section

/-! ### Complex Packing Order Parameter -/

/-- Complex `m`th-order packing order parameter `z_m[\rho]` (`\eqref{packingOPd}`) for a spatial
energy density profile `ρ : ℝ → ℝ` with mean density `ρ₀`. -/
def packingOrderParam (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) : ℂ :=
  (ρ₀⁻¹ : ℂ) *
    ∫ x in (0 : ℝ)..1,
      (ρ x : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))

/-- Unfolding lemma for `packingOrderParam`. -/
theorem packingOrderParam_def (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) :
    packingOrderParam m ρ₀ ρ =
      (ρ₀⁻¹ : ℂ) *
        ∫ x in (0 : ℝ)..1,
          (ρ x : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x)) :=
  rfl

private lemma integral_exp_I_two_pi_mul {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x)) = 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℂ := Complex.I * (2 * Real.pi * (m : ℝ))
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero Complex.I_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hm_ne)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ c⁻¹ * Complex.exp (c * y))
        (Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul c
    have h2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * y)) (Complex.exp (c * x) * (c * 1)) x :=
      Complex.hasDerivAt_exp (c * x) |>.comp x h1
    have h3 : HasDerivAt (fun y : ℝ ↦ c⁻¹ * Complex.exp (c * y))
        (c⁻¹ * (Complex.exp (c * x) * (c * 1))) x := h2.const_mul c⁻¹
    refine h3.congr_deriv ?_
    have hcx : c * (x : ℂ) = Complex.I * (2 * Real.pi * (m : ℝ) * x) := by
      dsimp [c]
      ring
    rw [hcx]
    field_simp [hc]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hc1 : c * (1 : ℝ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [c]
    ring
  rw [hc1, Complex.exp_nat_mul_two_pi_mul_I]
  simp

/-- For any positive harmonic `m ≥ 1`, the packing order parameter vanishes on a spatially
homogeneous profile `ρ(x) = ρ₀`. -/
@[simp]
theorem packingOrderParam_const {m : ℕ} {ρ₀ : ℝ} (hm : 1 ≤ m) (_hρ₀ : ρ₀ ≠ 0) :
    packingOrderParam m ρ₀ (fun _ ↦ ρ₀) = 0 := by
  rw [packingOrderParam_def, intervalIntegral.integral_const_mul, integral_exp_I_two_pi_mul hm]
  simp

/-- On any nonnegative density profile with mean `∫₀¹ ρ(x) dx = ρ₀ > 0`, the packing order
parameter satisfies `‖z_m[\rho]‖ ≤ 1`. -/
theorem norm_packingOrderParam_le_one (m : ℕ) {ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ρ x)
    (hρ_int : IntervalIntegrable ρ volume 0 1) (hρ_mean : ∫ x in (0 : ℝ)..1, ρ x = ρ₀) :
    ‖packingOrderParam m ρ₀ ρ‖ ≤ 1 := by
  rw [packingOrderParam_def, norm_mul]
  have hnorm_inv : ‖((ρ₀ : ℂ)⁻¹)‖ = ρ₀⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ₀)]
  rw [hnorm_inv]
  have hbound :
      ‖∫ x in (0 : ℝ)..1, (ρ x : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))‖ ≤
        ∫ x in (0 : ℝ)..1, ρ x := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hρ_int
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ_nonneg x hx')]
    have hexp_eq : Complex.I * (2 * Real.pi * (m : ℝ) * x) =
        ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hρ_mean] at hbound
  calc
    ρ₀⁻¹ *
        ‖∫ x in (0 : ℝ)..1, (ρ x : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))‖
      ≤ ρ₀⁻¹ * ρ₀ := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hρ₀.le)
    _ = 1 := inv_mul_cancel₀ hρ₀.ne'

/-- Spatial translation covariance: translating a `1`-periodic profile by `x₀` multiplies
`z_m[\rho]` by the phase factor `exp(i 2 π m x₀)`. -/
theorem packingOrderParam_shift (m : ℕ) (ρ₀ : ℝ) {ρ : ℝ → ℝ}
    (hρ_per : ∀ x, ρ (x + 1) = ρ x) (_hρ_int : IntervalIntegrable ρ volume 0 1) (x₀ : ℝ) :
    packingOrderParam m ρ₀ (fun x ↦ ρ (x - x₀)) =
      Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x₀)) * packingOrderParam m ρ₀ ρ := by
  let f : ℝ → ℂ := fun x ↦ (ρ x : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))
  have hf_per : Function.Periodic f 1 := by
    intro x
    dsimp [f]
    rw [hρ_per x]
    have hphase : Complex.I * (2 * Real.pi * (m : ℂ) * ((x + 1 : ℝ) : ℂ)) =
        Complex.I * (2 * Real.pi * (m : ℂ) * (x : ℂ)) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hphase, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hrewrite :
      (fun x : ℝ ↦ (ρ (x - x₀) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))) =
        fun x : ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x₀)) * f (x - x₀) := by
    ext x
    dsimp [f]
    have hphase : Complex.I * (2 * Real.pi * (m : ℂ) * (x : ℂ)) =
        Complex.I * (2 * Real.pi * (m : ℂ) * (x₀ : ℂ)) +
          Complex.I * (2 * Real.pi * (m : ℂ) * ((x - x₀ : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub]
      ring
    rw [hphase, Complex.exp_add]
    ring
  rw [packingOrderParam_def, packingOrderParam_def, hrewrite, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right f x₀]
  have hper_int : ∫ u in (0 - x₀)..(1 - x₀), f u = ∫ u in (0 : ℝ)..1, f u := by
    have h := hf_per.intervalIntegral_add_eq (-x₀) 0
    simpa [sub_eq_add_neg, add_comm] using h
  rw [hper_int]
  ring

/-! ### `m`th-Order Packing Field and Multi-Mode Superpositions -/

/-- The `m`th-order packing field `\mathcal{E}_x^{(m)}[\rho]` (`\eqref{packingfield}`). -/
def packingField (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (packingOrderParam m ρ₀ ρ * Complex.exp (-Complex.I * (2 * Real.pi * (m : ℝ) * x))).im

/-- Unfolding lemma for `packingField`. -/
theorem packingField_def (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    packingField m ρ₀ ρ x =
      (packingOrderParam m ρ₀ ρ * Complex.exp (-Complex.I * (2 * Real.pi * (m : ℝ) * x))).im :=
  rfl

/-- Polar representation `\mathcal{E}_x^{(m)}[\rho] = |z_m| \sin(\varphi_m - 2\pi m x)`
(`\eqref{packingfield}`). -/
theorem packingField_eq_norm_mul_sin (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    packingField m ρ₀ ρ x =
      ‖packingOrderParam m ρ₀ ρ‖ *
        Real.sin (Complex.arg (packingOrderParam m ρ₀ ρ) - 2 * Real.pi * (m : ℝ) * x) := by
  let z : ℂ := packingOrderParam m ρ₀ ρ
  let θ : ℝ := 2 * Real.pi * (m : ℝ) * x
  rw [packingField_def]
  have hphase_eq : (2 : ℂ) * Real.pi * ((m : ℝ) : ℂ) * (x : ℂ) = (θ : ℂ) := by
    dsimp [θ]
    push_cast
    ring
  rw [hphase_eq]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (packingOrderParam m ρ₀ ρ)]
  change ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) *
      Complex.exp (-Complex.I * (θ : ℂ))).im =
    ‖z‖ * Real.sin (Complex.arg z - θ)
  have hprod : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) *
      Complex.exp (-Complex.I * (θ : ℂ)) =
      (‖z‖ : ℂ) * Complex.exp (((Complex.arg z - θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  ring

/-- For `m ≥ 1` and `ρ₀ ≠ 0`, the packing field vanishes identically on a homogeneous density
profile. -/
@[simp]
theorem packingField_const {m : ℕ} {ρ₀ : ℝ} (hm : 1 ≤ m) (hρ₀ : ρ₀ ≠ 0) (x : ℝ) :
    packingField m ρ₀ (fun _ ↦ ρ₀) x = 0 := by
  rw [packingField_def, packingOrderParam_const hm hρ₀]
  simp

/-- Spatial `1`-periodicity of the `m`th-order packing field. -/
theorem packingField_periodic (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    packingField m ρ₀ ρ (x + 1) = packingField m ρ₀ ρ x := by
  rw [packingField_def, packingField_def]
  have hphase : -Complex.I * (2 * Real.pi * ((m : ℝ) : ℂ) * ((x + 1 : ℝ) : ℂ)) =
      -Complex.I * (2 * Real.pi * ((m : ℝ) : ℂ) * (x : ℂ)) +
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Int.cast_neg, Int.cast_natCast,
      Complex.ofReal_natCast]
    ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Spatial derivative of the `m`th-order packing field `\partial_x \mathcal{E}_x^{(m)}[\rho]`. -/
theorem hasDerivAt_packingField (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (packingField m ρ₀ ρ)
      (-(2 * Real.pi * (m : ℝ)) *
        (packingOrderParam m ρ₀ ρ *
          Complex.exp (-Complex.I * (2 * Real.pi * (m : ℝ) * x))).re) x := by
  let z : ℂ := packingOrderParam m ρ₀ ρ
  let ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hreal : HasDerivAt (fun y : ℝ ↦ ((ω * y : ℝ) : ℂ)) (ω : ℂ) x := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).const_mul ω)
  have hlin : HasDerivAt (fun y : ℝ ↦ -Complex.I * ((ω * y : ℝ) : ℂ)) (-Complex.I * (ω : ℂ)) x :=
    hreal.const_mul (-Complex.I)
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * ((ω * y : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ)) * (-Complex.I * (ω : ℂ))) x := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp x hlin
  have hmul : HasDerivAt (fun y : ℝ ↦ z * Complex.exp (-Complex.I * ((ω * y : ℝ) : ℂ)))
      (z * (Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ)) * (-Complex.I * (ω : ℂ)))) x :=
    hexp.const_mul z
  have him : HasDerivAt (fun y : ℝ ↦
      (z * Complex.exp (-Complex.I * ((ω * y : ℝ) : ℂ))).im)
      (Complex.imCLM (z * (Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ)) *
        (-Complex.I * (ω : ℂ))))) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hmul
  have hfn_eq : packingField m ρ₀ ρ =
      fun y : ℝ ↦ (z * Complex.exp (-Complex.I * ((ω * y : ℝ) : ℂ))).im := by
    ext y
    rw [packingField_def]
    dsimp [z, ω]
    push_cast
    ring_nf
  rw [hfn_eq]
  refine him.congr_deriv ?_
  have halg : z * (Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ)) * (-Complex.I * (ω : ℂ))) =
      (-(ω : ℂ) * Complex.I) * (z * Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ))) := by
    ring
  change (z * (Complex.exp (-Complex.I * ((ω * x : ℝ) : ℂ)) * (-Complex.I * (ω : ℂ)))).im = _
  rw [halg]
  dsimp [z, ω]
  push_cast
  simp [Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]

/-- External field `E_x[\rho] = E_0 + \lambda \mathcal{E}_x^{(m)}[\rho]` with a constant bulk
field `E₀` and a single `m`th-order packing component. -/
def singleModeField (E₀ lam : ℝ) (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  E₀ + lam * packingField m ρ₀ ρ x

/-- Unfolding lemma for `singleModeField`. -/
theorem singleModeField_def (E₀ lam : ℝ) (m : ℕ) (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    singleModeField E₀ lam m ρ₀ ρ x = E₀ + lam * packingField m ρ₀ ρ x :=
  rfl

/-- Time-modulated multi-mode packing field
`E_x[\rho] = E_0 + \sum_m \lambda_m(t) \mathcal{E}_x^{(m)}[\rho]` (`\eqref{Emodul}`). -/
def modulatedMultiModeField (E₀ : ℝ) (modes : Finset ℕ) (lam : ℕ → ℝ → ℝ)
    (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  E₀ + ∑ m ∈ modes, lam m t * packingField m ρ₀ ρ x

/-- Unfolding lemma for `modulatedMultiModeField`. -/
theorem modulatedMultiModeField_def (E₀ : ℝ) (modes : Finset ℕ) (lam : ℕ → ℝ → ℝ)
    (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x t : ℝ) :
    modulatedMultiModeField E₀ modes lam ρ₀ ρ x t =
      E₀ + ∑ m ∈ modes, lam m t * packingField m ρ₀ ρ x :=
  rfl

/-- A singleton mode set in `modulatedMultiModeField` reduces to `singleModeField`. -/
@[simp]
theorem modulatedMultiModeField_singleton (E₀ : ℝ) (m : ℕ) (lam : ℕ → ℝ → ℝ)
    (ρ₀ : ℝ) (ρ : ℝ → ℝ) (x t : ℝ) :
    modulatedMultiModeField E₀ {m} lam ρ₀ ρ x t = singleModeField E₀ (lam m t) m ρ₀ ρ x := by
  simp [modulatedMultiModeField_def, singleModeField_def]

/-- On a homogeneous density profile, a dynamic multi-mode field with positive modes reduces to
the constant bulk driving field `E₀`. -/
theorem modulatedMultiModeField_const (E₀ : ℝ) (modes : Finset ℕ) (lam : ℕ → ℝ → ℝ)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hmodes : ∀ m ∈ modes, 1 ≤ m) (x t : ℝ) :
    modulatedMultiModeField E₀ modes lam ρ₀ (fun _ ↦ ρ₀) x t = E₀ := by
  rw [modulatedMultiModeField_def]
  have hsum : ∑ m ∈ modes, lam m t * packingField m ρ₀ (fun _ ↦ ρ₀) x = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [packingField_const (hmodes m hm) hρ₀ x, mul_zero]
  rw [hsum, add_zero]

/-! ### Linear Stability Threshold and Exact Action on `m`th Fourier Modes -/

/-- Critical coupling `\lambda_c^{(m)} = 4 \pi m D(\rho_0) \rho_0 / \sigma(\rho_0)`
(`\eqref{criticalpoint}`) in terms of the diffusivity `D₀` and mobility `σ₀` at mean density
`ρ₀`. -/
def criticalCouplingOfCoeffs (D₀ σ₀ : ℝ) (m : ℕ) (ρ₀ : ℝ) : ℝ :=
  4 * Real.pi * (m : ℝ) * (D₀ * ρ₀ / σ₀)

/-- Unfolding lemma for `criticalCouplingOfCoeffs`. -/
theorem criticalCouplingOfCoeffs_def (D₀ σ₀ : ℝ) (m : ℕ) (ρ₀ : ℝ) :
    criticalCouplingOfCoeffs D₀ σ₀ m ρ₀ = 4 * Real.pi * (m : ℝ) * (D₀ * ρ₀ / σ₀) :=
  rfl

/-- Under the Einstein-like relation `\sigma(\rho_0) = 2 \rho_0^2 D(\rho_0)` (`\eqref{coeffs}`),
the critical coupling simplifies to `\lambda_c^{(m)} = 2 \pi m \rho_0^{-1}`
(`\eqref{criticalpoint}`). -/
theorem criticalCouplingOfCoeffs_of_einstein {D₀ σ₀ ρ₀ : ℝ} (m : ℕ)
    (hρ₀ : 0 < ρ₀) (hD₀ : D₀ ≠ 0) (hσ₀ : σ₀ = 2 * ρ₀ ^ 2 * D₀) :
    criticalCouplingOfCoeffs D₀ σ₀ m ρ₀ = 2 * Real.pi * (m : ℝ) * ρ₀⁻¹ := by
  rw [criticalCouplingOfCoeffs_def, hσ₀]
  have hρ_ne : ρ₀ ≠ 0 := hρ₀.ne'
  field_simp [hρ_ne, hD₀]
  ring

/-- Real `m`th-harmonic Fourier perturbation `a \cos(2\pi m x) + b \sin(2\pi m x)`. -/
def fourierModePerturb (m : ℕ) (a b x : ℝ) : ℝ :=
  a * Real.cos (2 * Real.pi * (m : ℝ) * x) + b * Real.sin (2 * Real.pi * (m : ℝ) * x)

/-- Unfolding lemma for `fourierModePerturb`. -/
theorem fourierModePerturb_def (m : ℕ) (a b x : ℝ) :
    fourierModePerturb m a b x =
      a * Real.cos (2 * Real.pi * (m : ℝ) * x) + b * Real.sin (2 * Real.pi * (m : ℝ) * x) :=
  rfl

/-- Shifting the spatial argument of a single `m`th Fourier mode rotates its `(a, b)`
coefficients rigidly. -/
theorem fourierModePerturb_shift (m : ℕ) (a b x δ : ℝ) :
    fourierModePerturb m a b (x - δ) =
      fourierModePerturb m
        (a * Real.cos (2 * Real.pi * (m : ℝ) * δ) -
          b * Real.sin (2 * Real.pi * (m : ℝ) * δ))
        (a * Real.sin (2 * Real.pi * (m : ℝ) * δ) +
          b * Real.cos (2 * Real.pi * (m : ℝ) * δ)) x := by
  rw [fourierModePerturb_def, fourierModePerturb_def]
  have harg : 2 * Real.pi * (m : ℝ) * (x - δ) =
      2 * Real.pi * (m : ℝ) * x - 2 * Real.pi * (m : ℝ) * δ := by ring
  rw [harg, Real.cos_sub, Real.sin_sub]
  ring

/-- Exact value of the `m`th-order packing order parameter on a homogeneous state perturbed by
an `m`th Fourier mode:
`z_m[\rho_0 + a \cos(2\pi m x) + b \sin(2\pi m x)] = (a + i b) / (2 \rho_0)`. -/
theorem packingOrderParam_perturbation {m : ℕ} {ρ₀ : ℝ} (hm : 1 ≤ m) (_hρ₀ : ρ₀ ≠ 0)
    (a b : ℝ) :
    packingOrderParam m ρ₀ (fun x ↦ ρ₀ + fourierModePerturb m a b x) =
      ((a : ℂ) + Complex.I * (b : ℂ)) / (2 * (ρ₀ : ℂ)) := by
  rw [packingOrderParam_def]
  have hdecomp :
      (fun x : ℝ ↦ ((ρ₀ + fourierModePerturb m a b x : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))) =
        fun x : ℝ ↦
          (ρ₀ : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x)) +
            (((a : ℂ) - Complex.I * (b : ℂ)) / 2) *
              Complex.exp (Complex.I * (2 * Real.pi * ((2 * m : ℕ) : ℝ) * x)) +
            (((a : ℂ) + Complex.I * (b : ℂ)) / 2) := by
    ext x
    rw [fourierModePerturb_def]
    let θ : ℂ := ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ)
    have hθ1 : Complex.I * (2 * Real.pi * ((m : ℝ) : ℂ) * (x : ℂ)) = θ * Complex.I := by
      dsimp [θ]
      push_cast
      ring
    have hθ2 : Complex.I * (2 * Real.pi * (((2 * m : ℕ) : ℝ) : ℂ) * (x : ℂ)) =
        θ * Complex.I + θ * Complex.I := by
      dsimp [θ]
      push_cast
      ring
    have hexp_inv : Complex.exp (-θ * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hexp_sq : Complex.exp (θ * Complex.I + θ * Complex.I) =
        Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := Complex.exp_add _ _
    rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin]
    change ((ρ₀ : ℂ) + ((a : ℂ) * Complex.cos θ + (b : ℂ) * Complex.sin θ)) *
        Complex.exp (Complex.I * (2 * Real.pi * ((m : ℝ) : ℂ) * (x : ℂ))) = _
    rw [hθ1, hθ2, hexp_sq, Complex.cos, Complex.sin]
    linear_combination (((a : ℂ) + Complex.I * (b : ℂ)) / 2) * hexp_inv
  rw [hdecomp]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ (ρ₀ : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ (((a : ℂ) - Complex.I * (b : ℂ)) / 2) *
        Complex.exp (Complex.I * (2 * Real.pi * ((2 * m : ℕ) : ℝ) * x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint3 : IntervalIntegrable (fun _ : ℝ ↦ ((a : ℂ) + Complex.I * (b : ℂ)) / 2) volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_exp_I_two_pi_mul hm,
    integral_exp_I_two_pi_mul (by omega : 1 ≤ 2 * m),
    intervalIntegral.integral_const]
  simp only [mul_zero, zero_add, sub_zero, one_smul]
  ring

/-- Exact value of the `m`th-order packing field on a homogeneous state perturbed by an `m`th
Fourier mode. -/
theorem packingField_perturbation {m : ℕ} {ρ₀ : ℝ} (hm : 1 ≤ m) (hρ₀ : ρ₀ ≠ 0) (a b x : ℝ) :
    packingField m ρ₀ (fun y ↦ ρ₀ + fourierModePerturb m a b y) x =
      (b * Real.cos (2 * Real.pi * (m : ℝ) * x) -
        a * Real.sin (2 * Real.pi * (m : ℝ) * x)) / (2 * ρ₀) := by
  rw [packingField_def, packingOrderParam_perturbation hm hρ₀ a b]
  have hexp : Complex.exp (-Complex.I * (2 * Real.pi * ((m : ℝ) : ℂ) * (x : ℂ))) =
      (Real.cos (2 * Real.pi * (m : ℝ) * x) : ℂ) -
        (Real.sin (2 * Real.pi * (m : ℝ) * x) : ℂ) * Complex.I := by
    have hphase : -Complex.I * (2 * Real.pi * ((m : ℝ) : ℂ) * (x : ℂ)) =
        ((-(2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hphase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp]
  have hdiv : ((a : ℂ) + Complex.I * (b : ℂ)) / (2 * (ρ₀ : ℂ)) *
      ((Real.cos (2 * Real.pi * (m : ℝ) * x) : ℂ) -
        (Real.sin (2 * Real.pi * (m : ℝ) * x) : ℂ) * Complex.I) =
      (((a : ℂ) + Complex.I * (b : ℂ)) *
        ((Real.cos (2 * Real.pi * (m : ℝ) * x) : ℂ) -
          (Real.sin (2 * Real.pi * (m : ℝ) * x) : ℂ) * Complex.I)) *
        (((2 * ρ₀)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hdiv]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Spatial derivative of the `m`th-order packing field evaluated on an `m`th Fourier
perturbation:
`\partial_x \mathcal{E}_x^{(m)}[\rho_0 + \delta\rho] = -(\pi m / \rho_0) \delta\rho`. -/
theorem hasDerivAt_packingField_perturbation {m : ℕ} {ρ₀ : ℝ} (hm : 1 ≤ m) (hρ₀ : ρ₀ ≠ 0)
    (a b x : ℝ) :
    HasDerivAt (packingField m ρ₀ (fun y ↦ ρ₀ + fourierModePerturb m a b y))
      (-(Real.pi * (m : ℝ) / ρ₀) * fourierModePerturb m a b x) x := by
  let ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hfn : packingField m ρ₀ (fun y ↦ ρ₀ + fourierModePerturb m a b y) =
      fun y ↦ (b * Real.cos (ω * y) - a * Real.sin (ω * y)) / (2 * ρ₀) := by
    ext y
    exact packingField_perturbation hm hρ₀ a b y
  rw [hfn]
  have hω : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
    simpa using (hasDerivAt_id x).const_mul ω
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω * x)).comp x hω
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * x)).comp x hω
  have hnum : HasDerivAt (fun y : ℝ ↦ b * Real.cos (ω * y) - a * Real.sin (ω * y))
      (b * (-Real.sin (ω * x) * ω) - a * (Real.cos (ω * x) * ω)) x :=
    (hcos.const_mul b).sub (hsin.const_mul a)
  refine (hnum.div_const (2 * ρ₀)).congr_deriv ?_
  rw [fourierModePerturb_def]
  dsimp [ω]
  field_simp [hρ₀]
  ring

/-! ### Modal Growth Rate and Exact Linearized Hydrodynamic Traveling Wave -/

/-- Linear stability growth rate
`\gamma_m(\lambda) = -(2\pi m)^2 D_0 + \lambda \sigma_0 (\pi m / \rho_0)` of the `m`th Fourier
mode around the homogeneous profile `\rho_0`. -/
def modeGrowthRate (D₀ σ₀ lam : ℝ) (m : ℕ) (ρ₀ : ℝ) : ℝ :=
  -(2 * Real.pi * (m : ℝ)) ^ 2 * D₀ + lam * σ₀ * (Real.pi * (m : ℝ) / ρ₀)

/-- Unfolding lemma for `modeGrowthRate`. -/
theorem modeGrowthRate_def (D₀ σ₀ lam : ℝ) (m : ℕ) (ρ₀ : ℝ) :
    modeGrowthRate D₀ σ₀ lam m ρ₀ =
      -(2 * Real.pi * (m : ℝ)) ^ 2 * D₀ + lam * σ₀ * (Real.pi * (m : ℝ) / ρ₀) :=
  rfl

/-- Factorization of the modal growth rate around the critical coupling `\lambda_c^{(m)}`. -/
theorem modeGrowthRate_factor (D₀ σ₀ lam : ℝ) (m : ℕ) {ρ₀ : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hσ₀ : σ₀ ≠ 0) :
    modeGrowthRate D₀ σ₀ lam m ρ₀ =
      (Real.pi * (m : ℝ) * σ₀ / ρ₀) * (lam - criticalCouplingOfCoeffs D₀ σ₀ m ρ₀) := by
  rw [modeGrowthRate_def, criticalCouplingOfCoeffs_def]
  field_simp [hρ₀, hσ₀]
  ring

/-- Subcritical stability (`\lambda < \lambda_c^{(m)}`): the `m`th-mode growth rate is strictly
negative for `m ≥ 1`, `ρ₀ > 0`, `σ₀ > 0`. -/
theorem modeGrowthRate_lt_zero_iff (D₀ : ℝ) {σ₀ ρ₀ : ℝ} (lam : ℝ) {m : ℕ}
    (hm : 1 ≤ m) (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) :
    modeGrowthRate D₀ σ₀ lam m ρ₀ < 0 ↔ lam < criticalCouplingOfCoeffs D₀ σ₀ m ρ₀ := by
  rw [modeGrowthRate_factor D₀ σ₀ lam m hρ₀.ne' hσ₀.ne']
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpref : 0 < Real.pi * (m : ℝ) * σ₀ / ρ₀ :=
    div_pos (mul_pos (mul_pos Real.pi_pos hm_pos) hσ₀) hρ₀
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Supercritical instability (`\lambda > \lambda_c^{(m)}`): the `m`th-mode growth rate is
strictly positive for `m ≥ 1`, `ρ₀ > 0`, `σ₀ > 0`, signaling the time-crystal transition. -/
theorem modeGrowthRate_gt_zero_iff (D₀ : ℝ) {σ₀ ρ₀ : ℝ} (lam : ℝ) {m : ℕ}
    (hm : 1 ≤ m) (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) :
    0 < modeGrowthRate D₀ σ₀ lam m ρ₀ ↔ criticalCouplingOfCoeffs D₀ σ₀ m ρ₀ < lam := by
  rw [modeGrowthRate_factor D₀ σ₀ lam m hρ₀.ne' hσ₀.ne']
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpref : 0 < Real.pi * (m : ℝ) * σ₀ / ρ₀ :=
    div_pos (mul_pos (mul_pos Real.pi_pos hm_pos) hσ₀) hρ₀
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Exact traveling-wave normal mode
`\delta\rho(x, t) = e^{\gamma_m t} u_m(x - \sigma'(\rho_0) E_0 t)` of the linearized
hydrodynamic equation around `\rho_0`. -/
def linearTravelingWave (D₀ σ₀ σ'₀ E₀ lam : ℝ) (m : ℕ) (ρ₀ a b x t : ℝ) : ℝ :=
  Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
    fourierModePerturb m a b (x - σ'₀ * E₀ * t)

/-- Unfolding lemma for `linearTravelingWave`. -/
theorem linearTravelingWave_def (D₀ σ₀ σ'₀ E₀ lam : ℝ) (m : ℕ) (ρ₀ a b x t : ℝ) :
    linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x t =
      Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
        fourierModePerturb m a b (x - σ'₀ * E₀ * t) :=
  rfl

/-- At any fixed time `t`, `x ↦ linearTravelingWave ... x t` is a pure `m`th Fourier mode. -/
theorem linearTravelingWave_eq_fourierModePerturb (D₀ σ₀ σ'₀ E₀ lam : ℝ) (m : ℕ)
    (ρ₀ a b x t : ℝ) :
    linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x t =
      fourierModePerturb m
        (Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
          (a * Real.cos (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t)) -
            b * Real.sin (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t))))
        (Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
          (a * Real.sin (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t)) +
            b * Real.cos (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t)))) x := by
  rw [linearTravelingWave_def, fourierModePerturb_shift, fourierModePerturb_def,
    fourierModePerturb_def]
  ring

private lemma hasDerivAt_fourierModePerturb (m : ℕ) (a b y : ℝ) :
    HasDerivAt (fourierModePerturb m a b)
      ((2 * Real.pi * (m : ℝ)) *
        (-a * Real.sin (2 * Real.pi * (m : ℝ) * y) +
          b * Real.cos (2 * Real.pi * (m : ℝ) * y))) y := by
  let ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hfn : fourierModePerturb m a b = fun z ↦ a * Real.cos (ω * z) + b * Real.sin (ω * z) := by
    ext z
    exact fourierModePerturb_def m a b z
  rw [hfn]
  have hω : HasDerivAt (fun z : ℝ ↦ ω * z) ω y := by
    simpa using (hasDerivAt_id y).const_mul ω
  have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (ω * z)) (-Real.sin (ω * y) * ω) y := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω * y)).comp y hω
  have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (ω * z)) (Real.cos (ω * y) * ω) y := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * y)).comp y hω
  refine ((hcos.const_mul a).add (hsin.const_mul b)).congr_deriv ?_
  dsimp [ω]
  ring

/-- Time derivative `\partial_t (\delta\rho)(x, t)` of `linearTravelingWave`. -/
theorem hasDerivAt_linearTravelingWave_time (D₀ σ₀ σ'₀ E₀ lam : ℝ) (m : ℕ) (ρ₀ a b x t : ℝ) :
    HasDerivAt (fun s ↦ linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x s)
      (modeGrowthRate D₀ σ₀ lam m ρ₀ * Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
          fourierModePerturb m a b (x - σ'₀ * E₀ * t) -
        (σ'₀ * E₀) * Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
          ((2 * Real.pi * (m : ℝ)) *
            (-a * Real.sin (2 * Real.pi * (m : ℝ) * (x - σ'₀ * E₀ * t)) +
              b * Real.cos (2 * Real.pi * (m : ℝ) * (x - σ'₀ * E₀ * t))))) t := by
  let γ : ℝ := modeGrowthRate D₀ σ₀ lam m ρ₀
  let c : ℝ := σ'₀ * E₀
  have hfn : (fun s ↦ linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x s) =
      fun s ↦ Real.exp (γ * s) * fourierModePerturb m a b (x - c * s) := by
    ext s
    exact linearTravelingWave_def D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x s
  rw [hfn]
  have hγ : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (Real.exp (γ * t) * γ) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (γ * t)).comp t hγ
  have harg : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    simpa using hc.const_sub x
  have hmode : HasDerivAt (fun s : ℝ ↦ fourierModePerturb m a b (x - c * s))
      (((2 * Real.pi * (m : ℝ)) *
        (-a * Real.sin (2 * Real.pi * (m : ℝ) * (x - c * t)) +
          b * Real.cos (2 * Real.pi * (m : ℝ) * (x - c * t)))) * (-c)) t := by
    simpa [Function.comp_def] using (hasDerivAt_fourierModePerturb m a b (x - c * t)).comp t harg
  refine (hexp.mul hmode).congr_deriv ?_
  dsimp [γ, c]
  ring

/-- First spatial derivative `\partial_x (\delta\rho)(x, t)` of `linearTravelingWave`. -/
theorem hasDerivAt_linearTravelingWave_space (D₀ σ₀ σ'₀ E₀ lam : ℝ) (m : ℕ) (ρ₀ a b x t : ℝ) :
    HasDerivAt (fun y ↦ linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t)
      (Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
        ((2 * Real.pi * (m : ℝ)) *
          (-a * Real.sin (2 * Real.pi * (m : ℝ) * (x - σ'₀ * E₀ * t)) +
            b * Real.cos (2 * Real.pi * (m : ℝ) * (x - σ'₀ * E₀ * t))))) x := by
  let γ : ℝ := modeGrowthRate D₀ σ₀ lam m ρ₀
  let c : ℝ := σ'₀ * E₀
  have hfn : (fun y ↦ linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t) =
      fun y ↦ Real.exp (γ * t) * fourierModePerturb m a b (y - c * t) := by
    ext y
    exact linearTravelingWave_def D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t
  rw [hfn]
  have harg : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (c * t)
  have hmode : HasDerivAt (fun y : ℝ ↦ fourierModePerturb m a b (y - c * t))
      (((2 * Real.pi * (m : ℝ)) *
        (-a * Real.sin (2 * Real.pi * (m : ℝ) * (x - c * t)) +
          b * Real.cos (2 * Real.pi * (m : ℝ) * (x - c * t)))) * 1) x := by
    simpa [Function.comp_def] using (hasDerivAt_fourierModePerturb m a b (x - c * t)).comp x harg
  refine (hmode.const_mul (Real.exp (γ * t))).congr_deriv ?_
  dsimp [γ, c]
  ring

/-- Second spatial derivative `\partial_x^2 (\delta\rho)(x, t)` of `linearTravelingWave`. -/
theorem hasDerivAt_linearTravelingWave_space_deriv (D₀ σ₀ σ'₀ E₀ lam : ℝ) (m : ℕ)
    (ρ₀ a b x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b z t) y)
      (-(2 * Real.pi * (m : ℝ)) ^ 2 * Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
        fourierModePerturb m a b (x - σ'₀ * E₀ * t)) x := by
  have hd_eq : (fun y ↦ deriv (fun z ↦ linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b z t) y) =
      fun y ↦ Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
        ((2 * Real.pi * (m : ℝ)) *
          (-a * Real.sin (2 * Real.pi * (m : ℝ) * (y - σ'₀ * E₀ * t)) +
            b * Real.cos (2 * Real.pi * (m : ℝ) * (y - σ'₀ * E₀ * t)))) := by
    ext y
    exact (hasDerivAt_linearTravelingWave_space D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t).deriv
  rw [hd_eq]
  let ω : ℝ := 2 * Real.pi * (m : ℝ)
  let c : ℝ := σ'₀ * E₀
  have harg : HasDerivAt (fun y : ℝ ↦ ω * (y - c * t)) ω x := by
    have hy : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    simpa using hy.const_mul ω
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (ω * (y - c * t)))
      (Real.cos (ω * (x - c * t)) * ω) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * (x - c * t))).comp x harg
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (ω * (y - c * t)))
      (-Real.sin (ω * (x - c * t)) * ω) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω * (x - c * t))).comp x harg
  have hcomb : HasDerivAt
      (fun y : ℝ ↦ -a * Real.sin (ω * (y - c * t)) + b * Real.cos (ω * (y - c * t)))
      (-a * (Real.cos (ω * (x - c * t)) * ω) + b * (-Real.sin (ω * (x - c * t)) * ω)) x :=
    (hsin.const_mul (-a)).add (hcos.const_mul b)
  refine ((hcomb.const_mul ω).const_mul
    (Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t))).congr_deriv ?_
  rw [fourierModePerturb_def]
  dsimp [ω, c]
  ring

/-- Spatial derivative `\partial_x \mathcal{E}_x^{(m)}[\rho_0 + \delta\rho(\cdot, t)](x)` of the
packing field induced by `linearTravelingWave`. -/
theorem hasDerivAt_packingField_linearTravelingWave (D₀ σ₀ σ'₀ E₀ lam : ℝ) {m : ℕ} {ρ₀ : ℝ}
    (hm : 1 ≤ m) (hρ₀ : ρ₀ ≠ 0) (a b x t : ℝ) :
    HasDerivAt
      (packingField m ρ₀ (fun y ↦ ρ₀ + linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t))
      (-(Real.pi * (m : ℝ) / ρ₀) * linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x t) x := by
  let a_t : ℝ := Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
    (a * Real.cos (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t)) -
      b * Real.sin (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t)))
  let b_t : ℝ := Real.exp (modeGrowthRate D₀ σ₀ lam m ρ₀ * t) *
    (a * Real.sin (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t)) +
      b * Real.cos (2 * Real.pi * (m : ℝ) * (σ'₀ * E₀ * t)))
  have hprof : (fun y ↦ ρ₀ + linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t) =
      fun y ↦ ρ₀ + fourierModePerturb m a_t b_t y := by
    ext y
    rw [linearTravelingWave_eq_fourierModePerturb]
  rw [hprof, linearTravelingWave_eq_fourierModePerturb]
  exact hasDerivAt_packingField_perturbation hm hρ₀ a_t b_t x

/-- Exact linearized hydrodynamic PDE satisfied by `linearTravelingWave`:
`\partial_t (\delta\rho) = D_0 \partial_x^2 (\delta\rho) - \sigma'_0 E_0 \partial_x (\delta\rho)`
`- \lambda \sigma_0 \partial_x \mathcal{E}_x^{(m)}[\rho_0 + \delta\rho]`. -/
theorem linearTravelingWave_satisfies_pde (D₀ σ₀ σ'₀ E₀ lam : ℝ) {m : ℕ} {ρ₀ : ℝ}
    (hm : 1 ≤ m) (hρ₀ : ρ₀ ≠ 0) (a b x t : ℝ) :
    deriv (fun s ↦ linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x s) t =
      D₀ * deriv (fun y ↦ deriv (fun z ↦
        linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b z t) y) x -
      σ'₀ * E₀ * deriv (fun y ↦
        linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t) x -
      lam * σ₀ * deriv (packingField m ρ₀ (fun y ↦
        ρ₀ + linearTravelingWave D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b y t)) x := by
  rw [(hasDerivAt_linearTravelingWave_time D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x t).deriv,
    (hasDerivAt_linearTravelingWave_space_deriv D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x t).deriv,
    (hasDerivAt_linearTravelingWave_space D₀ σ₀ σ'₀ E₀ lam m ρ₀ a b x t).deriv,
    (hasDerivAt_packingField_linearTravelingWave D₀ σ₀ σ'₀ E₀ lam hm hρ₀ a b x t).deriv,
    linearTravelingWave_def, modeGrowthRate_def]
  ring

/-- Critical packing coupling `\lambda_c^{(m)} = 2\pi m \rho_0^{-1}` (`\eqref{criticalpoint}`)
evaluated directly on the hydrodynamic diffusivity and mobility functionals. -/
theorem criticalCouplingOfCoeffs_diffusivity_mobility (π : ℝ → ℝ) (m : ℕ) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hD : diffusivity π ρ₀ ≠ 0) :
    criticalCouplingOfCoeffs (diffusivity π ρ₀) (mobility π ρ₀) m ρ₀ =
      2 * Real.pi * (m : ℝ) * ρ₀⁻¹ :=
  criticalCouplingOfCoeffs_of_einstein m hρ₀ hD
    (mobility_eq_two_mul_sq_mul_diffusivity π ρ₀)

/-- Critical packing coupling `\lambda_c^{(m)} = 2\pi m \rho_0^{-1}` (`\eqref{criticalpoint}`)
for the power-law collision kernel `\pi(\nu) = \frac{2}{\Gamma(\beta + 3)} \nu^\beta`
with `\beta > -3` and `\rho_0 > 0`. -/
theorem criticalCouplingOfCoeffs_powerLawKernel {β ρ₀ : ℝ} (hβ : -3 < β) (hρ₀ : 0 < ρ₀)
    (m : ℕ) :
    criticalCouplingOfCoeffs
        (diffusivity (powerLawKernel β) ρ₀)
        (mobility (powerLawKernel β) ρ₀) m ρ₀ =
      2 * Real.pi * (m : ℝ) * ρ₀⁻¹ := by
  have hD : diffusivity (powerLawKernel β) ρ₀ ≠ 0 := by
    rw [diffusivity_powerLawKernel hβ hρ₀]
    exact mul_ne_zero (div_ne_zero (by linarith) (by norm_num)) (Real.rpow_pos_of_pos hρ₀ β).ne'
  exact criticalCouplingOfCoeffs_diffusivity_mobility (powerLawKernel β) m hρ₀ hD

end

end Papers.arxiv_2607_07325
