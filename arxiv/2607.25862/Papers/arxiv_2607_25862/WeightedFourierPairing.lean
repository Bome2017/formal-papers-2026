module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.Autocorrelation
public import Papers.arxiv_2607_25862.WeightedSineSpace

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Weighted Fourier Sequences, Bilinear Energy Pairing, and Sine-Series Autocorrelations

This module establishes:
1. Integration by parts and fifth-order Fourier coefficient decay for $C^5$ $2\pi$-periodic
   functions on $\mathbb{T}$.
2. The `ZeroSlopeSineSpace` representation `autocorrSineElem` of $B_{e^{i\theta}}$ for
   smooth $2\pi$-periodic real phases $\theta$, together with term-by-term differentiation
   of `WeightedSineSpace.evalReal` at $0$.
3. The weighted sequence Banach space `WeightedFourierSeq` ($\ell^1(\mathbb{Z}; 1 + |m|^3)$),
   its continuous $\mathbb{R}$-bilinear energy pairing `energyPairingCLM` into
   `WeightedSineSpace`, and the Parseval + Cauchy–Schwarz Sobolev bound (`eq:weighted-bilinear`).

## Main declarations

* `Papers.arxiv_2607_25862.circleExpPeriodic`, `Papers.arxiv_2607_25862.circleExpCMap`:
  unimodular torus maps $x \mapsto e^{i\theta(x)}$ induced by $2\pi$-periodic real lifts.
* `Papers.arxiv_2607_25862.autocorrSineElem`,
  `Papers.arxiv_2607_25862.autocorrSineElem_mem_zeroSlope`: representation of
  $B_{e^{i\theta}}$ in `ZeroSlopeSineSpace` for smooth periodic phases.
* `Papers.arxiv_2607_25862.WeightedFourierSeq`,
  `Papers.arxiv_2607_25862.energyPairingCLM`,
  `Papers.arxiv_2607_25862.norm_energyPairing_fourierSeq_le`: weighted Fourier sequence
  space and bilinear energy pairing (`eq:weighted-bilinear`).

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 2.3 (`\label{eq:weighted-bilinear}`, lines 637–645).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Torus Maps $e^{i\theta}$ and Integration by Parts for Fourier Coefficients -/

/-- Lift a continuous $2\pi$-periodic complex function to $C(\mathbb{T}, \mathbb{C})$. -/
def liftPeriodicC (g : ℝ → ℂ) (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) : C(Torus, ℂ) where
  toFun := hper.lift
  continuous_toFun :=
    continuous_coinduced_dom.mpr ((congrArg Continuous (funext hper.lift_coe)).mpr hcont)

theorem liftPeriodicC_coe (g : ℝ → ℂ) (hper : Function.Periodic g (2 * Real.pi))
    (hcont : Continuous g) (x : ℝ) :
    liftPeriodicC g hper hcont (x : Torus) = g x :=
  hper.lift_coe x

theorem periodic_derivC {g : ℝ → ℂ} (hper : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (deriv g) (2 * Real.pi) := fun x ↦ by
  have hcomp : deriv (fun y : ℝ ↦ g (y + 2 * Real.pi)) x = deriv g (x + 2 * Real.pi) :=
    deriv_comp_add_const g (2 * Real.pi) x
  have heq : (fun y : ℝ ↦ g (y + 2 * Real.pi)) = g := funext hper
  rw [heq] at hcomp
  exact hcomp.symm

theorem periodic_iteratedDerivC (k : ℕ) {g : ℝ → ℂ}
    (hper : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (iteratedDeriv k g) (2 * Real.pi) := by
  induction k generalizing g with
  | zero => simpa using hper
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih (periodic_derivC hper)

/-- The unimodular torus map $x \mapsto e^{i\theta(x)}$ induced by a $2\pi$-periodic real
lift $\theta : \mathbb{R} \to \mathbb{R}$. -/
def circleExpPeriodic (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) (x : Torus) : ℂ :=
  (Circle.exp (liftPeriodic θ hper hcont x) : ℂ)

@[simp]
theorem circleExpPeriodic_apply (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) (x : Torus) :
    circleExpPeriodic θ hper hcont x = (Circle.exp (liftPeriodic θ hper hcont x) : ℂ) := rfl

theorem circleExpPeriodic_coe (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) (x : ℝ) :
    circleExpPeriodic θ hper hcont (x : Torus) = Complex.exp ((θ x : ℂ) * Complex.I) := by
  simp [circleExpPeriodic, liftPeriodic_coe, Circle.coe_exp]

theorem norm_circleExpPeriodic (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) (x : Torus) :
    ‖circleExpPeriodic θ hper hcont x‖ = 1 := by
  simp [circleExpPeriodic]

/-- Continuous torus map $x \mapsto e^{i\theta(x)}$ for continuous $2\pi$-periodic $\theta$. -/
def circleExpCMap (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) : C(Torus, ℂ) where
  toFun := circleExpPeriodic θ hper hcont
  continuous_toFun :=
    (Circle.exp.continuous.comp (liftPeriodic θ hper hcont).continuous).subtype_val

/-- Fourier coefficient of a $2\pi$-periodic function on $[0, 2\pi]$. -/
def torusFourierCoeff (g : ℝ → ℂ) (m : ℤ) : ℂ :=
  ((2 * Real.pi : ℂ))⁻¹ *
    ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
      g x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))

theorem torusFourierCoeff_def (g : ℝ → ℂ) (m : ℤ) :
    torusFourierCoeff g m =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          g x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) := rfl

theorem fourierCoeff_eq_torusFourierCoeff (f : C(Torus, ℂ)) (g : ℝ → ℂ)
    (hg : ∀ x : ℝ, f (x : Torus) = g x) (m : ℤ) :
    fourierCoeff f m = torusFourierCoeff g m := by
  rw [fourierCoeff_eq_intervalIntegral f m 0]
  simp only [torusFourierCoeff, zero_add, hg, one_div, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [fourier_coe_apply, smul_eq_mul]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (-m : ℤ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I)) := by
    congr 1
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    field_simp [hpi]
  rw [hexp, mul_comm]

theorem torusFourierCoeff_circleExp (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hcont : Continuous θ) (m : ℤ) :
    fourierCoeff (circleExpCMap θ hper hcont) m =
      torusFourierCoeff (fun x : ℝ ↦ Complex.exp ((θ x : ℂ) * Complex.I)) m :=
  fourierCoeff_eq_torusFourierCoeff _ _ (circleExpPeriodic_coe θ hper hcont) m

/-- First-order integration by parts for `torusFourierCoeff` of $C^1$ $2\pi$-periodic
functions. -/
theorem torusFourierCoeff_deriv (g : ℝ → ℂ)
    (hper : Function.Periodic g (2 * Real.pi)) (hc1 : ContDiff ℝ 1 g) (m : ℤ) :
    torusFourierCoeff (deriv g) m = ((m : ℂ) * Complex.I) * torusFourierCoeff g m := by
  have hc_dg : Continuous (deriv g) := hc1.continuous_deriv le_rfl
  unfold torusFourierCoeff
  set e : ℝ → ℂ := fun x ↦ Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))
  set de : ℝ → ℂ := fun x ↦ (-((m : ℂ) * Complex.I)) * e x
  have hde (x : ℝ) : HasDerivAt e (de x) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hm1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * (-((m : ℂ) * Complex.I)))
        (1 * (-((m : ℂ) * Complex.I))) x := hid.mul_const (-((m : ℂ) * Complex.I))
    have hfun : (fun y : ℝ ↦ (y : ℂ) * (-((m : ℂ) * Complex.I))) =
        fun y : ℝ ↦ -((m : ℂ) * (y : ℂ) * Complex.I) := by
      ext y; ring
    rw [hfun, one_mul] at hm1
    simpa [e, de, mul_comm] using hm1.cexp
  have hdg (x : ℝ) : HasDerivAt g (deriv g x) x :=
    (hc1.differentiable one_ne_zero x).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * Real.pi) (u := g) (v := e) (u' := deriv g) (v' := de)
    (fun x _ ↦ hdg x) (fun x _ ↦ hde x)
    (hc_dg.intervalIntegrable (0 : ℝ) (2 * Real.pi))
    ((continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable
      (0 : ℝ) (2 * Real.pi))
  have he_per : e (2 * Real.pi) = e 0 := by
    have h0 : e 0 = 1 := by
      simp only [e, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
    rw [h0]
    dsimp [e]
    rw [show -((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (-m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  have hbnd : g (2 * Real.pi) * e (2 * Real.pi) - g 0 * e 0 = 0 := by
    have hg_per : g (2 * Real.pi) = g 0 := by simpa using hper 0
    rw [hg_per, he_per, sub_self]
  rw [hbnd, zero_sub] at hibp
  have hswap : (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), deriv g x * e x) =
      ((m : ℂ) * Complex.I) * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g x * e x := by
    have hibp' : (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), deriv g x * e x) =
        -(∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g x * de x) := by
      rw [hibp, neg_neg]
    calc (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), deriv g x * e x)
        = -(∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g x * de x) := hibp'
      _ = -(∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), (-((m : ℂ) * Complex.I)) * (g x * e x)) := by
          congr 1
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp [de]; ring
      _ = -((-((m : ℂ) * Complex.I)) * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g x * e x) := by
          rw [intervalIntegral.integral_const_mul]
      _ = ((m : ℂ) * Complex.I) * ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g x * e x := by ring
  change ((2 * Real.pi : ℂ))⁻¹ * (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), deriv g x * e x) = _
  rw [hswap]
  ring

/-- Higher-order integration by parts for `torusFourierCoeff` of $C^k$ $2\pi$-periodic
functions. -/
theorem torusFourierCoeff_iteratedDeriv (k : ℕ) (g : ℝ → ℂ)
    (hper : Function.Periodic g (2 * Real.pi)) (hck : ContDiff ℝ k g) (m : ℤ) :
    torusFourierCoeff (iteratedDeriv k g) m =
      ((m : ℂ) * Complex.I) ^ k * torusFourierCoeff g m := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have hc1 : ContDiff ℝ 1 g := hck.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hck_deriv : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hck).2.2
    rw [iteratedDeriv_succ', ih (deriv g) (periodic_derivC hper) hck_deriv,
      torusFourierCoeff_deriv g hper hc1 m]
    ring

/-- Uniform sup-norm bound on `torusFourierCoeff`. -/
theorem norm_torusFourierCoeff_le (g : ℝ → ℂ)
    {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖g x‖ ≤ M) (m : ℤ) :
    ‖torusFourierCoeff g m‖ ≤ M := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 (left_mem_Icc.mpr Real.two_pi_pos.le))
  rw [torusFourierCoeff, norm_mul, norm_inv]
  have hnorm_pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [hnorm_pi]
  have hint_le :
      ‖∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
        g x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))‖ ≤
        M * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hx
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
      have : -((m : ℂ) * (x : ℂ) * Complex.I) = (((-(m : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
    exact hM x (Ioc_subset_Icc_self hx)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  calc (2 * Real.pi)⁻¹ *
        ‖∫ x : ℝ in (0 : ℝ)..(2 * Real.pi),
          g x * Complex.exp (-((m : ℂ) * (x : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) := by gcongr
    _ = M := by field_simp [Real.two_pi_pos.ne']

/-- Fifth-order Fourier decay for $C^5$ $2\pi$-periodic functions. -/
theorem norm_torusFourierCoeff_le_of_contDiff5 (g : ℝ → ℂ)
    (hper : Function.Periodic g (2 * Real.pi)) (hc5 : ContDiff ℝ 5 g)
    {M : ℝ} (hM0 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖g x‖ ≤ M)
    (hM5 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖iteratedDeriv 5 g x‖ ≤ M) (m : ℤ) :
    (1 + (|m| : ℝ) ^ 3) * ‖torusFourierCoeff g m‖ ≤
      (12 * M) * ((1 + (m : ℝ) ^ 2)⁻¹) := by
  have h0 := norm_torusFourierCoeff_le g hM0 m
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans h0
  have hibp := torusFourierCoeff_iteratedDeriv 5 g hper hc5 m
  have h5_bound := norm_torusFourierCoeff_le (iteratedDeriv 5 g) hM5 m
  rw [hibp, norm_mul, norm_pow, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one]
    at h5_bound
  have hpoly : (1 + (|m| : ℝ) ^ 3) * (1 + (m : ℝ) ^ 2) ≤ 4 * (1 + |(m : ℝ)| ^ 5) := by
    have hm_sq : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs (m : ℝ)).symm
    have hm_int : (|m| : ℝ) = |(m : ℝ)| := by simp
    rw [hm_sq, hm_int]
    rcases le_or_gt |(m : ℝ)| 1 with hle | hgt
    · have h2 : |(m : ℝ)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
      have h3 : |(m : ℝ)| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
      nlinarith [pow_nonneg (abs_nonneg (m : ℝ)) 5]
    · have h1 : 1 ≤ |(m : ℝ)| ^ 5 := one_le_pow₀ hgt.le
      have h2 : |(m : ℝ)| ^ 2 ≤ |(m : ℝ)| ^ 5 :=
        pow_le_pow_right₀ hgt.le (by norm_num)
      have h3 : |(m : ℝ)| ^ 3 ≤ |(m : ℝ)| ^ 5 :=
        pow_le_pow_right₀ hgt.le (by norm_num)
      have h5 : |(m : ℝ)| ^ 3 * |(m : ℝ)| ^ 2 = |(m : ℝ)| ^ 5 := by ring
      nlinarith
  have h45 : (1 + |(m : ℝ)| ^ 5) * ‖torusFourierCoeff g m‖ ≤ 3 * M := by
    calc (1 + |(m : ℝ)| ^ 5) * ‖torusFourierCoeff g m‖
        = ‖torusFourierCoeff g m‖ + |(m : ℝ)| ^ 5 * ‖torusFourierCoeff g m‖ := by ring
      _ ≤ M + M := by linarith
      _ ≤ 3 * M := by linarith
  have h1m_pos : 0 < 1 + (m : ℝ) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1m_pos]
  calc (1 + (|m| : ℝ) ^ 3) * ‖torusFourierCoeff g m‖ * (1 + (m : ℝ) ^ 2)
      = ((1 + (|m| : ℝ) ^ 3) * (1 + (m : ℝ) ^ 2)) * ‖torusFourierCoeff g m‖ := by ring
    _ ≤ (4 * (1 + |(m : ℝ)| ^ 5)) * ‖torusFourierCoeff g m‖ := by gcongr
    _ = 4 * ((1 + |(m : ℝ)| ^ 5) * ‖torusFourierCoeff g m‖) := by ring
    _ ≤ 4 * (3 * M) := by gcongr
    _ = 12 * M := by ring

/-! ### 2. `WeightedSineSpace` Representation of Smooth Phase Autocorrelations -/

/-- Summability of `(1 + (m : ℝ) ^ 2)⁻¹` over `ℤ`. -/
theorem summable_inv_one_add_sq_int : Summable (fun m : ℤ ↦ ((1 + (m : ℝ) ^ 2)⁻¹)) := by
  have hshift : Summable (fun n : ℕ ↦ ((1 + ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
    have hp := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at hp
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    linarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ) ^ 2)⁻¹)) :=
    (summable_nat_add_iff 1).mp hshift
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

/-- Term-by-term derivative of `H.evalReal` at `0` equals `H.slope` for any
`H : WeightedSineSpace`. -/
theorem hasDerivAt_evalReal_zero (H : WeightedSineSpace) :
    HasDerivAt H.evalReal H.slope 0 := by
  let f : ℕ → ℝ → ℝ := fun n t ↦ H.coeff n * Real.sin ((n : ℝ) * t)
  let f' : ℕ → ℝ → ℝ := fun n t ↦ H.coeff n * ((n : ℝ) * Real.cos ((n : ℝ) * t))
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ((n : ℝ) ^ 3) * |H.coeff n|
  have hu_summable : Summable u := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) H.summable_cube
    · dsimp [u]; split_ifs <;> positivity
    · dsimp [u]; split_ifs with hn
      · simp [hn]
      · simp
  have hf_diff (n : ℕ) (t : ℝ) : HasDerivAt (f n) (f' n t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    simpa [f, f', mul_comm, mul_left_comm, mul_assoc] using
      (HasDerivAt.sin h1).const_mul (H.coeff n)
  have hf_bound (n : ℕ) (t : ℝ) : ‖f' n t‖ ≤ u n := by
    rw [Real.norm_eq_abs]
    dsimp [f', u]
    split_ifs with hn
    · simp [hn]
    · rw [abs_mul, abs_mul, Nat.abs_cast]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn13 : (n : ℝ) * 1 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
      calc |H.coeff n| * ((n : ℝ) * |Real.cos ((n : ℝ) * t)|)
          ≤ |H.coeff n| * ((n : ℝ) * 1) := by gcongr; exact Real.abs_cos_le_one _
        _ ≤ |H.coeff n| * ((n : ℝ) ^ 3) := by gcongr
        _ = ((n : ℝ) ^ 3) * |H.coeff n| := by ring
  have hf0_summable : Summable (fun n : ℕ ↦ f n 0) := by
    simp [f]
  have hmain := hasDerivAt_tsum hu_summable hf_diff hf_bound hf0_summable 0
  have heval_eq : (fun t : ℝ ↦ ∑' n : ℕ, f n t) = H.evalReal := by
    ext t; simp [WeightedSineSpace.evalReal_def, f]
  have hslope_eq : (∑' n : ℕ, f' n 0) = H.slope := by
    simp only [f', mul_zero, Real.cos_zero, mul_one, WeightedSineSpace.slope_def]
    exact tsum_congr fun n ↦ mul_comm _ _
  rw [heval_eq, hslope_eq] at hmain
  exact hmain

/-- Continuous linear point-evaluation functional `H ↦ H.evalReal t` on `WeightedSineSpace`. -/
def evalRealCLM (t : ℝ) : WeightedSineSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ H.evalReal t
      map_add' := fun H K ↦ WeightedSineSpace.evalReal_add H K t
      map_smul' := fun c H ↦ WeightedSineSpace.evalReal_smul c H t }
    (1 : ℝ)
    (fun H ↦ by simpa [Real.norm_eq_abs] using WeightedSineSpace.abs_evalReal_le_norm H t)

@[simp]
theorem evalRealCLM_apply (t : ℝ) (H : WeightedSineSpace) :
    evalRealCLM t H = H.evalReal t := rfl

/-- Sine-coefficient recovery formula for `H : WeightedSineSpace`:
$2 \int_0^{2\pi} H(t) \sin((m+1)t) \frac{dt}{2\pi} = H_{m+1}$. -/
theorem two_mul_integral_evalReal_mul_sin (H : WeightedSineSpace) (m : ℕ) :
    2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
      H.evalReal t * Real.sin (((m + 1 : ℕ) : ℝ) * t)) = H.coeff (m + 1) := by
  have ha_summable : Summable (fun n : ℕ ↦ |H.coeff (n + 1)|) := by
    have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 1)|) :=
      (summable_nat_add_iff 1).mpr H.summable_cube
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hshift
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hn3 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hn1
    calc |H.coeff (n + 1)| = 1 * |H.coeff (n + 1)| := (one_mul _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * |H.coeff (n + 1)| :=
          mul_le_mul_of_nonneg_right hn3 (abs_nonneg _)
  have heval_shift (t : ℝ) :
      HasSum (fun n : ℕ ↦ H.coeff (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t))
        (H.evalReal t) := by
    have hs : HasSum (fun n : ℕ ↦ H.coeff n * Real.sin ((n : ℝ) * t)) (H.evalReal t) :=
      (H.summable_evalReal t).hasSum
    rw [← hasSum_nat_add_iff' 1] at hs
    simpa [Finset.range_one, H.coeff_zero] using hs
  have hhasSum : HasSum (fun n : ℕ ↦
      ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        (H.coeff (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) *
          Real.sin (((m + 1 : ℕ) : ℝ) * t))
      (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        H.evalReal t * Real.sin (((m + 1 : ℕ) : ℝ) * t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ ↦ |H.coeff (n + 1)|) ?_ ?_ (ae_of_all _ fun _ _ ↦ ha_summable)
      intervalIntegrable_const (ae_of_all _ fun t _ ↦ (heval_shift t).mul_right _)
    · intro n
      exact ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |H.coeff (n + 1)| * |Real.sin (((n + 1 : ℕ) : ℝ) * t)| *
              |Real.sin (((m + 1 : ℕ) : ℝ) * t)|
          ≤ |H.coeff (n + 1)| * 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_sin_le_one _
        _ = |H.coeff (n + 1)| := by ring
  rw [← hhasSum.tsum_eq]
  have hterm (n : ℕ) :
      (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        (H.coeff (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) *
          Real.sin (((m + 1 : ℕ) : ℝ) * t)) =
      H.coeff (n + 1) * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t) := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [hterm]
  rw [← tsum_mul_left, ← tsum_mul_left]
  have hsingle (n : ℕ) :
      2 * ((2 * Real.pi)⁻¹ * (H.coeff (n + 1) * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t))) =
      if n = m then H.coeff (m + 1) else 0 := by
    have horth := integral_sin_mul_sin_torus n m
    calc 2 * ((2 * Real.pi)⁻¹ * (H.coeff (n + 1) * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t)))
        = 2 * H.coeff (n + 1) * ((∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) *
            (2 * Real.pi)⁻¹) := by ring
      _ = 2 * H.coeff (n + 1) * (if n = m then (1 / 2 : ℝ) else 0) := by rw [horth]
      _ = if n = m then H.coeff (m + 1) else 0 := by
          split_ifs with hnm
          · subst hnm; ring
          · ring
  simp_rw [hsingle, tsum_ite_eq]

/-- Injectivity of `WeightedSineSpace.evalReal`: two elements of `WeightedSineSpace` with the
same pointwise sine-series sum on `ℝ` are equal. -/
theorem ext_evalReal {H K : WeightedSineSpace} (h : ∀ t : ℝ, H.evalReal t = K.evalReal t) :
    H = K := by
  ext n
  cases n with
  | zero => rw [H.coeff_zero, K.coeff_zero]
  | succ m =>
    rw [← two_mul_integral_evalReal_mul_sin H m, ← two_mul_integral_evalReal_mul_sin K m]
    simp_rw [h]

theorem summable_autocorrSineElem_cube (θ : ℝ → ℝ)
    (hper : Function.Periodic θ (2 * Real.pi)) (hsmooth : ContDiff ℝ ⊤ θ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 *
      |if n = 0 then (0 : ℝ) else
        ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2 -
          ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2|) := by
  set g : ℝ → ℂ := fun x ↦ Complex.exp ((θ x : ℂ) * Complex.I)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun x ↦ by
    simp [g, hper x]
  have hg_smooth : ContDiff ℝ ⊤ g :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hsmooth).mul contDiff_const)
  have hg5 : ContDiff ℝ 5 g := hg_smooth.of_le (by exact_mod_cast le_top)
  obtain ⟨M5, hM5⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg5.continuous_iteratedDeriv 5 le_rfl).continuousOn
  set M : ℝ := max 1 M5
  have hM0 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖g x‖ ≤ M := fun x _ ↦ by
    have : ‖g x‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ x)
    rw [this]; exact le_max_left 1 M5
  have hM5' : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖iteratedDeriv 5 g x‖ ≤ M := fun x hx ↦
    (hM5 x hx).trans (le_max_right 1 M5)
  have hcoeff_decay (m : ℤ) :
      (1 + (|m| : ℝ) ^ 3) * ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) m‖ ≤
        (12 * M) * ((1 + (m : ℝ) ^ 2)⁻¹) := by
    rw [torusFourierCoeff_circleExp]
    exact norm_torusFourierCoeff_le_of_contDiff5 g hg_per hg5 hM0 hM5' m
  have hcoeff_one (m : ℤ) : ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) m‖ ≤ 1 := by
    rw [torusFourierCoeff_circleExp]
    exact norm_torusFourierCoeff_le g (fun x _ ↦ by simp [g, Complex.norm_exp_ofReal_mul_I]) m
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_inv_one_add_sq_int.comp_injective Nat.cast_injective).mul_left (24 * M))
  · split_ifs <;> positivity
  · split_ifs with hn
    · simp only [abs_zero, mul_zero, Function.comp_apply, Int.cast_natCast]
      positivity
    · have h1 : ((n : ℝ) ^ 3) *
          |‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2 -
            ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2| ≤
          ((n : ℝ) ^ 3) *
            (‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ +
              ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖) := by
        gcongr
        have ha := hcoeff_one n
        have hb := hcoeff_one (-n)
        have ha0 : 0 ≤ ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ :=
          norm_nonneg _
        have hb0 : 0 ≤ ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ :=
          norm_nonneg _
        calc |‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2 -
                ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2|
            ≤ |‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2| +
                |‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2| :=
              abs_sub _ _
          _ = ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2 +
                ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
          _ ≤ ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ +
                ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ := by
              nlinarith
      have h2 := hcoeff_decay (n : ℤ)
      have h3 := hcoeff_decay (-(n : ℤ))
      have hn_pos : ((n : ℝ) ^ 3) ≤ 1 + (|(n : ℤ)| : ℝ) ^ 3 := by simp
      have hn_neg : ((n : ℝ) ^ 3) ≤ 1 + (|-(n : ℤ)| : ℝ) ^ 3 := by simp
      have h_pos_bound : ((n : ℝ) ^ 3) *
          ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ≤
          (12 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := by
        calc ((n : ℝ) ^ 3) * ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖
            ≤ (1 + (|(n : ℤ)| : ℝ) ^ 3) *
                ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ := by gcongr
          _ ≤ (12 * M) * ((1 + ((n : ℤ) : ℝ) ^ 2)⁻¹) := h2
          _ = (12 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := by push_cast; rfl
      have h_neg_bound : ((n : ℝ) ^ 3) *
          ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ≤
          (12 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := by
        have h3' :
            (1 + (n : ℝ) ^ 3) * ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ≤
              (12 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := by
          simpa using h3
        calc ((n : ℝ) ^ 3) * ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖
            ≤ (1 + (n : ℝ) ^ 3) *
                ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ := by
              have : (n : ℝ) ^ 3 ≤ 1 + (n : ℝ) ^ 3 := by linarith
              exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ ≤ (12 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := h3'
      have hdom_eq :
          (24 * M) * ((fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹) ∘ Nat.cast) n =
            (24 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := by
        simp
      rw [hdom_eq]
      calc ((n : ℝ) ^ 3) *
            |‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2 -
              ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2|
          ≤ ((n : ℝ) ^ 3) *
              (‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ +
                ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖) := h1
        _ = ((n : ℝ) ^ 3) * ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ +
              ((n : ℝ) ^ 3) * ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ := by
            ring
        _ ≤ (12 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) + (12 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := by
            linarith
        _ = (24 * M) * ((1 + (n : ℝ) ^ 2)⁻¹) := by ring

/-- For any smooth $2\pi$-periodic phase $\theta : \mathbb{R} \to \mathbb{R}$,
`autocorrSineElem θ hper hsmooth` represents $B_{e^{i\theta}}$ inside `WeightedSineSpace`. -/
def autocorrSineElem (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hsmooth : ContDiff ℝ ⊤ θ) : WeightedSineSpace where
  coeff n := if n = 0 then 0 else
    ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2 -
      ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2
  coeff_zero := rfl
  summable_cube := summable_autocorrSineElem_cube θ hper hsmooth

@[simp]
theorem coeff_autocorrSineElem (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hsmooth : ContDiff ℝ ⊤ θ) (n : ℕ) :
    (autocorrSineElem θ hper hsmooth).coeff n =
      if n = 0 then 0 else
        ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) n‖ ^ 2 -
          ‖fourierCoeff (circleExpCMap θ hper hsmooth.continuous) (-n)‖ ^ 2 := rfl

theorem evalReal_autocorrSineElem (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hsmooth : ContDiff ℝ ⊤ θ) (t : ℝ) :
    (autocorrSineElem θ hper hsmooth).evalReal t =
      imagAutocorrelation (circleExpPeriodic θ hper hsmooth.continuous) (t : Torus) := by
  have hsum := hasSum_imagAutocorrelation_nat (circleExpCMap θ hper hsmooth.continuous) t
  change HasSum _ (imagAutocorrelation (circleExpPeriodic θ hper hsmooth.continuous) (t : Torus))
    at hsum
  rw [← hsum.tsum_eq]
  change (∑' n : ℕ, (autocorrSineElem θ hper hsmooth).coeff n * Real.sin ((n : ℝ) * t)) = _
  rw [← Summable.sum_add_tsum_nat_add 1 ((autocorrSineElem θ hper hsmooth).summable_evalReal t)]
  simp only [Finset.range_one, Finset.sum_singleton, coeff_autocorrSineElem, ↓reduceIte,
    zero_mul, zero_add]
  refine tsum_congr fun n ↦ ?_
  simp [Nat.cast_add]

theorem autocorrSineElem_mem_zeroSlope (θ : ℝ → ℝ) (hper : Function.Periodic θ (2 * Real.pi))
    (hsmooth : ContDiff ℝ ⊤ θ) :
    autocorrSineElem θ hper hsmooth ∈ ZeroSlopeSineSpace := by
  change (autocorrSineElem θ hper hsmooth).slope = 0
  have hd1 := hasDerivAt_evalReal_zero (autocorrSineElem θ hper hsmooth)
  have heq : (autocorrSineElem θ hper hsmooth).evalReal =
      fun t : ℝ ↦
        imagAutocorrelation (circleExpPeriodic θ hper hsmooth.continuous) (t : Torus) :=
    funext (evalReal_autocorrSineElem θ hper hsmooth)
  rw [heq] at hd1
  have hd2 :=
    deriv_imagAutocorrelation_circleExp_zero (hsmooth.of_le (by exact_mod_cast le_top)) hper
  exact hd1.deriv.symm.trans hd2

/-! ### 3. Weighted Fourier Sequence Space and Bounded Energy Pairing -/

/-- Weighted $\ell^1(\mathbb{Z}; 1 + |m|^3)$ sequence space for differentiating Fourier
energies in $\tau$. -/
structure WeightedFourierSeq where
  /-- Underlying sequence indexed by Fourier frequency $m \in \mathbb{Z}$. -/
  seq : ℤ → ℂ
  summable_weight : Summable (fun m : ℤ ↦ (1 + (|m| : ℝ) ^ 3) * ‖seq m‖)

namespace WeightedFourierSeq

@[ext]
theorem ext {u v : WeightedFourierSeq} (h : ∀ m : ℤ, u.seq m = v.seq m) : u = v := by
  cases u; cases v; congr; exact funext h

private theorem summable_zero_weight :
    Summable (fun m : ℤ ↦ (1 + (|m| : ℝ) ^ 3) * ‖(0 : ℂ)‖) := by simp

theorem summable_add_weight (u v : WeightedFourierSeq) :
    Summable (fun m : ℤ ↦ (1 + (|m| : ℝ) ^ 3) * ‖u.seq m + v.seq m‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (u.summable_weight.add v.summable_weight)
  calc (1 + (|m| : ℝ) ^ 3) * ‖u.seq m + v.seq m‖
      ≤ (1 + (|m| : ℝ) ^ 3) * (‖u.seq m‖ + ‖v.seq m‖) := by
        gcongr; exact norm_add_le _ _
    _ = (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖ + (1 + (|m| : ℝ) ^ 3) * ‖v.seq m‖ := by ring

theorem summable_neg_weight (u : WeightedFourierSeq) :
    Summable (fun m : ℤ ↦ (1 + (|m| : ℝ) ^ 3) * ‖-u.seq m‖) := by
  simpa using u.summable_weight

theorem summable_sub_weight (u v : WeightedFourierSeq) :
    Summable (fun m : ℤ ↦ (1 + (|m| : ℝ) ^ 3) * ‖u.seq m - v.seq m‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (u.summable_weight.add v.summable_weight)
  calc (1 + (|m| : ℝ) ^ 3) * ‖u.seq m - v.seq m‖
      ≤ (1 + (|m| : ℝ) ^ 3) * (‖u.seq m‖ + ‖v.seq m‖) := by
        gcongr; exact norm_sub_le _ _
    _ = (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖ + (1 + (|m| : ℝ) ^ 3) * ‖v.seq m‖ := by ring

theorem summable_smul_weight (c : ℝ) (u : WeightedFourierSeq) :
    Summable (fun m : ℤ ↦ (1 + (|m| : ℝ) ^ 3) * ‖(c : ℂ) * u.seq m‖) := by
  refine (u.summable_weight.mul_left |c|).congr fun m ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring

instance instZero : Zero WeightedFourierSeq where
  zero := ⟨fun _ ↦ 0, by simp⟩

instance instAdd : Add WeightedFourierSeq where
  add u v := ⟨fun m ↦ u.seq m + v.seq m, summable_add_weight u v⟩

instance instNeg : Neg WeightedFourierSeq where
  neg u := ⟨fun m ↦ -u.seq m, summable_neg_weight u⟩

instance instSub : Sub WeightedFourierSeq where
  sub u v := ⟨fun m ↦ u.seq m - v.seq m, summable_sub_weight u v⟩

instance instSMulReal : SMul ℝ WeightedFourierSeq where
  smul c u := ⟨fun m ↦ (c : ℂ) * u.seq m, summable_smul_weight c u⟩

instance instSMulNat : SMul ℕ WeightedFourierSeq where
  smul n u := ⟨fun m ↦ ((n : ℝ) : ℂ) * u.seq m, summable_smul_weight (n : ℝ) u⟩

instance instSMulInt : SMul ℤ WeightedFourierSeq where
  smul z u := ⟨fun m ↦ ((z : ℝ) : ℂ) * u.seq m, summable_smul_weight (z : ℝ) u⟩

@[simp] theorem seq_zero (m : ℤ) : (0 : WeightedFourierSeq).seq m = 0 := rfl
@[simp] theorem seq_add (u v : WeightedFourierSeq) (m : ℤ) :
    (u + v).seq m = u.seq m + v.seq m := rfl
@[simp] theorem seq_neg (u : WeightedFourierSeq) (m : ℤ) : (-u).seq m = -u.seq m := rfl
@[simp] theorem seq_sub (u v : WeightedFourierSeq) (m : ℤ) :
    (u - v).seq m = u.seq m - v.seq m := rfl
@[simp] theorem seq_smul (c : ℝ) (u : WeightedFourierSeq) (m : ℤ) :
    (c • u).seq m = (c : ℂ) * u.seq m := rfl

/-- Weighted $\ell^1(\mathbb{Z}; 1 + |m|^3)$ norm of a `WeightedFourierSeq`. -/
def normVal (u : WeightedFourierSeq) : ℝ :=
  ∑' m : ℤ, (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖

theorem normVal_nonneg (u : WeightedFourierSeq) : 0 ≤ u.normVal :=
  tsum_nonneg fun _ ↦ by positivity

theorem normVal_eq_zero {u : WeightedFourierSeq} (h : u.normVal = 0) : u = 0 := by
  ext m
  have hle := u.summable_weight.le_tsum m (fun _ _ ↦ by positivity)
  change (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖ ≤ u.normVal at hle
  rw [h] at hle
  have hterm : (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖ = 0 := le_antisymm hle (by positivity)
  have hpos : (0 : ℝ) < 1 + (|m| : ℝ) ^ 3 := by positivity
  exact norm_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hpos.ne')

private theorem normVal_neg (u : WeightedFourierSeq) : normVal (-u) = normVal u := by
  simp [normVal]

private theorem normVal_add_le (u v : WeightedFourierSeq) :
    normVal (u + v) ≤ normVal u + normVal v := by
  rw [normVal, normVal, normVal, ← u.summable_weight.tsum_add v.summable_weight]
  refine (u + v).summable_weight.tsum_le_tsum (fun m ↦ ?_)
    (u.summable_weight.add v.summable_weight)
  simp only [seq_add]
  calc (1 + (|m| : ℝ) ^ 3) * ‖u.seq m + v.seq m‖
      ≤ (1 + (|m| : ℝ) ^ 3) * (‖u.seq m‖ + ‖v.seq m‖) := by
        gcongr; exact norm_add_le _ _
    _ = (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖ + (1 + (|m| : ℝ) ^ 3) * ‖v.seq m‖ := by ring

instance instNormedAddCommGroup : NormedAddCommGroup WeightedFourierSeq where
  add := (· + ·)
  zero := 0
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg u v := ext fun _ ↦ sub_eq_add_neg _ _
  add_assoc u v w := ext fun _ ↦ add_assoc _ _ _
  zero_add u := ext fun _ ↦ zero_add _
  add_zero u := ext fun _ ↦ add_zero _
  nsmul k u := k • u
  nsmul_zero u := ext fun m ↦ by
    change (((0 : ℕ) : ℝ) : ℂ) * u.seq m = (0 : WeightedFourierSeq).seq m
    simp
  nsmul_succ k u := ext fun m ↦ by
    change (((k + 1 : ℕ) : ℝ) : ℂ) * u.seq m = ((k : ℝ) : ℂ) * u.seq m + u.seq m
    push_cast; ring
  zsmul z u := z • u
  zsmul_zero' u := ext fun m ↦ by
    change (((0 : ℤ) : ℝ) : ℂ) * u.seq m = (0 : WeightedFourierSeq).seq m
    simp
  zsmul_succ' k u := ext fun m ↦ by
    change (((k.succ : ℤ) : ℝ) : ℂ) * u.seq m = ((k : ℝ) : ℂ) * u.seq m + u.seq m
    push_cast; ring
  zsmul_neg' k u := ext fun m ↦ by
    change (((Int.negSucc k : ℤ) : ℝ) : ℂ) * u.seq m = -((((k + 1 : ℕ) : ℝ) : ℂ) * u.seq m)
    push_cast; ring
  neg_add_cancel u := ext fun _ ↦ neg_add_cancel _
  add_comm u v := ext fun _ ↦ add_comm _ _
  norm := normVal
  dist u v := normVal (u - v)
  dist_self u := by
    have h : u - u = 0 := ext fun _ ↦ sub_self _
    rw [h]; simp [normVal]
  dist_comm u v := by
    have h : u - v = -(v - u) := ext fun _ ↦ (neg_sub _ _).symm
    rw [h, normVal_neg]
  dist_triangle u v w := by
    have h : u - w = (u - v) + (v - w) := ext fun _ ↦ (sub_add_sub_cancel _ _ _).symm
    rw [h]; exact normVal_add_le _ _
  eq_of_dist_eq_zero {u v} h := by
    have h0 := normVal_eq_zero h
    ext m
    exact sub_eq_zero.mp (congrArg (fun W : WeightedFourierSeq ↦ W.seq m) h0)
  dist_eq u v := by
    change normVal (u - v) = normVal (-u + v)
    have h : -u + v = -(u - v) := ext fun m ↦ by
      change -u.seq m + v.seq m = -(u.seq m - v.seq m)
      ring
    rw [h, normVal_neg]

instance instModule : Module ℝ WeightedFourierSeq where
  one_smul u := ext fun m ↦ by simp
  mul_smul a b u := ext fun m ↦ by simp [mul_assoc]
  smul_zero a := ext fun m ↦ by simp
  smul_add a u v := ext fun m ↦ by simp [mul_add]
  add_smul a b u := ext fun m ↦ by simp [add_mul]
  zero_smul u := ext fun m ↦ by simp

theorem norm_def (u : WeightedFourierSeq) :
    ‖u‖ = ∑' m : ℤ, (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖ := rfl

theorem norm_seq_le_norm (u : WeightedFourierSeq) (m : ℤ) :
    ‖u.seq m‖ ≤ ‖u‖ := by
  rw [norm_def]
  calc ‖u.seq m‖ ≤ (1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖ := by
        have hpos : (0 : ℝ) ≤ (|m| : ℝ) ^ 3 := by positivity
        nlinarith [norm_nonneg (u.seq m)]
    _ ≤ ∑' i : ℤ, (1 + (|i| : ℝ) ^ 3) * ‖u.seq i‖ :=
        u.summable_weight.le_tsum m (fun _ _ ↦ by positivity)

instance instNormedSpace : NormedSpace ℝ WeightedFourierSeq where
  norm_smul_le a u := by
    rw [norm_def, norm_def, ← tsum_mul_left]
    refine le_of_eq (tsum_congr fun m ↦ ?_)
    rw [seq_smul, norm_mul, Complex.norm_real a]
    ring

end WeightedFourierSeq

private theorem summable_weighted_pair (u v : WeightedFourierSeq) :
    Summable (fun m : ℤ ↦ (|m| : ℝ) ^ 3 * (‖u.seq m‖ * ‖v.seq m‖)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (u.summable_weight.mul_right ‖v‖)
  have hv_term := v.norm_seq_le_norm m
  calc (|m| : ℝ) ^ 3 * (‖u.seq m‖ * ‖v.seq m‖)
      ≤ (1 + (|m| : ℝ) ^ 3) * (‖u.seq m‖ * ‖v.seq m‖) := by gcongr; linarith
    _ = ((1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖) * ‖v.seq m‖ := by ring
    _ ≤ ((1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖) * ‖v‖ := by gcongr

private theorem re_conj_sub_bound (z₁ w₁ z₂ w₂ : ℂ) :
    |Complex.re (z₁ * starRingEnd ℂ w₁ - z₂ * starRingEnd ℂ w₂)| ≤
      ‖z₁‖ * ‖w₁‖ + ‖z₂‖ * ‖w₂‖ := by
  calc |Complex.re (z₁ * starRingEnd ℂ w₁ - z₂ * starRingEnd ℂ w₂)|
      ≤ ‖z₁ * starRingEnd ℂ w₁ - z₂ * starRingEnd ℂ w₂‖ := Complex.abs_re_le_norm _
    _ ≤ ‖z₁ * starRingEnd ℂ w₁‖ + ‖z₂ * starRingEnd ℂ w₂‖ := norm_sub_le _ _
    _ = ‖z₁‖ * ‖w₁‖ + ‖z₂‖ * ‖w₂‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]

theorem summable_energyPairing_cube (u v : WeightedFourierSeq) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 *
      |if n = 0 then 0 else
        Complex.re (u.seq n * starRingEnd ℂ (v.seq n) -
          u.seq (-n) * starRingEnd ℂ (v.seq (-n)))|) := by
  have hsum_int := summable_weighted_pair u v
  have hnat_pos : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * (‖u.seq n‖ * ‖v.seq n‖)) := by
    refine (hsum_int.comp_injective Nat.cast_injective).congr fun n ↦ ?_
    simp
  have hnat_neg : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * (‖u.seq (-n)‖ * ‖v.seq (-n)‖)) := by
    refine (hsum_int.comp_injective (neg_injective.comp Nat.cast_injective)).congr fun n ↦ ?_
    simp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hnat_pos.add hnat_neg)
  split_ifs with hn
  · subst hn; rw [abs_zero, mul_zero]; positivity
  · have hre := re_conj_sub_bound (u.seq n) (v.seq n) (u.seq (-n)) (v.seq (-n))
    calc (n : ℝ) ^ 3 *
          |Complex.re (u.seq n * starRingEnd ℂ (v.seq n) -
            u.seq (-n) * starRingEnd ℂ (v.seq (-n)))|
        ≤ (n : ℝ) ^ 3 * (‖u.seq n‖ * ‖v.seq n‖ + ‖u.seq (-n)‖ * ‖v.seq (-n)‖) :=
          mul_le_mul_of_nonneg_left hre (pow_nonneg (Nat.cast_nonneg n) 3)
      _ = (n : ℝ) ^ 3 * (‖u.seq n‖ * ‖v.seq n‖) +
            (n : ℝ) ^ 3 * (‖u.seq (-n)‖ * ‖v.seq (-n)‖) := mul_add _ _ _

/-- Bounded $\mathbb{R}$-bilinear energy pairing
$\mathcal{B}(u, v)_n = \mathrm{Re}(u(n)\overline{v(n)} - u(-n)\overline{v(-n)})$
from `WeightedFourierSeq` into `WeightedSineSpace`. -/
def energyPairing (u v : WeightedFourierSeq) : WeightedSineSpace where
  coeff n := if n = 0 then 0 else
    Complex.re (u.seq n * starRingEnd ℂ (v.seq n) -
      u.seq (-n) * starRingEnd ℂ (v.seq (-n)))
  coeff_zero := rfl
  summable_cube := summable_energyPairing_cube u v

@[simp]
theorem coeff_energyPairing (u v : WeightedFourierSeq) (n : ℕ) :
    (energyPairing u v).coeff n =
      if n = 0 then 0 else
        Complex.re (u.seq n * starRingEnd ℂ (v.seq n) -
          u.seq (-n) * starRingEnd ℂ (v.seq (-n))) := rfl

theorem norm_energyPairing_le_sum (u v : WeightedFourierSeq) :
    ‖energyPairing u v‖ ≤ ∑' m : ℤ, (|m| : ℝ) ^ 3 * (‖u.seq m‖ * ‖v.seq m‖) := by
  have hsum_int := summable_weighted_pair u v
  rw [WeightedSineSpace.norm_def]
  refine (energyPairing u v).summable_cube.tsum_le_of_sum_le fun S ↦ ?_
  classical
  let T : Finset ℤ :=
    (S.filter (· ≠ 0)).image (fun n : ℕ ↦ (n : ℤ)) ∪
      (S.filter (· ≠ 0)).image (fun n : ℕ ↦ -(n : ℤ))
  have hdisj : Disjoint ((S.filter (· ≠ 0)).image (fun n : ℕ ↦ (n : ℤ)))
      ((S.filter (· ≠ 0)).image (fun n : ℕ ↦ -(n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨n1, hn1, rfl⟩
    rcases Finset.mem_image.mp hm2 with ⟨n2, _, hm_eq⟩
    have hn1_ne : n1 ≠ 0 := (Finset.mem_filter.mp hn1).2
    omega
  have hsum_T : ∑ m ∈ T, (|m| : ℝ) ^ 3 * (‖u.seq m‖ * ‖v.seq m‖) =
      ∑ n ∈ S.filter (· ≠ 0), ((n : ℝ) ^ 3 * (‖u.seq n‖ * ‖v.seq n‖) +
        (n : ℝ) ^ 3 * (‖u.seq (-n)‖ * ‖v.seq (-n)‖)) := by
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  have hS_le : ∑ n ∈ S, (n : ℝ) ^ 3 * |(energyPairing u v).coeff n| ≤
      ∑ m ∈ T, (|m| : ℝ) ^ 3 * (‖u.seq m‖ * ‖v.seq m‖) := by
    rw [hsum_T, ← Finset.sum_filter_add_sum_filter_not S (· ≠ 0)]
    have hzero : ∑ n ∈ S.filter (fun n ↦ ¬n ≠ 0),
        (n : ℝ) ^ 3 * |(energyPairing u v).coeff n| = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hn0 : n = 0 := not_not.mp (Finset.mem_filter.mp hn).2
      simp [hn0]
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_ne : n ≠ 0 := (Finset.mem_filter.mp hn).2
    simp only [coeff_energyPairing, hn_ne, ↓reduceIte]
    have hre := re_conj_sub_bound (u.seq n) (v.seq n) (u.seq (-n)) (v.seq (-n))
    calc (n : ℝ) ^ 3 * |Complex.re (u.seq n * starRingEnd ℂ (v.seq n) -
            u.seq (-n) * starRingEnd ℂ (v.seq (-n)))|
        ≤ (n : ℝ) ^ 3 * (‖u.seq n‖ * ‖v.seq n‖ + ‖u.seq (-n)‖ * ‖v.seq (-n)‖) :=
          mul_le_mul_of_nonneg_left hre (pow_nonneg (Nat.cast_nonneg n) 3)
      _ = (n : ℝ) ^ 3 * (‖u.seq n‖ * ‖v.seq n‖) +
            (n : ℝ) ^ 3 * (‖u.seq (-n)‖ * ‖v.seq (-n)‖) := mul_add _ _ _
  exact hS_le.trans (hsum_int.sum_le_tsum T fun _ _ ↦ by positivity)

theorem norm_energyPairing_le (u v : WeightedFourierSeq) :
    ‖energyPairing u v‖ ≤ ‖u‖ * ‖v‖ := by
  calc ‖energyPairing u v‖
      ≤ ∑' m : ℤ, (|m| : ℝ) ^ 3 * (‖u.seq m‖ * ‖v.seq m‖) := norm_energyPairing_le_sum u v
    _ ≤ ∑' m : ℤ, ((1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖) * ‖v‖ := by
        refine (summable_weighted_pair u v).tsum_le_tsum (fun m ↦ ?_)
          (u.summable_weight.mul_right ‖v‖)
        have hv_term := v.norm_seq_le_norm m
        calc (|m| : ℝ) ^ 3 * (‖u.seq m‖ * ‖v.seq m‖)
            ≤ (1 + (|m| : ℝ) ^ 3) * (‖u.seq m‖ * ‖v.seq m‖) := by gcongr; linarith
          _ = ((1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖) * ‖v.seq m‖ := by ring
          _ ≤ ((1 + (|m| : ℝ) ^ 3) * ‖u.seq m‖) * ‖v‖ := by gcongr
    _ = ‖u‖ * ‖v‖ := by rw [tsum_mul_right, ← WeightedFourierSeq.norm_def]

/-- Linear bilinear map underlying `energyPairingCLM`. -/
def energyPairingLM : WeightedFourierSeq →ₗ[ℝ] WeightedFourierSeq →ₗ[ℝ] WeightedSineSpace where
  toFun u :=
    { toFun := energyPairing u
      map_add' := fun v₁ v₂ ↦ by
        ext n
        simp only [WeightedSineSpace.coeff_add, coeff_energyPairing, WeightedFourierSeq.seq_add]
        split_ifs
        · simp
        · rw [map_add, map_add, ← Complex.add_re]
          congr 1; ring
      map_smul' := fun c v ↦ by
        ext n
        simp only [WeightedSineSpace.coeff_smul, RingHom.id_apply, coeff_energyPairing,
          WeightedFourierSeq.seq_smul]
        split_ifs
        · simp
        · rw [map_mul, map_mul, Complex.conj_ofReal]
          have h1 : u.seq n * ((c : ℂ) * starRingEnd ℂ (v.seq n)) -
              u.seq (-n) * ((c : ℂ) * starRingEnd ℂ (v.seq (-n))) =
              (c : ℂ) * (u.seq n * starRingEnd ℂ (v.seq n) -
                u.seq (-n) * starRingEnd ℂ (v.seq (-n))) := by ring
          rw [h1, Complex.re_ofReal_mul] }
  map_add' u₁ u₂ := by
    ext v n
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, WeightedSineSpace.coeff_add,
      coeff_energyPairing, WeightedFourierSeq.seq_add]
    split_ifs
    · simp
    · rw [← Complex.add_re]
      congr 1; ring
  map_smul' c u := by
    ext v n
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      WeightedSineSpace.coeff_smul, coeff_energyPairing, WeightedFourierSeq.seq_smul]
    split_ifs
    · simp
    · have h1 : (c : ℂ) * u.seq n * starRingEnd ℂ (v.seq n) -
          (c : ℂ) * u.seq (-n) * starRingEnd ℂ (v.seq (-n)) =
          (c : ℂ) * (u.seq n * starRingEnd ℂ (v.seq n) -
            u.seq (-n) * starRingEnd ℂ (v.seq (-n))) := by ring
      rw [h1, Complex.re_ofReal_mul]

/-- Continuous $\mathbb{R}$-linear map `v ↦ energyPairing u v` for fixed `u`. -/
def energyPairingRightCLM (u : WeightedFourierSeq) : WeightedFourierSeq →L[ℝ] WeightedSineSpace :=
  LinearMap.mkContinuous (energyPairingLM u) ‖u‖ fun v ↦ norm_energyPairing_le u v

/-- `energyPairing` packaged as a continuous $\mathbb{R}$-bilinear map. -/
def energyPairingCLM : WeightedFourierSeq →L[ℝ] WeightedFourierSeq →L[ℝ] WeightedSineSpace :=
  LinearMap.mkContinuous
    { toFun := energyPairingRightCLM
      map_add' := fun u₁ u₂ ↦ by
        ext v n
        exact congrArg (fun H : WeightedSineSpace ↦ H.coeff n)
          (LinearMap.congr_fun (energyPairingLM.map_add u₁ u₂) v)
      map_smul' := fun c u ↦ by
        ext v n
        exact congrArg (fun H : WeightedSineSpace ↦ H.coeff n)
          (LinearMap.congr_fun (energyPairingLM.map_smul c u) v) }
    1
    fun u ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
      exact norm_energyPairing_le u v

@[simp]
theorem energyPairingCLM_apply (u v : WeightedFourierSeq) :
    energyPairingCLM u v = energyPairing u v := rfl

/-- Parseval $L^2$-norm bound $\sum_{m \in \mathbb{Z}} |\widehat{F}(m)|^2 \le M^2$ for
continuous periodic functions bounded by $M$ on $[0, 2\pi]$. -/
theorem tsum_norm_sq_fourierCoeff_le (g : ℝ → ℂ)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖g x‖ ≤ M) :
    (∑' m : ℤ, ‖fourierCoeff (liftPeriodicC g hg_per hg_cont) m‖ ^ 2) ≤ M ^ 2 := by
  let F : C(Torus, ℂ) := liftPeriodicC g hg_per hg_cont
  have hA0 := hasSum_complexAutocorrelation F 0
  have h0_im : ∀ m : ℤ, fourier m (0 : Torus) = 1 := fun m ↦ by simp
  have hsum_real : HasSum (fun m : ℤ ↦ ‖fourierCoeff F m‖ ^ 2)
      (complexAutocorrelation F 0).re := by
    have hre := Complex.reCLM.hasSum hA0
    refine hre.congr_fun fun m ↦ ?_
    simp [h0_im, ← Complex.ofReal_pow]
  rw [hsum_real.tsum_eq]
  have hpt : ∀ x : Torus, ‖F x * starRingEnd ℂ (F x)‖ ≤ M ^ 2 := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    let k : ℤ := ⌊y / (2 * Real.pi)⌋
    let z : ℝ := y - k * (2 * Real.pi)
    have hz_mem : z ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
      have h1 : (k : ℝ) ≤ y / (2 * Real.pi) := Int.floor_le _
      have h2 : y / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ hpi] at h1
      rw [div_lt_iff₀ hpi] at h2
      exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hgy : g y = g z := by
      have hyz : y = z + k * (2 * Real.pi) := by dsimp [z]; ring
      rw [hyz]
      exact hg_per.int_mul k z
    have hFy : F (y : Torus) = g z := by
      change liftPeriodicC g hg_per hg_cont (y : Torus) = g z
      rw [liftPeriodicC_coe, hgy]
    change ‖F (y : Torus) * starRingEnd ℂ (F (y : Torus))‖ ≤ M ^ 2
    rw [norm_mul, Complex.norm_conj, hFy, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM z hz_mem) 2
  have hint : Integrable (fun x : Torus ↦ F x * starRingEnd ℂ (F x)) AddCircle.haarAddCircle :=
    (F.continuous.mul F.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc (complexAutocorrelation F 0).re
      ≤ ‖complexAutocorrelation F 0‖ := Complex.re_le_norm _
    _ = ‖∫ x : Torus, F x * starRingEnd ℂ (F x) ∂AddCircle.haarAddCircle‖ := by
        change ‖∫ x : Torus, F (x + 0) * starRingEnd ℂ (F x) ∂AddCircle.haarAddCircle‖ = _
        simp only [add_zero]
    _ ≤ ∫ x : Torus, ‖F x * starRingEnd ℂ (F x)‖ ∂AddCircle.haarAddCircle :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Torus, M ^ 2 ∂AddCircle.haarAddCircle :=
        integral_mono hint.norm (integrable_const _) hpt
    _ = M ^ 2 := by simp

/-- Equation (`eq:weighted-bilinear`): Parseval + Cauchy–Schwarz bound for the weighted
bilinear Fourier pairing on smooth periodic functions. -/
theorem norm_energyPairing_fourierSeq_le (g h : ℝ → ℂ)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_smooth : ContDiff ℝ ⊤ g)
    (hh_per : Function.Periodic h (2 * Real.pi)) (hh_smooth : ContDiff ℝ ⊤ h)
    (ug vh : WeightedFourierSeq)
    (hug : ∀ m : ℤ, ug.seq m = torusFourierCoeff g m)
    (hvh : ∀ m : ℤ, vh.seq m = torusFourierCoeff h m)
    {M3 M0 : ℝ}
    (hM3 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖iteratedDeriv 3 g x‖ ≤ M3)
    (hM0 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖h x‖ ≤ M0) :
    ‖energyPairing ug vh‖ ≤ M3 * M0 := by
  have hM3_nonneg : 0 ≤ M3 :=
    (norm_nonneg _).trans (hM3 0 (left_mem_Icc.mpr Real.two_pi_pos.le))
  have hM0_nonneg : 0 ≤ M0 :=
    (norm_nonneg _).trans (hM0 0 (left_mem_Icc.mpr Real.two_pi_pos.le))
  have hg3_cont : Continuous (iteratedDeriv 3 g) :=
    hg_smooth.continuous_iteratedDeriv 3 (by exact_mod_cast le_top)
  let g3C : C(Torus, ℂ) := liftPeriodicC (iteratedDeriv 3 g)
    (periodic_iteratedDerivC 3 hg_per) hg3_cont
  let hC : C(Torus, ℂ) := liftPeriodicC h hh_per hh_smooth.continuous
  have hg3_fc (m : ℤ) : fourierCoeff g3C m = torusFourierCoeff (iteratedDeriv 3 g) m :=
    fourierCoeff_eq_torusFourierCoeff g3C (iteratedDeriv 3 g)
      (liftPeriodicC_coe (iteratedDeriv 3 g) _ _) m
  have hh_fc (m : ℤ) : fourierCoeff hC m = torusFourierCoeff h m :=
    fourierCoeff_eq_torusFourierCoeff hC h (liftPeriodicC_coe h _ _) m
  have hibp3 (m : ℤ) : (|m| : ℝ) ^ 3 * ‖ug.seq m‖ = ‖fourierCoeff g3C m‖ := by
    rw [hug m, hg3_fc m, torusFourierCoeff_iteratedDeriv 3 g hg_per
      (hg_smooth.of_le (by exact_mod_cast le_top)) m,
      norm_mul, norm_pow, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one]
  have hparseval_g3 := tsum_norm_sq_fourierCoeff_le (iteratedDeriv 3 g)
    (periodic_iteratedDerivC 3 hg_per) hg3_cont hM3
  have hparseval_h := tsum_norm_sq_fourierCoeff_le h hh_per hh_smooth.continuous hM0
  have hsum_int := summable_weighted_pair ug vh
  have hcs_fin (S : Finset ℤ) :
      ∑ m ∈ S, (|m| : ℝ) ^ 3 * (‖ug.seq m‖ * ‖vh.seq m‖) ≤ M3 * M0 := by
    have heq : ∑ m ∈ S, (|m| : ℝ) ^ 3 * (‖ug.seq m‖ * ‖vh.seq m‖) =
        ∑ m ∈ S, ‖fourierCoeff g3C m‖ * ‖fourierCoeff hC m‖ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, hibp3 m, hvh m, hh_fc m]
    rw [heq]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S
      (fun m ↦ ‖fourierCoeff g3C m‖) (fun m ↦ ‖fourierCoeff hC m‖)
    have hs1 : ∑ m ∈ S, ‖fourierCoeff g3C m‖ ^ 2 ≤ M3 ^ 2 :=
      ((summable_norm_sq_fourierCoeff g3C).sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans
        hparseval_g3
    have hs2 : ∑ m ∈ S, ‖fourierCoeff hC m‖ ^ 2 ≤ M0 ^ 2 :=
      ((summable_norm_sq_fourierCoeff hC).sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans
        hparseval_h
    calc ∑ m ∈ S, ‖fourierCoeff g3C m‖ * ‖fourierCoeff hC m‖
        ≤ Real.sqrt (∑ m ∈ S, ‖fourierCoeff g3C m‖ ^ 2) *
            Real.sqrt (∑ m ∈ S, ‖fourierCoeff hC m‖ ^ 2) := hcs
      _ ≤ Real.sqrt (M3 ^ 2) * Real.sqrt (M0 ^ 2) := by gcongr
      _ = M3 * M0 := by
          rw [Real.sqrt_sq hM3_nonneg, Real.sqrt_sq hM0_nonneg]
  exact (norm_energyPairing_le_sum ug vh).trans (hsum_int.tsum_le_of_sum_le hcs_fin)

end Papers.arxiv_2607_25862
