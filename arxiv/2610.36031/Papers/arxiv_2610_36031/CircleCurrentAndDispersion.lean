module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/


public import PaperLib.Analysis.ODE.Ermakov
public import PaperLib.Analysis.ODE.Wronskian
public import Papers.arxiv_2610_36031.CircleSchrodinger

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Probability Current, Polar Decomposition, and Hellmann–Feynman Dispersion

Formalization of probability current conservation, polar decomposition `ψ = R e^{i W}`,
Ermakov–Pinney amplitude ODE (`ODE.IsErmakovSol`), quadratic current-density differential
identity, Hellmann–Feynman dispersion `dE/da = 2π J`, and Wronskian nodelessness for circle
eigenstates.

## Main declarations

* `CircleSchrodinger.probCurrent`, `CircleSchrodinger.probCurrent_eq_im`,
  `CircleSchrodinger.probCurrent_conj`, `CircleSchrodinger.hasDerivAt_probCurrent_eq_zero`,
  `CircleSchrodinger.probCurrent_eq_const`,
  `CircleSchrodinger.expectation_kinMomentum_eq_two_pi_mul_current`: stationary probability
  current, conservation `∂_θ J = 0`, time-reversal negation, and `⟨p̃⟩ = 2π J`.
* `CircleSchrodinger.probCurrent_polar`, `CircleSchrodinger.phase_add_holonomy_eq_integral`,
  `CircleSchrodinger.phase_sub_center_odd`, `CircleSchrodinger.exists_winding_phase_sub`,
  `CircleSchrodinger.schrodingerOp_polar_eq`, `CircleSchrodinger.schrodingerOp_polar_real`,
  `CircleSchrodinger.schrodingerOp_polar_imag`,
  `CircleSchrodinger.isErmakovSol_amplitude_of_isCircleEigenstate`,
  `CircleSchrodinger.current_sq_eq_density_diff`: polar decomposition, centered odd phase
  symmetry, winding quantization `W(π) - W(-π) = 2π w`, Ermakov–Pinney amplitude equation,
  and exact `J^2` differential formula.
* `CircleSchrodinger.hasDerivAt_energy_eq_two_pi_mul_current`,
  `CircleSchrodinger.hasDerivAt_holonomy_eq_inv_current`,
  `CircleSchrodinger.wronskian_gauge_conj_eq`,
  `CircleSchrodinger.eigenstate_ne_zero_of_current_ne_zero`: Hellmann–Feynman dispersion,
  inverse dispersion, `TauCeti.scalarWronskian` bridge, and nodelessness for `J ≠ 0`.

## Source correspondence

- `arXiv:2610.36031v1`, Section 2:
  - Eqs. (6)–(15): `probCurrent`,
    `hasDerivAt_probCurrent_eq_zero`, `probCurrent_eq_const`,
    `expectation_kinMomentum_eq_two_pi_mul_current`, `probCurrent_polar`,
    `phase_add_holonomy_eq_integral`, `phase_sub_center_odd`, `exists_winding_phase_sub`,
    `schrodingerOp_polar_real`, `schrodingerOp_polar_imag`,
    `isErmakovSol_amplitude_of_isCircleEigenstate`, `current_sq_eq_density_diff`.
  - Eq. (16) and the following Wronskian discussion:
    `hasDerivAt_energy_eq_two_pi_mul_current`, `hasDerivAt_holonomy_eq_inv_current`,
    `wronskian_gauge_conj_eq`, `eigenstate_ne_zero_of_current_ne_zero`.

## Implementation notes

- **Section 2 (after Eq. (10))**: `W(\theta)` is defined up to `W(0)` and is odd about `(0, W(0))`:
  `W(-\theta) - W(0) = -(W(\theta) - W(0))` (`phase_sub_center_odd`).
- **Section 2 (after Eq. (16))**: nodelessness `\psi(\theta) \neq 0` holds whenever `J \neq 0`
  (`J^2 > 0`), for either sign of `J` (`eigenstate_ne_zero_of_current_ne_zero`).
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2610_36031

namespace CircleSchrodinger

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t).re) f'.re x :=
  (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t).im) f'.im x :=
  (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_ofReal {g : ℝ → ℝ} {g' : ℝ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) (g' : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ starRingEnd ℂ (f t)) (starRingEnd ℂ f') x :=
  hf.star

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ Complex.normSq (f t))
      (2 * (starRingEnd ℂ (f x) * f').re) x := by
  have hfun : (fun t : ℝ ↦ Complex.normSq (f t)) =
      fun t : ℝ ↦ (starRingEnd ℂ (f t) * f t).re := by
    ext t; simp [Complex.normSq]
  rw [hfun]
  refine (hasDerivAt_re ((hasDerivAt_conj hf).mul hf)).congr_deriv ?_
  have hconj : (starRingEnd ℂ f' * f x).re = (starRingEnd ℂ (f x) * f').re := by
    rw [← Complex.conj_re (starRingEnd ℂ (f x) * f'), map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  simp only [Complex.add_re]
  linarith

private lemma hasDerivAt_exp_I_ofReal {W : ℝ → ℝ} {W' : ℝ} {θ : ℝ} (hW : HasDerivAt W W' θ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((W t : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((W θ : ℝ) : ℂ)) * (Complex.I * ((W' : ℝ) : ℂ))) θ :=
  ((hasDerivAt_ofReal hW).const_mul Complex.I).cexp

private lemma periodic_pi_eq {E : Type*} {f : ℝ → E} (hper : Function.Periodic f (2 * Real.pi)) :
    f Real.pi = f (-Real.pi) := by
  have h : Real.pi = -Real.pi + 2 * Real.pi := by ring
  nth_rw 1 [h]
  exact hper (-Real.pi)

private lemma intervalIntegral_periodic_deriv_eq_zero {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hcont : Continuous (deriv f)) :
    ∫ θ in -Real.pi..Real.pi, deriv f θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hf θ).hasDerivAt)
    (hcont.intervalIntegrable (-Real.pi) Real.pi), periodic_pi_eq hper, sub_self]

private lemma intervalIntegral_complex_periodic_deriv_eq_zero {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f)
    (hcont : Continuous (deriv f)) :
    ∫ θ in -Real.pi..Real.pi, deriv f θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hf θ).hasDerivAt)
    (hcont.intervalIntegrable (-Real.pi) Real.pi), periodic_pi_eq hper, sub_self]

private lemma star_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) :=
  Complex.ext (by simp [Complex.normSq]) (by simp; ring)

private lemma conj_exp_I_mul_real (a θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))) =
      Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma exp_neg_mul_exp_self (z : ℂ) :
    Complex.exp (-z) * Complex.exp z = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma exp_neg_I_mul_exp_I (a θ : ℝ) :
    Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) *
      Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) = 1 := by
  have harg : -Complex.I * (a : ℂ) * (θ : ℂ) = -(Complex.I * (a : ℂ) * (θ : ℂ)) := by ring
  rw [harg, exp_neg_mul_exp_self]

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun θ ↦ by
  have hfun : (fun t : ℝ ↦ f (t + T)) = f := funext hper
  calc deriv f (θ + T) = deriv (fun t : ℝ ↦ f (t + T)) θ := (deriv_comp_add_const f T θ).symm
    _ = deriv f θ := by rw [hfun]

private lemma periodic_covDeriv (a : ℝ) {ψ : ℝ → ℂ} (hper : Function.Periodic ψ (2 * Real.pi)) :
    Function.Periodic (covDeriv a ψ) (2 * Real.pi) := fun θ ↦ by
  simp only [covDeriv_apply, periodic_deriv hper θ, hper θ]

/-! ### 4. Stationary Probability Current, Polar Decomposition, and Ermakov–Pinney ODE -/

section ProbabilityCurrentAndErmakov

/-- Stationary probability current
`J(θ) = Re(ψ*(θ) (-i D_θ ψ(θ)) - (-i (D_θ ψ(θ))*) ψ(θ)) / 2`. -/
noncomputable def probCurrent (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℝ :=
  (starRingEnd ℂ (ψ θ) * (-Complex.I * covDeriv a ψ θ) -
    (-Complex.I * starRingEnd ℂ (covDeriv a ψ θ)) * ψ θ).re / 2

/-- Definitional unfolding of `CircleSchrodinger.probCurrent`. -/
theorem probCurrent_def (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    probCurrent a ψ θ =
      (starRingEnd ℂ (ψ θ) * (-Complex.I * covDeriv a ψ θ) -
        (-Complex.I * starRingEnd ℂ (covDeriv a ψ θ)) * ψ θ).re / 2 := rfl

/-- Pointwise evaluation of `CircleSchrodinger.probCurrent`. -/
@[simp, grind =]
theorem probCurrent_apply (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    probCurrent a ψ θ =
      (starRingEnd ℂ (ψ θ) * (-Complex.I * covDeriv a ψ θ) -
        (-Complex.I * starRingEnd ℂ (covDeriv a ψ θ)) * ψ θ).re / 2 := rfl

/-- Simplified imaginary-part formula `J(θ) = Im(ψ*(θ) * D_θ ψ(θ))`. -/
theorem probCurrent_eq_im (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    probCurrent a ψ θ = (starRingEnd ℂ (ψ θ) * covDeriv a ψ θ).im := by
  simp only [probCurrent_apply, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.mul_im]
  ring

/-- Time-reversal negation of probability current `J_{-a}[ψ*] = -J_a[ψ]`. -/
theorem probCurrent_conj (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ} (h1 : DifferentiableAt ℝ ψ θ) :
    probCurrent (-a) (starRingEnd ℂ ∘ ψ) θ = -probCurrent a ψ θ := by
  have hd : deriv (starRingEnd ℂ ∘ ψ) θ = starRingEnd ℂ (deriv ψ θ) :=
    (hasDerivAt_conj h1.hasDerivAt).deriv
  have hcov : covDeriv (-a) (starRingEnd ℂ ∘ ψ) θ = starRingEnd ℂ (covDeriv a ψ θ) := by
    simp only [covDeriv_apply, hd, Function.comp_apply, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    push_cast; ring
  simp only [probCurrent_eq_im, Function.comp_apply, RingHomCompTriple.comp_apply,
    RingHom.id_apply, hcov, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Pointwise vanishing derivative `HasDerivAt (probCurrent a ψ) 0 θ` for any circle
eigenstate `ψ`. -/
theorem hasDerivAt_probCurrent_eq_zero {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (θ : ℝ) :
    HasDerivAt (probCurrent a ψ) 0 θ := by
  rw [show probCurrent a ψ = fun t : ℝ ↦ (starRingEnd ℂ (ψ t) * covDeriv a ψ t).im from
    funext (probCurrent_eq_im a ψ)]
  have heig := hψ.2.2.2 θ
  rw [schrodingerOp_apply] at heig
  have hcov2 : covDeriv a (covDeriv a ψ) θ = 2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ := by
    linear_combination -2 * heig
  have hcov_deriv : HasDerivAt (covDeriv a ψ)
      (2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ - (a : ℂ) * Complex.I * covDeriv a ψ θ) θ := by
    rw [show covDeriv a ψ = fun t : ℝ ↦ deriv ψ t + (a : ℂ) * Complex.I * ψ t from
      funext (covDeriv_apply a ψ)]
    refine ((hψ.2.2.1 θ).hasDerivAt.add ((hψ.2.1 θ).hasDerivAt.const_mul
      ((a : ℂ) * Complex.I))).congr_deriv ?_
    have hcov2' : deriv (covDeriv a ψ) θ + (a : ℂ) * Complex.I * covDeriv a ψ θ =
        2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ := hcov2
    rw [deriv_covDeriv a (hψ.2.1 θ) (hψ.2.2.1 θ), covDeriv_apply] at hcov2'
    linear_combination hcov2'
  refine (hasDerivAt_im ((hasDerivAt_conj (hψ.2.1 θ).hasDerivAt).mul hcov_deriv)).congr_deriv ?_
  have hstar_d : starRingEnd ℂ (deriv ψ θ) =
      starRingEnd ℂ (covDeriv a ψ θ) + (a : ℂ) * Complex.I * starRingEnd ℂ (ψ θ) := by
    simp only [covDeriv_apply, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hval : starRingEnd ℂ (deriv ψ θ) * covDeriv a ψ θ +
      starRingEnd ℂ (ψ θ) *
        (2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ - (a : ℂ) * Complex.I * covDeriv a ψ θ) =
      ((Complex.normSq (covDeriv a ψ θ) + 2 * (V θ - E) * Complex.normSq (ψ θ) : ℝ) : ℂ) := by
    rw [hstar_d]
    have hn1 := star_mul_self_eq_normSq (covDeriv a ψ θ)
    have hn2 := star_mul_self_eq_normSq (ψ θ)
    push_cast; linear_combination hn1 + 2 * ((V θ : ℂ) - (E : ℂ)) * hn2
  rw [hval, Complex.ofReal_im]

/-- Constancy of the probability current `probCurrent a ψ θ = probCurrent a ψ 0` along any
circle eigenstate `ψ`. -/
theorem probCurrent_eq_const {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (θ : ℝ) :
    probCurrent a ψ θ = probCurrent a ψ 0 :=
  is_const_of_deriv_eq_zero (fun t ↦ (hasDerivAt_probCurrent_eq_zero hψ t).differentiableAt)
    (fun t ↦ (hasDerivAt_probCurrent_eq_zero hψ t).deriv) θ 0

/-- Expectation of kinetic momentum `⟨p̃⟩ = 2π J` for any circle eigenstate `ψ`. -/
theorem expectation_kinMomentum_eq_two_pi_mul_current {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) :
    ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * kinMomentum a ψ θ =
      ((2 * Real.pi * probCurrent a ψ 0 : ℝ) : ℂ) := by
  have hμ_deriv : ∀ θ : ℝ, HasDerivAt (probDensity ψ)
      (2 * (starRingEnd ℂ (ψ θ) * deriv ψ θ).re) θ := fun θ ↦
    hasDerivAt_normSq (hψ.2.1 θ).hasDerivAt
  have hμ_per : Function.Periodic (probDensity ψ) (2 * Real.pi) := fun θ ↦ by
    simp only [probDensity_apply, hψ.1 θ]
  have hμ_cont : Continuous (deriv (probDensity ψ)) := by
    rw [show deriv (probDensity ψ) = fun θ : ℝ ↦ 2 * (starRingEnd ℂ (ψ θ) * deriv ψ θ).re from
      funext fun θ ↦ (hμ_deriv θ).deriv]
    exact continuous_const.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp hψ.2.1.continuous).mul hψ.2.2.1.continuous))
  have hμ_int := intervalIntegral_periodic_deriv_eq_zero hμ_per
    (fun θ ↦ (hμ_deriv θ).differentiableAt) hμ_cont
  have hpt : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * kinMomentum a ψ θ) =
      fun θ : ℝ ↦ ((probCurrent a ψ 0 : ℝ) : ℂ) -
        (Complex.I / 2) * ((deriv (probDensity ψ) θ : ℝ) : ℂ) := by
    ext θ
    rw [← probCurrent_eq_const hψ θ, probCurrent_eq_im, (hμ_deriv θ).deriv]
    simp only [kinMomentum_apply, covDeriv_apply]
    refine Complex.ext ?_ ?_
    · simp; ring
    · simp; ring
  have hint_d : IntervalIntegrable (fun θ : ℝ ↦ ((deriv (probDensity ψ) θ : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_ofReal.comp hμ_cont).intervalIntegrable (-Real.pi) Real.pi
  rw [hpt, intervalIntegral.integral_sub intervalIntegrable_const (hint_d.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, hμ_int, Complex.ofReal_zero, mul_zero, sub_zero]
  simp only [sub_neg_eq_add, two_mul, Complex.real_smul]; push_cast; ring

/-- Polar formula `probCurrent a ψ θ = R θ ^ 2 * (deriv W θ + a)` for `ψ θ = R θ * exp(i * W θ)`.
-/
theorem probCurrent_polar (a : ℝ) {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR : Differentiable ℝ R) (hW : Differentiable ℝ W) (θ : ℝ) :
    probCurrent a ψ θ = R θ ^ 2 * (deriv W θ + a) := by
  have hdψ : deriv ψ θ =
      (((deriv R θ : ℝ) : ℂ) + Complex.I * ((R θ : ℂ) * ((deriv W θ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (W θ : ℂ)) := by
    rw [show ψ = fun t : ℝ ↦ (R t : ℂ) * Complex.exp (Complex.I * (W t : ℂ)) from funext hpolar]
    have hmul := (hasDerivAt_ofReal (hR θ).hasDerivAt).fun_mul
      (hasDerivAt_exp_I_ofReal (hW θ).hasDerivAt)
    rw [hmul.deriv]
    ring
  have hconjW : starRingEnd ℂ (Complex.exp (Complex.I * (W θ : ℂ))) =
      Complex.exp (-Complex.I * (W θ : ℂ)) := by
    simpa using conj_exp_I_mul_real (W θ) 1
  rw [probCurrent_eq_im, hpolar θ, covDeriv_apply, hdψ, map_mul, Complex.conj_ofReal, hconjW]
  have hid : Complex.exp (-Complex.I * (W θ : ℂ)) * Complex.exp (Complex.I * (W θ : ℂ)) = 1 := by
    have harg : -Complex.I * (W θ : ℂ) = -(Complex.I * (W θ : ℂ)) := by ring
    rw [harg, exp_neg_mul_exp_self]
  have hprod : (R θ : ℂ) * Complex.exp (-Complex.I * (W θ : ℂ)) *
      ((((deriv R θ : ℝ) : ℂ) + Complex.I * ((R θ : ℂ) * ((deriv W θ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (W θ : ℂ)) +
      (a : ℂ) * Complex.I * ((R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))) =
      ((R θ * deriv R θ : ℝ) : ℂ) + Complex.I * ((R θ ^ 2 * (deriv W θ + a) : ℝ) : ℂ) := by
    calc (R θ : ℂ) * Complex.exp (-Complex.I * (W θ : ℂ)) *
          ((((deriv R θ : ℝ) : ℂ) + Complex.I * ((R θ : ℂ) * ((deriv W θ : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (W θ : ℂ)) +
          (a : ℂ) * Complex.I * ((R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ))))
        = (Complex.exp (-Complex.I * (W θ : ℂ)) * Complex.exp (Complex.I * (W θ : ℂ))) *
          ((R θ : ℂ) * ((deriv R θ : ℝ) : ℂ) +
            Complex.I * ((R θ : ℂ) ^ 2 * (((deriv W θ : ℝ) : ℂ) + (a : ℂ)))) := by ring
      _ = ((R θ * deriv R θ : ℝ) : ℂ) + Complex.I * ((R θ ^ 2 * (deriv W θ + a) : ℝ) : ℂ) := by
          rw [hid, one_mul]; push_cast; ring
  rw [hpolar θ, hprod, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Phase-holonomy integral identity `W θ - W (-π) + a * (θ + π) = ∫ θ' in -π..θ, J / R θ' ^ 2`
for nodeless polar eigenstates. -/
theorem phase_add_holonomy_eq_integral {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (hψ : IsCircleEigenstate V a E ψ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR : Differentiable ℝ R) (hW : Differentiable ℝ W) (hR_ne : ∀ θ : ℝ, R θ ≠ 0) (θ : ℝ) :
    W θ - W (-Real.pi) + a * (θ + Real.pi) =
      ∫ θ' in -Real.pi..θ, probCurrent a ψ 0 / R θ' ^ 2 := by
  let J := probCurrent a ψ 0
  have hd : ∀ θ' : ℝ, HasDerivAt (fun t : ℝ ↦ W t + a * (t + Real.pi)) (J / R θ' ^ 2) θ' := by
    intro θ'
    have h1 := (hW θ').hasDerivAt.add
      (((hasDerivAt_id θ').add_const Real.pi).const_mul a |>.congr_deriv (by ring))
    have hcur : R θ' ^ 2 * (deriv W θ' + a) = J := by
      rw [← probCurrent_polar a hpolar hR hW θ', probCurrent_eq_const hψ θ']
    exact h1.congr_deriv (eq_div_of_mul_eq (pow_ne_zero 2 (hR_ne θ')) (by linarith))
  have hint : IntervalIntegrable (fun θ' : ℝ ↦ J / R θ' ^ 2) volume (-Real.pi) θ :=
    (continuous_const.div (hR.continuous.pow 2)
      (fun θ' ↦ pow_ne_zero 2 (hR_ne θ'))).intervalIntegrable (-Real.pi) θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ' _ ↦ hd θ') hint]; ring

/-- Centered oddness of the phase `W(-θ) - W(0) = -(W(θ) - W(0))` and
`W(θ) + W(-θ) = W(π) + W(-π) = 2 * W(0)` when the modulus `R` is even and nonvanishing. -/
theorem phase_sub_center_odd {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (hψ : IsCircleEigenstate V a E ψ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR : Differentiable ℝ R) (hW : Differentiable ℝ W) (hR_ne : ∀ θ : ℝ, R θ ≠ 0)
    (hR_even : ∀ θ' : ℝ, R (-θ') = R θ') (θ : ℝ) :
    (W (-θ) - W 0) = -(W θ - W 0) ∧ W θ + W (-θ) = W Real.pi + W (-Real.pi) ∧
      W Real.pi + W (-Real.pi) = 2 * W 0 := by
  have hdW_even : ∀ t : ℝ, deriv W (-t) = deriv W t := fun t ↦ by
    have h1 := probCurrent_polar a hpolar hR hW (-t)
    have h2 := probCurrent_polar a hpolar hR hW t
    rw [probCurrent_eq_const hψ (-t), hR_even t] at h1
    rw [probCurrent_eq_const hψ t] at h2
    linarith [mul_left_cancel₀ (pow_ne_zero 2 (hR_ne t)) (by linarith :
      R t ^ 2 * (deriv W (-t) + a) = R t ^ 2 * (deriv W t + a))]
  have hsum_const : ∀ t : ℝ, W t + W (-t) = 2 * W 0 := fun t ↦ by
    have hd : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ W x + W (-x)) 0 r := fun r ↦
      ((hW r).hasDerivAt.add (HasDerivAt.comp r (hW (-r)).hasDerivAt
        (hasDerivAt_neg r))).congr_deriv (by rw [hdW_even r]; ring)
    simpa only [neg_zero, two_mul] using
      is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t 0
  have hθ := hsum_const θ
  have hpi := hsum_const Real.pi
  exact ⟨by linarith, by linarith, hpi⟩

/-- Integer winding quantization `W(π) - W(-π) = 2π w` for a `2π`-periodic polar wavefunction. -/
theorem exists_winding_phase_sub {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (hper : Function.Periodic ψ (2 * Real.pi))
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR_eq : R (-Real.pi) = R Real.pi) (hR_ne : R Real.pi ≠ 0) :
    ∃ w : ℤ, W Real.pi - W (-Real.pi) = 2 * Real.pi * w := by
  have hper_pi := periodic_pi_eq hper
  rw [hpolar Real.pi, hpolar (-Real.pi), hR_eq] at hper_pi
  have hexp_eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR_ne) hper_pi
  have hexp_one : Complex.exp (Complex.I * ((W Real.pi - W (-Real.pi) : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((W Real.pi - W (-Real.pi) : ℝ) : ℂ) =
        Complex.I * (W Real.pi : ℂ) - Complex.I * (W (-Real.pi) : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨w, hw⟩ := Complex.exp_eq_one_iff.mp hexp_one
  refine ⟨w, Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero ?_)⟩
  calc Complex.I * ((W Real.pi - W (-Real.pi) : ℝ) : ℂ)
      = (w : ℂ) * (2 * Real.pi * Complex.I) := hw
    _ = Complex.I * ((2 * Real.pi * (w : ℝ) : ℝ) : ℂ) := by push_cast; ring

/-- Exact polar decomposition of `(Ĥ - E) ψ` into amplitude and phase parts. -/
theorem schrodingerOp_polar_eq (V : ℝ → ℝ) (a E : ℝ) {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR1 : Differentiable ℝ R) (hR2 : Differentiable ℝ (deriv R))
    (hW1 : Differentiable ℝ W) (hW2 : Differentiable ℝ (deriv W)) (θ : ℝ) :
    schrodingerOp V a ψ θ - (E : ℂ) * ψ θ =
      -(1 / 2 : ℂ) *
        (((deriv (deriv R) θ - R θ * (deriv W θ + a) ^ 2 + 2 * R θ * (E - V θ) : ℝ) : ℂ) +
          Complex.I * ((2 * deriv R θ * (deriv W θ + a) + R θ * deriv (deriv W) θ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (W θ : ℂ)) := by
  have hfun : ψ = fun t : ℝ ↦ (R t : ℂ) * Complex.exp (Complex.I * (W t : ℂ)) := funext hpolar
  have hd_eq : ∀ t : ℝ, deriv ψ t =
      (((deriv R t : ℝ) : ℂ) + Complex.I * ((R t : ℂ) * ((deriv W t : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (W t : ℂ)) := fun t ↦ by
    rw [hfun]
    have hmul := (hasDerivAt_ofReal (hR1 t).hasDerivAt).fun_mul
      (hasDerivAt_exp_I_ofReal (hW1 t).hasDerivAt)
    rw [hmul.deriv]
    ring
  have h1 : Differentiable ℝ ψ := by
    rw [hfun]
    exact (Complex.ofRealCLM.differentiable.comp hR1).mul
      (Complex.differentiable_exp.comp
        ((Complex.ofRealCLM.differentiable.comp hW1).const_mul Complex.I))
  have hpre : HasDerivAt
      (fun t : ℝ ↦ ((deriv R t : ℝ) : ℂ) + Complex.I * ((R t : ℂ) * ((deriv W t : ℝ) : ℂ)))
      (((deriv (deriv R) θ : ℝ) : ℂ) +
        Complex.I * (((deriv R θ : ℝ) : ℂ) * ((deriv W θ : ℝ) : ℂ) +
          (R θ : ℂ) * ((deriv (deriv W) θ : ℝ) : ℂ)))
      θ :=
    (hasDerivAt_ofReal (hR2 θ).hasDerivAt).fun_add
      (((hasDerivAt_ofReal (hR1 θ).hasDerivAt).fun_mul
        (hasDerivAt_ofReal (hW2 θ).hasDerivAt)).const_mul Complex.I)
  have hdd : HasDerivAt (deriv ψ)
      ((((deriv (deriv R) θ : ℝ) : ℂ) +
        Complex.I * (((deriv R θ : ℝ) : ℂ) * ((deriv W θ : ℝ) : ℂ) +
          (R θ : ℂ) * ((deriv (deriv W) θ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (W θ : ℂ)) +
      (((deriv R θ : ℝ) : ℂ) + Complex.I * ((R θ : ℂ) * ((deriv W θ : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * (W θ : ℂ)) * (Complex.I * ((deriv W θ : ℝ) : ℂ)))) θ := by
    have hderiv_fun : deriv ψ = fun t : ℝ ↦
        (((deriv R t : ℝ) : ℂ) + Complex.I * ((R t : ℂ) * ((deriv W t : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (W t : ℂ)) := funext hd_eq
    rw [hderiv_fun]
    exact hpre.fun_mul (hasDerivAt_exp_I_ofReal (hW1 θ).hasDerivAt)
  rw [schrodingerOp_expanded V a (h1 θ) hdd.differentiableAt, hdd.deriv, hd_eq θ, hpolar θ]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma schrodingerOp_polar_zero {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (heig : ∀ θ : ℝ, schrodingerOp V a ψ θ = (E : ℂ) * ψ θ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR1 : Differentiable ℝ R) (hR2 : Differentiable ℝ (deriv R))
    (hW1 : Differentiable ℝ W) (hW2 : Differentiable ℝ (deriv W)) (θ : ℝ) :
    (((deriv (deriv R) θ - R θ * (deriv W θ + a) ^ 2 + 2 * R θ * (E - V θ) : ℝ) : ℂ) +
      Complex.I * ((2 * deriv R θ * (deriv W θ + a) + R θ * deriv (deriv W) θ : ℝ) : ℂ)) = 0 := by
  have h := schrodingerOp_polar_eq V a E hpolar hR1 hR2 hW1 hW2 θ
  rw [heig θ, sub_self] at h
  exact mul_left_cancel₀ (show -(1 / 2 : ℂ) ≠ 0 by norm_num)
    (mul_right_cancel₀ (Complex.exp_ne_zero (Complex.I * (W θ : ℂ)))
      (by simpa only [mul_zero, zero_mul] using h.symm))

/-- Real part of the polar Schrödinger equation:
`R'' - R * (W' + a)^2 + 2 * R * (E - V) = 0`. -/
theorem schrodingerOp_polar_real {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (heig : ∀ θ : ℝ, schrodingerOp V a ψ θ = (E : ℂ) * ψ θ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR1 : Differentiable ℝ R) (hR2 : Differentiable ℝ (deriv R))
    (hW1 : Differentiable ℝ W) (hW2 : Differentiable ℝ (deriv W)) (θ : ℝ) :
    deriv (deriv R) θ - R θ * (deriv W θ + a) ^ 2 + 2 * R θ * (E - V θ) = 0 := by
  have hre := congrArg Complex.re (schrodingerOp_polar_zero heig hpolar hR1 hR2 hW1 hW2 θ)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
  exact hre

/-- Imaginary part of the polar Schrödinger equation:
`2 * R' * (W' + a) + R * W'' = 0`. -/
theorem schrodingerOp_polar_imag {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} {R W : ℝ → ℝ}
    (heig : ∀ θ : ℝ, schrodingerOp V a ψ θ = (E : ℂ) * ψ θ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR1 : Differentiable ℝ R) (hR2 : Differentiable ℝ (deriv R))
    (hW1 : Differentiable ℝ W) (hW2 : Differentiable ℝ (deriv W)) (θ : ℝ) :
    2 * deriv R θ * (deriv W θ + a) + R θ * deriv (deriv W) θ = 0 := by
  have him := congrArg Complex.im (schrodingerOp_polar_zero heig hpolar hR1 hR2 hW1 hW2 θ)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_add, Complex.zero_im] at him
  exact him

/-- Bridge to `ODE.IsErmakovSol`: for any nodeless polar eigenstate `ψ = R * exp(i * W)`, the
modulus `R` solves `R'' + 2 * (E - V) * R = J^2 * R ^ (-3)`. -/
theorem isErmakovSol_amplitude_of_isCircleEigenstate {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    {R W : ℝ → ℝ} (hψ : IsCircleEigenstate V a E ψ)
    (hpolar : ∀ θ : ℝ, ψ θ = (R θ : ℂ) * Complex.exp (Complex.I * (W θ : ℂ)))
    (hR1 : Differentiable ℝ R) (hR2 : Differentiable ℝ (deriv R))
    (hW1 : Differentiable ℝ W) (hW2 : Differentiable ℝ (deriv W))
    (hR_ne : ∀ θ : ℝ, R θ ≠ 0) :
    PaperLib.ODE.IsErmakovSol (fun θ : ℝ ↦ 2 * (E - V θ)) (probCurrent a ψ 0 ^ 2) R := by
  rw [PaperLib.ODE.isErmakovSol_def]
  intro θ
  refine ⟨hR_ne θ, hR1 θ, hR2 θ, ?_⟩
  have hreal := schrodingerOp_polar_real hψ.2.2.2 hpolar hR1 hR2 hW1 hW2 θ
  have hcur : R θ ^ 2 * (deriv W θ + a) = probCurrent a ψ 0 := by
    rw [← probCurrent_polar a hpolar hR1 hW1 θ, probCurrent_eq_const hψ θ]
  have hwa : deriv W θ + a = probCurrent a ψ 0 / R θ ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 (hR_ne θ)) (by linarith)
  rw [hwa] at hreal
  have hr3 : R θ * (probCurrent a ψ 0 / R θ ^ 2) ^ 2 =
      probCurrent a ψ 0 ^ 2 * (R θ) ^ (-3 : ℤ) := by
    have hr := hR_ne θ; rw [zpow_neg, zpow_ofNat]; field_simp [hr]
  linarith

/-- Exact differential identity expressing `J^2` in terms of `μ = |ψ|^2` and its first two
derivatives, valid for every circle eigenstate `ψ` without polar coordinates or nodelessness. -/
theorem current_sq_eq_density_diff {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (θ : ℝ) :
    let μ := probDensity ψ
    HasDerivAt μ (deriv μ θ) θ ∧
    HasDerivAt (deriv μ) (deriv (deriv μ) θ) θ ∧
    probCurrent a ψ 0 ^ 2 =
      (1 / 4 : ℝ) * (2 * deriv (deriv μ) θ * μ θ - deriv μ θ ^ 2) +
        2 * μ θ ^ 2 * (E - V θ) := by
  dsimp only
  let ψt := gaugeTransform a ψ
  have hψt1 : ∀ t : ℝ, HasDerivAt ψt (deriv ψt t) t := fun t ↦
    (hasDerivAt_gaugeTransform a (hψ.2.1 t)).congr_deriv
      (hasDerivAt_gaugeTransform a (hψ.2.1 t)).deriv.symm
  have hψt2 := hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate hψ
  have hμ_eq : probDensity ψ = fun t : ℝ ↦ Complex.normSq (ψt t) := by
    ext t
    simp only [probDensity_apply, ψt, gaugeTransform_apply, Complex.normSq_mul]
    have hexp : Complex.normSq (Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, show Complex.I * (a : ℂ) * (t : ℂ) =
        ((a * t : ℝ) : ℂ) * Complex.I from by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        one_pow]
    rw [hexp, one_mul]
  have hdμ : ∀ t : ℝ, HasDerivAt (probDensity ψ)
      (2 * (starRingEnd ℂ (ψt t) * deriv ψt t).re) t := fun t ↦ by
    rw [hμ_eq]; exact hasDerivAt_normSq (hψt1 t)
  have hddμ : HasDerivAt (deriv (probDensity ψ))
      (2 * Complex.normSq (deriv ψt θ) + 4 * (V θ - E) * probDensity ψ θ) θ := by
    rw [show deriv (probDensity ψ) = fun t : ℝ ↦ 2 * (starRingEnd ℂ (ψt t) * deriv ψt t).re from
      funext fun t ↦ (hdμ t).deriv]
    refine ((hasDerivAt_re ((hasDerivAt_conj (hψt1 θ)).mul
      (hψt2 θ))).const_mul 2).congr_deriv ?_
    have hval : starRingEnd ℂ (deriv ψt θ) * deriv ψt θ +
        starRingEnd ℂ (ψt θ) * ((2 * ((V θ : ℂ) - (E : ℂ))) * ψt θ) =
        ((Complex.normSq (deriv ψt θ) + 2 * (V θ - E) * probDensity ψ θ : ℝ) : ℂ) := by
      have hn1 := star_mul_self_eq_normSq (deriv ψt θ)
      have hn2 : starRingEnd ℂ (ψt θ) * ψt θ = (probDensity ψ θ : ℂ) := by
        rw [star_mul_self_eq_normSq, ← congrArg (fun f : ℝ → ℝ ↦ (f θ : ℂ)) hμ_eq]
      push_cast; linear_combination hn1 + 2 * ((V θ : ℂ) - (E : ℂ)) * hn2
    rw [hval, Complex.ofReal_re]; ring
  refine ⟨(hdμ θ).congr_deriv (hdμ θ).deriv.symm, hddμ.congr_deriv hddμ.deriv.symm, ?_⟩
  let z : ℂ := starRingEnd ℂ (ψt θ) * deriv ψt θ
  have hz_eq : z = starRingEnd ℂ (ψ θ) * covDeriv a ψ θ := by
    simp only [z, ψt, gaugeTransform_apply, (hasDerivAt_gaugeTransform a (hψ.2.1 θ)).deriv,
      map_mul, conj_exp_I_mul_real]
    calc Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) * starRingEnd ℂ (ψ θ) *
          (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * covDeriv a ψ θ)
        = (Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))) *
          (starRingEnd ℂ (ψ θ) * covDeriv a ψ θ) := by ring
      _ = starRingEnd ℂ (ψ θ) * covDeriv a ψ θ := by rw [exp_neg_I_mul_exp_I, one_mul]
  have hz_im : z.im = probCurrent a ψ 0 := by
    rw [hz_eq, ← probCurrent_eq_im, probCurrent_eq_const hψ θ]
  have hz_re : z.re = deriv (probDensity ψ) θ / 2 := by rw [(hdμ θ).deriv]; ring
  have hz_normSq : Complex.normSq z = probDensity ψ θ * Complex.normSq (deriv ψt θ) := by
    rw [congrArg (fun f : ℝ → ℝ ↦ f θ) hμ_eq, Complex.normSq_mul, Complex.normSq_conj]
  have hri : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by simp [Complex.normSq]; ring
  rw [hz_im, hz_re, hz_normSq] at hri
  rw [hddμ.deriv]
  linarith

end ProbabilityCurrentAndErmakov

/-! ### 5. Hellmann–Feynman Dispersion Relation and Wronskian Nonvanishing -/

section HellmannFeynmanAndWronskian

private lemma energy_eq_integral_covDeriv_sq {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsNormalizedCircleEigenstate V a E ψ) :
    E = ∫ θ in -Real.pi..Real.pi,
      ((1 / 2 : ℝ) * Complex.normSq (covDeriv a ψ θ) + V θ * Complex.normSq (ψ θ)) := by
  have h1 := hψ.1.2.1
  have h2 := hψ.1.2.2.1
  have hcov_fun : covDeriv a ψ = fun t : ℝ ↦ deriv ψ t + (a : ℂ) * Complex.I * ψ t :=
    funext (covDeriv_apply a ψ)
  have hcov_diff : Differentiable ℝ (covDeriv a ψ) := by
    rw [hcov_fun]; exact h2.add (h1.const_mul ((a : ℂ) * Complex.I))
  let G : ℝ → ℂ := fun θ ↦ starRingEnd ℂ (ψ θ) * covDeriv a ψ θ
  have hG_deriv : ∀ θ : ℝ, HasDerivAt G
      ((Complex.normSq (covDeriv a ψ θ) + 2 * (V θ - E) * Complex.normSq (ψ θ) : ℝ) : ℂ) θ := by
    intro θ
    have heig := hψ.1.2.2.2 θ
    rw [schrodingerOp_apply] at heig
    have hcov2 : covDeriv a (covDeriv a ψ) θ = 2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ := by
      linear_combination -2 * heig
    have hd_cov : HasDerivAt (covDeriv a ψ)
        (2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ - (a : ℂ) * Complex.I * covDeriv a ψ θ) θ := by
      rw [hcov_fun]
      refine ((h2 θ).hasDerivAt.add ((h1 θ).hasDerivAt.const_mul
        ((a : ℂ) * Complex.I))).congr_deriv ?_
      have hcov2' : deriv (covDeriv a ψ) θ + (a : ℂ) * Complex.I * covDeriv a ψ θ =
          2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ := hcov2
      rw [deriv_covDeriv a (h1 θ) (h2 θ), covDeriv_apply] at hcov2'
      linear_combination hcov2'
    refine ((hasDerivAt_conj (h1 θ).hasDerivAt).mul hd_cov).congr_deriv ?_
    have hstar_d : starRingEnd ℂ (deriv ψ θ) =
        starRingEnd ℂ (covDeriv a ψ θ) + (a : ℂ) * Complex.I * starRingEnd ℂ (ψ θ) := by
      simp only [covDeriv_apply, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hstar_d]
    have hn1 := star_mul_self_eq_normSq (covDeriv a ψ θ)
    have hn2 := star_mul_self_eq_normSq (ψ θ)
    push_cast; linear_combination hn1 + 2 * ((V θ : ℂ) - (E : ℂ)) * hn2
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
    simp only [G, hψ.1.1 θ, periodic_covDeriv a hψ.1.1 θ]
  have hG_cont : Continuous (deriv G) := by
    rw [show deriv G = fun θ : ℝ ↦
      ((Complex.normSq (covDeriv a ψ θ) + 2 * (V θ - E) * Complex.normSq (ψ θ) : ℝ) : ℂ) from
      funext fun θ ↦ (hG_deriv θ).deriv]
    exact Complex.continuous_ofReal.comp
      ((Complex.continuous_normSq.comp hcov_diff.continuous).add
        ((continuous_const.mul (hV.sub continuous_const)).mul
          (Complex.continuous_normSq.comp h1.continuous)))
  have hG_int := intervalIntegral_complex_periodic_deriv_eq_zero hG_per
    (fun θ ↦ (hG_deriv θ).differentiableAt) hG_cont
  have hre_int : ∫ θ in -Real.pi..Real.pi,
      (Complex.normSq (covDeriv a ψ θ) + 2 * (V θ - E) * Complex.normSq (ψ θ)) = 0 := by
    have hcongr : deriv G = fun θ : ℝ ↦
        ((Complex.normSq (covDeriv a ψ θ) + 2 * (V θ - E) * Complex.normSq (ψ θ) : ℝ) : ℂ) :=
      funext fun θ ↦ (hG_deriv θ).deriv
    rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_eq_zero] at hG_int
    exact hG_int
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Complex.normSq (covDeriv a ψ θ))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_normSq.comp hcov_diff.continuous).intervalIntegrable (-Real.pi) Real.pi
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ V θ * Complex.normSq (ψ θ))
      volume (-Real.pi) Real.pi :=
    (hV.mul (Complex.continuous_normSq.comp h1.continuous)).intervalIntegrable (-Real.pi) Real.pi
  have hint3 : IntervalIntegrable (fun θ : ℝ ↦ Complex.normSq (ψ θ))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_normSq.comp h1.continuous).intervalIntegrable (-Real.pi) Real.pi
  have hsplit1 : (fun θ : ℝ ↦
      Complex.normSq (covDeriv a ψ θ) + 2 * (V θ - E) * Complex.normSq (ψ θ)) =
      fun θ : ℝ ↦ Complex.normSq (covDeriv a ψ θ) + 2 * (V θ * Complex.normSq (ψ θ)) -
        (2 * E) * Complex.normSq (ψ θ) := by ext θ; ring
  rw [hsplit1, intervalIntegral.integral_sub (hint1.add (hint2.const_mul 2)) (hint3.const_mul _),
    intervalIntegral.integral_add hint1 (hint2.const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hψ.2, mul_one] at hre_int
  have hsplit2 : (fun θ : ℝ ↦
      (1 / 2 : ℝ) * Complex.normSq (covDeriv a ψ θ) + V θ * Complex.normSq (ψ θ)) =
      fun θ : ℝ ↦ (1 / 2 : ℝ) * Complex.normSq (covDeriv a ψ θ) +
        V θ * Complex.normSq (ψ θ) := rfl
  rw [hsplit2, intervalIntegral.integral_add (hint1.const_mul _) hint2,
    intervalIntegral.integral_const_mul]
  linarith

/-- Hellmann–Feynman dispersion identity: along a `C^1` family `(ψ a, E a)` of normalized
`2π`-periodic eigenstates on an open set `U`, `HasDerivAt E (2 * π * J(a₀)) a₀`. -/
private lemma hasDerivAt_intervalIntegral_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → ℝ → E} {U : Set ℝ} (hU : IsOpen U) {a₀ : ℝ} (ha₀ : a₀ ∈ U)
    {α β : ℝ} (hF_cont : ContinuousOn F.uncurry (U ×ˢ [[α, β]]))
    (hF'_cont : ContinuousOn F'.uncurry (U ×ˢ [[α, β]]))
    (hF_deriv : ∀ a ∈ U, ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ F x θ) (F' a θ) a) :
    HasDerivAt (fun a : ℝ ↦ ∫ θ in α..β, F a θ) (∫ θ in α..β, F' a₀ θ) a₀ := by
  let L : ℝ × ℝ → ℝ →L[ℝ] E := fun p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (F' p.1 p.2)
  have hL_cont : ContinuousOn L (U ×ˢ [[α, β]]) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hF'_cont
  have hCLM : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y : ℝ ↦ F y p.2) p.1)
      (U ×ˢ [[α, β]]) := by
    refine hL_cont.congr ?_
    rintro ⟨a, θ⟩ ⟨ha, _⟩
    ext
    simp [L, (hF_deriv a ha θ).hasFDerivAt.fderiv]
  have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (f := F) (x₀ := a₀) (u := U) (hU.mem_nhds ha₀) (a := α) (b := β)
    hF_cont (fun θ _ a ha ↦ (hF_deriv a ha θ).differentiableAt.differentiableWithinAt) hCLM
  have hL₀_cont : ContinuousOn (fun θ : ℝ ↦ L (a₀, θ)) [[α, β]] :=
    hL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ hθ ↦ ⟨ha₀, hθ⟩)
  have hint_clm : IntervalIntegrable (fun θ : ℝ ↦ fderiv ℝ (fun x : ℝ ↦ F x θ) a₀) volume α β := by
    refine (hL₀_cont.congr fun θ _ ↦ ?_).intervalIntegrable
    ext
    simp [L, (hF_deriv a₀ ha₀ θ).hasFDerivAt.fderiv]
  refine hfd.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hint_clm 1]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [(hF_deriv a₀ ha₀ θ).hasFDerivAt.fderiv]

/-- **Hellmann–Feynman dispersion identity**: if `a ↦ ψ a` is a `C^1` family of normalized
eigenstates of `H(a) = -(1/2) (∂_θ + i a)^2 + V` with energies `E a` on an open interval `U`,
such that `(a, θ) ↦ ∂_θ ψ a θ` is also `C^1`, then `dE/da = 2π J` at every `a₀ ∈ U`. -/
theorem hasDerivAt_energy_eq_two_pi_mul_current {V : ℝ → ℝ} (hV : Continuous V)
    {U : Set ℝ} (hU : IsOpen U) {a₀ : ℝ} (ha₀ : a₀ ∈ U)
    {ψ : ℝ → ℝ → ℂ} {E : ℝ → ℝ}
    (hψ_eig : ∀ a ∈ U, IsNormalizedCircleEigenstate V a (E a) (ψ a))
    (hψ_c1 : ContDiffOn ℝ 1 ψ.uncurry (U ×ˢ Set.univ))
    (hdψ_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (ψ p.1) p.2) (U ×ˢ Set.univ)) :
    HasDerivAt E (2 * Real.pi * probCurrent a₀ (ψ a₀) 0) a₀ := by
  have hOpen : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  let dψ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ ψ.uncurry p (1, 0)
  let ddψ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (ψ q.1) q.2) p (1, 0)
  have hdψ_cont : ContinuousOn dψ (U ×ˢ Set.univ) :=
    (hψ_c1.continuousOn_fderiv_of_isOpen hOpen le_rfl).clm_apply continuousOn_const
  have hddψ_cont : ContinuousOn ddψ (U ×ˢ Set.univ) :=
    (hdψ_c1.continuousOn_fderiv_of_isOpen hOpen le_rfl).clm_apply continuousOn_const
  have hasDeriv_fst : ∀ {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ 1 g (U ×ˢ Set.univ))
      {a θ : ℝ} (ha : a ∈ U),
      HasDerivAt (fun x : ℝ ↦ g (x, θ)) (fderiv ℝ g (a, θ) (1, 0)) a := by
    intro g hg a θ ha
    have hca : ContDiffAt ℝ 1 g (a, θ) := hg.contDiffAt (hOpen.mem_nhds ⟨ha, trivial⟩)
    have hline : HasFDerivAt (fun x : ℝ ↦ (x, θ))
        (ContinuousLinearMap.prod (1 : ℝ →L[ℝ] ℝ) 0) a :=
      (hasFDerivAt_id a).prodMk (hasFDerivAt_const θ a)
    exact (hca.differentiableAt one_ne_zero).hasFDerivAt.comp a hline |>.hasDerivAt
  let η : ℝ → ℝ → ℂ := fun a θ ↦ deriv (ψ a) θ + (a : ℂ) * Complex.I * ψ a θ
  let dη : ℝ → ℝ → ℂ := fun a θ ↦ ddψ (a, θ) + Complex.I * ψ a θ + (a : ℂ) * Complex.I * dψ (a, θ)
  have hη_deriv : ∀ a ∈ U, ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ η x θ) (dη a θ) a := by
    intro a ha θ
    have h1 := hasDeriv_fst hdψ_c1 ha (θ := θ)
    have h2 := hasDeriv_fst hψ_c1 ha (θ := θ)
    have ha_id : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I a :=
      ((hasDerivAt_ofReal (hasDerivAt_id a)).mul_const Complex.I).congr_deriv (by simp)
    refine (h1.add (ha_id.mul h2)).congr_deriv ?_
    dsimp [dη, dψ, ddψ, Function.uncurry]; ring
  let F : ℝ → ℝ → ℝ := fun a θ ↦
    (1 / 2 : ℝ) * Complex.normSq (η a θ) + V θ * Complex.normSq (ψ a θ)
  let F' : ℝ → ℝ → ℝ := fun a θ ↦
    (starRingEnd ℂ (η a θ) * dη a θ).re + 2 * V θ * (starRingEnd ℂ (ψ a θ) * dψ (a, θ)).re
  have hF_deriv : ∀ a ∈ U, ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ F x θ) (F' a θ) a := by
    intro a ha θ
    have hn1 := (hasDerivAt_normSq (hη_deriv a ha θ)).const_mul (1 / 2 : ℝ)
    have hn2 := (hasDerivAt_normSq (hasDeriv_fst hψ_c1 ha (θ := θ))).const_mul (V θ)
    refine (hn1.add hn2).congr_deriv ?_
    dsimp [F', dψ, Function.uncurry]; ring
  have hη_cont : ContinuousOn η.uncurry (U ×ˢ Set.univ) :=
    hdψ_c1.continuousOn.add
      (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_const).mul
        hψ_c1.continuousOn)
  have hdη_cont : ContinuousOn dη.uncurry (U ×ˢ Set.univ) :=
    (hddψ_cont.add (continuousOn_const.mul hψ_c1.continuousOn)).add
      (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul continuousOn_const).mul
        hdψ_cont)
  have hF_cont : ContinuousOn F.uncurry (U ×ˢ [[-Real.pi, Real.pi]]) := by
    refine ContinuousOn.mono ?_ (Set.prod_mono_right (Set.subset_univ _))
    exact (continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn hη_cont)).add
      ((hV.comp continuous_snd).continuousOn.mul
        (Complex.continuous_normSq.comp_continuousOn hψ_c1.continuousOn))
  have hF'_cont : ContinuousOn F'.uncurry (U ×ˢ [[-Real.pi, Real.pi]]) := by
    refine ContinuousOn.mono ?_ (Set.prod_mono_right (Set.subset_univ _))
    exact (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hη_cont).mul hdη_cont)).add
      ((continuousOn_const.mul (hV.comp continuous_snd).continuousOn).mul
        (Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn hψ_c1.continuousOn).mul hdψ_cont)))
  have hint_E : HasDerivAt (fun a : ℝ ↦ ∫ θ in -Real.pi..Real.pi, F a θ)
      (∫ θ in -Real.pi..Real.pi, F' a₀ θ) a₀ :=
    hasDerivAt_intervalIntegral_of_continuousOn hU ha₀ hF_cont hF'_cont hF_deriv
  have hE_eq : E =ᶠ[𝓝 a₀] fun a : ℝ ↦ ∫ θ in -Real.pi..Real.pi, F a θ := by
    filter_upwards [hU.mem_nhds ha₀] with a ha
    exact energy_eq_integral_covDeriv_sq hV (hψ_eig a ha)
  have hE_deriv : HasDerivAt E (∫ θ in -Real.pi..Real.pi, F' a₀ θ) a₀ :=
    hint_E.congr_of_eventuallyEq hE_eq
  have hnorm_deriv : ∫ θ in -Real.pi..Real.pi,
      2 * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)).re = 0 := by
    let N : ℝ → ℝ → ℝ := fun a θ ↦ Complex.normSq (ψ a θ)
    let N' : ℝ → ℝ → ℝ := fun a θ ↦ 2 * (starRingEnd ℂ (ψ a θ) * dψ (a, θ)).re
    have hN_deriv : ∀ a ∈ U, ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ N x θ) (N' a θ) a := fun a ha θ ↦
      hasDerivAt_normSq (hasDeriv_fst hψ_c1 ha (θ := θ))
    have hN_cont : ContinuousOn N.uncurry (U ×ˢ [[-Real.pi, Real.pi]]) :=
      (Complex.continuous_normSq.comp_continuousOn hψ_c1.continuousOn).mono
        (Set.prod_mono_right (Set.subset_univ _))
    have hN'_cont : ContinuousOn N'.uncurry (U ×ˢ [[-Real.pi, Real.pi]]) :=
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hψ_c1.continuousOn).mul hdψ_cont))).mono
        (Set.prod_mono_right (Set.subset_univ _))
    have hfd := hasDerivAt_intervalIntegral_of_continuousOn hU ha₀ hN_cont hN'_cont hN_deriv
    have hN_const : (fun a : ℝ ↦ ∫ θ in -Real.pi..Real.pi, N a θ) =ᶠ[𝓝 a₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hU.mem_nhds ha₀] with a ha
      exact (hψ_eig a ha).2
    have h0 := (hasDerivAt_const a₀ (1 : ℝ)).congr_of_eventuallyEq hN_const
    have hu := hfd.unique h0
    dsimp [N', dψ, Function.uncurry] at hu
    exact hu
  have hdψ_theta : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ dψ (a₀, t)) (ddψ (a₀, θ)) θ := by
    intro θ
    have hfun : (fun t : ℝ ↦ dψ (a₀, t)) =
        fun t : ℝ ↦ dψ (a₀, 0) + ∫ r in (0 : ℝ)..t, ddψ (a₀, r) := by
      ext t
      let dψ_θ : ℝ → ℝ → ℂ := fun a r ↦ deriv (ψ a) r
      let ddψ_θ : ℝ → ℝ → ℂ := fun a r ↦ ddψ (a, r)
      have hdψ_θ_cont : ContinuousOn dψ_θ.uncurry (U ×ˢ [[0, t]]) :=
        hdψ_c1.continuousOn.mono (Set.prod_mono_right (Set.subset_univ _))
      have hddψ_θ_cont : ContinuousOn ddψ_θ.uncurry (U ×ˢ [[0, t]]) :=
        hddψ_cont.mono (Set.prod_mono_right (Set.subset_univ _))
      have hfd_t := hasDerivAt_intervalIntegral_of_continuousOn hU ha₀ hdψ_θ_cont hddψ_θ_cont
        (fun a ha r ↦ hasDeriv_fst hdψ_c1 ha (θ := r))
      have hftc_t : (fun a : ℝ ↦ ∫ r in (0 : ℝ)..t, dψ_θ a r) =ᶠ[𝓝 a₀]
          fun a : ℝ ↦ ψ.uncurry (a, t) - ψ.uncurry (a, 0) := by
        filter_upwards [hU.mem_nhds ha₀] with a ha
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ ((hψ_eig a ha).1.2.1 r).hasDerivAt)
          ((hψ_eig a ha).1.2.2.1.continuous.intervalIntegrable 0 t)
      have hsub_t := ((hasDeriv_fst hψ_c1 ha₀ (θ := t)).sub
        (hasDeriv_fst hψ_c1 ha₀ (θ := 0))).congr_of_eventuallyEq hftc_t
      have hu_t := hfd_t.unique hsub_t
      dsimp [ddψ_θ] at hu_t
      exact eq_add_of_sub_eq' hu_t.symm
    rw [hfun]
    have hcont_dd : Continuous (fun r : ℝ ↦ ddψ (a₀, r)) :=
      continuousOn_univ.mp
        (hddψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨ha₀, trivial⟩)
    exact (intervalIntegral.integral_hasDerivAt_right
      (hcont_dd.intervalIntegrable 0 θ) (hcont_dd.stronglyMeasurableAtFilter volume (𝓝 θ))
      hcont_dd.continuousAt).const_add (dψ (a₀, 0))
  have hdψ_per : Function.Periodic (fun θ : ℝ ↦ dψ (a₀, θ)) (2 * Real.pi) := fun θ ↦ by
    have hev : (fun a : ℝ ↦ ψ.uncurry (a, θ + 2 * Real.pi)) =ᶠ[𝓝 a₀]
        fun a : ℝ ↦ ψ.uncurry (a, θ) := by
      filter_upwards [hU.mem_nhds ha₀] with a ha
      exact (hψ_eig a ha).1.1 θ
    exact (hasDeriv_fst hψ_c1 ha₀ (θ := θ + 2 * Real.pi)).unique
      ((hasDeriv_fst hψ_c1 ha₀ (θ := θ)).congr_of_eventuallyEq hev)
  let B : ℝ → ℝ := fun θ ↦ (starRingEnd ℂ (η a₀ θ) * dψ (a₀, θ)).re
  have hη₀_deriv : ∀ θ : ℝ, HasDerivAt (η a₀)
      (deriv (deriv (ψ a₀)) θ + (a₀ : ℂ) * Complex.I * deriv (ψ a₀) θ) θ := fun θ ↦
    (hψ_eig a₀ ha₀).1.2.2.1 θ |>.hasDerivAt.add
      ((hψ_eig a₀ ha₀).1.2.1 θ |>.hasDerivAt.const_mul ((a₀ : ℂ) * Complex.I))
  have hB_deriv : ∀ θ : ℝ, HasDerivAt B
      ((starRingEnd ℂ (deriv (η a₀) θ) * dψ (a₀, θ) +
        starRingEnd ℂ (η a₀ θ) * ddψ (a₀, θ)).re) θ := fun θ ↦
    (hasDerivAt_re ((hasDerivAt_conj (hη₀_deriv θ)).mul (hdψ_theta θ))).congr_deriv (by
      rw [(hη₀_deriv θ).deriv])
  have hB_per : Function.Periodic B (2 * Real.pi) := fun θ ↦ by
    simp only [B, η, (hψ_eig a₀ ha₀).1.1 θ, periodic_deriv (hψ_eig a₀ ha₀).1.1 θ, hdψ_per θ]
  have hB_cont : Continuous (deriv B) := by
    rw [show deriv B = fun θ : ℝ ↦
      (starRingEnd ℂ (deriv (η a₀) θ) * dψ (a₀, θ) +
        starRingEnd ℂ (η a₀ θ) * ddψ (a₀, θ)).re from funext fun θ ↦ (hB_deriv θ).deriv]
    have hdη₀_cont : Continuous (deriv (η a₀)) := by
      rw [show deriv (η a₀) = fun θ : ℝ ↦
        deriv (deriv (ψ a₀)) θ + (a₀ : ℂ) * Complex.I * deriv (ψ a₀) θ from
        funext fun θ ↦ (hη₀_deriv θ).deriv]
      exact ((hψ_eig a₀ ha₀).1.continuous_deriv_deriv hV).add
        (continuous_const.mul (hψ_eig a₀ ha₀).1.2.2.1.continuous)
    have hdψ₀_cont : Continuous (fun θ : ℝ ↦ dψ (a₀, θ)) :=
      continuousOn_univ.mp
        (hdψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨ha₀, trivial⟩)
    have hddψ₀_cont : Continuous (fun θ : ℝ ↦ ddψ (a₀, θ)) :=
      continuousOn_univ.mp
        (hddψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨ha₀, trivial⟩)
    have hη₀_cont : Continuous (η a₀) :=
      (hψ_eig a₀ ha₀).1.2.2.1.continuous.add
        (continuous_const.mul (hψ_eig a₀ ha₀).1.2.1.continuous)
    exact Complex.continuous_re.comp
      (((Complex.continuous_conj.comp hdη₀_cont).mul hdψ₀_cont).add
        ((Complex.continuous_conj.comp hη₀_cont).mul hddψ₀_cont))
  have hB_int := intervalIntegral_periodic_deriv_eq_zero hB_per
    (fun θ ↦ (hB_deriv θ).differentiableAt) hB_cont
  have hF'_eq : (fun θ : ℝ ↦ F' a₀ θ) = fun θ : ℝ ↦
      probCurrent a₀ (ψ a₀) 0 + deriv B θ +
        E a₀ * (2 * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)).re) := by
    ext θ
    rw [← probCurrent_eq_const (hψ_eig a₀ ha₀).1 θ, probCurrent_eq_im, (hB_deriv θ).deriv]
    have heig := (hψ_eig a₀ ha₀).1.2.2.2 θ
    rw [schrodingerOp_apply] at heig
    have hcov2 : covDeriv a₀ (covDeriv a₀ (ψ a₀)) θ =
        2 * ((V θ : ℂ) - (E a₀ : ℂ)) * ψ a₀ θ := by
      linear_combination -2 * heig
    have hη_eq : η a₀ θ = covDeriv a₀ (ψ a₀) θ := rfl
    have hdη_eq : deriv (η a₀) θ + (a₀ : ℂ) * Complex.I * η a₀ θ =
        2 * ((V θ : ℂ) - (E a₀ : ℂ)) * ψ a₀ θ := by
      rw [(hη₀_deriv θ).deriv, hη_eq]
      have hcov2' := hcov2
      rw [covDeriv_apply,
        deriv_covDeriv a₀ ((hψ_eig a₀ ha₀).1.2.1 θ) ((hψ_eig a₀ ha₀).1.2.2.1 θ)] at hcov2'
      exact hcov2'
    have hconj_eq : starRingEnd ℂ (η a₀ θ) * ((a₀ : ℂ) * Complex.I) +
        2 * (V θ : ℂ) * starRingEnd ℂ (ψ a₀ θ) =
        starRingEnd ℂ (deriv (η a₀) θ) + 2 * (E a₀ : ℂ) * starRingEnd ℂ (ψ a₀ θ) := by
      have hc := congrArg (starRingEnd ℂ) hdη_eq
      simp only [map_add, map_sub, map_mul, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal] at hc
      linear_combination -hc
    have him_eq : (starRingEnd ℂ (η a₀ θ) * (Complex.I * ψ a₀ θ)).re =
        (starRingEnd ℂ (ψ a₀ θ) * covDeriv a₀ (ψ a₀) θ).im := by
      rw [← hη_eq]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im]
      ring
    have hre_rem : (starRingEnd ℂ (η a₀ θ) * ddψ (a₀, θ) +
        starRingEnd ℂ (η a₀ θ) * ((a₀ : ℂ) * Complex.I * dψ (a₀, θ)) +
        2 * (V θ : ℂ) * starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)).re =
        (starRingEnd ℂ (deriv (η a₀) θ) * dψ (a₀, θ) +
          starRingEnd ℂ (η a₀ θ) * ddψ (a₀, θ)).re +
          E a₀ * (2 * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)).re) := by
      have halg : starRingEnd ℂ (η a₀ θ) * ddψ (a₀, θ) +
          starRingEnd ℂ (η a₀ θ) * ((a₀ : ℂ) * Complex.I * dψ (a₀, θ)) +
          2 * (V θ : ℂ) * starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ) =
          (starRingEnd ℂ (deriv (η a₀) θ) * dψ (a₀, θ) +
            starRingEnd ℂ (η a₀ θ) * ddψ (a₀, θ)) +
            ((2 * E a₀ : ℝ) : ℂ) * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)) := by
        push_cast
        linear_combination dψ (a₀, θ) * hconj_eq
      rw [halg]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      ring
    simp only [F', dη]
    have hsplit_c : starRingEnd ℂ (η a₀ θ) *
        (ddψ (a₀, θ) + Complex.I * ψ a₀ θ + (a₀ : ℂ) * Complex.I * dψ (a₀, θ)) +
        ((2 * V θ : ℝ) : ℂ) * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)) =
        starRingEnd ℂ (η a₀ θ) * (Complex.I * ψ a₀ θ) +
          (starRingEnd ℂ (η a₀ θ) * ddψ (a₀, θ) +
            starRingEnd ℂ (η a₀ θ) * ((a₀ : ℂ) * Complex.I * dψ (a₀, θ)) +
            2 * (V θ : ℂ) * starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)) := by
      push_cast; ring
    have hF'_c : (starRingEnd ℂ (η a₀ θ) *
        (ddψ (a₀, θ) + Complex.I * ψ a₀ θ + (a₀ : ℂ) * Complex.I * dψ (a₀, θ))).re +
        2 * V θ * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)).re =
        (starRingEnd ℂ (η a₀ θ) *
        (ddψ (a₀, θ) + Complex.I * ψ a₀ θ + (a₀ : ℂ) * Complex.I * dψ (a₀, θ)) +
        ((2 * V θ : ℝ) : ℂ) * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ))).re := by
      simp only [Complex.add_re, Complex.re_ofReal_mul]
    rw [hF'_c, hsplit_c, Complex.add_re, him_eq, hre_rem]
    ring
  have hint_N : IntervalIntegrable
      (fun θ : ℝ ↦ 2 * (starRingEnd ℂ (ψ a₀ θ) * dψ (a₀, θ)).re) volume (-Real.pi) Real.pi :=
    (continuousOn_univ.mp
      (((continuousOn_const (c := (2 : ℝ))).mul (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hψ_c1.continuousOn).mul hdψ_cont))).comp
        ((continuous_const (y := a₀)).prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨ha₀, trivial⟩)).intervalIntegrable (-Real.pi) Real.pi
  have hint_B : IntervalIntegrable (deriv B) volume (-Real.pi) Real.pi :=
    hB_cont.intervalIntegrable (-Real.pi) Real.pi
  have hint_cB : IntervalIntegrable (fun θ : ℝ ↦ probCurrent a₀ (ψ a₀) 0 + deriv B θ)
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_const.add hint_B
  rw [hF'_eq, intervalIntegral.integral_add hint_cB (hint_N.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const hint_B,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    hB_int, hnorm_deriv, mul_zero, add_zero, add_zero, smul_eq_mul] at hE_deriv
  exact hE_deriv.congr_deriv (by ring)

/-- Inverse Hellmann–Feynman dispersion identity: if `HasDerivAt E (2 * π * J₀) a₀` with
`J₀ ≠ 0`, `E` is continuous on a neighborhood of `a₀`, and `aFun` is a local left inverse
(`∀ᶠ a in 𝓝 a₀, aFun (E a) = a`), then `HasDerivAt aFun (1 / (2 * π * J₀)) (E a₀)`. -/
theorem hasDerivAt_holonomy_eq_inv_current {E aFun : ℝ → ℝ} {a₀ J₀ : ℝ}
    (hE : HasDerivAt E (2 * Real.pi * J₀) a₀)
    (hE_cont : ∃ s ∈ 𝓝 a₀, ContinuousOn E s)
    (hJ : J₀ ≠ 0) (haFun : ∀ᶠ a in 𝓝 a₀, aFun (E a) = a) :
    HasDerivAt aFun (1 / (2 * Real.pi * J₀)) (E a₀) := by
  have hderiv_ne : 2 * Real.pi * J₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hJ
  obtain ⟨s, hs, hEs⟩ := hE_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs haFun)
  let δ' : ℝ := δ / 2
  have hδ'_eq : δ' = δ / 2 := rfl
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hsub_ball : Ioo (a₀ - δ) (a₀ + δ) ⊆ Metric.ball a₀ δ := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hx.1, hx.2]
  have hsub_icc : Icc (a₀ - δ') (a₀ + δ') ⊆ Ioo (a₀ - δ) (a₀ + δ) := fun x hx ↦
    ⟨by linarith [hx.1, hδ'_eq], by linarith [hx.2, hδ'_eq]⟩
  have hinj : InjOn E (Ioo (a₀ - δ) (a₀ + δ)) := fun x hx y hy hxy ↦ by
    have hx_inv := (hδ (hsub_ball hx)).2
    have hy_inv := (hδ (hsub_ball hy)).2
    rw [← hx_inv, ← hy_inv, hxy]
  have hcont_ioo : ContinuousOn E (Ioo (a₀ - δ) (a₀ + δ)) :=
    hEs.mono fun x hx ↦ (hδ (hsub_ball hx)).1
  have hcont_icc : ContinuousOn E (Icc (a₀ - δ') (a₀ + δ')) :=
    hcont_ioo.mono hsub_icc
  have hmono_or := hcont_ioo.strictMonoOn_of_injOn_Ioo (by linarith) hinj
  have hleft_lt : a₀ - δ' < a₀ := by linarith
  have hright_lt : a₀ < a₀ + δ' := by linarith
  have ha₀_icc : a₀ ∈ Icc (a₀ - δ') (a₀ + δ') := ⟨hleft_lt.le, hright_lt.le⟩
  have hleft_icc : a₀ - δ' ∈ Icc (a₀ - δ') (a₀ + δ') := ⟨le_rfl, by linarith⟩
  have hright_icc : a₀ + δ' ∈ Icc (a₀ - δ') (a₀ + δ') := ⟨by linarith, le_rfl⟩
  have hright_inv : ∀ᶠ y in 𝓝 (E a₀), E (aFun y) = y := by
    rcases hmono_or with hmono | hanti
    · have hmono_icc := hmono.mono hsub_icc
      have himg := hcont_icc.image_Ioo_of_strictMonoOn (by linarith) hmono_icc
      have hmem : E a₀ ∈ Ioo (E (a₀ - δ')) (E (a₀ + δ')) :=
        ⟨hmono_icc hleft_icc ha₀_icc hleft_lt, hmono_icc ha₀_icc hright_icc hright_lt⟩
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
      rw [← himg] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [(hδ (hsub_ball (hsub_icc (Ioo_subset_Icc_self ha)))).2]
    · have hanti_icc := hanti.mono hsub_icc
      have himg := hcont_icc.image_Ioo_of_strictAntiOn (by linarith) hanti_icc
      have hmem : E a₀ ∈ Ioo (E (a₀ + δ')) (E (a₀ - δ')) :=
        ⟨hanti_icc ha₀_icc hright_icc hright_lt, hanti_icc hleft_icc ha₀_icc hleft_lt⟩
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
      rw [← himg] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [(hδ (hsub_ball (hsub_icc (Ioo_subset_Icc_self ha)))).2]
  have ha₀_eq : aFun (E a₀) = a₀ := (hδ (Metric.mem_ball_self hδ_pos)).2
  have haFun_cont : ContinuousAt aFun (E a₀) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let r : ℝ := min (ε / 2) δ'
    have hr_pos : 0 < r := lt_min (half_pos hε) hδ'_pos
    have hr_sub : Icc (a₀ - r) (a₀ + r) ⊆ Icc (a₀ - δ') (a₀ + δ') := fun x hx ↦
      ⟨by linarith [hx.1, min_le_right (ε / 2) δ'],
       by linarith [hx.2, min_le_right (ε / 2) δ']⟩
    have hcont_r := hcont_icc.mono hr_sub
    have hr_left : a₀ - r < a₀ := by linarith
    have hr_right : a₀ < a₀ + r := by linarith
    rcases hmono_or with hmono | hanti
    · have hmono_r := hmono.mono (hr_sub.trans hsub_icc)
      have himg := hcont_r.image_Ioo_of_strictMonoOn (by linarith) hmono_r
      have hmem : E a₀ ∈ Ioo (E (a₀ - r)) (E (a₀ + r)) :=
        ⟨hmono_r ⟨le_rfl, by linarith⟩ ⟨hr_left.le, hr_right.le⟩ hr_left,
         hmono_r ⟨hr_left.le, hr_right.le⟩ ⟨by linarith, le_rfl⟩ hr_right⟩
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hmem)
      refine ⟨η, hη_pos, fun {y} hy ↦ ?_⟩
      have hy_img : y ∈ E '' Ioo (a₀ - r) (a₀ + r) := by rw [himg]; exact hη hy
      obtain ⟨a, ha, rfl⟩ := hy_img
      rw [(hδ (hsub_ball (hsub_icc (hr_sub (Ioo_subset_Icc_self ha))))).2, ha₀_eq,
        Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [ha.1, ha.2, min_le_left (ε / 2) δ']
    · have hanti_r := hanti.mono (hr_sub.trans hsub_icc)
      have himg := hcont_r.image_Ioo_of_strictAntiOn (by linarith) hanti_r
      have hmem : E a₀ ∈ Ioo (E (a₀ + r)) (E (a₀ - r)) :=
        ⟨hanti_r ⟨hr_left.le, hr_right.le⟩ ⟨by linarith, le_rfl⟩ hr_right,
         hanti_r ⟨le_rfl, by linarith⟩ ⟨hr_left.le, hr_right.le⟩ hr_left⟩
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hmem)
      refine ⟨η, hη_pos, fun {y} hy ↦ ?_⟩
      have hy_img : y ∈ E '' Ioo (a₀ - r) (a₀ + r) := by rw [himg]; exact hη hy
      obtain ⟨a, ha, rfl⟩ := hy_img
      rw [(hδ (hsub_ball (hsub_icc (hr_sub (Ioo_subset_Icc_self ha))))).2, ha₀_eq,
        Real.dist_eq, abs_sub_lt_iff]
      have hmin_le : r ≤ ε / 2 := min_le_left (ε / 2) δ'
      constructor <;> linarith [ha.1, ha.2, hmin_le]
  have hE' : HasDerivAt E (2 * Real.pi * J₀) (aFun (E a₀)) := ha₀_eq.symm ▸ hE
  simpa only [one_div] using hE'.of_local_left_inverse haFun_cont hderiv_ne hright_inv

/-- Bridge to `TauCeti.scalarWronskian`: for the gauge-transformed wavefunction
`ψ̃(θ) = exp(i * a * θ) * ψ(θ)`, the Wronskian `W[ψ̃*, ψ̃](θ)` equals `2 i J(θ)`. -/
theorem wronskian_gauge_conj_eq (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ} (h1 : DifferentiableAt ℝ ψ θ) :
    let ψt := gaugeTransform a ψ
    TauCeti.scalarWronskian (fun t : ℝ ↦ starRingEnd ℂ (ψt t))
        (deriv (fun t : ℝ ↦ starRingEnd ℂ (ψt t))) ψt (deriv ψt) θ =
      2 * Complex.I * (probCurrent a ψ θ : ℂ) := by
  dsimp only
  let ψt := gaugeTransform a ψ
  have hd_conj : deriv (fun t : ℝ ↦ starRingEnd ℂ (ψt t)) θ = starRingEnd ℂ (deriv ψt θ) :=
    deriv.star
  rw [TauCeti.scalarWronskian_apply, hd_conj]
  set z : ℂ := starRingEnd ℂ (ψt θ) * deriv ψt θ
  have hz_eq : z = starRingEnd ℂ (ψ θ) * covDeriv a ψ θ := by
    simp only [z, ψt, gaugeTransform_apply, (hasDerivAt_gaugeTransform a h1).deriv, map_mul,
      conj_exp_I_mul_real]
    calc Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) * starRingEnd ℂ (ψ θ) *
          (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * covDeriv a ψ θ)
        = (Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))) *
          (starRingEnd ℂ (ψ θ) * covDeriv a ψ θ) := by ring
      _ = starRingEnd ℂ (ψ θ) * covDeriv a ψ θ := by rw [exp_neg_I_mul_exp_I, one_mul]
  have hsub : z - starRingEnd ℂ z = 2 * Complex.I * (z.im : ℂ) := by
    refine Complex.ext ?_ ?_
    · simp
    · simp; ring
  have hmul_comm : starRingEnd ℂ (deriv ψt θ) * ψt θ = starRingEnd ℂ z := by
    dsimp only [z]
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hmul_comm, hsub, hz_eq, probCurrent_eq_im]

/-- Nonvanishing of eigenstate wavefunctions with nonzero probability current (`J ≠ 0`,
equivalently `J^2 > 0`). -/
theorem eigenstate_ne_zero_of_current_ne_zero {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hJ : probCurrent a ψ 0 ≠ 0) (θ : ℝ) :
    ψ θ ≠ 0 := by
  intro hθ
  have hw := wronskian_gauge_conj_eq a (hψ.2.1 θ)
  dsimp only at hw
  have hψt0 : gaugeTransform a ψ θ = 0 := by simp [gaugeTransform_apply, hθ]
  rw [TauCeti.scalarWronskian_apply, hψt0, map_zero, zero_mul, mul_zero, sub_zero,
    probCurrent_eq_const hψ θ] at hw
  have hne : 2 * Complex.I * (probCurrent a ψ 0 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hJ)
  exact hne hw.symm

end HellmannFeynmanAndWronskian

end CircleSchrodinger

end Papers.arxiv_2610_36031
