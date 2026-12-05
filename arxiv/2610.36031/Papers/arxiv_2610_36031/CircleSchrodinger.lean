module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/


public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle Quantum Mechanics Bootstrap, Symmetries, and Mode Commutators

Formalization of the circle Schrödinger operator, formal self-adjointness, time-reversal,
spatial parity, `PT`-symmetry, automatic `PT`-proportionality via
`TauCeti.scalarWronskian_eq_of_hasDerivAt`, moment parity `t_{-n} = t_n`, and Fourier mode
commutator identities (`2 n ⟨e^{i n θ} p̃⟩ = -n^2 t_n`) for a quantum particle on the circle
with holonomy `a` and finite trigonometric cosine potential
`V(θ) = ∑ s, 2 c_s cos((s + 1) θ)`.

## Main declarations

* `CircleSchrodinger.trigCosPotential`, `CircleSchrodinger.covDeriv`,
  `CircleSchrodinger.kinMomentum`, `CircleSchrodinger.schrodingerOp`,
  `CircleSchrodinger.IsCircleEigenstate`, `CircleSchrodinger.IsNormalizedCircleEigenstate`,
  `CircleSchrodinger.probDensity`, `CircleSchrodinger.fourierMoment`,
  `CircleSchrodinger.fourierMoment_zero_eq_one`, `CircleSchrodinger.norm_fourierMoment_le_one`,
  `CircleSchrodinger.gaugeTransform`, `CircleSchrodinger.expectation_schrodingerOp_eq`,
  `CircleSchrodinger.expectation_commutator_eq_zero`: operators, eigenstates, Fourier moments,
  and formal self-adjointness on `2π`-periodic `C^2` wavefunctions.
* `CircleSchrodinger.conj_isCircleEigenstate`, `CircleSchrodinger.reflect_isCircleEigenstate`,
  `CircleSchrodinger.pt_isCircleEigenstate`,
  `CircleSchrodinger.exists_pt_proportional_of_not_half_int`,
  `CircleSchrodinger.probDensity_neg_eq`, `CircleSchrodinger.fourierMoment_neg_eq`:
  time-reversal, parity, `PT`-symmetry, automatic `PT`-proportionality via
  `TauCeti.scalarWronskian_eq_of_hasDerivAt`, and moment parity `t_{-n} = t_n`.
* `CircleSchrodinger.schrodingerOp_comm_exp`,
  `CircleSchrodinger.two_mul_expectation_exp_mul_kinMomentum`,
  `CircleSchrodinger.kinMomentum_comm_exp_expectation`: mode commutator and
  `2 n ⟨e^{i n θ} p̃⟩ = -n^2 t_n`.

## Source correspondence

- `arXiv:2610.36031v1`, Section 2 (`qmc_draft_v1.tex`, lines 99–136):
  - Eq. `(76)`: `expectation_schrodingerOp_eq`,
    `expectation_commutator_eq_zero`.
  - Eqs. `(103)`, `(105)`, `(107)`: `trigCosPotential`, `covDeriv`,
    `kinMomentum`, `schrodingerOp`, `IsCircleEigenstate`.
  - Lines 115–128, Eq. `(127)`: `probDensity`, `fourierMoment`,
    `conj_isCircleEigenstate`, `reflect_isCircleEigenstate`, `pt_isCircleEigenstate`,
    `exists_pt_proportional_of_not_half_int`, `probDensity_neg_eq`, `fourierMoment_neg_eq`.
  - Eqs. `(118)`, `(131)`, `(135)`:
    `schrodingerOp_comm_exp`, `two_mul_expectation_exp_mul_kinMomentum`,
    `kinMomentum_comm_exp_expectation`.

## Formalization Notes

- **Eq. `(135)`**: the source writes
  `\langle n\tilde{p}\exp(\mathrm{i} n \theta)- n \exp(\mathrm{i} n\theta) \tilde{p} \rangle = 0`
  with a minus sign; expanding `[\hat{H}, e^{\mathrm{i}n\theta}]` gives a plus sign
  `\frac{n}{2}(\tilde{p}e^{\mathrm{i}n\theta} + e^{\mathrm{i}n\theta}\tilde{p})`, while the
  minus-sign commutator satisfies `n\langle [\tilde{p}, e^{\mathrm{i}n\theta}]\rangle = n^2 t_n`
  (`kinMomentum_comm_exp_expectation`).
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

private lemma hasDerivAt_exp_I_mul (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ)))
      (Complex.I * c * Complex.exp (Complex.I * c * (θ : ℂ))) θ :=
  (((hasDerivAt_id θ).ofReal_comp.const_mul (Complex.I * c)).congr_deriv
    (mul_one _)).cexp.congr_deriv (mul_comm _ _)

private lemma differentiable_exp_I_mul (c : ℂ) :
    Differentiable ℝ (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ))) :=
  fun θ ↦ (hasDerivAt_exp_I_mul c θ).differentiableAt

private lemma contDiff_exp_I_mul (c : ℂ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ))) :=
  Complex.contDiff_exp.comp (ContDiff.mul contDiff_const Complex.ofRealCLM.contDiff)

private lemma periodic_exp_I_mul_int (n : ℤ) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) (2 * Real.pi) := by
  intro θ
  have h : Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (n : ℂ) * (θ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  dsimp only
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma periodic_pi_eq {E : Type*} {f : ℝ → E} (hper : Function.Periodic f (2 * Real.pi)) :
    f Real.pi = f (-Real.pi) := by
  have h : Real.pi = -Real.pi + 2 * Real.pi := by ring
  nth_rw 1 [h]
  exact hper (-Real.pi)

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

private lemma ofReal_sin_eq (x : ℝ) :
    (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ))) /
        (2 * Complex.I) := by
  have h1 := Complex.exp_mul_I (x : ℂ)
  have h2 := Complex.exp_mul_I (-(x : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsub : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
    have ha : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
    have hb : -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I := by ring
    rw [ha, hb, h1, h2]; push_cast; ring
  rw [hsub, mul_div_cancel_left₀ _ hI]

/-! ### 1. Potentials, Differential Operators, Eigenstates, and Expectation Values -/

section OperatorsAndEigenstates

/-- Finite trigonometric cosine potential `V(θ) = ∑ s : Fin k, 2 * c s * cos ((s + 1) * θ)`. -/
noncomputable def trigCosPotential {k : ℕ} (c : Fin k → ℝ) (θ : ℝ) : ℝ :=
  ∑ s : Fin k, 2 * c s * Real.cos (((s : ℕ) + 1 : ℝ) * θ)

/-- Definitional unfolding of `CircleSchrodinger.trigCosPotential`. -/
theorem trigCosPotential_def {k : ℕ} (c : Fin k → ℝ) (θ : ℝ) :
    trigCosPotential c θ = ∑ s : Fin k, 2 * c s * Real.cos (((s : ℕ) + 1 : ℝ) * θ) := rfl

/-- Pointwise evaluation of `CircleSchrodinger.trigCosPotential`. -/
@[simp, grind =]
theorem trigCosPotential_apply {k : ℕ} (c : Fin k → ℝ) (θ : ℝ) :
    trigCosPotential c θ = ∑ s : Fin k, 2 * c s * Real.cos (((s : ℕ) + 1 : ℝ) * θ) := rfl

/-- `CircleSchrodinger.trigCosPotential` is `2π`-periodic. -/
theorem trigCosPotential_periodic {k : ℕ} (c : Fin k → ℝ) :
    Function.Periodic (trigCosPotential c) (2 * Real.pi) := by
  intro θ
  simp only [trigCosPotential_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have harg : (((s : ℕ) + 1 : ℝ) * (θ + 2 * Real.pi)) =
      (((s : ℕ) + 1 : ℝ) * θ) + (((s : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- `CircleSchrodinger.trigCosPotential` is an even function of `θ`. -/
theorem trigCosPotential_even {k : ℕ} (c : Fin k → ℝ) (θ : ℝ) :
    trigCosPotential c (-θ) = trigCosPotential c θ := by
  simp only [trigCosPotential_apply, mul_neg, Real.cos_neg]

/-- Pointwise derivative of `CircleSchrodinger.trigCosPotential`. -/
theorem hasDerivAt_trigCosPotential {k : ℕ} (c : Fin k → ℝ) (θ : ℝ) :
    HasDerivAt (trigCosPotential c)
      (∑ s : Fin k, -(2 * c s * ((s : ℕ) + 1 : ℝ) * Real.sin (((s : ℕ) + 1 : ℝ) * θ))) θ := by
  have hfun : trigCosPotential c =
      fun t : ℝ ↦ ∑ s : Fin k, 2 * c s * Real.cos (((s : ℕ) + 1 : ℝ) * t) :=
    funext (trigCosPotential_apply c)
  rw [hfun]
  refine HasDerivAt.fun_sum fun s _ ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ ((s : ℕ) + 1 : ℝ) * t) ((s : ℕ) + 1 : ℝ) θ :=
    ((hasDerivAt_id θ).const_mul ((s : ℕ) + 1 : ℝ)).congr_deriv (mul_one _)
  exact (hlin.cos.const_mul (2 * c s)).congr_deriv (by ring)

/-- `CircleSchrodinger.trigCosPotential` is continuously differentiable of any finite order. -/
theorem contDiff_trigCosPotential {k : ℕ} (c : Fin k → ℝ) (n : ℕ) :
    ContDiff ℝ n (trigCosPotential c) := by
  have hfun : trigCosPotential c =
      fun t : ℝ ↦ ∑ s : Fin k, 2 * c s * Real.cos (((s : ℕ) + 1 : ℝ) * t) :=
    funext (trigCosPotential_apply c)
  rw [hfun]
  exact ContDiff.sum fun s _ ↦
    ContDiff.mul contDiff_const (Real.contDiff_cos.comp (ContDiff.mul contDiff_const contDiff_id))

/-- `CircleSchrodinger.trigCosPotential` is continuous on `ℝ`. -/
theorem continuous_trigCosPotential {k : ℕ} (c : Fin k → ℝ) : Continuous (trigCosPotential c) :=
  (contDiff_trigCosPotential c 0).continuous

/-- `CircleSchrodinger.trigCosPotential` is differentiable on `ℝ`. -/
theorem differentiable_trigCosPotential {k : ℕ} (c : Fin k → ℝ) :
    Differentiable ℝ (trigCosPotential c) :=
  fun θ ↦ (hasDerivAt_trigCosPotential c θ).differentiableAt

/-- Complex exponential expansion of `i * deriv (trigCosPotential c) θ`. -/
theorem complex_I_mul_deriv_trigCosPotential {k : ℕ} (c : Fin k → ℝ) (θ : ℝ) :
    Complex.I * ((deriv (trigCosPotential c) θ : ℝ) : ℂ) =
      ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
        (Complex.exp (-Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ))) := by
  rw [(hasDerivAt_trigCosPotential c θ).deriv, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    ofReal_sin_eq]
  push_cast
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]
  ring_nf

/-- Covariant derivative `D_θ ψ = ψ' + i * a * ψ` on the circle with holonomy `a`. -/
noncomputable def covDeriv (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  deriv ψ θ + (a : ℂ) * Complex.I * ψ θ

/-- Definitional unfolding of `CircleSchrodinger.covDeriv`. -/
theorem covDeriv_def (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    covDeriv a ψ θ = deriv ψ θ + (a : ℂ) * Complex.I * ψ θ := rfl

/-- Pointwise evaluation of `CircleSchrodinger.covDeriv`. -/
@[simp, grind =]
theorem covDeriv_apply (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    covDeriv a ψ θ = deriv ψ θ + (a : ℂ) * Complex.I * ψ θ := rfl

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun θ ↦ by
  have hfun : (fun t : ℝ ↦ f (t + T)) = f := funext hper
  calc deriv f (θ + T) = deriv (fun t : ℝ ↦ f (t + T)) θ := (deriv_comp_add_const f T θ).symm
    _ = deriv f θ := by rw [hfun]

private lemma periodic_covDeriv (a : ℝ) {ψ : ℝ → ℂ} (hper : Function.Periodic ψ (2 * Real.pi)) :
    Function.Periodic (covDeriv a ψ) (2 * Real.pi) := fun θ ↦ by
  simp only [covDeriv_apply, periodic_deriv hper θ, hper θ]

/-- Gauge-covariant kinetic momentum `p̃ ψ = -i * D_θ ψ = -i * ψ' + a * ψ`. -/
noncomputable def kinMomentum (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -Complex.I * covDeriv a ψ θ

/-- Definitional unfolding of `CircleSchrodinger.kinMomentum`. -/
theorem kinMomentum_def (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    kinMomentum a ψ θ = -Complex.I * covDeriv a ψ θ := rfl

/-- Pointwise evaluation of `CircleSchrodinger.kinMomentum`. -/
@[simp, grind =]
theorem kinMomentum_apply (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    kinMomentum a ψ θ = -Complex.I * covDeriv a ψ θ := rfl

/-- Expanded form `p̃ ψ = -i * ψ' + a * ψ` of the kinetic momentum operator. -/
theorem kinMomentum_eq (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    kinMomentum a ψ θ = -Complex.I * deriv ψ θ + (a : ℂ) * ψ θ := by
  simp only [kinMomentum_apply, covDeriv_apply]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Constant scalar homogeneity of `CircleSchrodinger.kinMomentum`. -/
theorem kinMomentum_const_mul (a : ℝ) (c : ℂ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : DifferentiableAt ℝ ψ θ) :
    kinMomentum a (fun t : ℝ ↦ c * ψ t) θ = c * kinMomentum a ψ θ := by
  have hd : deriv (fun t : ℝ ↦ c * ψ t) θ = c * deriv ψ θ := (h1.hasDerivAt.const_mul c).deriv
  simp only [kinMomentum_eq, hd]; ring

/-- Stationary circle Schrödinger operator `Ĥ ψ = -(1 / 2) * D_θ^2 ψ + V * ψ`. -/
noncomputable def schrodingerOp (V : ℝ → ℝ) (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * covDeriv a (covDeriv a ψ) θ + (V θ : ℂ) * ψ θ

/-- Definitional unfolding of `CircleSchrodinger.schrodingerOp`. -/
theorem schrodingerOp_def (V : ℝ → ℝ) (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    schrodingerOp V a ψ θ = -(1 / 2 : ℂ) * covDeriv a (covDeriv a ψ) θ + (V θ : ℂ) * ψ θ := rfl

/-- Pointwise evaluation of `CircleSchrodinger.schrodingerOp`. -/
@[simp, grind =]
theorem schrodingerOp_apply (V : ℝ → ℝ) (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    schrodingerOp V a ψ θ = -(1 / 2 : ℂ) * covDeriv a (covDeriv a ψ) θ + (V θ : ℂ) * ψ θ := rfl

/-- Derivative of `CircleSchrodinger.covDeriv` when `ψ` and `deriv ψ` are differentiable at `θ`. -/
theorem deriv_covDeriv (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : DifferentiableAt ℝ ψ θ) (h2 : DifferentiableAt ℝ (deriv ψ) θ) :
    deriv (covDeriv a ψ) θ = deriv (deriv ψ) θ + (a : ℂ) * Complex.I * deriv ψ θ := by
  have hcov_fun : covDeriv a ψ = fun t : ℝ ↦ deriv ψ t + (a : ℂ) * Complex.I * ψ t :=
    funext (covDeriv_apply a ψ)
  rw [hcov_fun]
  exact (h2.hasDerivAt.add (h1.hasDerivAt.const_mul ((a : ℂ) * Complex.I))).deriv

/-- Relation `Ĥ ψ = (1 / 2) * p̃^2 ψ + V * ψ` when `ψ` and `deriv ψ` are differentiable at `θ`. -/
theorem schrodingerOp_eq_half_kinMomentum_sq (V : ℝ → ℝ) (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : DifferentiableAt ℝ ψ θ) (h2 : DifferentiableAt ℝ (deriv ψ) θ) :
    schrodingerOp V a ψ θ =
      (1 / 2 : ℂ) * kinMomentum a (kinMomentum a ψ) θ + (V θ : ℂ) * ψ θ := by
  have hcov_fun : covDeriv a ψ = fun t : ℝ ↦ deriv ψ t + (a : ℂ) * Complex.I * ψ t :=
    funext (covDeriv_apply a ψ)
  have hkin_fun : kinMomentum a ψ = fun t : ℝ ↦ -Complex.I * covDeriv a ψ t :=
    funext (kinMomentum_apply a ψ)
  have hcov_diff : DifferentiableAt ℝ (covDeriv a ψ) θ := by
    rw [hcov_fun]; exact h2.add (h1.const_mul ((a : ℂ) * Complex.I))
  have hd_kin : deriv (kinMomentum a ψ) θ = -Complex.I * deriv (covDeriv a ψ) θ := by
    rw [hkin_fun]; exact (hcov_diff.hasDerivAt.const_mul (-Complex.I)).deriv
  simp only [schrodingerOp_apply, kinMomentum_apply, covDeriv_apply, hd_kin]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; ring
  ring_nf; rw [hI2, hI3, hI4]; ring

/-- Expanded second-order form of `CircleSchrodinger.schrodingerOp`. -/
theorem schrodingerOp_expanded (V : ℝ → ℝ) (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : DifferentiableAt ℝ ψ θ) (h2 : DifferentiableAt ℝ (deriv ψ) θ) :
    schrodingerOp V a ψ θ =
      -(1 / 2 : ℂ) * deriv (deriv ψ) θ - (a : ℂ) * Complex.I * deriv ψ θ +
        ((a : ℂ) ^ 2 / 2 + (V θ : ℂ)) * ψ θ := by
  simp only [schrodingerOp_apply, covDeriv_apply, deriv_covDeriv a h1 h2]
  ring_nf; simp only [Complex.I_sq]; ring

/-- A `2π`-periodic `C^2` eigenstate of `schrodingerOp V a` at real energy `E`. -/
def IsCircleEigenstate (V : ℝ → ℝ) (a E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  Function.Periodic ψ (2 * Real.pi) ∧
    Differentiable ℝ ψ ∧ Differentiable ℝ (deriv ψ) ∧
    ∀ θ : ℝ, schrodingerOp V a ψ θ = (E : ℂ) * ψ θ

/-- Definitional unfolding of `CircleSchrodinger.IsCircleEigenstate`. -/
theorem isCircleEigenstate_def (V : ℝ → ℝ) (a E : ℝ) (ψ : ℝ → ℂ) :
    IsCircleEigenstate V a E ψ =
      (Function.Periodic ψ (2 * Real.pi) ∧ Differentiable ℝ ψ ∧
        Differentiable ℝ (deriv ψ) ∧ ∀ θ : ℝ, schrodingerOp V a ψ θ = (E : ℂ) * ψ θ) := rfl

/-- Pointwise characterization of `CircleSchrodinger.IsCircleEigenstate`. -/
@[simp, grind =]
theorem isCircleEigenstate_iff {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} :
    IsCircleEigenstate V a E ψ ↔
      Function.Periodic ψ (2 * Real.pi) ∧ Differentiable ℝ ψ ∧
        Differentiable ℝ (deriv ψ) ∧ ∀ θ : ℝ, schrodingerOp V a ψ θ = (E : ℂ) * ψ θ := Iff.rfl

/-- Second derivative identity for any `CircleSchrodinger.IsCircleEigenstate`. -/
theorem IsCircleEigenstate.deriv_deriv_eq {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (θ : ℝ) :
    deriv (deriv ψ) θ =
      -2 * (a : ℂ) * Complex.I * deriv ψ θ +
        ((a : ℂ) ^ 2 + 2 * (V θ : ℂ) - 2 * (E : ℂ)) * ψ θ := by
  have heig := hψ.2.2.2 θ
  rw [schrodingerOp_expanded V a (hψ.2.1 θ) (hψ.2.2.1 θ)] at heig
  linear_combination -2 * heig

/-- Continuity of `deriv (deriv ψ)` for any eigenstate with continuous potential `V`. -/
theorem IsCircleEigenstate.continuous_deriv_deriv {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hV : Continuous V) :
    Continuous (deriv (deriv ψ)) := by
  have hfun : deriv (deriv ψ) = fun θ : ℝ ↦
      -2 * (a : ℂ) * Complex.I * deriv ψ θ +
        ((a : ℂ) ^ 2 + 2 * (V θ : ℂ) - 2 * (E : ℂ)) * ψ θ := funext hψ.deriv_deriv_eq
  rw [hfun]
  exact (continuous_const.mul hψ.2.2.1.continuous).add
    (((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp hV))).sub
      continuous_const).mul hψ.2.1.continuous)

/-- Any eigenstate with continuous potential `V` is twice continuously differentiable. -/
theorem IsCircleEigenstate.contDiff_two {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hV : Continuous V) : ContDiff ℝ 2 ψ := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hψ.2.1, fun h ↦ absurd h (by decide),
    contDiff_one_iff_deriv.mpr ⟨hψ.2.2.1, hψ.continuous_deriv_deriv hV⟩⟩

/-- Any eigenstate with `C^1` potential `V` is three times continuously differentiable. -/
theorem IsCircleEigenstate.contDiff_three {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (hV : ContDiff ℝ 1 V) : ContDiff ℝ 3 ψ := by
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hψ.2.1, fun h ↦ absurd h (by decide), ?_⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hψ.2.2.1, fun h ↦ absurd h (by decide), ?_⟩
  have hfun : deriv (deriv ψ) = fun θ : ℝ ↦
      -2 * (a : ℂ) * Complex.I * deriv ψ θ +
        ((a : ℂ) ^ 2 + 2 * (V θ : ℂ) - 2 * (E : ℂ)) * ψ θ := funext hψ.deriv_deriv_eq
  rw [hfun]
  have h1 : ContDiff ℝ 1 ψ := contDiff_one_iff_deriv.mpr ⟨hψ.2.1, hψ.2.2.1.continuous⟩
  have h2 : ContDiff ℝ 1 (deriv ψ) :=
    contDiff_one_iff_deriv.mpr ⟨hψ.2.2.1, hψ.continuous_deriv_deriv hV.continuous⟩
  have hVc : ContDiff ℝ 1 (fun θ : ℝ ↦ (V θ : ℂ)) := Complex.ofRealCLM.contDiff.comp hV
  exact (contDiff_const.mul h2).add
    (((contDiff_const.add (contDiff_const.mul hVc)).sub contDiff_const).mul h1)

/-- Normalized circle eigenstate with `∫ θ in -π..π, |ψ(θ)|^2 = 1`. -/
def IsNormalizedCircleEigenstate (V : ℝ → ℝ) (a E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  IsCircleEigenstate V a E ψ ∧ ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ θ) = 1

/-- Definitional unfolding of `CircleSchrodinger.IsNormalizedCircleEigenstate`. -/
theorem isNormalizedCircleEigenstate_def (V : ℝ → ℝ) (a E : ℝ) (ψ : ℝ → ℂ) :
    IsNormalizedCircleEigenstate V a E ψ =
      (IsCircleEigenstate V a E ψ ∧ ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ θ) = 1) := rfl

/-- Pointwise characterization of `CircleSchrodinger.IsNormalizedCircleEigenstate`. -/
@[simp, grind =]
theorem isNormalizedCircleEigenstate_iff {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} :
    IsNormalizedCircleEigenstate V a E ψ ↔
      IsCircleEigenstate V a E ψ ∧ ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ θ) = 1 :=
  Iff.rfl

/-- Probability density `μ(θ) = |ψ(θ)|^2` associated to a wavefunction `ψ`. -/
def probDensity (ψ : ℝ → ℂ) (θ : ℝ) : ℝ := Complex.normSq (ψ θ)

/-- Definitional unfolding of `CircleSchrodinger.probDensity`. -/
theorem probDensity_def (ψ : ℝ → ℂ) (θ : ℝ) : probDensity ψ θ = Complex.normSq (ψ θ) := rfl

/-- Pointwise evaluation of `CircleSchrodinger.probDensity`. -/
@[simp, grind =]
theorem probDensity_apply (ψ : ℝ → ℂ) (θ : ℝ) : probDensity ψ θ = Complex.normSq (ψ θ) := rfl

/-- `n`-th Fourier moment `t_n = ∫ θ in -π..π, exp(i * n * θ) * μ(θ)` of the density `μ`. -/
noncomputable def fourierMoment (ψ : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ θ in -Real.pi..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ)

/-- Definitional unfolding of `CircleSchrodinger.fourierMoment`. -/
theorem fourierMoment_def (ψ : ℝ → ℂ) (n : ℤ) :
    fourierMoment ψ n =
      ∫ θ in -Real.pi..Real.pi,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) := rfl

/-- Pointwise evaluation of `CircleSchrodinger.fourierMoment`. -/
@[simp, grind =]
theorem fourierMoment_apply (ψ : ℝ → ℂ) (n : ℤ) :
    fourierMoment ψ n =
      ∫ θ in -Real.pi..Real.pi,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) := rfl

/-- Zeroth Fourier moment normalization `t_0 = 1`. -/
theorem fourierMoment_zero_eq_one {ψ : ℝ → ℂ}
    (hnorm : ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ θ) = 1) :
    fourierMoment ψ 0 = 1 := by
  simp only [fourierMoment_apply, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    probDensity_apply]
  rw [intervalIntegral.integral_ofReal, hnorm, Complex.ofReal_one]

/-- Unit-disc bound `‖t_n‖ ≤ 1` for every Fourier moment of a normalized state. -/
theorem norm_fourierMoment_le_one {ψ : ℝ → ℂ}
    (hnorm : ∫ θ in -Real.pi..Real.pi, Complex.normSq (ψ θ) = 1) (n : ℤ) :
    ‖fourierMoment ψ n‖ ≤ 1 := by
  rw [fourierMoment_apply]
  have hle : ‖∫ θ in -Real.pi..Real.pi,
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ)‖ ≤
      ∫ θ in -Real.pi..Real.pi,
        ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
  have hnorm_eq : (fun θ : ℝ ↦
      ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ)‖) =
      fun θ : ℝ ↦ Complex.normSq (ψ θ) := by
    ext θ
    have hexp : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      probDensity_apply, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
  rwa [hnorm_eq, hnorm] at hle

/-- Gauge-transformed wavefunction `ψ̃(θ) = exp(i * a * θ) * ψ(θ)`. -/
noncomputable def gaugeTransform (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * ψ θ

/-- Definitional unfolding of `CircleSchrodinger.gaugeTransform`. -/
theorem gaugeTransform_def (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    gaugeTransform a ψ θ = Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * ψ θ := rfl

/-- Pointwise evaluation of `CircleSchrodinger.gaugeTransform`. -/
@[simp, grind =]
theorem gaugeTransform_apply (a : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    gaugeTransform a ψ θ = Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * ψ θ := rfl

/-- First derivative of `gaugeTransform a ψ` in terms of `covDeriv a ψ`. -/
theorem hasDerivAt_gaugeTransform (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : DifferentiableAt ℝ ψ θ) :
    HasDerivAt (gaugeTransform a ψ)
      (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * covDeriv a ψ θ) θ := by
  have hfun : gaugeTransform a ψ =
      fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) * ψ t :=
    funext (gaugeTransform_apply a ψ)
  rw [hfun]
  exact ((hasDerivAt_exp_I_mul (a : ℂ) θ).mul h1.hasDerivAt).congr_deriv
    (by simp only [covDeriv_apply]; ring)

/-- Second derivative of `gaugeTransform a ψ` in terms of `covDeriv a (covDeriv a ψ)`. -/
theorem hasDerivAt_deriv_gaugeTransform (a : ℝ) {ψ : ℝ → ℂ}
    (h1 : Differentiable ℝ ψ) (h2 : Differentiable ℝ (deriv ψ)) (θ : ℝ) :
    HasDerivAt (deriv (gaugeTransform a ψ))
      (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * covDeriv a (covDeriv a ψ) θ) θ := by
  have hfun : deriv (gaugeTransform a ψ) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) * covDeriv a ψ t :=
    funext fun t : ℝ ↦ (hasDerivAt_gaugeTransform a (h1 t)).deriv
  have hcov : Differentiable ℝ (covDeriv a ψ) := by
    have hc : covDeriv a ψ = fun t : ℝ ↦ deriv ψ t + (a : ℂ) * Complex.I * ψ t :=
      funext (covDeriv_apply a ψ)
    rw [hc]; exact h2.add (h1.const_mul ((a : ℂ) * Complex.I))
  rw [hfun]
  exact ((hasDerivAt_exp_I_mul (a : ℂ) θ).mul (hcov θ).hasDerivAt).congr_deriv
    (by simp only [covDeriv_apply]; ring)

/-- Gauge-transformed eigenstates solve the zero-holonomy Hill equation `ψ̃'' = 2 (V - E) ψ̃`. -/
theorem hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (θ : ℝ) :
    HasDerivAt (deriv (gaugeTransform a ψ))
      ((2 * ((V θ : ℂ) - (E : ℂ))) * gaugeTransform a ψ θ) θ := by
  refine (hasDerivAt_deriv_gaugeTransform a hψ.2.1 hψ.2.2.1 θ).congr_deriv ?_
  have heig := hψ.2.2.2 θ
  rw [schrodingerOp_apply] at heig
  have hcov2 : covDeriv a (covDeriv a ψ) θ = 2 * ((V θ : ℂ) - (E : ℂ)) * ψ θ := by
    linear_combination -2 * heig
  rw [hcov2, gaugeTransform_apply]; ring

private lemma gaugeTransform_bilinear_periodic (a : ℝ) {ψ φ : ℝ → ℂ}
    (hψ : Function.Periodic ψ (2 * Real.pi)) (hφ : Function.Periodic φ (2 * Real.pi)) :
    Function.Periodic (fun θ : ℝ ↦ starRingEnd ℂ (gaugeTransform a ψ θ) * gaugeTransform a φ θ)
      (2 * Real.pi) := fun θ ↦ by
  dsimp only
  simp only [gaugeTransform_apply, map_mul, conj_exp_I_mul_real, hψ θ, hφ θ]
  have hid (t : ℝ) : Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) * starRingEnd ℂ (ψ θ) *
      (Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) * φ θ) =
      (Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) *
      (starRingEnd ℂ (ψ θ) * φ θ) := by ring
  rw [hid (θ + 2 * Real.pi), hid θ, exp_neg_I_mul_exp_I, exp_neg_I_mul_exp_I]

private lemma continuous_schrodingerOp {V : ℝ → ℝ} (hV : Continuous V) (a : ℝ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (schrodingerOp V a φ) := by
  have h1 : Differentiable ℝ φ := hφ.differentiable (by decide)
  have h2 : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hs : schrodingerOp V a φ = fun θ : ℝ ↦
      -(1 / 2 : ℂ) * deriv (deriv φ) θ - (a : ℂ) * Complex.I * deriv φ θ +
        ((a : ℂ) ^ 2 / 2 + (V θ : ℂ)) * φ θ :=
    funext fun θ : ℝ ↦ schrodingerOp_expanded V a (h1 θ) (h2 θ)
  have h2c : Continuous (deriv (deriv φ)) := by
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply] using (hφ.iterate_deriv' 0 2).continuous
  rw [hs]
  exact (((continuous_const.mul h2c).sub (continuous_const.mul h2.continuous)).add
    (((continuous_const.add (Complex.continuous_ofReal.comp hV)).mul h1.continuous)))

private lemma continuous_deriv_deriv_gaugeTransform (a : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (deriv (deriv (gaugeTransform a ψ))) := by
  have h1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have h2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hfun : deriv (deriv (gaugeTransform a ψ)) = fun θ : ℝ ↦
      Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * covDeriv a (covDeriv a ψ) θ :=
    funext fun θ : ℝ ↦ (hasDerivAt_deriv_gaugeTransform a h1 h2 θ).deriv
  have hc : covDeriv a (covDeriv a ψ) = fun θ : ℝ ↦
      deriv (deriv ψ) θ + 2 * (a : ℂ) * Complex.I * deriv ψ θ - (a : ℂ) ^ 2 * ψ θ := by
    ext θ; simp only [covDeriv_apply, deriv_covDeriv a (h1 θ) (h2 θ)]
    ring_nf; simp only [Complex.I_sq]; ring
  have hddψ : Continuous (deriv (deriv ψ)) := by
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply] using (hψ.iterate_deriv' 0 2).continuous
  rw [hfun, hc]
  exact (differentiable_exp_I_mul (a : ℂ)).continuous.mul
    ((hddψ.add (continuous_const.mul h2.continuous)).sub (continuous_const.mul h1.continuous))

/-- Formal self-adjointness of `schrodingerOp V a` on `2π`-periodic `C^2` wavefunctions. -/
theorem expectation_schrodingerOp_eq {V : ℝ → ℝ} (hV : Continuous V) (a : ℝ) {ψ φ : ℝ → ℂ}
    (hψ_per : Function.Periodic ψ (2 * Real.pi)) (hψ_c2 : ContDiff ℝ 2 ψ)
    (hφ_per : Function.Periodic φ (2 * Real.pi)) (hφ_c2 : ContDiff ℝ 2 φ) :
    ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * schrodingerOp V a φ θ =
      ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (schrodingerOp V a ψ θ) * φ θ := by
  have hψ1 : Differentiable ℝ ψ := hψ_c2.differentiable (by decide)
  have hψ2 : Differentiable ℝ (deriv ψ) := hψ_c2.differentiable_deriv_two
  have hφ1 : Differentiable ℝ φ := hφ_c2.differentiable (by decide)
  have hφ2 : Differentiable ℝ (deriv φ) := hφ_c2.differentiable_deriv_two
  let ψt := gaugeTransform a ψ
  let φt := gaugeTransform a φ
  let F : ℝ → ℂ := fun θ ↦ starRingEnd ℂ (ψt θ) * deriv φt θ - starRingEnd ℂ (deriv ψt θ) * φt θ
  have hψt1 : Differentiable ℝ ψt := fun θ ↦ (hasDerivAt_gaugeTransform a (hψ1 θ)).differentiableAt
  have hψt2 : Differentiable ℝ (deriv ψt) :=
    fun θ ↦ (hasDerivAt_deriv_gaugeTransform a hψ1 hψ2 θ).differentiableAt
  have hφt1 : Differentiable ℝ φt := fun θ ↦ (hasDerivAt_gaugeTransform a (hφ1 θ)).differentiableAt
  have hφt2 : Differentiable ℝ (deriv φt) :=
    fun θ ↦ (hasDerivAt_deriv_gaugeTransform a hφ1 hφ2 θ).differentiableAt
  have hF_deriv : ∀ θ, HasDerivAt F
      (starRingEnd ℂ (ψt θ) * deriv (deriv φt) θ -
        starRingEnd ℂ (deriv (deriv ψt) θ) * φt θ) θ := fun θ ↦
    ((hasDerivAt_conj (hψt1 θ).hasDerivAt).mul (hφt2 θ).hasDerivAt).sub
      ((hasDerivAt_conj (hψt2 θ).hasDerivAt).mul (hφt1 θ).hasDerivAt) |>.congr_deriv (by ring)
  have hF_per : Function.Periodic F (2 * Real.pi) := by
    have hF_eq : F = fun θ : ℝ ↦
        starRingEnd ℂ (gaugeTransform a ψ θ) * gaugeTransform a (covDeriv a φ) θ -
        starRingEnd ℂ (gaugeTransform a (covDeriv a ψ) θ) * gaugeTransform a φ θ := by
      ext θ
      simp only [F, ψt, φt, gaugeTransform_apply, (hasDerivAt_gaugeTransform a (hφ1 θ)).deriv,
        (hasDerivAt_gaugeTransform a (hψ1 θ)).deriv]
    rw [hF_eq]
    exact (gaugeTransform_bilinear_periodic a hψ_per (periodic_covDeriv a hφ_per)).sub
      (gaugeTransform_bilinear_periodic a (periodic_covDeriv a hψ_per) hφ_per)
  have hF_cont : Continuous (deriv F) := by
    have hd_eq : deriv F = fun θ : ℝ ↦
        starRingEnd ℂ (ψt θ) * deriv (deriv φt) θ -
        starRingEnd ℂ (deriv (deriv ψt) θ) * φt θ := funext fun θ ↦ (hF_deriv θ).deriv
    rw [hd_eq]
    exact (Complex.continuous_conj.comp hψt1.continuous |>.mul
      (continuous_deriv_deriv_gaugeTransform a hφ_c2)).sub
      ((Complex.continuous_conj.comp (continuous_deriv_deriv_gaugeTransform a hψ_c2)).mul
        hφt1.continuous)
  have hint_zero := intervalIntegral_complex_periodic_deriv_eq_zero hF_per
    (fun θ ↦ (hF_deriv θ).differentiableAt) hF_cont
  have hdiff_eq : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp V a φ θ -
      starRingEnd ℂ (schrodingerOp V a ψ θ) * φ θ) =
      fun θ : ℝ ↦ -(1 / 2 : ℂ) * deriv F θ := by
    ext θ
    rw [(hF_deriv θ).deriv]
    simp only [ψt, φt, gaugeTransform_apply, (hasDerivAt_deriv_gaugeTransform a hφ1 hφ2 θ).deriv,
      (hasDerivAt_deriv_gaugeTransform a hψ1 hψ2 θ).deriv, schrodingerOp_apply, map_add, map_neg,
      map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, conj_exp_I_mul_real]
    have h1 (u v : ℂ) : Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) * u *
        (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * v) = u * v := by
      calc Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) * u *
            (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * v)
          = (Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))) * (u * v) := by ring
        _ = u * v := by rw [exp_neg_I_mul_exp_I, one_mul]
    rw [h1, h1]
    ring
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp V a φ θ)
      volume (-Real.pi) Real.pi :=
    ((Complex.continuous_conj.comp hψ1.continuous).mul
      (continuous_schrodingerOp hV a hφ_c2)).intervalIntegrable (-Real.pi) Real.pi
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ starRingEnd ℂ (schrodingerOp V a ψ θ) * φ θ)
      volume (-Real.pi) Real.pi :=
    ((Complex.continuous_conj.comp (continuous_schrodingerOp hV a hψ_c2)).mul
      hφ1.continuous).intervalIntegrable (-Real.pi) Real.pi
  have hsub_int : ∫ θ in -Real.pi..Real.pi,
      (starRingEnd ℂ (ψ θ) * schrodingerOp V a φ θ -
        starRingEnd ℂ (schrodingerOp V a ψ θ) * φ θ) = 0 := by
    rw [hdiff_eq, intervalIntegral.integral_const_mul, hint_zero, mul_zero]
  rw [intervalIntegral.integral_sub hint1 hint2] at hsub_int
  exact sub_eq_zero.mp hsub_int

/-- Right-action eigenvalue expectation identity `⟨ψ, Ĥ φ⟩ = E ⟨ψ, φ⟩`. -/
theorem expectation_schrodingerOp_eigenstate_right {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    {ψ φ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ)
    (hφ_per : Function.Periodic φ (2 * Real.pi)) (hφ_c2 : ContDiff ℝ 2 φ) :
    ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * schrodingerOp V a φ θ =
      (E : ℂ) * ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) * φ θ := by
  rw [expectation_schrodingerOp_eq hV a hψ.1 (hψ.contDiff_two hV) hφ_per hφ_c2]
  have hfun : (fun θ : ℝ ↦ starRingEnd ℂ (schrodingerOp V a ψ θ) * φ θ) =
      fun θ : ℝ ↦ (E : ℂ) * (starRingEnd ℂ (ψ θ) * φ θ) := by
    ext θ; rw [hψ.2.2.2 θ, map_mul, Complex.conj_ofReal]; ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Vanishing of commutator expectation `⟨ψ, [Ĥ, O] ψ⟩ = 0` for any eigenstate `ψ` and
operator `O` preserving `2π`-periodic `C^2` regularity and scaling by `E`. -/
theorem expectation_commutator_eq_zero {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) (O : (ℝ → ℂ) → (ℝ → ℂ))
    (hO_per : Function.Periodic (O ψ) (2 * Real.pi)) (hO_c2 : ContDiff ℝ 2 (O ψ))
    (hO_smul : O (fun θ : ℝ ↦ (E : ℂ) * ψ θ) = fun θ : ℝ ↦ (E : ℂ) * O ψ θ) :
    ∫ θ in -Real.pi..Real.pi,
      starRingEnd ℂ (ψ θ) * (schrodingerOp V a (O ψ) θ - O (schrodingerOp V a ψ) θ) = 0 := by
  have hO_eig : O (schrodingerOp V a ψ) = fun θ : ℝ ↦ (E : ℂ) * O ψ θ := by
    rw [show schrodingerOp V a ψ = fun θ : ℝ ↦ (E : ℂ) * ψ θ from funext hψ.2.2.2, hO_smul]
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp V a (O ψ) θ)
      volume (-Real.pi) Real.pi :=
    ((Complex.continuous_conj.comp hψ.2.1.continuous).mul
      (continuous_schrodingerOp hV a hO_c2)).intervalIntegrable (-Real.pi) Real.pi
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * O (schrodingerOp V a ψ) θ) volume (-Real.pi) Real.pi := by
    rw [hO_eig]
    exact ((Complex.continuous_conj.comp hψ.2.1.continuous).mul
      (continuous_const.mul hO_c2.continuous)).intervalIntegrable (-Real.pi) Real.pi
  have hsplit : (fun θ : ℝ ↦
      starRingEnd ℂ (ψ θ) * (schrodingerOp V a (O ψ) θ - O (schrodingerOp V a ψ) θ)) =
      fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp V a (O ψ) θ -
        starRingEnd ℂ (ψ θ) * O (schrodingerOp V a ψ) θ := by ext θ; ring
  rw [hsplit, intervalIntegral.integral_sub hint1 hint2,
    expectation_schrodingerOp_eigenstate_right hV hψ hO_per hO_c2, hO_eig]
  have hmul : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * ((E : ℂ) * O ψ θ)) =
      fun θ : ℝ ↦ (E : ℂ) * (starRingEnd ℂ (ψ θ) * O ψ θ) := by ext θ; ring
  rw [hmul, intervalIntegral.integral_const_mul, sub_self]

end OperatorsAndEigenstates

/-! ### 2. Time-Reversal, Parity, PT-Symmetry, and Moment Parity -/

section SymmetriesAndParity

/-- Time-reversal symmetry: `starRingEnd ℂ ∘ ψ` solves the circle Schrödinger equation with
negated holonomy `-a` and identical energy `E`. -/
theorem conj_isCircleEigenstate {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) :
    IsCircleEigenstate V (-a) E (starRingEnd ℂ ∘ ψ) := by
  let ψc : ℝ → ℂ := starRingEnd ℂ ∘ ψ
  have hper : Function.Periodic ψc (2 * Real.pi) := fun θ ↦ by simp [ψc, hψ.1 θ]
  have h1 : Differentiable ℝ ψc := fun θ ↦ (hasDerivAt_conj (hψ.2.1 θ).hasDerivAt).differentiableAt
  have hd : deriv ψc = fun θ : ℝ ↦ starRingEnd ℂ (deriv ψ θ) :=
    funext fun θ ↦ (hasDerivAt_conj (hψ.2.1 θ).hasDerivAt).deriv
  have h2 : Differentiable ℝ (deriv ψc) := by
    rw [hd]; exact fun θ ↦ (hasDerivAt_conj (hψ.2.2.1 θ).hasDerivAt).differentiableAt
  refine ⟨hper, h1, h2, fun θ ↦ ?_⟩
  have hdd : deriv (deriv ψc) θ = starRingEnd ℂ (deriv (deriv ψ) θ) := by
    rw [hd]; exact (hasDerivAt_conj (hψ.2.2.1 θ).hasDerivAt).deriv
  rw [schrodingerOp_expanded V (-a) (h1 θ) (h2 θ), hdd, hd]
  have heig := hψ.2.2.2 θ
  rw [schrodingerOp_expanded V a (hψ.2.1 θ) (hψ.2.2.1 θ)] at heig
  have hconj := congrArg (starRingEnd ℂ) heig
  simp only [map_add, map_sub, map_neg, map_mul, map_div₀, map_one, map_ofNat, map_pow,
    Complex.conj_I, Complex.conj_ofReal] at hconj
  simp only [ψc, Function.comp_apply]
  push_cast
  linear_combination hconj

/-- Spatial parity reflection: for an even potential `V`, `θ ↦ ψ (-θ)` solves the circle
Schrödinger equation with negated holonomy `-a` and identical energy `E`. -/
theorem reflect_isCircleEigenstate {V : ℝ → ℝ} (hV : ∀ θ : ℝ, V (-θ) = V θ) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) :
    IsCircleEigenstate V (-a) E (fun θ : ℝ ↦ ψ (-θ)) := by
  let ψr : ℝ → ℂ := fun θ ↦ ψ (-θ)
  have hper : Function.Periodic ψr (2 * Real.pi) := fun θ ↦ by
    have h : -(θ + 2 * Real.pi) + 2 * Real.pi = -θ := by ring
    dsimp only [ψr]; rw [← h, hψ.1 (-(θ + 2 * Real.pi))]
  have hd1 : ∀ θ : ℝ, HasDerivAt ψr (-deriv ψ (-θ)) θ := fun θ ↦ by
    have hc := HasDerivAt.scomp θ (hψ.2.1 (-θ)).hasDerivAt (hasDerivAt_neg θ)
    simpa only [Function.comp_def, neg_smul, one_smul] using hc
  have h1 : Differentiable ℝ ψr := fun θ ↦ (hd1 θ).differentiableAt
  have hd_eq : deriv ψr = fun θ : ℝ ↦ -deriv ψ (-θ) := funext fun θ ↦ (hd1 θ).deriv
  have hd2 : ∀ θ : ℝ, HasDerivAt (deriv ψr) (deriv (deriv ψ) (-θ)) θ := fun θ ↦ by
    rw [hd_eq]
    have hc := HasDerivAt.scomp θ (hψ.2.2.1 (-θ)).hasDerivAt (hasDerivAt_neg θ)
    rw [neg_smul, one_smul] at hc
    simpa only [Function.comp_def, Pi.neg_def, Pi.neg_apply, neg_neg] using hc.neg
  have h2 : Differentiable ℝ (deriv ψr) := fun θ ↦ (hd2 θ).differentiableAt
  refine ⟨hper, h1, h2, fun θ ↦ ?_⟩
  rw [schrodingerOp_expanded V (-a) (h1 θ) (h2 θ), (hd2 θ).deriv, hd_eq]
  dsimp only [ψr]; rw [← hV θ]
  have heig := hψ.2.2.2 (-θ)
  rw [schrodingerOp_expanded V a (hψ.2.1 (-θ)) (hψ.2.2.1 (-θ))] at heig
  push_cast; linear_combination heig

/-- Combined `PT` symmetry: for an even potential `V`, `θ ↦ starRingEnd ℂ (ψ (-θ))` solves the
same circle Schrödinger equation with identical holonomy `a` and energy `E`. -/
theorem pt_isCircleEigenstate {V : ℝ → ℝ} (hV : ∀ θ : ℝ, V (-θ) = V θ) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) :
    IsCircleEigenstate V a E (fun θ : ℝ ↦ starRingEnd ℂ (ψ (-θ))) := by
  have h := conj_isCircleEigenstate (reflect_isCircleEigenstate hV hψ)
  simpa only [neg_neg, Function.comp_def] using h

private lemma scalarWronskian_complex_eq_of_hasDerivAt {q : ℝ → ℝ} {u u' v v' : ℝ → ℂ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' ((q t : ℂ) * u t) t)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' ((q t : ℂ) * v t) t)
    (t s : ℝ) :
    TauCeti.scalarWronskian u u' v v' t = TauCeti.scalarWronskian u u' v v' s := by
  have hre_u : ∀ x, HasDerivAt (fun r ↦ (u r).re) (u' x).re x := fun x ↦ hasDerivAt_re (hu x)
  have him_u : ∀ x, HasDerivAt (fun r ↦ (u r).im) (u' x).im x := fun x ↦ hasDerivAt_im (hu x)
  have hre_v : ∀ x, HasDerivAt (fun r ↦ (v r).re) (v' x).re x := fun x ↦ hasDerivAt_re (hv x)
  have him_v : ∀ x, HasDerivAt (fun r ↦ (v r).im) (v' x).im x := fun x ↦ hasDerivAt_im (hv x)
  have hre_u' : ∀ x, HasDerivAt (fun r ↦ (u' r).re) (q x * (u x).re) x := fun x ↦ by
    simpa only [Complex.re_ofReal_mul] using hasDerivAt_re (hu' x)
  have him_u' : ∀ x, HasDerivAt (fun r ↦ (u' r).im) (q x * (u x).im) x := fun x ↦ by
    simpa only [Complex.im_ofReal_mul] using hasDerivAt_im (hu' x)
  have hre_v' : ∀ x, HasDerivAt (fun r ↦ (v' r).re) (q x * (v x).re) x := fun x ↦ by
    simpa only [Complex.re_ofReal_mul] using hasDerivAt_re (hv' x)
  have him_v' : ∀ x, HasDerivAt (fun r ↦ (v' r).im) (q x * (v x).im) x := fun x ↦ by
    simpa only [Complex.im_ofReal_mul] using hasDerivAt_im (hv' x)
  have h1 := TauCeti.scalarWronskian_eq_of_hasDerivAt hre_v hre_v' hre_u hre_u' t s
  have h2 := TauCeti.scalarWronskian_eq_of_hasDerivAt him_v him_v' him_u him_u' t s
  have h3 := TauCeti.scalarWronskian_eq_of_hasDerivAt him_v him_v' hre_u hre_u' t s
  have h4 := TauCeti.scalarWronskian_eq_of_hasDerivAt hre_v hre_v' him_u him_u' t s
  simp only [TauCeti.scalarWronskian_apply] at h1 h2 h3 h4 ⊢
  refine Complex.ext ?_ ?_
  · simp only [Complex.sub_re, Complex.mul_re]; linarith
  · simp only [Complex.sub_im, Complex.mul_im]; linarith

private lemma gaugeTransform_add_two_pi (a : ℝ) {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ (2 * Real.pi)) (θ : ℝ) :
    gaugeTransform a ψ (θ + 2 * Real.pi) =
      Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) * gaugeTransform a ψ θ := by
  simp only [gaugeTransform_apply, hper θ]
  have h : Complex.I * (a : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      2 * Real.pi * (a : ℂ) * Complex.I + Complex.I * (a : ℂ) * (θ : ℂ) := by push_cast; ring
  rw [h, Complex.exp_add, mul_assoc]

private lemma deriv_gaugeTransform_add_two_pi (a : ℝ) {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ (2 * Real.pi)) (h1 : Differentiable ℝ ψ) (θ : ℝ) :
    deriv (gaugeTransform a ψ) (θ + 2 * Real.pi) =
      Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) * deriv (gaugeTransform a ψ) θ := by
  rw [(hasDerivAt_gaugeTransform a (h1 (θ + 2 * Real.pi))).deriv,
    (hasDerivAt_gaugeTransform a (h1 θ)).deriv, periodic_covDeriv a hper θ]
  have h : Complex.I * (a : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      2 * Real.pi * (a : ℂ) * Complex.I + Complex.I * (a : ℂ) * (θ : ℂ) := by push_cast; ring
  rw [h, Complex.exp_add, mul_assoc]

/-- Automatic `PT`-proportionality in the Brillouin-zone interior: when `2 * a` is not an
integer and `ψ ≠ 0`, `θ ↦ starRingEnd ℂ (ψ (-θ))` is a unit-modulus scalar multiple of `ψ`. -/
theorem exists_pt_proportional_of_not_half_int {V : ℝ → ℝ} (hVcont : Continuous V)
    (hVeven : ∀ θ : ℝ, V (-θ) = V θ) {a E : ℝ} (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m)
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) (hψ_ne : ψ ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ θ : ℝ, starRingEnd ℂ (ψ (-θ)) = c * ψ θ := by
  let φ : ℝ → ℂ := fun θ ↦ starRingEnd ℂ (ψ (-θ))
  have hφ : IsCircleEigenstate V a E φ := pt_isCircleEigenstate hVeven hψ
  let ψt := gaugeTransform a ψ
  let φt := gaugeTransform a φ
  let W := TauCeti.scalarWronskian ψt (deriv ψt) φt (deriv φt)
  have hW_const : ∀ t s : ℝ, W t = W s :=
    scalarWronskian_complex_eq_of_hasDerivAt (q := fun θ : ℝ ↦ 2 * (V θ - E))
      (fun θ ↦ (hasDerivAt_gaugeTransform a (hψ.2.1 θ)).congr_deriv
        (hasDerivAt_gaugeTransform a (hψ.2.1 θ)).deriv.symm)
      (fun θ ↦ by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub] using
          hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate hψ θ)
      (fun θ ↦ (hasDerivAt_gaugeTransform a (hφ.2.1 θ)).congr_deriv
        (hasDerivAt_gaugeTransform a (hφ.2.1 θ)).deriv.symm)
      (fun θ ↦ by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub] using
          hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate hφ θ)
  have hW_zero : ∀ θ : ℝ, W θ = 0 := by
    intro θ
    have hshift : W (θ + 2 * Real.pi) =
        Complex.exp (4 * Real.pi * (a : ℂ) * Complex.I) * W θ := by
      dsimp only [W, ψt, φt]
      rw [TauCeti.scalarWronskian_apply, gaugeTransform_add_two_pi a hψ.1 θ,
        deriv_gaugeTransform_add_two_pi a hψ.1 hψ.2.1 θ,
        gaugeTransform_add_two_pi a hφ.1 θ,
        deriv_gaugeTransform_add_two_pi a hφ.1 hφ.2.1 θ,
        TauCeti.scalarWronskian_apply]
      have hexp : Complex.exp (4 * Real.pi * (a : ℂ) * Complex.I) =
          Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * (a : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hmul : (Complex.exp (4 * Real.pi * (a : ℂ) * Complex.I) - 1) * W θ = 0 := by
      have h1 := hW_const (θ + 2 * Real.pi) θ; rw [hshift] at h1; linear_combination h1
    refine (mul_eq_zero.mp hmul).resolve_left fun hexp_sub ↦ ?_
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hexp_sub)
    apply ha; refine ⟨m, ?_⟩
    have hI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h2a : ((2 : ℝ) * a : ℂ) = (m : ℂ) := mul_right_cancel₀ hI (by
      calc ((2 : ℝ) * a : ℂ) * (2 * Real.pi * Complex.I)
          = 4 * Real.pi * (a : ℂ) * Complex.I := by push_cast; ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm)
    exact Complex.ofReal_injective (by simpa using h2a)
  obtain ⟨θ₀, hθ₀⟩ := Function.ne_iff.mp hψ_ne
  have hψt₀ : ψt θ₀ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hθ₀
  let c : ℂ := φt θ₀ / ψt θ₀
  let u : ℝ → ℂ := fun θ ↦ φt θ - c * ψt θ
  let L₁ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℂ ℂ) 0
  let L₂ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    ContinuousLinearMap.prod 0 (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let M : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun θ ↦ L₁ + (2 * (V θ - E)) • L₂
  have hM : Continuous M :=
    continuous_const.add
      ((continuous_const.mul (hVcont.sub continuous_const)).smul continuous_const)
  have hu1 : ∀ θ : ℝ, HasDerivAt u (deriv φt θ - c * deriv ψt θ) θ := fun θ ↦ by
    have h := (hasDerivAt_gaugeTransform a (hφ.2.1 θ)).sub
      ((hasDerivAt_gaugeTransform a (hψ.2.1 θ)).const_mul c)
    rw [← (hasDerivAt_gaugeTransform a (hφ.2.1 θ)).deriv,
      ← (hasDerivAt_gaugeTransform a (hψ.2.1 θ)).deriv] at h
    exact h
  have hu2 : ∀ θ : ℝ, HasDerivAt (fun r ↦ deriv φt r - c * deriv ψt r)
      ((2 * ((V θ : ℂ) - (E : ℂ))) * u θ) θ := fun θ ↦
    ((hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate hφ θ).sub
      ((hasDerivAt_deriv_gaugeTransform_of_isCircleEigenstate hψ θ).const_mul c)).congr_deriv
      (by simp only [u]; ring)
  let w : ℝ → ℂ × ℂ := fun θ ↦ (u θ, deriv φt θ - c * deriv ψt θ)
  have hw : ∀ θ : ℝ, HasDerivAt w (M θ (w θ)) θ := fun θ ↦ by
    refine ((hu1 θ).hasFDerivAt.prodMk (hu2 θ).hasFDerivAt).hasDerivAt.congr_deriv ?_
    ext
    · simp [M, L₁, L₂, w]
    · simp [M, L₁, L₂, w, Complex.real_smul]
  have hw₀ : w θ₀ = 0 := by
    refine Prod.ext ?_ ?_
    · change u θ₀ = 0; simp only [u, c, div_mul_cancel₀ _ hψt₀, sub_self]
    · change deriv φt θ₀ - c * deriv ψt θ₀ = 0
      have hW0 := hW_zero θ₀
      simp only [W, TauCeti.scalarWronskian_apply] at hW0
      calc deriv φt θ₀ - (φt θ₀ / ψt θ₀) * deriv ψt θ₀
          = (ψt θ₀ * deriv φt θ₀ - deriv ψt θ₀ * φt θ₀) / ψt θ₀ := by field_simp [hψt₀]
        _ = 0 := by rw [hW0, zero_div]
  have hu_zero : ∀ θ : ℝ, φ θ = c * ψ θ := fun θ ↦ by
    have hprop := TauCeti.eq_linearPropagator_apply hM hw θ θ₀
    rw [hw₀, map_zero] at hprop
    have huθ : φt θ - c * ψt θ = 0 := congrArg Prod.fst hprop
    simp only [φt, ψt, gaugeTransform_apply] at huθ
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by linear_combination huθ)
  refine ⟨c, ?_, hu_zero⟩
  have hnorm_eq : ((Complex.normSq c : ℝ) : ℂ) * ψ θ₀ = ψ θ₀ := by
    calc ((Complex.normSq c : ℝ) : ℂ) * ψ θ₀
        = starRingEnd ℂ c * (c * ψ θ₀) := by rw [← star_mul_self_eq_normSq]; ring
      _ = starRingEnd ℂ c * φ θ₀ := by rw [← hu_zero θ₀]
      _ = starRingEnd ℂ (c * ψ (-θ₀)) := by simp [φ, map_mul]
      _ = starRingEnd ℂ (φ (-θ₀)) := by rw [← hu_zero (-θ₀)]
      _ = ψ θ₀ := by simp [φ]
  have hnorm_one : Complex.normSq c = 1 :=
    Complex.ofReal_injective (by
      simpa only [Complex.ofReal_one] using mul_right_cancel₀ hθ₀ (by simpa using hnorm_eq))
  have hsq : ‖c‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnorm_one]
  nlinarith [norm_nonneg c]

/-- Probability density parity `μ(-θ) = μ(θ)` for any `PT`-covariant wavefunction. -/
theorem probDensity_neg_eq_of_pt {ψ : ℝ → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hpt : ∀ θ : ℝ, starRingEnd ℂ (ψ (-θ)) = c * ψ θ) (θ : ℝ) :
    probDensity ψ (-θ) = probDensity ψ θ := by
  simp only [probDensity_apply]
  rw [← Complex.normSq_conj (ψ (-θ)), hpt θ, map_mul, Complex.normSq_eq_norm_sq c, hc, one_pow,
    one_mul]

/-- Probability density parity `μ(-θ) = μ(θ)` for any eigenstate of an even continuous
potential away from half-integer holonomy. -/
theorem probDensity_neg_eq {V : ℝ → ℝ} (hVcont : Continuous V) (hVeven : ∀ θ : ℝ, V (-θ) = V θ)
    {a E : ℝ} (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m) {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (θ : ℝ) :
    probDensity ψ (-θ) = probDensity ψ θ := by
  by_cases hψ0 : ψ = 0
  · subst hψ0; simp [probDensity_apply]
  · obtain ⟨c, hc, hpt⟩ := exists_pt_proportional_of_not_half_int hVcont hVeven ha hψ hψ0
    exact probDensity_neg_eq_of_pt hc hpt θ

/-- Fourier moment parity `t_{-n} = t_n` for any `PT`-covariant wavefunction. -/
theorem fourierMoment_neg_eq_of_pt {ψ : ℝ → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hpt : ∀ θ : ℝ, starRingEnd ℂ (ψ (-θ)) = c * ψ θ) (n : ℤ) :
    fourierMoment ψ (-n) = fourierMoment ψ n := by
  simp only [fourierMoment_apply]
  have hneg : (∫ θ in -Real.pi..Real.pi,
      Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * ((-θ : ℝ) : ℂ)) * (probDensity ψ (-θ) : ℂ)) =
      ∫ θ in -Real.pi..Real.pi,
        Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun θ : ℝ ↦ Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ))
  rw [← hneg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [probDensity_neg_eq_of_pt hc hpt θ]; congr 2; push_cast; ring

/-- Fourier moment parity `t_{-n} = t_n` for any eigenstate of an even continuous potential away
from half-integer holonomy. -/
theorem fourierMoment_neg_eq {V : ℝ → ℝ} (hVcont : Continuous V) (hVeven : ∀ θ : ℝ, V (-θ) = V θ)
    {a E : ℝ} (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m) {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate V a E ψ) (n : ℤ) :
    fourierMoment ψ (-n) = fourierMoment ψ n := by
  by_cases hψ0 : ψ = 0
  · subst hψ0; simp [fourierMoment_apply, probDensity_apply]
  · obtain ⟨c, hc, hpt⟩ := exists_pt_proportional_of_not_half_int hVcont hVeven ha hψ hψ0
    exact fourierMoment_neg_eq_of_pt hc hpt n

end SymmetriesAndParity

/-! ### 3. Commutator Identities for Fourier Modes -/

section FourierModeCommutators

private lemma kinMomentum_exp_mul (a : ℝ) (n : ℤ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : DifferentiableAt ℝ ψ θ) :
    kinMomentum a (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (kinMomentum a ψ θ + (n : ℂ) * ψ θ) := by
  have hd : deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        (deriv ψ θ + Complex.I * (n : ℂ) * ψ θ) :=
    ((hasDerivAt_exp_I_mul (n : ℂ) θ).mul h1.hasDerivAt).deriv.trans (by ring)
  simp only [kinMomentum_eq, hd]; ring_nf; simp only [Complex.I_sq]; ring

/-- Differential commutator `[Ĥ, e^{i n θ}] ψ` expressed in both asymmetric and symmetric
kinetic-momentum forms. -/
theorem schrodingerOp_comm_exp (V : ℝ → ℝ) (a : ℝ) (n : ℤ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ ψ t) (h2 : DifferentiableAt ℝ (deriv ψ) θ) :
    schrodingerOp V a (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ -
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * schrodingerOp V a ψ θ =
      (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ +
        ((n : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * ψ θ ∧
    ((n : ℂ) / 2) *
        (kinMomentum a (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ +
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ) =
      (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ +
        ((n : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * ψ θ := by
  have h1θ : DifferentiableAt ℝ ψ θ := h1.self_of_nhds
  refine ⟨?_, by rw [kinMomentum_exp_mul a n h1θ]; ring⟩
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t
  have hd_ev : deriv φ =ᶠ[𝓝 θ] fun t : ℝ ↦
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * (deriv ψ t + Complex.I * (n : ℂ) * ψ t) := by
    filter_upwards [h1] with t ht
    exact ((hasDerivAt_exp_I_mul (n : ℂ) t).mul ht.hasDerivAt).deriv.trans (by ring)
  have hsum : HasDerivAt (fun t : ℝ ↦ deriv ψ t + Complex.I * (n : ℂ) * ψ t)
      (deriv (deriv ψ) θ + Complex.I * (n : ℂ) * deriv ψ θ) θ :=
    h2.hasDerivAt.add (h1θ.hasDerivAt.const_mul (Complex.I * (n : ℂ)))
  have hφ2 := ((hasDerivAt_exp_I_mul (n : ℂ) θ).mul hsum).congr_of_eventuallyEq hd_ev
  have hφ_diff : DifferentiableAt ℝ φ θ := (differentiable_exp_I_mul (n : ℂ) θ).mul h1θ
  rw [schrodingerOp_expanded V a hφ_diff hφ2.differentiableAt,
    schrodingerOp_expanded V a h1θ h2, hφ2.deriv, hd_ev.eq_of_nhds, kinMomentum_eq]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Expectation identity `2 * n * ⟨e^{i n θ} p̃⟩ = -n^2 * t_n` for any circle eigenstate. -/
theorem two_mul_expectation_exp_mul_kinMomentum {V : ℝ → ℝ} (hV : Continuous V) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) (n : ℤ) :
    2 * (n : ℂ) * (∫ θ in -Real.pi..Real.pi,
        starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          kinMomentum a ψ θ) =
      -((n : ℂ) ^ 2) * fourierMoment ψ n := by
  let φ : ℝ → ℂ := (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) * ψ
  have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_exp_I_mul (n : ℂ) 2).mul (hψ.contDiff_two hV)
  have hexp := expectation_schrodingerOp_eigenstate_right hV hψ
    ((periodic_exp_I_mul_int n).mul hψ.1) hφ_c2
  have hcomm_int : ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
      (schrodingerOp V a φ θ - Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        schrodingerOp V a ψ θ) = 0 := by
    have hfun : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
        (schrodingerOp V a φ θ - Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          schrodingerOp V a ψ θ)) =
        fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp V a φ θ -
          (E : ℂ) * (starRingEnd ℂ (ψ θ) * φ θ) := by
      ext θ; rw [hψ.2.2.2 θ]; simp only [φ, Pi.mul_apply]; ring
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp V a φ θ)
        volume (-Real.pi) Real.pi :=
      ((Complex.continuous_conj.comp hψ.2.1.continuous).mul
        (continuous_schrodingerOp hV a hφ_c2)).intervalIntegrable (-Real.pi) Real.pi
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (E : ℂ) * (starRingEnd ℂ (ψ θ) * φ θ))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((Complex.continuous_conj.comp hψ.2.1.continuous).mul
        hφ_c2.continuous)).intervalIntegrable (-Real.pi) Real.pi
    rw [hfun, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul, hexp,
      sub_self]
  have hcomm_eq : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
      (schrodingerOp V a φ θ - Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        schrodingerOp V a ψ θ)) =
      fun θ : ℝ ↦ (n : ℂ) * (starRingEnd ℂ (ψ θ) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ) +
        ((n : ℂ) ^ 2 / 2) * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ)) := by
    ext θ
    simp only [φ, Pi.mul_def]
    rw [(schrodingerOp_comm_exp V a n (Filter.Eventually.of_forall hψ.2.1) (hψ.2.2.1 θ)).1]
    simp only [probDensity_apply, ← star_mul_self_eq_normSq (ψ θ)]; ring
  have hint_kin : IntervalIntegrable (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ)
      volume (-Real.pi) Real.pi := by
    have hkin_c : Continuous (kinMomentum a ψ) := by
      rw [show kinMomentum a ψ = fun θ : ℝ ↦ -Complex.I * deriv ψ θ + (a : ℂ) * ψ θ from
        funext (kinMomentum_eq a ψ)]
      exact (continuous_const.mul hψ.2.2.1.continuous).add (continuous_const.mul hψ.2.1.continuous)
    exact (((Complex.continuous_conj.comp hψ.2.1.continuous).mul
      (differentiable_exp_I_mul (n : ℂ)).continuous).mul hkin_c).intervalIntegrable
      (-Real.pi) Real.pi
  have hint_mom : IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ))
      volume (-Real.pi) Real.pi :=
    ((differentiable_exp_I_mul (n : ℂ)).continuous.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp
        hψ.2.1.continuous))).intervalIntegrable (-Real.pi) Real.pi
  rw [hcomm_eq, intervalIntegral.integral_add (hint_kin.const_mul _)
    (hint_mom.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← fourierMoment_apply] at hcomm_int
  linear_combination 2 * hcomm_int

/-- Commutator expectation `n * ⟨[p̃, e^{i n θ}]⟩ = n^2 * t_n`. -/
theorem kinMomentum_comm_exp_expectation (a : ℝ) {ψ : ℝ → ℂ} (h1 : Differentiable ℝ ψ) (n : ℤ) :
    (n : ℂ) * (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
        (kinMomentum a (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ -
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ)) =
      (n : ℂ) ^ 2 * fourierMoment ψ n := by
  have hfun : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
      (kinMomentum a (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ -
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ)) =
      fun θ : ℝ ↦ (n : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        (probDensity ψ θ : ℂ)) := by
    ext θ; rw [kinMomentum_exp_mul a n (h1 θ)]
    simp only [probDensity_apply, ← star_mul_self_eq_normSq (ψ θ)]; ring
  rw [hfun, intervalIntegral.integral_const_mul, ← fourierMoment_apply]; ring

end FourierModeCommutators

end CircleSchrodinger

end Papers.arxiv_2610_36031
