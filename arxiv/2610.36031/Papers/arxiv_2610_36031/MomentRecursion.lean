module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Papers.arxiv_2610_36031.CircleSchrodinger

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `(2k + 1)`-Term Fourier Moment Recursion and Linear Solution Space

Formalization of the operator commutator `[\hat{H}, e^{i n \theta} \tilde{p}]`, elimination of
`\tilde{p}^2` and `\langle e^{i n \theta} \tilde{p} \rangle` to obtain the `(2k + 1)`-term
Fourier moment recursion for finite trigonometric potentials
`V(\theta) = \sum_{s=0}^{k-1} 2 c_s \cos((s + 1)\theta)`, the `2k`-dimensional linear isomorphism
on the centered window `\{-(k - 1), \dots, k\}`, and the `(k + 1)`-parameter determination of
even solutions.

## Main declarations

* `CircleSchrodinger.schrodingerOp_comm_exp_kinMomentum`: exact commutator identity
  `[\hat{H}, e^{i n \theta} \tilde{p}]\psi = (n^2 / 2) e^{i n \theta} \tilde{p}\psi +
  n e^{i n \theta} \tilde{p}^2\psi + i e^{i n \theta} V'(\theta) \psi`.
* `CircleSchrodinger.trigCosPotential_moment_recurrence`: `(2k + 1)`-term Fourier moment
  recursion for any eigenstate of `trigCosPotential c`.
* `CircleSchrodinger.IsTrigRecurrenceSol`, `CircleSchrodinger.trigRecurrenceSubmodule`,
  `CircleSchrodinger.trigCosPotential_fourierMoment_mem_recurrence`: complex linear solution space
  of the `(2k + 1)`-term moment recurrence.
* `CircleSchrodinger.trigRecurrenceEquiv`: explicit `ℂ`-linear isomorphism
  `trigRecurrenceSubmodule c E ≃ₗ[ℂ] (Fin (2 * k) → ℂ)` via the centered window
  `\{-(k - 1), \dots, k\}` when `1 ≤ k` and `c ⟨k - 1, _⟩ ≠ 0`.
* `CircleSchrodinger.evenTrigRecurrenceSubmodule`,
  `CircleSchrodinger.trigCosPotential_fourierMoment_mem_even_recurrence`,
  `CircleSchrodinger.evenTrigRecurrence_eq_of_init_eq`,
  `CircleSchrodinger.not_injective_eval_nat_trigRecurrenceSol_two`: `(k + 1)`-parameter even
  determination and boundary degeneracy of `{0, ..., 2k - 1}` for even `k = 2`.

## Source correspondence

- `arXiv:2610.36031v1`, Section 2 (`qmc_draft_v1.tex`, lines 207–222):
  - Eqs. `(209)`–`(213)`: `schrodingerOp_comm_exp_kinMomentum`.
  - Line 214: `trigCosPotential_moment_recurrence`, `IsTrigRecurrenceSol`,
    `trigRecurrenceSubmodule`, `trigCosPotential_fourierMoment_mem_recurrence`.
  - Line 216: `trigRecurrenceEquiv`, `evenTrigRecurrenceSubmodule`,
    `trigCosPotential_fourierMoment_mem_even_recurrence`, `evenTrigRecurrence_eq_of_init_eq`,
    `not_injective_eval_nat_trigRecurrenceSol_two`.

## Formalization Notes

None.

## Implementation notes

- **Line 216**: under moment parity `t_{-s} = t_s`, even solutions are uniquely determined by
  `(t_0, \dots, t_k)` for all `k \ge 1` (`evenTrigRecurrence_eq_of_init_eq`). On the full
  non-even `2k`-dimensional solution space, when `k` is even (`k = 2`), `2n - k = 0` at
  `n = k / 2 \in \{1, \dots, k - 1\}` imposes a linear relation on `u(0), \dots, u(2k - 1)`
  (`not_injective_eval_nat_trigRecurrenceSol_two`), whereas the centered `2k`-element window
  `\{-(k - 1), \dots, k\}` gives the linear isomorphism with `Fin (2 * k) → ℂ` for all `k \ge 1`
  (`trigRecurrenceEquiv`).
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2610_36031

namespace CircleSchrodinger

/-! ### Private Calculus and Trigonometric Helpers -/

private lemma hasDerivAt_ofReal {g : ℝ → ℝ} {g' : ℝ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) (g' : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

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

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun θ ↦ by
  have hfun : (fun t : ℝ ↦ f (t + T)) = f := funext hper
  calc deriv f (θ + T) = deriv (fun t : ℝ ↦ f (t + T)) θ := (deriv_comp_add_const f T θ).symm
    _ = deriv f θ := by rw [hfun]

private lemma periodic_kinMomentum (a : ℝ) {ψ : ℝ → ℂ} (hper : Function.Periodic ψ (2 * Real.pi)) :
    Function.Periodic (kinMomentum a ψ) (2 * Real.pi) := fun θ ↦ by
  simp only [kinMomentum_eq, periodic_deriv hper θ, hper θ]

private lemma star_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) :=
  Complex.ext (by simp [Complex.normSq_apply]) (by simp; ring)

private lemma ofReal_cos_eq (x : ℝ) :
    (Real.cos x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) / 2 := by
  have h1 := Complex.exp_mul_I (x : ℂ)
  have h2 := Complex.exp_mul_I (-(x : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  have hadd : Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
    have ha : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
    have hb : -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I := by ring
    rw [ha, hb, h1, h2]; push_cast; ring
  rw [hadd, mul_div_cancel_left₀ _ two_ne_zero]

/-! ### 1. Operator Commutator `[\hat{H}, e^{i n \theta} \tilde{p}]` and Moment Recursion -/

section MomentRecursionDerivation

private lemma kinMomentum_real_mul {V : ℝ → ℝ} (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ}
    (hV : DifferentiableAt ℝ V θ) (hψ : DifferentiableAt ℝ ψ θ) :
    kinMomentum a (fun t : ℝ ↦ (V t : ℂ) * ψ t) θ =
      -Complex.I * ((deriv V θ : ℝ) : ℂ) * ψ θ + (V θ : ℂ) * kinMomentum a ψ θ := by
  have hd : deriv (fun t : ℝ ↦ (V t : ℂ) * ψ t) θ =
      ((deriv V θ : ℝ) : ℂ) * ψ θ + (V θ : ℂ) * deriv ψ θ :=
    ((hasDerivAt_ofReal hV.hasDerivAt).mul hψ.hasDerivAt).deriv
  simp only [kinMomentum_eq, hd]
  ring

/-- Operator commutator `[\hat{H}, e^{i n \theta} \tilde{p}] \psi` expanded into
`(n^2 / 2) e^{i n \theta} \tilde{p}\psi + n e^{i n \theta} \tilde{p}^2\psi +
i e^{i n \theta} V'(\theta) \psi`. -/
theorem schrodingerOp_comm_exp_kinMomentum (V : ℝ → ℝ) (a : ℝ) (n : ℤ) {ψ : ℝ → ℂ} {θ : ℝ}
    (hV : DifferentiableAt ℝ V θ)
    (h1 : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ ψ t)
    (h2 : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (deriv ψ) t)
    (h3 : DifferentiableAt ℝ (deriv (deriv ψ)) θ) :
    schrodingerOp V a (fun t : ℝ ↦
        Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * kinMomentum a ψ t) θ -
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        kinMomentum a (schrodingerOp V a ψ) θ =
      ((n : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ +
        (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          kinMomentum a (kinMomentum a ψ) θ +
        Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          ((deriv V θ : ℝ) : ℂ) * ψ θ := by
  let φ₁ : ℝ → ℂ := kinMomentum a ψ
  have hφ₁_eq : φ₁ = fun t : ℝ ↦ -Complex.I * deriv ψ t + (a : ℂ) * ψ t :=
    funext (kinMomentum_eq a ψ)
  have hφ₁_1 : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ φ₁ t := by
    filter_upwards [h1, h2] with t ht1 ht2
    rw [hφ₁_eq]
    exact (ht2.const_mul (-Complex.I)).add (ht1.const_mul (a : ℂ))
  have hdφ₁_ev : deriv φ₁ =ᶠ[𝓝 θ] fun t : ℝ ↦
      -Complex.I * deriv (deriv ψ) t + (a : ℂ) * deriv ψ t := by
    filter_upwards [h1, h2] with t ht1 ht2
    rw [hφ₁_eq]
    exact ((ht2.hasDerivAt.const_mul (-Complex.I)).add (ht1.hasDerivAt.const_mul (a : ℂ))).deriv
  have hda : DifferentiableAt ℝ (fun t : ℝ ↦
      -Complex.I * deriv (deriv ψ) t + (a : ℂ) * deriv ψ t) θ :=
    (h3.const_mul (-Complex.I)).add (h2.self_of_nhds.const_mul (a : ℂ))
  have hφ₁_2 : DifferentiableAt ℝ (deriv φ₁) θ :=
    hda.congr_of_eventuallyEq hdφ₁_ev
  have hcomm1 := (schrodingerOp_comm_exp V a n hφ₁_1 hφ₁_2).1
  have hschr_ev : schrodingerOp V a ψ =ᶠ[𝓝 θ] fun t : ℝ ↦
      (1 / 2 : ℂ) * kinMomentum a φ₁ t + (V t : ℂ) * ψ t := by
    filter_upwards [h1, h2] with t ht1 ht2
    exact schrodingerOp_eq_half_kinMomentum_sq V a ht1 ht2
  have hkin_schr : kinMomentum a (schrodingerOp V a ψ) θ =
      kinMomentum a (fun t : ℝ ↦ (1 / 2 : ℂ) * kinMomentum a φ₁ t + (V t : ℂ) * ψ t) θ := by
    simp only [kinMomentum_eq, hschr_ev.deriv_eq, hschr_ev.eq_of_nhds]
  have hkin_half : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℂ) * kinMomentum a φ₁ t) θ := by
    have hke : (fun t : ℝ ↦ (1 / 2 : ℂ) * kinMomentum a φ₁ t) =
        fun t : ℝ ↦ (1 / 2 : ℂ) * (-Complex.I * deriv φ₁ t + (a : ℂ) * φ₁ t) := by
      ext t; rw [kinMomentum_eq a φ₁ t]
    rw [hke]
    exact ((hφ₁_2.const_mul (-Complex.I)).add (hφ₁_1.self_of_nhds.const_mul (a : ℂ))).const_mul _
  have hkin_V : DifferentiableAt ℝ (fun t : ℝ ↦ (V t : ℂ) * ψ t) θ :=
    (hasDerivAt_ofReal hV.hasDerivAt).differentiableAt.mul h1.self_of_nhds
  have hkin_split : kinMomentum a (schrodingerOp V a ψ) θ =
      (1 / 2 : ℂ) * kinMomentum a (kinMomentum a φ₁) θ +
        (-Complex.I * ((deriv V θ : ℝ) : ℂ) * ψ θ + (V θ : ℂ) * φ₁ θ) := by
    rw [hkin_schr]
    have hadd_d : deriv (fun t : ℝ ↦ (1 / 2 : ℂ) * kinMomentum a φ₁ t + (V t : ℂ) * ψ t) θ =
        deriv (fun t : ℝ ↦ (1 / 2 : ℂ) * kinMomentum a φ₁ t) θ +
          deriv (fun t : ℝ ↦ (V t : ℂ) * ψ t) θ :=
      (hkin_half.hasDerivAt.add hkin_V.hasDerivAt).deriv
    have h1_eq : kinMomentum a (fun t : ℝ ↦ (1 / 2 : ℂ) * kinMomentum a φ₁ t) θ =
        (1 / 2 : ℂ) * kinMomentum a (kinMomentum a φ₁) θ :=
      kinMomentum_const_mul a (1 / 2 : ℂ) (by
        have hke : kinMomentum a φ₁ =
            fun t : ℝ ↦ -Complex.I * deriv φ₁ t + (a : ℂ) * φ₁ t :=
          funext (kinMomentum_eq a φ₁)
        rw [hke]
        exact (hφ₁_2.const_mul (-Complex.I)).add (hφ₁_1.self_of_nhds.const_mul (a : ℂ)))
    have h2_eq := kinMomentum_real_mul a hV h1.self_of_nhds
    simp only [kinMomentum_eq] at hadd_d h1_eq h2_eq ⊢
    rw [hadd_d]
    have hφ₁_val : φ₁ θ = -Complex.I * deriv ψ θ + (a : ℂ) * ψ θ := kinMomentum_eq a ψ θ
    rw [hφ₁_val]
    linear_combination h1_eq + h2_eq
  have hschr_φ₁ : schrodingerOp V a φ₁ θ =
      (1 / 2 : ℂ) * kinMomentum a (kinMomentum a φ₁) θ + (V θ : ℂ) * φ₁ θ :=
    schrodingerOp_eq_half_kinMomentum_sq V a hφ₁_1.self_of_nhds hφ₁_2
  calc
    schrodingerOp V a (fun t : ℝ ↦
        Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * φ₁ t) θ -
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a (schrodingerOp V a ψ) θ
      = (schrodingerOp V a (fun t : ℝ ↦
          Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * φ₁ t) θ -
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * schrodingerOp V a φ₁ θ) +
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          (schrodingerOp V a φ₁ θ - kinMomentum a (schrodingerOp V a ψ) θ) := by ring
    _ = ((n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a φ₁ θ +
          ((n : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * φ₁ θ) +
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          (Complex.I * ((deriv V θ : ℝ) : ℂ) * ψ θ) := by
      rw [hcomm1, hschr_φ₁, hkin_split]
      ring
    _ = ((n : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * φ₁ θ +
          (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a φ₁ θ +
          Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            ((deriv V θ : ℝ) : ℂ) * ψ θ := by ring

private lemma contDiff_kinMomentum {a : ℝ} {ψ : ℝ → ℂ} {m : ℕ}
    (hψ : ContDiff ℝ (m + 1) ψ) : ContDiff ℝ m (kinMomentum a ψ) := by
  have hfun : kinMomentum a ψ = fun t : ℝ ↦ -Complex.I * deriv ψ t + (a : ℂ) * ψ t :=
    funext (kinMomentum_eq a ψ)
  rw [hfun]
  have hd : ContDiff ℝ m (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  exact (contDiff_const.mul hd).add
    (contDiff_const.mul (hψ.of_le (by exact_mod_cast Nat.le_succ m)))

private lemma continuous_kinMomentum {a : ℝ} {ψ : ℝ → ℂ}
    (h1 : Differentiable ℝ ψ) (h2 : Differentiable ℝ (deriv ψ)) :
    Continuous (kinMomentum a ψ) := by
  have hfun : kinMomentum a ψ = fun t : ℝ ↦ -Complex.I * deriv ψ t + (a : ℂ) * ψ t :=
    funext (kinMomentum_eq a ψ)
  rw [hfun]
  exact (continuous_const.mul h2.continuous).add (continuous_const.mul h1.continuous)

/-- Elimination of `\langle e^{i n \theta} \tilde{p}^2 \rangle` in terms of `E` and the
shifted Fourier moments `t_{n \pm (s + 1)}`. -/
theorem expectation_exp_mul_kinMomentum_sq {k : ℕ} (c : Fin k → ℝ) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ) (n : ℤ) :
    (∫ θ in -Real.pi..Real.pi,
        starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          kinMomentum a (kinMomentum a ψ) θ) =
      2 * (E : ℂ) * fourierMoment ψ n -
        ∑ s : Fin k, 2 * (c s : ℂ) *
          (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
           fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ))) := by
  have hV_cont : Continuous (trigCosPotential c) := continuous_trigCosPotential c
  have hp2_eq : ∀ θ : ℝ, kinMomentum a (kinMomentum a ψ) θ =
      2 * ((E : ℂ) - (trigCosPotential c θ : ℂ)) * ψ θ := fun θ ↦ by
    have h1 := schrodingerOp_eq_half_kinMomentum_sq (trigCosPotential c) a (hψ.2.1 θ) (hψ.2.2.1 θ)
    have h2 := hψ.2.2.2 θ
    linear_combination 2 * h2 - 2 * h1
  have hpt : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a (kinMomentum a ψ) θ) =
      fun θ : ℝ ↦ 2 * (E : ℂ) *
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ)) -
        ∑ s : Fin k, 2 * (c s : ℂ) *
          (Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ) +
           Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ)) := by
    ext θ
    rw [hp2_eq θ, trigCosPotential_apply, Complex.ofReal_sum]
    have hprob : starRingEnd ℂ (ψ θ) * ψ θ = (probDensity ψ θ : ℂ) := by
      rw [probDensity_apply, star_mul_self_eq_normSq]
    have hexp_add (s : Fin k) :
        Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((((s : ℕ) + 1 : ℝ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_sub (s : Fin k) :
        Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * ((((s : ℕ) + 1 : ℝ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, ofReal_cos_eq, hexp_add, hexp_sub]
    set S : ℂ := ∑ x : Fin k, 2 * (c x : ℂ) *
      ((Complex.exp (Complex.I * ((((x : ℕ) + 1 : ℝ) : ℂ) * (θ : ℂ))) +
        Complex.exp (-Complex.I * ((((x : ℕ) + 1 : ℝ) : ℂ) * (θ : ℂ)))) / 2)
    have hfactor : (∑ x : Fin k, 2 * (c x : ℂ) *
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((((x : ℕ) + 1 : ℝ) : ℂ) * (θ : ℂ))) *
          (probDensity ψ θ : ℂ) +
         Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * ((((x : ℕ) + 1 : ℝ) : ℂ) * (θ : ℂ))) *
          (probDensity ψ θ : ℂ))) =
        2 * (starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * ψ θ) * S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hprob]
      ring
    have hmul_prob :
        starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * ψ θ =
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) := by
      rw [← hprob]; ring
    rw [hfactor]
    calc starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          (2 * ((E : ℂ) - S) * ψ θ)
        = (starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * ψ θ) *
            (2 * ((E : ℂ) - S)) := by ring
      _ = (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ)) *
            (2 * ((E : ℂ) - S)) := by rw [hmul_prob]
      _ = 2 * (E : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ)) -
            2 * (starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * ψ θ) * S := by
          rw [hmul_prob]; ring
  have hint_mom (m : ℤ) : IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ))
      volume (-Real.pi) Real.pi :=
    ((differentiable_exp_I_mul (m : ℂ)).continuous.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp
        hψ.2.1.continuous))).intervalIntegrable (-Real.pi) Real.pi
  have hint_sum : IntervalIntegrable (fun θ : ℝ ↦ ∑ s : Fin k, 2 * (c s : ℂ) *
      (Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (probDensity ψ θ : ℂ) +
       Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (probDensity ψ θ : ℂ))) volume (-Real.pi) Real.pi := by
    have hsum_fn : (fun θ : ℝ ↦ ∑ s : Fin k, 2 * (c s : ℂ) *
        (Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ) +
         Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ))) =
        ∑ s : Fin k, fun θ : ℝ ↦ 2 * (c s : ℂ) *
          (Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ) +
           Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ)) := by
      ext θ; simp
    rw [hsum_fn]
    exact IntervalIntegrable.sum Finset.univ fun s _ ↦
      ((hint_mom _).add (hint_mom _)).const_mul _
  rw [hpt, intervalIntegral.integral_sub ((hint_mom n).const_mul _) hint_sum,
    intervalIntegral.integral_const_mul, ← fourierMoment_apply,
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin k)))
      (fun s _ ↦ ((hint_mom _).add (hint_mom _)).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint_mom _) (hint_mom _),
    ← fourierMoment_apply, ← fourierMoment_apply]

/-- Exact `(2k + 1)`-term Fourier moment recurrence for any eigenstate of
`trigCosPotential c`:
`(2 n E - n^3 / 4) t_n - ∑ s, c_s ((2 n + s + 1) t_{n + s + 1} + (2 n - s - 1) t_{n - s - 1}) = 0`.
-/
theorem trigCosPotential_moment_recurrence {k : ℕ} (c : Fin k → ℝ) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ) (n : ℤ) :
    (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * fourierMoment ψ n -
      ∑ s : Fin k, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ))) = 0 := by
  have hV_cont : Continuous (trigCosPotential c) := continuous_trigCosPotential c
  have hV_c1 : ContDiff ℝ 1 (trigCosPotential c) := contDiff_trigCosPotential c 1
  have hψ_c3 : ContDiff ℝ 3 ψ := hψ.contDiff_three hV_c1
  have hφ₁_c2 : ContDiff ℝ 2 (kinMomentum a ψ) := contDiff_kinMomentum hψ_c3
  let φ : ℝ → ℂ := (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) * kinMomentum a ψ
  have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_exp_I_mul (n : ℂ) 2).mul hφ₁_c2
  have hφ_per : Function.Periodic φ (2 * Real.pi) :=
    (periodic_exp_I_mul_int n).mul (periodic_kinMomentum a hψ.1)
  have hexp := expectation_schrodingerOp_eigenstate_right hV_cont hψ hφ_per hφ_c2
  have hschr_eq : schrodingerOp (trigCosPotential c) a ψ = fun θ : ℝ ↦ (E : ℂ) * ψ θ :=
    funext hψ.2.2.2
  have hkin_schr : ∀ θ : ℝ,
      kinMomentum a (schrodingerOp (trigCosPotential c) a ψ) θ = (E : ℂ) * kinMomentum a ψ θ :=
    fun θ ↦ by
      rw [hschr_eq]
      exact kinMomentum_const_mul a (E : ℂ) (hψ.2.1 θ)
  have hcomm_int : ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
      (schrodingerOp (trigCosPotential c) a φ θ -
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          kinMomentum a (schrodingerOp (trigCosPotential c) a ψ) θ) = 0 := by
    have hfun : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
        (schrodingerOp (trigCosPotential c) a φ θ -
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            kinMomentum a (schrodingerOp (trigCosPotential c) a ψ) θ)) =
        fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp (trigCosPotential c) a φ θ -
          (E : ℂ) * (starRingEnd ℂ (ψ θ) * φ θ) := by
      ext θ
      rw [hkin_schr θ]
      simp only [φ, Pi.mul_apply]
      ring
    have hint1 : IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) * schrodingerOp (trigCosPotential c) a φ θ)
        volume (-Real.pi) Real.pi := by
      have hc_schr : Continuous (schrodingerOp (trigCosPotential c) a φ) := by
        have hφ1 := hφ_c2.differentiable (by decide)
        have hφ2 := hφ_c2.differentiable_deriv_two
        have hs : schrodingerOp (trigCosPotential c) a φ = fun θ : ℝ ↦
            -(1 / 2 : ℂ) * deriv (deriv φ) θ - (a : ℂ) * Complex.I * deriv φ θ +
              ((a : ℂ) ^ 2 / 2 + (trigCosPotential c θ : ℂ)) * φ θ :=
          funext fun θ ↦ schrodingerOp_expanded (trigCosPotential c) a (hφ1 θ) (hφ2 θ)
        have h2c : Continuous (deriv (deriv φ)) :=
          ((contDiff_succ_iff_deriv (n := (0 : ℕ∞ω))).mp
            ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hφ_c2).2.2).2.2.continuous
        rw [hs]
        exact (((continuous_const.mul h2c).sub (continuous_const.mul hφ2.continuous)).add
          (((continuous_const.add (Complex.continuous_ofReal.comp hV_cont)).mul hφ1.continuous)))
      exact ((Complex.continuous_conj.comp hψ.2.1.continuous).mul hc_schr).intervalIntegrable
        (-Real.pi) Real.pi
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (E : ℂ) * (starRingEnd ℂ (ψ θ) * φ θ))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((Complex.continuous_conj.comp hψ.2.1.continuous).mul
        hφ_c2.continuous)).intervalIntegrable (-Real.pi) Real.pi
    rw [hfun, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul, hexp,
      sub_self]
  have hψ_d2 : Differentiable ℝ (deriv (deriv ψ)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp
      ((contDiff_succ_iff_deriv (n := (2 : ℕ∞ω))).mp hψ_c3).2.2).2.2.differentiable one_ne_zero
  have hcomm_pt : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
      (schrodingerOp (trigCosPotential c) a φ θ -
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          kinMomentum a (schrodingerOp (trigCosPotential c) a ψ) θ)) =
      fun θ : ℝ ↦
        ((n : ℂ) ^ 2 / 2) * (starRingEnd ℂ (ψ θ) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ) +
        (n : ℂ) * (starRingEnd ℂ (ψ θ) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a (kinMomentum a ψ) θ) +
        ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
          (Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ) -
           Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ)) := by
    ext θ
    have hcm := schrodingerOp_comm_exp_kinMomentum (trigCosPotential c) a n
      (differentiable_trigCosPotential c θ)
      (Filter.Eventually.of_forall hψ.2.1) (Filter.Eventually.of_forall hψ.2.2.1) (hψ_d2 θ)
    have hcm' : schrodingerOp (trigCosPotential c) a φ θ -
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          kinMomentum a (schrodingerOp (trigCosPotential c) a ψ) θ =
        ((n : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ +
          (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            kinMomentum a (kinMomentum a ψ) θ +
          Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            ((deriv (trigCosPotential c) θ : ℝ) : ℂ) * ψ θ := hcm
    rw [hcm', mul_add, mul_add]
    have hV_term : starRingEnd ℂ (ψ θ) *
        (Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
          ((deriv (trigCosPotential c) θ : ℝ) : ℂ) * ψ θ) =
        ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
          (Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ) -
           Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ)) := by
      have hprob : starRingEnd ℂ (ψ θ) * ψ θ = (probDensity ψ θ : ℂ) := by
        rw [probDensity_apply, star_mul_self_eq_normSq]
      have hIv : Complex.I * ((deriv (trigCosPotential c) θ : ℝ) : ℂ) =
          ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
            (Complex.exp (-Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ)) -
              Complex.exp (Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ))) :=
        complex_I_mul_deriv_trigCosPotential c θ
      calc
        starRingEnd ℂ (ψ θ) * (Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            ((deriv (trigCosPotential c) θ : ℝ) : ℂ) * ψ θ)
          = (Complex.I * ((deriv (trigCosPotential c) θ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (starRingEnd ℂ (ψ θ) * ψ θ) := by ring
        _ = (∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
              (Complex.exp (-Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ)) -
                Complex.exp (Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
              Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) := by
            rw [hIv, hprob]
        _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hexp1 : Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
              Complex.exp (-Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hexp2 : Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
              Complex.exp (Complex.I * (((s : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp1, hexp2]
          ring
    rw [hV_term]
    ring
  have hint_t1 : IntervalIntegrable (fun θ : ℝ ↦
      starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ)
      volume (-Real.pi) Real.pi :=
    (((Complex.continuous_conj.comp hψ.2.1.continuous).mul
      (differentiable_exp_I_mul (n : ℂ)).continuous).mul
      (continuous_kinMomentum hψ.2.1 hψ.2.2.1)).intervalIntegrable (-Real.pi) Real.pi
  have hint_t2 : IntervalIntegrable (fun θ : ℝ ↦
      starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        kinMomentum a (kinMomentum a ψ) θ) volume (-Real.pi) Real.pi :=
    (((Complex.continuous_conj.comp hψ.2.1.continuous).mul
      (differentiable_exp_I_mul (n : ℂ)).continuous).mul
      (continuous_kinMomentum (hφ₁_c2.differentiable (by decide))
        hφ₁_c2.differentiable_deriv_two)).intervalIntegrable (-Real.pi) Real.pi
  have hint_mom (m : ℤ) : IntervalIntegrable (fun θ : ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ))
      volume (-Real.pi) Real.pi :=
    ((differentiable_exp_I_mul (m : ℂ)).continuous.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp
        hψ.2.1.continuous))).intervalIntegrable (-Real.pi) Real.pi
  have hint_t3 : IntervalIntegrable (fun θ : ℝ ↦ ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
      (Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (probDensity ψ θ : ℂ) -
       Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (probDensity ψ θ : ℂ))) volume (-Real.pi) Real.pi := by
    have hsum_fn : (fun θ : ℝ ↦ ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
        (Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ) -
         Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          (probDensity ψ θ : ℂ))) =
        ∑ s : Fin k, fun θ : ℝ ↦ (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
          (Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ) -
           Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (probDensity ψ θ : ℂ)) := by
      ext θ; simp
    rw [hsum_fn]
    exact IntervalIntegrable.sum Finset.univ fun s _ ↦
      ((hint_mom _).sub (hint_mom _)).const_mul _
  rw [hcomm_pt, intervalIntegral.integral_add ((hint_t1.const_mul _).add (hint_t2.const_mul _))
    hint_t3, intervalIntegral.integral_add (hint_t1.const_mul _) (hint_t2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin k)))
      (fun s _ ↦ ((hint_mom _).sub (hint_mom _)).const_mul _)]
    at hcomm_int
  have h1_val : ((n : ℂ) ^ 2 / 2) * (∫ θ in -Real.pi..Real.pi,
      starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ) =
      -((n : ℂ) ^ 3 / 4) * fourierMoment ψ n := by
    have h2n := two_mul_expectation_exp_mul_kinMomentum hV_cont hψ n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_c : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      have h2n_ne : (2 : ℂ) * (n : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hn_c
      have hi : (∫ θ in -Real.pi..Real.pi,
          starRingEnd ℂ (ψ θ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
            kinMomentum a ψ θ) =
          (-((n : ℂ) ^ 2) * fourierMoment ψ n) / (2 * (n : ℂ)) :=
        eq_div_of_mul_eq h2n_ne (by linear_combination h2n)
      rw [hi]
      field_simp [hn_c]
      ring
  have h2_val := expectation_exp_mul_kinMomentum_sq c hψ n
  have h3_val : (∑ x : Fin k, ∫ θ in -Real.pi..Real.pi, (c x : ℂ) * ((x : ℕ) + 1 : ℂ) *
      (Complex.exp (Complex.I * ((n - ((x : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (probDensity ψ θ : ℂ) -
       Complex.exp (Complex.I * ((n + ((x : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (probDensity ψ θ : ℂ))) =
      ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
        (fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)) -
         fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_mom _) (hint_mom _),
      ← fourierMoment_apply, ← fourierMoment_apply]
  rw [h1_val, h2_val, h3_val] at hcomm_int
  have hsum_comb :
      (n : ℂ) * (2 * (E : ℂ) * fourierMoment ψ n -
        ∑ s : Fin k, 2 * (c s : ℂ) *
          (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
           fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)))) +
      ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
        (fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)) -
         fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ))) =
      2 * (n : ℂ) * (E : ℂ) * fourierMoment ψ n -
        ∑ s : Fin k, (c s : ℂ) *
          ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
           (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ))) := by
    have hsum_eq :
        (∑ s : Fin k, (c s : ℂ) *
          ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
           (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)))) =
        (n : ℂ) * (∑ s : Fin k, 2 * (c s : ℂ) *
          (fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ)) +
           fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)))) -
        ∑ s : Fin k, (c s : ℂ) * ((s : ℕ) + 1 : ℂ) *
          (fourierMoment ψ (n - ((s : ℕ) + 1 : ℤ)) -
           fourierMoment ψ (n + ((s : ℕ) + 1 : ℤ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hsum_eq]
    ring
  linear_combination hcomm_int - hsum_comb

end MomentRecursionDerivation

/-! ### 2. Linear Solution Space and `2k`-Dimensional Window Isomorphism -/

section LinearSolutionSpace

/-- Linear `(2k + 1)`-term moment recurrence predicate for `u : ℤ → ℂ` associated with
cosine potential coefficients `c : Fin k → ℝ` and energy `E : ℝ`. -/
def IsTrigRecurrenceSol {k : ℕ} (c : Fin k → ℝ) (E : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ n : ℤ,
    (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * u n -
      ∑ s : Fin k, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (n + ((s : ℕ) + 1 : ℤ)) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (n - ((s : ℕ) + 1 : ℤ))) = 0

/-- Definitional unfolding of `CircleSchrodinger.IsTrigRecurrenceSol`. -/
theorem isTrigRecurrenceSol_def {k : ℕ} (c : Fin k → ℝ) (E : ℝ) (u : ℤ → ℂ) :
    IsTrigRecurrenceSol c E u ↔
      ∀ n : ℤ,
        (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * u n -
          ∑ s : Fin k, (c s : ℂ) *
            ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (n + ((s : ℕ) + 1 : ℤ)) +
             (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (n - ((s : ℕ) + 1 : ℤ))) = 0 :=
  Iff.rfl

/-- Pointwise characterization of `CircleSchrodinger.IsTrigRecurrenceSol`. -/
@[simp, grind =]
theorem isTrigRecurrenceSol_iff {k : ℕ} (c : Fin k → ℝ) (E : ℝ) (u : ℤ → ℂ) :
    IsTrigRecurrenceSol c E u ↔
      ∀ n : ℤ,
        (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * u n -
          ∑ s : Fin k, (c s : ℂ) *
            ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (n + ((s : ℕ) + 1 : ℤ)) +
             (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (n - ((s : ℕ) + 1 : ℤ))) = 0 :=
  Iff.rfl

/-- `ℂ`-linear subspace of sequences `ℤ → ℂ` solving the `(2k + 1)`-term moment recurrence. -/
def trigRecurrenceSubmodule {k : ℕ} (c : Fin k → ℝ) (E : ℝ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {u | IsTrigRecurrenceSol c E u}
  zero_mem' n := by simp
  add_mem' {u v} hu hv n := by
    change IsTrigRecurrenceSol c E u at hu
    change IsTrigRecurrenceSol c E v at hv
    change (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * (u n + v n) -
      ∑ s : Fin k, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * (u (n + ((s : ℕ) + 1 : ℤ)) +
          v (n + ((s : ℕ) + 1 : ℤ))) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * (u (n - ((s : ℕ) + 1 : ℤ)) +
          v (n - ((s : ℕ) + 1 : ℤ)))) = 0
    have hu' := hu n
    have hv' := hv n
    have hsum : (∑ s : Fin k, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * (u (n + ((s : ℕ) + 1 : ℤ)) +
          v (n + ((s : ℕ) + 1 : ℤ))) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * (u (n - ((s : ℕ) + 1 : ℤ)) +
          v (n - ((s : ℕ) + 1 : ℤ))))) =
        (∑ s : Fin k, (c s : ℂ) *
          ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (n + ((s : ℕ) + 1 : ℤ)) +
           (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (n - ((s : ℕ) + 1 : ℤ)))) +
        (∑ s : Fin k, (c s : ℂ) *
          ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * v (n + ((s : ℕ) + 1 : ℤ)) +
           (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * v (n - ((s : ℕ) + 1 : ℤ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hsum]
    linear_combination hu' + hv'
  smul_mem' a {u} hu n := by
    change IsTrigRecurrenceSol c E u at hu
    change (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * (a * u n) -
      ∑ s : Fin k, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * (a * u (n + ((s : ℕ) + 1 : ℤ))) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * (a * u (n - ((s : ℕ) + 1 : ℤ)))) = 0
    have hu' := hu n
    have hsum : (∑ s : Fin k, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * (a * u (n + ((s : ℕ) + 1 : ℤ))) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * (a * u (n - ((s : ℕ) + 1 : ℤ))))) =
        a * ∑ s : Fin k, (c s : ℂ) *
          ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (n + ((s : ℕ) + 1 : ℤ)) +
           (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (n - ((s : ℕ) + 1 : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hsum]
    linear_combination a * hu'

/-- Membership characterization for `CircleSchrodinger.trigRecurrenceSubmodule`. -/
@[simp, grind =]
theorem mem_trigRecurrenceSubmodule {k : ℕ} (c : Fin k → ℝ) (E : ℝ) (u : ℤ → ℂ) :
    u ∈ trigRecurrenceSubmodule c E ↔ IsTrigRecurrenceSol c E u :=
  Iff.rfl

/-- Every eigenstate of `trigCosPotential c` has Fourier moments in
`trigRecurrenceSubmodule c E`. -/
theorem trigCosPotential_fourierMoment_mem_recurrence {k : ℕ} (c : Fin k → ℝ) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ) :
    fourierMoment ψ ∈ trigRecurrenceSubmodule c E :=
  (mem_trigRecurrenceSubmodule c E (fourierMoment ψ)).mpr
    (trigCosPotential_moment_recurrence c hψ)

private lemma fwd_coeff_ne_zero {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    ((c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) : ℂ) *
      (2 * ((n : ℤ) : ℂ) + (((k - 1 : ℕ) : ℕ) + 1 : ℂ)) ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) ?_
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + ((k - 1 : ℕ) : ℝ) + 1 := by positivity
  exact_mod_cast hpos.ne'

private lemma bwd_coeff_ne_zero {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (d : ℕ) :
    ((c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) : ℂ) *
      (2 * ((-(d : ℤ) : ℤ) : ℂ) - (((k - 1 : ℕ) : ℕ) + 1 : ℂ)) ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) ?_
  have hneg : 2 * (-(d : ℝ)) - (((k - 1 : ℕ) : ℝ) + 1) < 0 := by
    have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ k - 1 + 1)
    linarith [Nat.cast_nonneg (α := ℝ) d]
  exact_mod_cast hneg.ne

/-- Window lookup reading `v : Fin (2 * k) → ℂ` at integer index `m ∈ \{-(k - 1), \dots, k\}`. -/
noncomputable def winRead {k : ℕ} (v : Fin (2 * k) → ℂ) (m : ℤ) : ℂ :=
  if h : -(k - 1 : ℤ) ≤ m ∧ m ≤ (k : ℤ) then
    v ⟨(m + (k - 1 : ℤ)).toNat, by omega⟩
  else 0

/-- Forward recursive extension of `v : Fin (2 * k) → ℂ` to non-negative indices `ℕ`. -/
noncomputable def fwdSeq {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (E : ℝ)
    (v : Fin (2 * k) → ℂ) : ℕ → ℂ
  | r =>
    if hr : r ≤ k then v ⟨r + (k - 1), by omega⟩
    else
      let n : ℕ := r - k
      let s₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      let uPrev : ℤ → ℂ := fun m ↦
        if hm : 0 ≤ m then
          if hm_lt : m.toNat < r then fwdSeq hk c E v m.toNat else 0
        else winRead v m
      let num : ℂ :=
        (2 * (n : ℂ) * (E : ℂ) - (n : ℂ) ^ 3 / 4) * uPrev n -
          (∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
            ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * uPrev ((n : ℤ) + ((s : ℕ) + 1 : ℤ)) +
             (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * uPrev ((n : ℤ) - ((s : ℕ) + 1 : ℤ)))) -
          (c s₀ : ℂ) * (2 * (n : ℂ) - ((s₀ : ℕ) + 1 : ℂ)) *
            uPrev ((n : ℤ) - ((s₀ : ℕ) + 1 : ℤ))
      num / ((c s₀ : ℂ) * (2 * (n : ℂ) + ((s₀ : ℕ) + 1 : ℂ)))
termination_by r => r
decreasing_by
  omega

/-- Backward recursive extension of `v : Fin (2 * k) → ℂ` to non-positive indices `-d`. -/
noncomputable def bwdSeq {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (E : ℝ)
    (v : Fin (2 * k) → ℂ) : ℕ → ℂ
  | d =>
    if hd : d ≤ k - 1 then v ⟨(k - 1) - d, by omega⟩
    else
      let n : ℕ := d - k
      let nZ : ℤ := -(n : ℤ)
      let s₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      let uPrev : ℤ → ℂ := fun m ↦
        if hm : m ≤ 0 then
          if hm_lt : (-m).toNat < d then bwdSeq hk c E v (-m).toNat else 0
        else winRead v m
      let num : ℂ :=
        (2 * (nZ : ℂ) * (E : ℂ) - (nZ : ℂ) ^ 3 / 4) * uPrev nZ -
          (∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
            ((2 * (nZ : ℂ) + ((s : ℕ) + 1 : ℂ)) * uPrev (nZ + ((s : ℕ) + 1 : ℤ)) +
             (2 * (nZ : ℂ) - ((s : ℕ) + 1 : ℂ)) * uPrev (nZ - ((s : ℕ) + 1 : ℤ)))) -
          (c s₀ : ℂ) * (2 * (nZ : ℂ) + ((s₀ : ℕ) + 1 : ℂ)) *
            uPrev (nZ + ((s₀ : ℕ) + 1 : ℤ))
      num / ((c s₀ : ℂ) * (2 * (nZ : ℂ) - ((s₀ : ℕ) + 1 : ℂ)))
termination_by d => d
decreasing_by
  omega

/-- Two-sided extension of a centered `2k`-window `v : Fin (2 * k) → ℂ` to a solution in
`trigRecurrenceSubmodule c E`. -/
noncomputable def extendWindow {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (E : ℝ)
    (v : Fin (2 * k) → ℂ) (m : ℤ) : ℂ :=
  if 0 ≤ m then fwdSeq hk c E v m.toNat else bwdSeq hk c E v (-m).toNat

private lemma extendWindow_eq_fwdSeq {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (E : ℝ)
    (v : Fin (2 * k) → ℂ) (r : ℕ) :
    extendWindow hk c E v (r : ℤ) = fwdSeq hk c E v r := by
  simp [extendWindow]

private lemma extendWindow_eq_bwdSeq {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (E : ℝ)
    (v : Fin (2 * k) → ℂ) (d : ℕ) :
    extendWindow hk c E v (-(d : ℤ)) = bwdSeq hk c E v d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [CharP.cast_eq_zero, neg_zero]
    rw [← Nat.cast_zero, extendWindow_eq_fwdSeq, fwdSeq.eq_1, dite_eq_left (Nat.zero_le k),
      bwdSeq.eq_1, dite_eq_left (Nat.zero_le (k - 1))]
    congr 1; ext; simp
  · have hlt : ¬ (0 : ℤ) ≤ -(d : ℤ) := by omega
    rw [extendWindow, ite_eq_right hlt, neg_neg, Int.toNat_natCast]

/-- Window agreement of `CircleSchrodinger.extendWindow` on `\{-(k - 1), \dots, k\}`. -/
theorem extendWindow_win {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (E : ℝ)
    (v : Fin (2 * k) → ℂ) {m : ℤ} (hm1 : -(k - 1 : ℤ) ≤ m) (hm2 : m ≤ (k : ℤ)) :
    extendWindow hk c E v m = v ⟨(m + (k - 1 : ℤ)).toNat, by omega⟩ := by
  have hv_eq : ∀ {i j : ℕ} (hi : i < 2 * k) (hj : j < 2 * k),
      i = j → v ⟨i, hi⟩ = v ⟨j, hj⟩ := fun hi hj hij ↦ by subst hij; rfl
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hr : r ≤ k := by omega
    rw [extendWindow_eq_fwdSeq, fwdSeq.eq_1, dite_eq_left hr]
    exact hv_eq _ _ (by omega)
  · obtain ⟨d, rfl⟩ := Int.eq_negSucc_of_lt_zero hm0
    have hd : d + 1 ≤ k - 1 := by omega
    calc extendWindow hk c E v (Int.negSucc d)
        = extendWindow hk c E v (-((d + 1 : ℕ) : ℤ)) := rfl
      _ = bwdSeq hk c E v (d + 1) := extendWindow_eq_bwdSeq hk c E v (d + 1)
      _ = v ⟨(k - 1) - (d + 1), by omega⟩ := by rw [bwdSeq.eq_1, dite_eq_left hd]
      _ = v ⟨(Int.negSucc d + (k - 1 : ℤ)).toNat, by omega⟩ := hv_eq _ _ (by omega)

/-- Verification that `CircleSchrodinger.extendWindow` solves `IsTrigRecurrenceSol c E`. -/
theorem extendWindow_isTrigRecurrenceSol {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ)
    (v : Fin (2 * k) → ℂ) :
    IsTrigRecurrenceSol c E (extendWindow hk c E v) := by
  intro nZ
  set u := extendWindow hk c E v
  set s₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hs₀_val : (s₀ : ℕ) + 1 = k := by simp [s₀]; omega
  have hs₀_Z : ((s₀ : ℕ) : ℤ) + 1 = k := by exact_mod_cast hs₀_val
  rcases le_or_gt 1 nZ with hn1 | hn0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ nZ)
    have hn_pos : 1 ≤ n := by omega
    have hnotle : ¬ (n + k ≤ k) := by omega
    have hval : u ((n + k : ℕ) : ℤ) = fwdSeq hk c E v (n + k) :=
      extendWindow_eq_fwdSeq hk c E v (n + k)
    rw [fwdSeq.eq_1, dite_eq_right hnotle] at hval
    simp only [Nat.add_sub_cancel] at hval
    have hmatch : ∀ m : ℤ, -(k - 1 : ℤ) ≤ m → m < ((n + k : ℕ) : ℤ) →
        (if hm : 0 ≤ m then
          if hm_lt : m.toNat < n + k then fwdSeq hk c E v m.toNat else 0
        else winRead v m) = u m := by
      intro m hm1 hm2
      split_ifs with h0 hlt
      · exact (extendWindow_eq_fwdSeq hk c E v m.toNat).symm.trans
          (by rw [Int.toNat_of_nonneg h0])
      · omega
      · have hwin_cond : -(k - 1 : ℤ) ≤ m ∧ m ≤ (k : ℤ) := ⟨hm1, by omega⟩
        rw [winRead, dite_eq_left hwin_cond]
        exact (extendWindow_win hk c E v hm1 (by omega)).symm
    have h_n : (if hm : (0 : ℤ) ≤ n then
        if hm_lt : (n : ℤ).toNat < n + k then fwdSeq hk c E v (n : ℤ).toNat else 0
      else winRead v n) = u n := hmatch n (by omega) (by omega)
    have h_s₀_sub : (if hm : 0 ≤ (n : ℤ) - ((s₀ : ℕ) + 1 : ℤ) then
        if hm_lt : ((n : ℤ) - ((s₀ : ℕ) + 1 : ℤ)).toNat < n + k then
          fwdSeq hk c E v ((n : ℤ) - ((s₀ : ℕ) + 1 : ℤ)).toNat else 0
      else winRead v ((n : ℤ) - ((s₀ : ℕ) + 1 : ℤ))) =
        u ((n : ℤ) - ((s₀ : ℕ) + 1 : ℤ)) :=
      hmatch _ (by omega) (by omega)
    have h_sum : (∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) *
          (if hm : 0 ≤ (n : ℤ) + ((s : ℕ) + 1 : ℤ) then
            if hm_lt : ((n : ℤ) + ((s : ℕ) + 1 : ℤ)).toNat < n + k then
              fwdSeq hk c E v ((n : ℤ) + ((s : ℕ) + 1 : ℤ)).toNat else 0
          else winRead v ((n : ℤ) + ((s : ℕ) + 1 : ℤ))) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) *
          (if hm : 0 ≤ (n : ℤ) - ((s : ℕ) + 1 : ℤ) then
            if hm_lt : ((n : ℤ) - ((s : ℕ) + 1 : ℤ)).toNat < n + k then
              fwdSeq hk c E v ((n : ℤ) - ((s : ℕ) + 1 : ℤ)).toNat else 0
          else winRead v ((n : ℤ) - ((s : ℕ) + 1 : ℤ))))) =
        ∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
          ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * u ((n : ℤ) + ((s : ℕ) + 1 : ℤ)) +
           (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * u ((n : ℤ) - ((s : ℕ) + 1 : ℤ))) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : (s : ℕ) < k - 1 := by
        have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
        have h1 : (s : ℕ) < k := s.2
        have h2 : (s : ℕ) ≠ k - 1 := fun heq ↦ hne (Fin.ext (by simp [s₀, heq]))
        omega
      rw [hmatch _ (by omega) (by omega), hmatch _ (by omega) (by omega)]
    rw [h_n, h_s₀_sub, h_sum] at hval
    have hcoeff : ((c s₀ : ℂ) * (2 * (n : ℂ) + ((s₀ : ℕ) + 1 : ℂ))) ≠ 0 :=
      fwd_coeff_ne_zero hk c hc n hn_pos
    have hnk_eq : (n : ℤ) + ((s₀ : ℕ) + 1 : ℤ) = ((n + k : ℕ) : ℤ) := by
      rw [hs₀_Z]; push_cast; ring
    have hmul := (eq_div_iff hcoeff).mp hval
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀), hnk_eq]
    linear_combination -hmul
  · obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero (by omega : nZ - 1 < 0)
    have hnZ_eq : nZ = -(n : ℤ) := by omega
    subst hnZ_eq
    have hnotle : ¬ (n + k ≤ k - 1) := by omega
    have hval : u (-((n + k : ℕ) : ℤ)) = bwdSeq hk c E v (n + k) :=
      extendWindow_eq_bwdSeq hk c E v (n + k)
    rw [bwdSeq.eq_1, dite_eq_right hnotle] at hval
    simp only [Nat.add_sub_cancel] at hval
    have hmatch : ∀ m : ℤ, -((n + k : ℕ) : ℤ) < m → m ≤ (k : ℤ) →
        (if hm : m ≤ 0 then
          if hm_lt : (-m).toNat < n + k then bwdSeq hk c E v (-m).toNat else 0
        else winRead v m) = u m := by
      intro m hm1 hm2
      split_ifs with h0 hlt
      · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
        have hm_eq : m = -(d : ℤ) := by omega
        subst hm_eq
        simpa using (extendWindow_eq_bwdSeq hk c E v d).symm
      · omega
      · have hwin_cond : -(k - 1 : ℤ) ≤ m ∧ m ≤ (k : ℤ) := ⟨by omega, hm2⟩
        rw [winRead, dite_eq_left hwin_cond]
        exact (extendWindow_win hk c E v (by omega) hm2).symm
    have h_n : (if hm : -(n : ℤ) ≤ 0 then
        if hm_lt : (-(-(n : ℤ))).toNat < n + k then
          bwdSeq hk c E v (-(-(n : ℤ))).toNat else 0
      else winRead v (-(n : ℤ))) = u (-(n : ℤ)) :=
      hmatch (-(n : ℤ)) (by omega) (by omega)
    have h_s₀_add : (if hm : -(n : ℤ) + ((s₀ : ℕ) + 1 : ℤ) ≤ 0 then
        if hm_lt : (-(-(n : ℤ) + ((s₀ : ℕ) + 1 : ℤ))).toNat < n + k then
          bwdSeq hk c E v (-(-(n : ℤ) + ((s₀ : ℕ) + 1 : ℤ))).toNat else 0
      else winRead v (-(n : ℤ) + ((s₀ : ℕ) + 1 : ℤ))) =
        u (-(n : ℤ) + ((s₀ : ℕ) + 1 : ℤ)) :=
      hmatch _ (by omega) (by omega)
    have h_sum : (∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
        ((2 * ((-(n : ℤ) : ℤ) : ℂ) + ((s : ℕ) + 1 : ℂ)) *
          (if hm : -(n : ℤ) + ((s : ℕ) + 1 : ℤ) ≤ 0 then
            if hm_lt : (-(-(n : ℤ) + ((s : ℕ) + 1 : ℤ))).toNat < n + k then
              bwdSeq hk c E v (-(-(n : ℤ) + ((s : ℕ) + 1 : ℤ))).toNat else 0
          else winRead v (-(n : ℤ) + ((s : ℕ) + 1 : ℤ))) +
         (2 * ((-(n : ℤ) : ℤ) : ℂ) - ((s : ℕ) + 1 : ℂ)) *
          (if hm : -(n : ℤ) - ((s : ℕ) + 1 : ℤ) ≤ 0 then
            if hm_lt : (-(-(n : ℤ) - ((s : ℕ) + 1 : ℤ))).toNat < n + k then
              bwdSeq hk c E v (-(-(n : ℤ) - ((s : ℕ) + 1 : ℤ))).toNat else 0
          else winRead v (-(n : ℤ) - ((s : ℕ) + 1 : ℤ))))) =
        ∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
          ((2 * ((-(n : ℤ) : ℤ) : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (-(n : ℤ) + ((s : ℕ) + 1 : ℤ)) +
           (2 * ((-(n : ℤ) : ℤ) : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (-(n : ℤ) - ((s : ℕ) + 1 : ℤ))) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : (s : ℕ) < k - 1 := by
        have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
        have h1 : (s : ℕ) < k := s.2
        have h2 : (s : ℕ) ≠ k - 1 := fun heq ↦ hne (Fin.ext (by simp [s₀, heq]))
        omega
      rw [hmatch _ (by omega) (by omega), hmatch _ (by omega) (by omega)]
    rw [h_n, h_s₀_add, h_sum] at hval
    have hcoeff : ((c s₀ : ℂ) * (2 * ((-(n : ℤ) : ℤ) : ℂ) - ((s₀ : ℕ) + 1 : ℂ))) ≠ 0 :=
      bwd_coeff_ne_zero hk c hc n
    have hnk_eq : -(n : ℤ) - ((s₀ : ℕ) + 1 : ℤ) = -((n + k : ℕ) : ℤ) := by
      rw [hs₀_Z]; push_cast; ring
    have hmul := (eq_div_iff hcoeff).mp hval
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀), hnk_eq]
    linear_combination -hmul

/-- Uniqueness of recurrence solutions vanishing on the centered `2k`-window
`\{-(k - 1), \dots, k\}`. -/
theorem eq_zero_of_window_eq_zero {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ) {u : ℤ → ℂ}
    (hu : IsTrigRecurrenceSol c E u)
    (hwin : ∀ m : ℤ, -(k - 1 : ℤ) ≤ m → m ≤ (k : ℤ) → u m = 0) :
    ∀ m : ℤ, u m = 0 := by
  set s₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hs₀_val : (s₀ : ℕ) + 1 = k := by simp [s₀]; omega
  have hs₀_Z : ((s₀ : ℕ) : ℤ) + 1 = k := by exact_mod_cast hs₀_val
  have hpos : ∀ r : ℕ, u (r : ℤ) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases le_or_gt r k with hr | hr
      · exact hwin (r : ℤ) (by omega) (by omega)
      · obtain ⟨n, rfl⟩ : ∃ n, r = n + k := ⟨r - k, by omega⟩
        have hn_pos : 1 ≤ n := by omega
        have hrec := hu (n : ℤ)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)] at hrec
        have h_n : u (n : ℤ) = 0 := ih n (by omega)
        have h_lt : ∀ m : ℤ, -(k - 1 : ℤ) ≤ m → m < ((n + k : ℕ) : ℤ) → u m = 0 := by
          intro m hm1 hm2
          rcases le_or_gt 0 m with hm0 | hm0
          · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
            exact ih q (by omega)
          · exact hwin m hm1 (by omega)
        have h_s₀_sub : u ((n : ℤ) - ((s₀ : ℕ) + 1 : ℤ)) = 0 := h_lt _ (by omega) (by omega)
        have h_sum : (∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
            ((2 * ((n : ℤ) : ℂ) + ((s : ℕ) + 1 : ℂ)) * u ((n : ℤ) + ((s : ℕ) + 1 : ℤ)) +
             (2 * ((n : ℤ) : ℂ) - ((s : ℕ) + 1 : ℂ)) * u ((n : ℤ) - ((s : ℕ) + 1 : ℤ)))) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hs_lt : (s : ℕ) < k - 1 := by
            have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
            have h1 : (s : ℕ) < k := s.2
            have h2 : (s : ℕ) ≠ k - 1 := fun heq ↦ hne (Fin.ext (by simp [s₀, heq]))
            omega
          rw [h_lt _ (by omega) (by omega), h_lt _ (by omega) (by omega)]
          ring
        have hnk_eq : (n : ℤ) + ((s₀ : ℕ) + 1 : ℤ) = ((n + k : ℕ) : ℤ) := by
          rw [hs₀_Z]; push_cast; ring
        rw [h_n, h_s₀_sub, hnk_eq, h_sum] at hrec
        have hmul : ((c s₀ : ℂ) * (2 * ((n : ℤ) : ℂ) + ((s₀ : ℕ) + 1 : ℂ))) *
            u ((n + k : ℕ) : ℤ) = 0 := by
          linear_combination -hrec
        exact (mul_eq_zero.mp hmul).resolve_left (fwd_coeff_ne_zero hk c hc n hn_pos)
  have hneg : ∀ d : ℕ, u (-(d : ℤ)) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases le_or_gt d (k - 1) with hd | hd
      · exact hwin (-(d : ℤ)) (by omega) (by omega)
      · obtain ⟨n, rfl⟩ : ∃ n, d = n + k := ⟨d - k, by omega⟩
        have hrec := hu (-(n : ℤ))
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)] at hrec
        have h_n : u (-(n : ℤ)) = 0 := ih n (by omega)
        have h_gt : ∀ m : ℤ, -((n + k : ℕ) : ℤ) < m → m ≤ (k : ℤ) → u m = 0 := by
          intro m hm1 hm2
          rcases le_or_gt m 0 with hm0 | hm0
          · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
            rw [show m = -(q : ℤ) by omega]
            exact ih q (by omega)
          · exact hwin m (by omega) hm2
        have h_s₀_add : u (-(n : ℤ) + ((s₀ : ℕ) + 1 : ℤ)) = 0 := h_gt _ (by omega) (by omega)
        have h_sum : (∑ s ∈ Finset.univ.erase s₀, (c s : ℂ) *
            ((2 * ((-(n : ℤ) : ℤ) : ℂ) + ((s : ℕ) + 1 : ℂ)) *
              u (-(n : ℤ) + ((s : ℕ) + 1 : ℤ)) +
             (2 * ((-(n : ℤ) : ℤ) : ℂ) - ((s : ℕ) + 1 : ℂ)) *
              u (-(n : ℤ) - ((s : ℕ) + 1 : ℤ)))) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hs_lt : (s : ℕ) < k - 1 := by
            have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
            have h1 : (s : ℕ) < k := s.2
            have h2 : (s : ℕ) ≠ k - 1 := fun heq ↦ hne (Fin.ext (by simp [s₀, heq]))
            omega
          rw [h_gt _ (by omega) (by omega), h_gt _ (by omega) (by omega)]
          ring
        have hnk_eq : -(n : ℤ) - ((s₀ : ℕ) + 1 : ℤ) = -((n + k : ℕ) : ℤ) := by
          rw [hs₀_Z]; push_cast; ring
        rw [h_n, h_s₀_add, hnk_eq, h_sum] at hrec
        have hmul : ((c s₀ : ℂ) * (2 * ((-(n : ℤ) : ℤ) : ℂ) - ((s₀ : ℕ) + 1 : ℂ))) *
            u (-((n + k : ℕ) : ℤ)) = 0 := by
          linear_combination -hrec
        exact (mul_eq_zero.mp hmul).resolve_left (bwd_coeff_ne_zero hk c hc n)
  intro m
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hpos r
  · obtain ⟨d, hd⟩ := Int.eq_negSucc_of_lt_zero hm
    rw [hd]
    exact hneg (d + 1)

/-- Explicit `ℂ`-linear isomorphism `trigRecurrenceSubmodule c E ≃ₗ[ℂ] (Fin (2 * k) → ℂ)`
evaluating any solution on the centered `2k`-element window `\{-(k - 1), \dots, k\}` when
`1 ≤ k` and `c ⟨k - 1, _⟩ ≠ 0`. -/
noncomputable def trigRecurrenceEquiv {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ) :
    trigRecurrenceSubmodule c E ≃ₗ[ℂ] (Fin (2 * k) → ℂ) where
  toFun u j := u.1 ((j : ℤ) - ((k - 1 : ℕ) : ℤ))
  map_add' u v := by ext j; simp
  map_smul' a u := by ext j; simp
  invFun v :=
    ⟨extendWindow hk c E v,
      (mem_trigRecurrenceSubmodule c E _).mpr (extendWindow_isTrigRecurrenceSol hk c hc E v)⟩
  left_inv u := by
    ext m
    have hsub : (⟨extendWindow hk c E (fun j : Fin (2 * k) ↦ u.1 ((j : ℤ) - ((k - 1 : ℕ) : ℤ))),
        (mem_trigRecurrenceSubmodule c E _).mpr
          (extendWindow_isTrigRecurrenceSol hk c hc E _)⟩ : trigRecurrenceSubmodule c E) -
        u = 0 := by
      rw [Submodule.coe_eq_zero.symm]
      ext z
      have hsol_diff : IsTrigRecurrenceSol c E
          (extendWindow hk c E (fun j : Fin (2 * k) ↦ u.1 ((j : ℤ) - ((k - 1 : ℕ) : ℤ))) -
            u.1) :=
        (mem_trigRecurrenceSubmodule c E _).mp
          ((trigRecurrenceSubmodule c E).sub_mem
            ((mem_trigRecurrenceSubmodule c E _).mpr (extendWindow_isTrigRecurrenceSol hk c hc E _))
            u.2)
      refine eq_zero_of_window_eq_zero hk c hc E hsol_diff (fun w hw1 hw2 ↦ ?_) z
      simp only [Pi.sub_apply]
      rw [extendWindow_win hk c E _ hw1 hw2]
      have hidx : (((w + (k - 1 : ℤ)).toNat : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) = w := by
        omega
      dsimp only
      rw [hidx, sub_self]
    exact (sub_eq_zero.mp (congrArg (fun x : trigRecurrenceSubmodule c E ↦ x.1 m) hsub))
  right_inv v := by
    ext j
    simp only
    rw [extendWindow_win hk c E v (by omega) (by omega)]
    congr 1; ext; dsimp only; omega

/-- Evaluation formula for `CircleSchrodinger.trigRecurrenceEquiv`. -/
@[simp, grind =]
theorem trigRecurrenceEquiv_apply {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ)
    (u : trigRecurrenceSubmodule c E) (j : Fin (2 * k)) :
    trigRecurrenceEquiv hk c hc E u j = u.1 ((j : ℤ) - ((k - 1 : ℕ) : ℤ)) :=
  rfl

/-- Even-symmetric subspace `{u ∈ trigRecurrenceSubmodule c E | ∀ m : ℤ, u (-m) = u m}`. -/
def evenTrigRecurrenceSubmodule {k : ℕ} (c : Fin k → ℝ) (E : ℝ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {u | IsTrigRecurrenceSol c E u ∧ ∀ m : ℤ, u (-m) = u m}
  zero_mem' :=
    ⟨(mem_trigRecurrenceSubmodule c E 0).mp (trigRecurrenceSubmodule c E).zero_mem, fun _ ↦ rfl⟩
  add_mem' {u v} hu hv :=
    ⟨(mem_trigRecurrenceSubmodule c E _).mp
        ((trigRecurrenceSubmodule c E).add_mem
          ((mem_trigRecurrenceSubmodule c E u).mpr hu.1)
          ((mem_trigRecurrenceSubmodule c E v).mpr hv.1)),
     fun m ↦ by simp [hu.2 m, hv.2 m]⟩
  smul_mem' a {u} hu :=
    ⟨(mem_trigRecurrenceSubmodule c E _).mp
        ((trigRecurrenceSubmodule c E).smul_mem a
          ((mem_trigRecurrenceSubmodule c E u).mpr hu.1)),
     fun m ↦ by simp [hu.2 m]⟩

/-- Membership characterization for `CircleSchrodinger.evenTrigRecurrenceSubmodule`. -/
@[simp, grind =]
theorem mem_evenTrigRecurrenceSubmodule {k : ℕ} (c : Fin k → ℝ) (E : ℝ) (u : ℤ → ℂ) :
    u ∈ evenTrigRecurrenceSubmodule c E ↔
      IsTrigRecurrenceSol c E u ∧ ∀ m : ℤ, u (-m) = u m :=
  Iff.rfl

/-- Every eigenstate of `trigCosPotential c` away from half-integer holonomy has Fourier
moments in `evenTrigRecurrenceSubmodule c E`. -/
theorem trigCosPotential_fourierMoment_mem_even_recurrence {k : ℕ} (c : Fin k → ℝ) {a E : ℝ}
    (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m) {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ) :
    fourierMoment ψ ∈ evenTrigRecurrenceSubmodule c E :=
  (mem_evenTrigRecurrenceSubmodule c E (fourierMoment ψ)).mpr
    ⟨trigCosPotential_moment_recurrence c hψ,
     fourierMoment_neg_eq (continuous_trigCosPotential c) (trigCosPotential_even c) ha hψ⟩

/-- Unique determination of even recurrence solutions from their `(k + 1)` initial values
`u 0, u 1, ..., u k` (and hence linear determination of `u (k + 1), ..., u (2k - 1)` from
`u 0, ..., u k`) whenever `1 ≤ k` and `c ⟨k - 1, _⟩ ≠ 0`. -/
theorem evenTrigRecurrence_eq_of_init_eq {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ)
    {u v : ℤ → ℂ} (hu : u ∈ evenTrigRecurrenceSubmodule c E)
    (hv : v ∈ evenTrigRecurrenceSubmodule c E)
    (hinit : ∀ j : ℕ, j ≤ k → u (j : ℤ) = v (j : ℤ)) :
    u = v := by
  ext m
  have hdiff : u - v ∈ evenTrigRecurrenceSubmodule c E :=
    (evenTrigRecurrenceSubmodule c E).sub_mem hu hv
  have hsol_diff : IsTrigRecurrenceSol c E (u - v) :=
    ((mem_evenTrigRecurrenceSubmodule c E (u - v)).mp hdiff).1
  have hu_even : ∀ z : ℤ, u (-z) = u z :=
    ((mem_evenTrigRecurrenceSubmodule c E u).mp hu).2
  have hv_even : ∀ z : ℤ, v (-z) = v z :=
    ((mem_evenTrigRecurrenceSubmodule c E v).mp hv).2
  have hzero := eq_zero_of_window_eq_zero hk c hc E hsol_diff (fun w hw1 hw2 ↦ by
    simp only [Pi.sub_apply]
    rcases le_or_gt 0 w with hw0 | hw0
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
      rw [hinit j (by omega), sub_self]
    · obtain ⟨j, hj⟩ := Int.eq_negSucc_of_lt_zero hw0
      have hj_eq : w = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hj_eq, hu_even ((j + 1 : ℕ) : ℤ), hv_even ((j + 1 : ℕ) : ℤ),
        hinit (j + 1) (by omega), sub_self]) m
  exact sub_eq_zero.mp hzero

/-- Boundary degeneracy of the non-negative window `{0, ..., 2k - 1}` for even `k = 2`:
with `c = ![0, 1]` and `E = 0`, the `n = 1` equation has `2n - 2 = 0`, so evaluation on
`Fin 4 → ℂ` (`{0, 1, 2, 3}`) is not injective on `trigRecurrenceSubmodule c E`. -/
theorem not_injective_eval_nat_trigRecurrenceSol_two :
    let c : Fin 2 → ℝ := ![0, 1]
    ¬ Function.Injective
      (fun (u : trigRecurrenceSubmodule c 0) (j : Fin 4) ↦ u.1 (j : ℤ)) := by
  intro c hinj
  let v : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hk : 1 ≤ 2 := by omega
  have hc : c ⟨2 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0 := by
    simp [c]
  let u : trigRecurrenceSubmodule c 0 :=
    (trigRecurrenceEquiv hk c hc 0).symm v
  have h0 : u.1 0 = 0 := by
    have h := (trigRecurrenceEquiv hk c hc 0).apply_symm_apply v
    have hj : u.1 0 = v ⟨1, by omega⟩ := congrFun h ⟨1, by omega⟩
    simpa [v] using hj
  have h1 : u.1 1 = 0 := by
    have h := (trigRecurrenceEquiv hk c hc 0).apply_symm_apply v
    have hj : u.1 1 = v ⟨2, by omega⟩ := congrFun h ⟨2, by omega⟩
    simpa [v] using hj
  have h2 : u.1 2 = 0 := by
    have h := (trigRecurrenceEquiv hk c hc 0).apply_symm_apply v
    have hj : u.1 2 = v ⟨3, by omega⟩ := congrFun h ⟨3, by omega⟩
    simpa [v] using hj
  have hm1 : u.1 (-1) = 1 := by
    have h := (trigRecurrenceEquiv hk c hc 0).apply_symm_apply v
    have hj : u.1 (-1) = v ⟨0, by omega⟩ := congrFun h ⟨0, by omega⟩
    simpa [v] using hj
  have h3 : u.1 3 = 0 := by
    have hrec := ((mem_trigRecurrenceSubmodule c 0 u.1).mp u.2) 1
    simp only [Fin.sum_univ_two, Fin.isValue, c, Matrix.cons_val_zero, Complex.ofReal_zero,
      zero_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_one, one_mul,
      zero_add, Fin.val_zero, Fin.val_one] at hrec
    have h1' : (1 : ℤ) + ((1 : ℕ) + 1 : ℤ) = 3 := rfl
    have h2' : (1 : ℤ) - ((1 : ℕ) + 1 : ℤ) = -1 := rfl
    rw [h1', h2', h1] at hrec
    have hmul : (4 : ℂ) * u.1 3 = 0 := by linear_combination -hrec
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have heq : (fun j : Fin 4 ↦ u.1 (j : ℤ)) =
      fun j : Fin 4 ↦ (0 : trigRecurrenceSubmodule c 0).1 (j : ℤ) := by
    ext j
    fin_cases j <;> simp [h0, h1, h2, h3]
  have hu0 : u = 0 := hinj heq
  have hm1_zero : u.1 (-1) = 0 := by rw [hu0]; rfl
  rw [hm1] at hm1_zero
  exact one_ne_zero hm1_zero

end LinearSolutionSpace

end CircleSchrodinger

end Papers.arxiv_2610_36031
