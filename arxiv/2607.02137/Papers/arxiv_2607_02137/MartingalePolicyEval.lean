/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v1),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02137.GaussianRollout
public import Papers.arxiv_2607_02137.PolicyImprovement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Martingale Policy Evaluation and Taylor/Moment Helpers for ART-RL

Discrete-time critic and actor martingale orthogonality functionals, Theorem 3(i)
(`thm_martingale_policy_eval`) from Section 5.1 of `arXiv:2607.02137v1`
(`main_v1.tex`), Gaussian conditional moment identities, and
second-order Euler Taylor remainder bounds for `IsStateTimeC1` functions.

## Main declarations

- `criticOrthogonalitySum`, `actorOrthogonalitySum`: discrete-time critic and actor martingale
  orthogonality functionals along the Gaussian rollout `rolloutState`, `rolloutControl`.
- `criticOrthogonalitySum_const_one`, `tendsto_criticExpectedReturn`, `thm_martingale_policy_eval`:
  telescoping identity, discrete-to-continuous expected return convergence, and Theorem 3(i)
  characterizing `artRlObjective` via critic orthogonality.
- `integral_centered_mul_quadratic_gaussianReal`, `actorConditionalExpectation_eq`: exact centered
  cubic Gaussian policy expectations underlying Theorem 3(ii).
- `isStateTimeC1_euler_taylor_rem`: second-order space-time Taylor remainder bound along Euler
  steps for `IsStateTimeC1` functions with Lipschitz partial derivatives.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal Topology

namespace Papers.arxiv_2607_02137

/-! ### 1. Discrete Martingale Orthogonality Functionals and Telescoping -/

section OrthogonalityDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Discrete critic martingale orthogonality functional**: expectation under
`gaussianNoiseMeasure N` of the Riemann-Stieltjes orthogonality sum testing `Vhat` against test
function `ξ` along `rolloutState`, `rolloutControl` on `[s, T]` with step `h = (T - s) / N`. -/
noncomputable def criticOrthogonalitySum (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (Vhat ξ : ℝ → H → ℝ → ℝ)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) : ℝ :=
  let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
  let ctrl := rolloutControl T f g Shat μ lam s h N y φ
  ∫ ω, ∑ k : Fin N, ξ (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 *
    (Vhat (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
      Vhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
      (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
        γ * ctrl k.1 ω) * h) ∂(gaussianNoiseMeasure N)

lemma criticOrthogonalitySum_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (Vhat ξ : ℝ → H → ℝ → ℝ) :
    criticOrthogonalitySum T f g Shat γ μ lam Vhat ξ = fun (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
      let ctrl := rolloutControl T f g Shat μ lam s h N y φ
      ∫ ω, ∑ k : Fin N, ξ (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 *
        (Vhat (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
          Vhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h) ∂(gaussianNoiseMeasure N) := by rfl

lemma criticOrthogonalitySum_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (Vhat ξ : ℝ → H → ℝ → ℝ)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) :
    criticOrthogonalitySum T f g Shat γ μ lam Vhat ξ s N y φ =
      let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
      let ctrl := rolloutControl T f g Shat μ lam s h N y φ
      ∫ ω, ∑ k : Fin N, ξ (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 *
        (Vhat (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
          Vhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h) ∂(gaussianNoiseMeasure N) := by rfl

/-- **Discrete actor martingale orthogonality functional**: expectation under
`gaussianNoiseMeasure N` of the policy-gradient orthogonality sum testing candidate mean `μhat`
and critic `J` against test function `η` along `rolloutState`, `rolloutControl`. -/
noncomputable def actorOrthogonalitySum (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μhat : ℝ → H → ℝ → ℝ) (lam : ℝ) (J η : ℝ → H → ℝ → ℝ)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) : ℝ :=
  let h := (T - s) / N; let st := rolloutState T f g Shat μhat lam s h N y φ
  let ctrl := rolloutControl T f g Shat μhat lam s h N y φ
  ∫ ω, ∑ k : Fin N, η (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 *
    (ctrl k.1 ω - μhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) *
    (J (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
      J (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
      (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
        γ * ctrl k.1 ω) * h) ∂(gaussianNoiseMeasure N)

lemma actorOrthogonalitySum_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μhat : ℝ → H → ℝ → ℝ) (lam : ℝ) (J η : ℝ → H → ℝ → ℝ) :
    actorOrthogonalitySum T f g Shat γ μhat lam J η = fun (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μhat lam s h N y φ
      let ctrl := rolloutControl T f g Shat μhat lam s h N y φ
      ∫ ω, ∑ k : Fin N, η (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 *
        (ctrl k.1 ω - μhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) *
        (J (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
          J (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h) ∂(gaussianNoiseMeasure N) := by rfl

lemma actorOrthogonalitySum_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μhat : ℝ → H → ℝ → ℝ) (lam : ℝ) (J η : ℝ → H → ℝ → ℝ)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) :
    actorOrthogonalitySum T f g Shat γ μhat lam J η s N y φ =
      let h := (T - s) / N; let st := rolloutState T f g Shat μhat lam s h N y φ
      let ctrl := rolloutControl T f g Shat μhat lam s h N y φ
      ∫ ω, ∑ k : Fin N, η (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 *
        (ctrl k.1 ω - μhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) *
        (J (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
          J (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h) ∂(gaussianNoiseMeasure N) := by rfl

/-- When the step size is zero (`h = 0`), `rolloutState` remains constant at `(y, φ)`. -/
lemma rolloutState_step_zero {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam s : ℝ} {N : ℕ} {y : H} {φ : ℝ} (k : ℕ) (ω : Fin N → ℝ) :
    rolloutState T f g Shat μ lam s 0 N y φ k ω = (y, φ) := by
  induction k with
  | zero => exact rolloutState_zero T f g Shat μ lam s 0 N y φ ω
  | succ k ih => rw [rolloutState_succ, ih, rolloutStep_apply]; simp [zero_smul]

/-- When `ξ ≡ 1`, `N ≥ 1`, and `Vhat T x ψ = (γ + lam) * T`, the critic orthogonality sum
telescopes to `(γ + lam) * T - Vhat s y φ` minus the expected discrete running cost. -/
theorem criticOrthogonalitySum_const_one {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ : ℝ → H → ℝ → ℝ} {lam : ℝ} {Vhat : ℝ → H → ℝ → ℝ} {s : ℝ} {N : ℕ}
    {y : H} {φ : ℝ} (hN : 1 ≤ N) (hV_term : ∀ (x : H) (ψ : ℝ), Vhat T x ψ = (γ + lam) * T)
    (hint : Integrable (fun ω ↦ ∑ k : Fin N,
      (‖eulerErrorCoeff T f g Shat
          (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).1
          (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).2‖ *
        rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω ^ 2 +
        γ * rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω) *
      ((T - s) / N)) (gaussianNoiseMeasure N)) :
    criticOrthogonalitySum T f g Shat γ μ lam Vhat (fun _ _ _ ↦ 1) s N y φ =
      (γ + lam) * T - Vhat s y φ - ∫ ω, ∑ k : Fin N,
        (‖eulerErrorCoeff T f g Shat
            (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).1
            (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).2‖ *
          rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω ^ 2 +
          γ * rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω) *
        ((T - s) / N) ∂(gaussianNoiseMeasure N) := by
  let h : ℝ := (T - s) / N
  have hT_eq : s + (N : ℝ) * h = T := by
    dsimp only [h]; rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne']; ring
  rw [criticOrthogonalitySum_apply]; dsimp only
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
    ((integral_sub (integrable_const _) hint).trans
      (by rw [integral_const, probReal_univ, one_smul]))
  let Vseq : ℕ → ℝ := fun k ↦ Vhat (s + (k : ℝ) * h)
    (rolloutState T f g Shat μ lam s h N y φ k ω).1
    (rolloutState T f g Shat μ lam s h N y φ k ω).2
  simp_rw [one_mul]; rw [Finset.sum_sub_distrib,
    show (∑ k : Fin N, _) = ∑ k : Fin N, (Vseq (k.1 + 1) - Vseq k.1) from rfl,
    Fin.sum_univ_eq_sum_range (fun k ↦ Vseq (k + 1) - Vseq k), Finset.sum_range_sub]
  simp only [Vseq, Nat.cast_zero, zero_mul, add_zero, rolloutState_zero, hT_eq, hV_term]

end OrthogonalityDefs

/-! ### 2. Gaussian Moments and Space-Time Taylor Remainder Helpers -/

section MomentHelpers

/-- Exact centered polynomial expectation under `gaussianReal m v`:
`∫ θ, (θ - m) * (a + b * θ - q * θ^2) ∂gaussianReal m v = v * (b - 2 * q * m)`. -/
theorem integral_centered_mul_quadratic_gaussianReal (m : ℝ) (v : ℝ≥0) (a b q : ℝ) :
    ∫ θ : ℝ, (θ - m) * (a + b * θ - q * θ ^ 2) ∂(gaussianReal m v) =
      (v : ℝ) * (b - 2 * q * m) := by
  have hint := TauCeti.integrable_pow_gaussianReal m v
  have hint1 : Integrable (fun θ : ℝ ↦ θ) (gaussianReal m v) := by simpa using hint 1
  have h1 : Integrable (fun θ : ℝ ↦ θ - m) (gaussianReal m v) := hint1.sub (integrable_const m)
  have h2a : Integrable (fun θ : ℝ ↦ θ ^ 2 - 2 * m * θ) (gaussianReal m v) :=
    (hint 2).sub (hint1.const_mul (2 * m))
  have h2 : Integrable (fun θ : ℝ ↦ (θ - m) ^ 2) (gaussianReal m v) :=
    (h2a.add (integrable_const (m ^ 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
  have h3 : Integrable (fun θ : ℝ ↦ (θ - m) ^ 3) (gaussianReal m v) :=
    ((((hint 3).sub ((hint 2).const_mul (3 * m))).add (hint1.const_mul (3 * m ^ 2))).sub
      (integrable_const (m ^ 3))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hm1 : ∫ θ : ℝ, (θ - m) ∂(gaussianReal m v) = 0 := by
    rw [integral_sub hint1 (integrable_const m), integral_id_gaussianReal, integral_const,
      probReal_univ, one_smul, sub_self]
  have hm2 : ∫ θ : ℝ, (θ - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ show
        (_ : ℝ) ^ 2 = _ ^ 2 - 2 * m * _ + m ^ 2 by ring),
      integral_add h2a (integrable_const _), integral_sub (hint 2) (hint1.const_mul _),
      integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal, integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul]; ring
  have hm3 : ∫ θ : ℝ, (θ - m) ^ 3 ∂(gaussianReal m v) = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 1
  have ht1 := h1.const_mul (a + b * m - q * m ^ 2); have ht2 := h2.const_mul (b - 2 * q * m)
  have ht3 := h3.const_mul (-q)
  have heq123 : ∫ θ : ℝ, ((a + b * m - q * m ^ 2) * (θ - m) +
        (b - 2 * q * m) * (θ - m) ^ 2 + -q * (θ - m) ^ 3) ∂(gaussianReal m v) =
      (∫ θ : ℝ, ((a + b * m - q * m ^ 2) * (θ - m) +
        (b - 2 * q * m) * (θ - m) ^ 2) ∂(gaussianReal m v)) +
      ∫ θ : ℝ, (-q * (θ - m) ^ 3) ∂(gaussianReal m v) :=
    integral_add (f := fun θ ↦ (a + b * m - q * m ^ 2) * (θ - m) +
        (b - 2 * q * m) * (θ - m) ^ 2) (g := fun θ ↦ -q * (θ - m) ^ 3) (ht1.add ht2) ht3
  have heq12 : ∫ θ : ℝ, ((a + b * m - q * m ^ 2) * (θ - m) +
        (b - 2 * q * m) * (θ - m) ^ 2) ∂(gaussianReal m v) =
      (∫ θ : ℝ, (a + b * m - q * m ^ 2) * (θ - m) ∂(gaussianReal m v)) +
      ∫ θ : ℝ, (b - 2 * q * m) * (θ - m) ^ 2 ∂(gaussianReal m v) :=
    integral_add (f := fun θ ↦ (a + b * m - q * m ^ 2) * (θ - m))
      (g := fun θ ↦ (b - 2 * q * m) * (θ - m) ^ 2) ht1 ht2
  rw [integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ show
      (θ - m) * (a + b * θ - q * θ ^ 2) = (a + b * m - q * m ^ 2) * (θ - m) +
        (b - 2 * q * m) * (θ - m) ^ 2 + -q * (θ - m) ^ 3 by ring),
    heq123, heq12, integral_const_mul, integral_const_mul, integral_const_mul, hm1, hm2, hm3]; ring

/-- **Instantaneous actor conditional expectation identity**: under `gaussianPolicy` when
`0 ≤ lam`, centering the policy increment `θ - μhat` against the quadratic Feynman-Kac PDE
drift leaves `(lam / ‖Q‖) * (⟨∇ₓ vbar, F⟩ + ∂_ψ vbar - γ - 2 * ‖Q‖ * μhat)`. -/
theorem actorConditionalExpectation_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ) (μhat : ℝ → H → ℝ → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (vbar : ℝ → H → ℝ → ℝ) (t : ℝ) (x : H) (ψ : ℝ) :
    ∫ θ : ℝ, (θ - μhat t x ψ) *
        (deriv (fun τ ↦ vbar τ x ψ) t + lam +
          (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
            deriv (fun ψ' ↦ vbar t x ψ') ψ - γ) * θ -
          ‖eulerErrorCoeff T f g Shat x ψ‖ * θ ^ 2)
        ∂(gaussianPolicy T f g Shat μhat lam t x ψ) =
      (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) *
        (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
          deriv (fun ψ' ↦ vbar t x ψ') ψ - γ -
          2 * ‖eulerErrorCoeff T f g Shat x ψ‖ * μhat t x ψ) := by
  rw [gaussianPolicy_apply, integral_centered_mul_quadratic_gaussianReal,
    Real.coe_toNNReal _ (div_nonneg hlam (norm_nonneg _))]

private lemma mp_eval_noise {N : ℕ} (i : Fin N) :
    MeasurePreserving (Function.eval i) (gaussianNoiseMeasure N) (gaussianReal 0 1) := by
  rw [gaussianNoiseMeasure_def]; exact measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i

/-- Every polynomial power of a single standard normal noise coordinate is integrable under
`gaussianNoiseMeasure N`. -/
lemma integrable_pow_gaussianNoise {N : ℕ} (i : Fin N) (p : ℕ) :
    Integrable (fun ω : Fin N → ℝ ↦ ω i ^ p) (gaussianNoiseMeasure N) :=
  (mp_eval_noise i).integrable_comp_of_integrable (TauCeti.integrable_pow_gaussianReal 0 1 p)

/-- The `p`-th moment of coordinate `i` under `gaussianNoiseMeasure N` equals the `p`-th moment of
`gaussianReal 0 1`. -/
lemma integral_coord_pow_gaussianNoise {N : ℕ} (i : Fin N) (p : ℕ) :
    ∫ ω : Fin N → ℝ, ω i ^ p ∂(gaussianNoiseMeasure N) = ∫ x : ℝ, x ^ p ∂(gaussianReal 0 1) :=
  ((integral_map (measurable_pi_apply i).aemeasurable <| by
    rw [(mp_eval_noise i).map_eq]; exact (measurable_id.pow_const p).aestronglyMeasurable).symm
  ).trans (by rw [(mp_eval_noise i).map_eq]; rfl)

/-- The second moment of any coordinate `i` under `gaussianNoiseMeasure N` equals `1`. -/
lemma integral_coord_sq_gaussianNoise {N : ℕ} (i : Fin N) :
    ∫ ω : Fin N → ℝ, ω i ^ 2 ∂(gaussianNoiseMeasure N) = 1 := by
  rw [integral_coord_pow_gaussianNoise i 2, TauCeti.Probability.integral_sq_gaussianReal]; norm_num

end MomentHelpers

section TaylorAndLipHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Adding a linear time drift `c * t` preserves `IsStateTimeC1 s₀ T` and shifts `∂ₜ Φ` by `c`. -/
lemma isStateTimeC1_add_mul_fst {s₀ T c : ℝ} {Φ : ℝ → H → ℝ → ℝ} (hΦ : IsStateTimeC1 s₀ T Φ) :
    IsStateTimeC1 s₀ T (fun t x ψ ↦ Φ t x ψ + c * t) ∧
      (∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
        deriv (fun τ ↦ Φ τ x ψ + c * τ) t = deriv (fun τ ↦ Φ τ x ψ) t + c) := by
  rw [isStateTimeC1_iff] at hΦ ⊢; obtain ⟨hc, hdt, hgrad, hdψ, hdiff⟩ := hΦ
  have hdt_eq : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
      deriv (fun τ ↦ Φ τ x ψ + c * τ) t = deriv (fun τ ↦ Φ τ x ψ) t + c := fun t ht x ψ ↦ by
    have hd : DifferentiableAt ℝ (fun τ ↦ Φ τ x ψ) t := by
      simpa only [Function.comp_def, id_eq] using ((hdiff t ht x ψ).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk
          (hasDerivAt_const t ψ)))).differentiableAt
    exact ((hd.hasDerivAt.add ((hasDerivAt_id t).const_mul c)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv.trans (by simp)
  refine ⟨⟨hc.add (continuousOn_fst.const_smul c),
    (hdt.add (continuousOn_const (c := c))).congr fun p hp ↦ hdt_eq p.1 hp.1 p.2.1 p.2.2,
    hgrad.congr fun _ _ ↦ by simp only [gradient, fderiv_add_const],
    hdψ.congr fun _ _ ↦ by simp only [deriv_add_const],
    fun t ht x ψ ↦ (hdiff t ht x ψ).add (differentiableAt_fst.const_mul c)⟩, hdt_eq⟩

/-- **Second-order space-time Taylor remainder along Euler transitions**: if `Φ` is
`IsStateTimeC1 s₀ T` with globally Lipschitz partial derivatives on `Icc s₀ T × H × ℝ`, then for
any `t, t + h ∈ Icc s₀ T` (`0 ≤ h`) and bounded drift vector `‖v‖ ≤ M_F`, the linear Euler
Taylor remainder is bounded by `C * h^2 * (1 + θ^2)` uniformly in `(t, x, ψ, v, θ)`. -/
theorem isStateTimeC1_euler_taylor_rem {s₀ T L_t L_x L_ψ M_F : ℝ} {Φ : ℝ → H → ℝ → ℝ}
    (hΦ : IsStateTimeC1 s₀ T Φ)
    (hΦ_dt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ Φ τ x₁ ψ₁) t₁ - deriv (fun τ ↦ Φ τ x₂ ψ₂) t₂| ≤
        L_t * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hΦ_dx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ Φ t₁ y ψ₁) x₁ - gradient (fun y ↦ Φ t₂ y ψ₂) x₂‖ ≤
        L_x * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hΦ_dψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ Φ t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ Φ t₂ x₂ ψ') ψ₂| ≤
        L_ψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hM_F : 0 ≤ M_F) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {t h : ℝ} {x v : H} {ψ θ : ℝ},
        t ∈ Icc s₀ T → t + h ∈ Icc s₀ T → 0 ≤ h → ‖v‖ ≤ M_F →
        |Φ (t + h) (x + h • (θ • v)) (ψ + h * θ) - Φ t x ψ -
          h * (deriv (fun τ ↦ Φ τ x ψ) t +
            inner ℝ (gradient (fun y ↦ Φ t y ψ) x) (θ • v) +
            deriv (fun ψ' ↦ Φ t x ψ') ψ * θ)| ≤
          C * h ^ 2 * (1 + θ ^ 2) := by
  rcases le_or_gt s₀ T with hsT | hsT
  · have hm0 := left_mem_Icc.mpr hsT
    have hL_t : 0 ≤ L_t := by simpa using (abs_nonneg _).trans (hΦ_dt_lip s₀ hm0 s₀ hm0 0 0 0 1)
    have hL_x : 0 ≤ L_x := by simpa using (norm_nonneg _).trans (hΦ_dx_lip s₀ hm0 s₀ hm0 0 0 0 1)
    have hL_ψ : 0 ≤ L_ψ := by simpa using (abs_nonneg _).trans (hΦ_dψ_lip s₀ hm0 s₀ hm0 0 0 0 1)
    refine ⟨(L_t + L_x * M_F + L_ψ) * (2 * M_F + 3), by positivity, fun ht hth hh hv ↦ ?_⟩
    rename_i t h x v ψ θ; obtain ⟨h_cont, h_dt, h_dx, h_dψ, h_diff⟩ := isStateTimeC1_iff.mp hΦ
    let pt := fun τ : ℝ ↦ t + τ * h; let px := fun τ : ℝ ↦ x + τ • (h • (θ • v))
    let pψ := fun τ : ℝ ↦ ψ + τ * (h * θ); let p : ℝ → ℝ × H × ℝ := fun τ ↦ (pt τ, px τ, pψ τ)
    let g' : ℝ → ℝ := fun τ ↦ h * (deriv (fun τ' ↦ Φ τ' (px τ) (pψ τ)) (pt τ) +
      inner ℝ (gradient (fun y ↦ Φ (pt τ) y (pψ τ)) (px τ)) (θ • v) +
      deriv (fun ψ' ↦ Φ (pt τ) (px τ) ψ') (pψ τ) * θ)
    have hp_mem : ∀ τ ∈ Icc (0 : ℝ) 1, pt τ ∈ Icc s₀ T := fun τ hτ ↦
      ⟨ht.1.trans (le_add_of_nonneg_right (mul_nonneg hτ.1 hh)),
        by dsimp only [pt]; linarith [mul_le_of_le_one_left hh hτ.2, hth.2]⟩
    have hp_cont : Continuous p :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))
    have hp_map : MapsTo p (Icc (0 : ℝ) 1) (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) :=
      fun τ hτ ↦ ⟨hp_mem τ hτ, trivial, trivial⟩
    have hg'_cont : ContinuousOn g' (Icc (0 : ℝ) 1) := continuousOn_const.mul
      (((h_dt.comp hp_cont.continuousOn hp_map).add ((h_dx.comp hp_cont.continuousOn hp_map).inner
        continuousOn_const)).add ((h_dψ.comp hp_cont.continuousOn hp_map).mul continuousOn_const))
    have hftc : Φ (pt 1) (px 1) (pψ 1) - Φ (pt 0) (px 0) (pψ 0) = ∫ τ in (0 : ℝ)..1, g' τ := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (h_cont.comp hp_cont.continuousOn hp_map) (fun τ hτ ↦ ?_)
        (hg'_cont.intervalIntegrable_of_Icc zero_le_one)).symm
      let qx := fun u : ℝ ↦ x + (u - t) • (θ • v); let qψ := fun u : ℝ ↦ ψ + (u - t) * θ
      have hqx : ∀ τ', qx (pt τ') = px τ' := fun _ ↦ by
        dsimp only [qx, pt, px]; rw [add_sub_cancel_left, ← smul_smul]
      have hqψ : ∀ τ', qψ (pt τ') = pψ τ' := fun _ ↦ by dsimp only [qψ, pt, pψ]; ring
      have hdiff_τ := h_diff (pt τ) (hp_mem τ (Ioo_subset_Icc_self hτ)) (px τ) (pψ τ)
      rw [← hqx τ, ← hqψ τ] at hdiff_τ
      have hc := (hasDerivAt_comp_stateTime (Φ := Φ) (x := qx) (ψ := qψ) hdiff_τ
        (by simpa [qx] using ((((hasDerivAt_id' (pt τ)).sub_const t).smul_const
          (θ • v)).const_add x))
        (by simpa [qψ] using ((((hasDerivAt_id' (pt τ)).sub_const t).mul_const
          θ).const_add ψ))).comp τ
          (by simpa [pt, add_comm] using ((hasDerivAt_id' τ).mul_const h).const_add t)
      rw [Function.comp_def, show (fun u ↦ Φ (pt u) (qx (pt u)) (qψ (pt u))) =
        fun u ↦ Φ (pt u) (px u) (pψ u) from funext fun u ↦ by rw [hqx, hqψ], hqx, hqψ] at hc
      rw [Function.comp_def]; exact hc.congr_deriv (by dsimp only [g']; ring)
    have h_eq : Φ (t + h) (x + h • (θ • v)) (ψ + h * θ) - Φ t x ψ -
        h * (deriv (fun τ ↦ Φ τ x ψ) t + inner ℝ (gradient (fun y ↦ Φ t y ψ) x) (θ • v) +
          deriv (fun ψ' ↦ Φ t x ψ') ψ * θ) = ∫ τ in (0 : ℝ)..1, (g' τ - g' 0) := by
      rw [show h * (deriv (fun τ ↦ Φ τ x ψ) t + inner ℝ (gradient (fun y ↦ Φ t y ψ) x) (θ • v) +
          deriv (fun ψ' ↦ Φ t x ψ') ψ * θ) = g' 0 by simp [g', pt, px, pψ],
        show Φ (t + h) (x + h • (θ • v)) (ψ + h * θ) = Φ (pt 1) (px 1) (pψ 1) by
          simp [pt, px, pψ],
        show Φ t x ψ = Φ (pt 0) (px 0) (pψ 0) by simp [pt, px, pψ], hftc,
        intervalIntegral.integral_sub (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [h_eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun τ ↦ g' τ - g' 0)
      (C := (L_t + L_x * M_F + L_ψ) * (2 * M_F + 3) * h ^ 2 * (1 + θ ^ 2)) fun τ hτ ↦ ?_).trans
      (by simp)
    rw [uIoc_of_le zero_le_one] at hτ; have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
    let Δ := h * (1 + (M_F + 1) * |θ|)
    have h1 : |pt τ - t| ≤ h := by
      simpa [pt, abs_mul, abs_of_nonneg hh, abs_of_nonneg hτ_mem.1] using
        mul_le_of_le_one_left hh hτ_mem.2
    have h2 : ‖px τ - x‖ ≤ h * |θ| * M_F := by
      simp only [px, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh,
        abs_of_nonneg hτ_mem.1]
      exact (mul_le_mul hτ_mem.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
        (abs_nonneg _)) hh) (by positivity) zero_le_one).trans_eq (by ring)
    have h3 : |pψ τ - ψ| ≤ h * |θ| := by
      simpa [pψ, abs_mul, abs_of_nonneg hh, abs_of_nonneg hτ_mem.1, mul_assoc] using
        mul_le_of_le_one_left (mul_nonneg hh (abs_nonneg _)) hτ_mem.2
    have h_dist : |pt τ - t| + ‖px τ - x‖ + |pψ τ - ψ| ≤ Δ := by dsimp only [Δ]; linarith
    let d1 := deriv (fun τ' ↦ Φ τ' (px τ) (pψ τ)) (pt τ) - deriv (fun τ' ↦ Φ τ' x ψ) t
    let d2 := inner ℝ (gradient (fun y ↦ Φ (pt τ) y (pψ τ)) (px τ) -
      gradient (fun y ↦ Φ t y ψ) x) (θ • v)
    let d3 := (deriv (fun ψ' ↦ Φ (pt τ) (px τ) ψ') (pψ τ) - deriv (fun ψ' ↦ Φ t x ψ') ψ) * θ
    have hd1 : |d1| ≤ L_t * Δ := (hΦ_dt_lip _ (hp_mem τ hτ_mem) t ht _ x _ ψ).trans (by gcongr)
    have hd2 : |d2| ≤ L_x * M_F * |θ| * Δ := (abs_real_inner_le_norm _ _).trans <| by
      have hθv : ‖θ • v‖ ≤ |θ| * M_F := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      exact (mul_le_mul ((hΦ_dx_lip _ (hp_mem τ hτ_mem) t ht _ x _ ψ).trans
        (mul_le_mul_of_nonneg_left h_dist hL_x)) hθv (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hd3 : |d3| ≤ L_ψ * |θ| * Δ := (abs_mul _ _).trans_le <| (mul_le_mul_of_nonneg_right
      ((hΦ_dψ_lip _ (hp_mem τ hτ_mem) t ht _ x _ ψ).trans (mul_le_mul_of_nonneg_left h_dist hL_ψ))
      (abs_nonneg _)).trans_eq (by ring)
    have hpoly : (1 + |θ|) * (1 + (M_F + 1) * |θ|) ≤ (2 * M_F + 3) * (1 + θ ^ 2) := by
      have : |θ| ≤ 1 + θ ^ 2 := by nlinarith [sq_abs θ, sq_nonneg (|θ| - 1)]
      nlinarith [sq_abs θ, sq_nonneg θ, abs_nonneg θ]
    have hsum : L_t * Δ + L_x * M_F * |θ| * Δ + L_ψ * |θ| * Δ ≤
        (L_t + L_x * M_F + L_ψ) * ((1 + |θ|) * Δ) := by
      have : 0 ≤ Δ := by positivity
      nlinarith [mul_nonneg hL_t this, mul_nonneg (mul_nonneg hL_x hM_F) this,
        mul_nonneg hL_ψ this, abs_nonneg θ]
    rw [Real.norm_eq_abs, show g' τ - g' 0 = h * (d1 + d2 + d3) by
      dsimp only [g', d1, d2, d3, pt, px, pψ]; simp [inner_sub_left]; ring,
      abs_mul, abs_of_nonneg hh]
    calc h * |d1 + d2 + d3| ≤ h * (|d1| + |d2| + |d3|) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ h * (L_t * Δ + L_x * M_F * |θ| * Δ + L_ψ * |θ| * Δ) := by gcongr
      _ ≤ (L_t + L_x * M_F + L_ψ) * h ^ 2 * ((1 + |θ|) * (1 + (M_F + 1) * |θ|)) :=
          (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by dsimp only [Δ]; ring)
      _ ≤ (L_t + L_x * M_F + L_ψ) * (2 * M_F + 3) * h ^ 2 * (1 + θ ^ 2) :=
          (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by ring)
  · exact ⟨0, le_rfl, fun ht _ _ _ ↦ absurd (ht.1.trans ht.2) hsT.not_ge⟩

end TaylorAndLipHelpers

section MeasAndLipUtils

/-- Global Lipschitz regularity on `ℝ × H × ℝ` implies continuity. -/
lemma continuous_of_lip3 {H : Type*} [NormedAddCommGroup H] {f : ℝ × H × ℝ → ℝ} {L : ℝ}
    (hLip : ∀ p₁ p₂ : ℝ × H × ℝ,
      |f p₁ - f p₂| ≤ L * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|)) :
    Continuous f := Metric.continuous_iff.mpr fun p ε hε ↦ by
  have hpos : (0 : ℝ) < max L 1 := by positivity
  refine ⟨ε / (3 * max L 1), div_pos hε (by positivity), fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Prod.dist_eq, max_lt_iff, dist_eq_norm,
    Real.dist_eq] at hq; rw [Real.dist_eq]
  have hd : |q.1 - p.1| + ‖q.2.1 - p.2.1‖ + |q.2.2 - p.2.2| < ε / max L 1 := by
    have : 3 * (ε / (3 * max L 1)) = ε / max L 1 := by field_simp [hpos.ne']
    linarith [hq.1, hq.2.1, hq.2.2]
  exact ((hLip q p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans_lt
    ((mul_lt_mul_of_pos_left hd hpos).trans_eq (by field_simp [hpos.ne']))

/-- Global Lipschitz regularity on `H × ℝ` implies continuity. -/
lemma continuous_of_lip_state {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]
    {Φ : H → ℝ → E} {L : ℝ}
    (hLip : ∀ x₁ x₂ ψ₁ ψ₂, ‖Φ x₁ ψ₁ - Φ x₂ ψ₂‖ ≤ L * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Continuous (fun p : H × ℝ ↦ Φ p.1 p.2) := Metric.continuous_iff.mpr fun p ε hε ↦ by
  have hpos : (0 : ℝ) < max L 1 := by positivity
  refine ⟨ε / (2 * max L 1), div_pos hε (by positivity), fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hq; rw [dist_eq_norm]
  have hd : ‖q.1 - p.1‖ + |q.2 - p.2| < ε / max L 1 := by
    have : 2 * (ε / (2 * max L 1)) = ε / max L 1 := by field_simp [hpos.ne']
    linarith [hq.1, hq.2]
  exact ((hLip _ _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity))).trans_lt ((mul_lt_mul_of_pos_left hd hpos).trans_eq
      (by field_simp [hpos.ne']))

/-- Independence factorization for `A (rolloutState ... k ω) * ω k ^ p` under
`gaussianNoiseMeasure N`. -/
lemma integral_rolloutState_mul_noise_pow {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) {N k : ℕ}
    (hk : k < N) (y : H) (φ : ℝ)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * h) p.1 p.2))
    {A : H × ℝ → ℝ} {M_A : ℝ} (hA_meas : Measurable A) (hA_bd : ∀ p, |A p| ≤ M_A) (p : ℕ) :
    ∫ ω : Fin N → ℝ, A (rolloutState T f g Shat μ lam s h N y φ k ω) * ω ⟨k, hk⟩ ^ p
        ∂(gaussianNoiseMeasure N) =
      (∫ ω : Fin N → ℝ, A (rolloutState T f g Shat μ lam s h N y φ k ω)
        ∂(gaussianNoiseMeasure N)) *
      (∫ ω : Fin N → ℝ, ω ⟨k, hk⟩ ^ p ∂(gaussianNoiseMeasure N)) :=
  ((indepFun_rolloutState_noise lam s h hk y φ hF_meas hQ_meas hμ_meas).comp hA_meas
    (measurable_id.pow_const p)).integral_fun_mul_eq_mul_integral
    (Integrable.of_bound (hA_meas.comp
      (measurable_rolloutState lam s h N y φ hF_meas hQ_meas hμ_meas k)).aestronglyMeasurable
      M_A (Filter.Eventually.of_forall fun _ ↦ hA_bd _)).aestronglyMeasurable
    (integrable_pow_gaussianNoise ⟨k, hk⟩ p).aestronglyMeasurable

/-- Grid endpoints `t_k` and `t_{k+1}` on `[s, T]` lie in `[s₀, T]` whenever `s₀ ≤ s < T`. -/
lemma step_time_mem_Icc {s₀ s T : ℝ} {N : ℕ} (hs₀s : s₀ ≤ s) (hsT : s < T)
    (hN : 1 ≤ N) (k : Fin N) :
    s + (k.1 : ℝ) * ((T - s) / N) ∈ Icc s₀ T ∧
      s + ((k.1 + 1 : ℕ) : ℝ) * ((T - s) / N) ∈ Icc s₀ T := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh_pos : 0 < (T - s) / N := div_pos (sub_pos.mpr hsT) hN_pos
  have hN_mul : (N : ℝ) * ((T - s) / N) = T - s := mul_div_cancel₀ _ hN_pos.ne'
  have hk1 : ((k.1 + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr k.2
  refine ⟨⟨hs₀s.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)),
      by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.2.le) hh_pos.le]⟩,
    ⟨hs₀s.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)),
      by linarith [mul_le_mul_of_nonneg_right hk1 hh_pos.le]⟩⟩

/-- Time slice `p ↦ Φ (t, p.1, p.2)` is Borel measurable when `Φ` is `ContinuousOn` on
`Icc s₀ T ×ˢ univ ×ˢ univ` and `t ∈ Icc s₀ T`. -/
lemma measurable_slice_continuousOn {H E : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {s₀ T t : ℝ} {Φ : ℝ × H × ℝ → E}
    (hΦ : ContinuousOn Φ (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ)) (ht : t ∈ Icc s₀ T) :
    Measurable (fun p : H × ℝ ↦ Φ (t, p.1, p.2)) :=
  (continuousOn_univ.mp (hΦ.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ ↦ ⟨ht, trivial, trivial⟩)).measurable

end MeasAndLipUtils

/-! ### 3. Theorem 3(i): Martingale Characterization of Policy Evaluation -/

section Theorem3PolicyEval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] in
private lemma criticRunningCost_step_integrable_and_integral
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ} {μ : ℝ → H → ℝ → ℝ} {lam s : ℝ}
    {y : H} {φ c_Q M_Q M_μ : ℝ} (hlam : 0 ≤ lam) (hc_Q : 0 < c_Q)
    (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2)) (N : ℕ)
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * ((T - s) / N)) p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ) (k : Fin N) :
    let h : ℝ := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ k.1
    let θ := rolloutControl T f g Shat μ lam s h N y φ k.1
    Integrable (fun ω ↦ (‖eulerErrorCoeff T f g Shat (st ω).1 (st ω).2‖ * θ ω ^ 2 +
        γ * θ ω) * h) (gaussianNoiseMeasure N) ∧
      ∫ ω, (‖eulerErrorCoeff T f g Shat (st ω).1 (st ω).2‖ * θ ω ^ 2 + γ * θ ω) * h
          ∂(gaussianNoiseMeasure N) =
        ∫ ω, h * (‖eulerErrorCoeff T f g Shat (st ω).1 (st ω).2‖ *
            μ (s + (k.1 : ℝ) * h) (st ω).1 (st ω).2 ^ 2 +
          γ * μ (s + (k.1 : ℝ) * h) (st ω).1 (st ω).2 + lam) ∂(gaussianNoiseMeasure N) := by
  intro h st θ; let P := gaussianNoiseMeasure N; let tk := s + (k.1 : ℝ) * h
  let q : H × ℝ → ℝ := fun p ↦ ‖eulerErrorCoeff T f g Shat p.1 p.2‖
  let σ : H × ℝ → ℝ := fun p ↦ Real.sqrt (lam / q p)
  let A₀ : H × ℝ → ℝ := fun p ↦ h * (q p * μ tk p.1 p.2 ^ 2 + γ * μ tk p.1 p.2)
  let A₁ : H × ℝ → ℝ := fun p ↦ h * (2 * q p * μ tk p.1 p.2 * σ p + γ * σ p)
  have hM_Q : 0 ≤ M_Q := hc_Q.le.trans ((hQ_lb y φ).trans (hQ_bd y φ))
  have hM_μ : 0 ≤ M_μ := (abs_nonneg _).trans (hμ_bd 0 y φ); let M_σ := Real.sqrt (lam / c_Q)
  have hσ_bd : ∀ p, |σ p| ≤ M_σ := fun p ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).symm ▸
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlam hc_Q (hQ_lb p.1 p.2))
  have hq_m : Measurable q := continuous_norm.measurable.comp hQ_meas
  have hσ_m : Measurable σ := Real.continuous_sqrt.measurable.comp (measurable_const.div hq_m)
  have hA₀_m : Measurable A₀ := measurable_const.mul
    ((hq_m.mul ((hμ_meas k.1).pow_const 2)).add (measurable_const.mul (hμ_meas k.1)))
  have hA₁_m : Measurable A₁ := measurable_const.mul
    ((((measurable_const.mul hq_m).mul (hμ_meas k.1)).mul hσ_m).add (measurable_const.mul hσ_m))
  have hA₁_bd : ∀ p, |A₁ p| ≤ |h| * (2 * M_Q * M_μ * M_σ + |γ| * M_σ) := fun p ↦ by
    dsimp only [A₁]; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hσ_bd p) (abs_nonneg _)))))
      (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hQ_bd _ _) zero_le_two) (hμ_bd _ _ _)
      (abs_nonneg _) (mul_nonneg zero_le_two hM_Q)) (hσ_bd p) (abs_nonneg _) (by positivity)
  have hst_m := measurable_rolloutState lam s h N y φ hF_meas hQ_meas hμ_meas k.1
  have h0_int : Integrable (fun ω ↦ A₀ (st ω)) P := .of_bound
    (hA₀_m.comp hst_m).aestronglyMeasurable (|h| * (M_Q * M_μ ^ 2 + |γ| * M_μ))
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [A₀]; rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hμ_bd _ _ _) (abs_nonneg _)))))
        (abs_nonneg _)
      rw [abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hQ_bd _ _) (pow_le_pow_left₀ (abs_nonneg _) (hμ_bd _ _ _) 2)
        (sq_nonneg _) hM_Q)
  have h1_int : Integrable (fun ω ↦ A₁ (st ω) * ω ⟨k.1, k.2⟩) P :=
    ((integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 1).norm.const_mul _).mono'
      ((hA₁_m.comp hst_m).mul (measurable_pi_apply _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, pow_one]
        exact mul_le_mul_of_nonneg_right (hA₁_bd _) (abs_nonneg _))
  have h2_int : Integrable (fun ω ↦ (h * lam) * ω ⟨k.1, k.2⟩ ^ 2) P :=
    (integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 2).const_mul (h * lam)
  simp_rw [show ∀ ω : Fin N → ℝ, (‖eulerErrorCoeff T f g Shat (st ω).1 (st ω).2‖ * θ ω ^ 2 +
      γ * θ ω) * h = A₀ (st ω) + A₁ (st ω) * ω ⟨k.1, k.2⟩ + (h * lam) * ω ⟨k.1, k.2⟩ ^ 2 from
    fun ω ↦ by
      have hθ : θ ω = μ tk (st ω).1 (st ω).2 + σ (st ω) * ω ⟨k.1, k.2⟩ := by
        dsimp only [θ, st, tk, σ, q]; rw [rolloutControl_apply]; simp [k.2]
      have hσ_sq : q (st ω) * σ (st ω) ^ 2 = lam := by
        dsimp only [σ]; rw [Real.sq_sqrt (div_nonneg hlam (norm_nonneg _))]
        exact mul_div_cancel₀ _ (hc_Q.trans_le (hQ_lb _ _)).ne'
      rw [hθ]; dsimp only [A₀, A₁]; linear_combination h * ω ⟨k.1, k.2⟩ ^ 2 * hσ_sq]
  refine ⟨(h0_int.add h1_int).add h2_int, ?_⟩
  have hI1 : ∫ ω, A₁ (st ω) * ω ⟨k.1, k.2⟩ ∂P = 0 := by
    have hz1 : ∫ ω : Fin N → ℝ, ω ⟨k.1, k.2⟩ ∂(gaussianNoiseMeasure N) = 0 := by
      simpa only [pow_one] using
        (integral_coord_pow_gaussianNoise ⟨k.1, k.2⟩ 1).trans (by simp [integral_id_gaussianReal])
    simpa only [pow_one, hz1, mul_zero] using integral_rolloutState_mul_noise_pow
      (T := T) (f := f) (g := g) (Shat := Shat) (μ := μ) lam s h k.2 y φ hF_meas hQ_meas hμ_meas
      hA₁_m hA₁_bd 1
  have hI2 : ∫ ω, (h * lam) * ω ⟨k.1, k.2⟩ ^ 2 ∂P = ∫ ω, h * lam ∂P := by
    simpa only [integral_coord_sq_gaussianNoise, mul_one] using integral_rolloutState_mul_noise_pow
      (T := T) (f := f) (g := g) (Shat := Shat) (μ := μ) lam s h k.2 y φ hF_meas hQ_meas hμ_meas
      (A := fun _ ↦ h * lam) measurable_const (fun _ ↦ le_rfl) 2
  have h012 : ∫ ω, A₀ (st ω) + A₁ (st ω) * ω ⟨k.1, k.2⟩ + (h * lam) * ω ⟨k.1, k.2⟩ ^ 2 ∂P =
      (∫ ω, A₀ (st ω) + A₁ (st ω) * ω ⟨k.1, k.2⟩ ∂P) +
      ∫ ω, (h * lam) * ω ⟨k.1, k.2⟩ ^ 2 ∂P :=
    integral_add (f := fun ω ↦ A₀ (st ω) + A₁ (st ω) * ω ⟨k.1, k.2⟩)
      (g := fun ω ↦ (h * lam) * ω ⟨k.1, k.2⟩ ^ 2) (h0_int.add h1_int) h2_int
  have h0_1 : ∫ ω, A₀ (st ω) + A₁ (st ω) * ω ⟨k.1, k.2⟩ ∂P =
      (∫ ω, A₀ (st ω) ∂P) + ∫ ω, A₁ (st ω) * ω ⟨k.1, k.2⟩ ∂P :=
    integral_add (f := fun ω ↦ A₀ (st ω)) (g := fun ω ↦ A₁ (st ω) * ω ⟨k.1, k.2⟩) h0_int h1_int
  rw [h012, h0_1, hI1, add_zero, hI2, ← integral_add h0_int (integrable_const (h * lam))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only [A₀, q, tk]; ring)

/-- **Convergence of expected discrete critic return**: under `GaussianRollout` regularity
hypotheses (`0 ≤ lam`, `0 < c_Q ≤ ‖Q‖ ≤ M_Q`, Lipschitz `Q`, bounded Lipschitz `F, μ`), the
expected discrete-rollout return converges to `artRlObjective T f g Shat γ lam μ xStar ψStar s`
as `N → ∞`. -/
theorem tendsto_criticExpectedReturn {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ : ℝ → H → ℝ → ℝ} {lam s : ℝ} {y : H} {φ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t : ℝ}
    (hsT : s ≤ T) (hlam : 0 ≤ lam) (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂, |μ t x₁ ψ₁ - μ t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|) :
    Tendsto (fun N : ℕ ↦ (γ + lam) * T -
        ∫ ω, ∑ k : Fin N,
          (‖eulerErrorCoeff T f g Shat
              (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).1
              (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).2‖ *
            rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω ^ 2 +
            γ * rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω) *
          ((T - s) / N) ∂(gaussianNoiseMeasure N))
      atTop (𝓝 (artRlObjective T f g Shat γ lam μ xStar ψStar s)) := by
  rcases eq_or_lt_of_le hsT with rfl | hsT_lt; · simp [artRlObjective_apply]
  have hQ_m := (continuous_of_lip_state hQ_lip).measurable
  have hF_m := (continuous_of_lip_state hF_lip).measurable
  have hμ_m : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2) :=
    fun t ↦ (continuous_of_lip_state (hμ_lip_state t)).measurable
  have hM_Q : 0 ≤ M_Q := hc_Q.le.trans ((hQ_lb y φ).trans (hQ_bd y φ))
  have hM_μ : 0 ≤ M_μ := (abs_nonneg _).trans (hμ_bd s y φ)
  have hL_Q : 0 ≤ L_Q := by simpa using (norm_nonneg _).trans (hQ_lip (0 : H) 0 0 1)
  let G : ℝ × H × ℝ → ℝ := fun p ↦
    ‖eulerErrorCoeff T f g Shat p.2.1 p.2.2‖ * μ p.1 p.2.1 p.2.2 ^ 2 + γ * μ p.1 p.2.1 p.2.2 + lam
  have hG_bd : ∀ p, |G p| ≤ M_Q * M_μ ^ 2 + |γ| * M_μ + |lam| := fun p ↦ by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hμ_bd _ _ _) (abs_nonneg _))))) le_rfl)
    rw [abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul (hQ_bd _ _) (pow_le_pow_left₀ (abs_nonneg _) (hμ_bd _ _ _) 2)
      (sq_nonneg _) hM_Q
  have hG_lip : ∀ p₁ p₂ : ℝ × H × ℝ,
      |G p₁ - G p₂| ≤ (L_Q * M_μ ^ 2 + (2 * M_Q * M_μ + |γ|) * max L_t L_μ) *
        (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|) := fun p₁ p₂ ↦ by
    let d := |p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|
    have hμ_lip : |μ p₁.1 p₁.2.1 p₁.2.2 - μ p₂.1 p₂.2.1 p₂.2.2| ≤ max L_t L_μ * d :=
      (abs_sub_le (μ p₁.1 p₁.2.1 p₁.2.2) (μ p₂.1 p₁.2.1 p₁.2.2) _).trans <| by
        have ht := mul_le_mul_of_nonneg_right (le_max_left L_t L_μ) (abs_nonneg (p₁.1 - p₂.1))
        have hs := mul_le_mul_of_nonneg_right (le_max_right L_t L_μ)
          (add_nonneg (norm_nonneg (p₁.2.1 - p₂.2.1)) (abs_nonneg (p₁.2.2 - p₂.2.2)))
        linarith [hμ_lip_time p₁.1 p₂.1 p₁.2.1 p₁.2.2,
          hμ_lip_state p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2]
    have hq_lip : |‖eulerErrorCoeff T f g Shat p₁.2.1 p₁.2.2‖ -
        ‖eulerErrorCoeff T f g Shat p₂.2.1 p₂.2.2‖| ≤ L_Q * d :=
      (abs_norm_sub_norm_le _ _).trans ((hQ_lip _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (by dsimp only [d]; linarith [abs_nonneg (p₁.1 - p₂.1)]) hL_Q))
    rw [show G p₁ - G p₂ = (‖eulerErrorCoeff T f g Shat p₁.2.1 p₁.2.2‖ -
          ‖eulerErrorCoeff T f g Shat p₂.2.1 p₂.2.2‖) * μ p₁.1 p₁.2.1 p₁.2.2 ^ 2 +
        (‖eulerErrorCoeff T f g Shat p₂.2.1 p₂.2.2‖ *
          (μ p₁.1 p₁.2.1 p₁.2.2 + μ p₂.1 p₂.2.1 p₂.2.2) + γ) *
          (μ p₁.1 p₁.2.1 p₁.2.2 - μ p₂.1 p₂.2.1 p₂.2.2) by dsimp only [G]; ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_pow]
    have ht1 : |‖eulerErrorCoeff T f g Shat p₁.2.1 p₁.2.2‖ -
          ‖eulerErrorCoeff T f g Shat p₂.2.1 p₂.2.2‖| * |μ p₁.1 p₁.2.1 p₁.2.2| ^ 2 ≤
        L_Q * M_μ ^ 2 * d :=
      (mul_le_mul hq_lip (pow_le_pow_left₀ (abs_nonneg _) (hμ_bd _ _ _) 2) (sq_nonneg _)
        (mul_nonneg hL_Q (by dsimp only [d]; positivity))).trans_eq (by ring)
    have hfac : |‖eulerErrorCoeff T f g Shat p₂.2.1 p₂.2.2‖ *
          (μ p₁.1 p₁.2.1 p₁.2.2 + μ p₂.1 p₂.2.1 p₂.2.2) + γ| ≤ 2 * M_Q * M_μ + |γ| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact (mul_le_mul (hQ_bd _ _) ((abs_add_le _ _).trans (add_le_add (hμ_bd _ _ _)
        (hμ_bd _ _ _))) (abs_nonneg _) hM_Q).trans_eq (by ring)
    have ht2 : |‖eulerErrorCoeff T f g Shat p₂.2.1 p₂.2.2‖ *
          (μ p₁.1 p₁.2.1 p₁.2.2 + μ p₂.1 p₂.2.1 p₂.2.2) + γ| *
          |μ p₁.1 p₁.2.1 p₁.2.2 - μ p₂.1 p₂.2.1 p₂.2.2| ≤
        (2 * M_Q * M_μ + |γ|) * max L_t L_μ * d :=
      (mul_le_mul hfac hμ_lip (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hriem := tendsto_expectation_riemann_sum hsT_lt hlam hx0 hψ0 htraj hQ_m hF_bd hF_lip hμ_bd
    hμ_lip_state hμ_lip_time hc_Q hQ_lb (G := G) hG_bd hG_lip
  have hG_m : Measurable G := (continuous_of_lip3 hG_lip).measurable
  have heq_all : ∀ N : ℕ, (∫ ω, ∑ k : Fin N,
        (‖eulerErrorCoeff T f g Shat
            (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).1
            (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).2‖ *
          rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω ^ 2 +
          γ * rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω) *
        ((T - s) / N) ∂(gaussianNoiseMeasure N)) =
      ∫ ω, ∑ k : Fin N, ((T - s) / N) * G (s + (k.1 : ℝ) * ((T - s) / N),
        rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω) ∂(gaussianNoiseMeasure N) :=
    fun N ↦ by
      have hstep := fun k : Fin N ↦ criticRunningCost_step_integrable_and_integral
        (T := T) (f := f) (g := g) (Shat := Shat) (γ := γ) (μ := μ) (s := s) (y := y) (φ := φ)
        hlam hc_Q hQ_lb hQ_bd hF_m hQ_m N (fun _ ↦ hμ_m _) hμ_bd k
      rw [integral_finsetSum _ fun k _ ↦ (hstep k).1, integral_finsetSum _ fun k _ ↦ .of_bound
        ((hG_m.comp (measurable_const.prodMk (measurable_rolloutState lam s ((T - s) / N) N y φ
          hF_m hQ_m (fun _ ↦ hμ_m _) k.1))).const_mul _).aestronglyMeasurable
        (|(T - s) / N| * (M_Q * M_μ ^ 2 + |γ| * M_μ + |lam|))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hG_bd _) (abs_nonneg _))]
      refine Finset.sum_congr rfl fun k _ ↦ (hstep k).2
  have hobj_eq : (γ + lam) * T - ∫ t in s..T, G (t, xStar t, ψStar t) =
      artRlObjective T f g Shat γ lam μ xStar ψStar s := by
    rw [artRlObjective_eq_mean_form T f g Shat γ hlam μ xStar ψStar hsT_lt.le
      fun t _ ↦ norm_ne_zero_iff.mp (hc_Q.trans_le (hQ_lb _ _)).ne']
    simp_rw [show ∀ t, (-‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
        μ t (xStar t) (ψStar t) ^ 2 - γ * μ t (xStar t) (ψStar t) - lam) =
      -G (t, xStar t, ψStar t) from fun _ ↦ by dsimp only [G]; ring,
      intervalIntegral.integral_neg]; ring
  simp_rw [heq_all]; rw [← hobj_eq]; exact tendsto_const_nhds.sub hriem

/-- **Martingale policy evaluation characterization**: if `Vhat(T, x, ψ) = (γ + lam) * T` and the
critic orthogonality sum with test function `ξ ≡ 1` converges to `0` as `N → ∞`, then
`Vhat s y φ = artRlObjective T f g Shat γ lam μ xStar ψStar s`. -/
theorem thm_martingale_policy_eval {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ Vhat : ℝ → H → ℝ → ℝ} {lam s : ℝ} {y : H} {φ : ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ} {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t : ℝ}
    (hsT : s ≤ T) (hlam : 0 ≤ lam) (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂, |μ t x₁ ψ₁ - μ t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hV_term : ∀ (x : H) (ψ : ℝ), Vhat T x ψ = (γ + lam) * T)
    (horth : Tendsto (fun N : ℕ ↦
      criticOrthogonalitySum T f g Shat γ μ lam Vhat (fun _ _ _ ↦ 1) s N y φ)
      atTop (𝓝 (0 : ℝ))) :
    Vhat s y φ = artRlObjective T f g Shat γ lam μ xStar ψStar s := by
  have hev : (fun N : ℕ ↦ ((γ + lam) * T - ∫ ω, ∑ k : Fin N,
        (‖eulerErrorCoeff T f g Shat
            (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).1
            (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).2‖ *
          rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω ^ 2 +
          γ * rolloutControl T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω) *
        ((T - s) / N) ∂(gaussianNoiseMeasure N)) - Vhat s y φ) =ᶠ[atTop]
      fun N ↦ criticOrthogonalitySum T f g Shat γ μ lam Vhat (fun _ _ _ ↦ 1) s N y φ :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ by
      dsimp only; rw [criticOrthogonalitySum_const_one (T := T) (f := f) (g := g) (Shat := Shat)
        (γ := γ) (μ := μ) (lam := lam) (Vhat := Vhat) (s := s) (N := N) (y := y) (φ := φ) hN
        hV_term (integrable_finsetSum _ fun k _ ↦ (criticRunningCost_step_integrable_and_integral
          (T := T) (f := f) (g := g) (Shat := Shat) (γ := γ) (μ := μ) (s := s) (y := y) (φ := φ)
          hlam hc_Q hQ_lb hQ_bd (continuous_of_lip_state hF_lip).measurable
          (continuous_of_lip_state hQ_lip).measurable N
          (fun _ ↦ (continuous_of_lip_state (hμ_lip_state _)).measurable) hμ_bd k).1)]
      ring⟩
  linarith [tendsto_nhds_unique horth (((tendsto_criticExpectedReturn (γ := γ) hsT hlam hx0 hψ0
    htraj hc_Q hQ_lb hQ_bd hQ_lip hF_bd hF_lip hμ_bd hμ_lip_state hμ_lip_time).sub_const
    (Vhat s y φ)).congr' hev)]

end Theorem3PolicyEval

end Papers.arxiv_2607_02137

end
