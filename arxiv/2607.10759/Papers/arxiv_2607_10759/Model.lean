module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Martin Moriamé, Maxime
   Lucas, Hiroya Nakao, Timoteo Carletti, "Higher-order interactions for controlling
   time-delayed Kuramoto model", arXiv:2607.10759 (v1), https://arxiv.org/abs/2607.10759v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Time-Delayed Kuramoto Model, Higher-Order Approximation, and Ott–Antonsen Dynamics

This module formalizes the dynamical models and Ott–Antonsen order-parameter equations for
globally coupled identical phase oscillators with time-delayed pairwise interactions under
mean-field feedback control, together with their delay-free higher-order and pairwise
approximations.

## Main declarations

- `KuramotoParams`: positive coupling strength `ε`, positive time delay `τ`, and nonzero
  natural frequency `ω₀`.
- `delayedKuramotoRHS`, `IsDelayedKuramotoSol`: the time-delayed Kuramoto delay-differential
  system with sinusoidal phase sensitivity and control input `u(t)`.
- `higherOrderKuramotoRHS`, `pairwiseKuramotoRHS`: the delay-free higher-order (three-body)
  and pairwise (Sakaguchi–Kuramoto) phase-lag approximations.
- `polarOrderParam`, `oaComplexRHS`, `feedbackControl`, `oaAmplitudeRHS`, `oaPhaseRHS`:
  the complex Ott–Antonsen order-parameter vector field and its polar decomposition into
  slow amplitude `R` and fast collective phase `Ψ` under `u(t) = D(R(t)) cos Ψ(t)`.
- `slowAmpFirst`, `slowAmpSecond`, `fastPhaseFirst`, `fastPhaseSecond`: the `O(ε)` and `O(ε²)`
  components of the polar Ott–Antonsen system prepared for second-order averaging.
- `defaultBenchmarkParams`, `largeDelayParams`: the two benchmark parameter regimes studied in
  the paper (`ε = 0.1`, `ω₀ = π / 2`, `τ = 2.9` and `τ = 6.8`).

## Source correspondence

- `sec:TDKmodel` (`eq:Kuramoto_time_delay_with_control`, `eq:higher-order_model_with_control`):
  `KuramotoParams`, `delayedKuramotoRHS`, `IsDelayedKuramotoSol`, `higherOrderKuramotoRHS`.
- `sec:Avedyn` (`eq:OA_with_control`, `eq:control0`, `eq:OA_with_control_R_Psi`,
  `eq:OA_with_control_R_Psi_2`): `oaComplexRHS`, `feedbackControl`, `oaAmplitudeRHS`,
  `oaPhaseRHS`, `oaComplexRHS_polar_eq`, `hasDerivAt_polarOrderParam_oa_iff`, and the slow-fast
  decomposition lemmas.
- `sec:feedbck` (`eq:pairwise_model_with_control`): `pairwiseKuramotoRHS`.
- `sec:numsim`, `app:addnum`: `defaultBenchmarkParams`, `largeDelayParams`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10759

open Complex Finset Real

/-- Physical parameters for identical globally coupled Kuramoto oscillators with time-delayed
interactions: natural frequency `ω₀ ≠ 0`, small coupling strength `ε > 0`, and delay `τ > 0`. -/
@[ext]
structure KuramotoParams where
  /-- Common natural frequency of the identical oscillators. -/
  ω₀ : ℝ
  /-- Pairwise coupling strength. -/
  ε : ℝ
  /-- Signal propagation time delay. -/
  τ : ℝ
  /-- Nonzero natural frequency required for fast-phase averaging. -/
  hω₀ : ω₀ ≠ 0
  /-- Positivity of the coupling strength. -/
  hε : 0 < ε
  /-- Positivity of the interaction time delay. -/
  hτ : 0 < τ

/-- Benchmark parameters `ε = 0.1`, `τ = 2.9`, `ω₀ = π / 2` used in the main numerical study. -/
noncomputable def defaultBenchmarkParams : KuramotoParams where
  ω₀ := Real.pi / 2
  ε := 1 / 10
  τ := 29 / 10
  hω₀ := by positivity
  hε := by norm_num
  hτ := by norm_num

/-- Larger-delay benchmark parameters `ε = 0.1`, `τ = 6.8`, `ω₀ = π / 2`. -/
noncomputable def largeDelayParams : KuramotoParams where
  ω₀ := Real.pi / 2
  ε := 1 / 10
  τ := 34 / 5
  hω₀ := by positivity
  hε := by norm_num
  hτ := by norm_num

/-- Right-hand side of the `j`-th oscillator in the globally coupled time-delayed Kuramoto model
with sinusoidal phase sensitivity and scalar control input `u(t)`. -/
noncomputable def delayedKuramotoRHS (p : KuramotoParams) (N : ℕ) (u : ℝ → ℝ)
    (θ : ℝ → Fin N → ℝ) (t : ℝ) (j : Fin N) : ℝ :=
  p.ω₀ + (p.ε / (N : ℝ)) * ∑ k ∈ univ.erase j, Real.sin (θ (t - p.τ) k - θ t j) +
    p.ε * Real.sin (θ t j) * u t

theorem delayedKuramotoRHS_def (p : KuramotoParams) (N : ℕ) (u : ℝ → ℝ)
    (θ : ℝ → Fin N → ℝ) (t : ℝ) (j : Fin N) :
    delayedKuramotoRHS p N u θ t j =
      p.ω₀ + (p.ε / (N : ℝ)) * ∑ k ∈ univ.erase j, Real.sin (θ (t - p.τ) k - θ t j) +
        p.ε * Real.sin (θ t j) * u t :=
  rfl

/-- A differentiable trajectory `θ : ℝ → Fin N → ℝ` solves the time-delayed Kuramoto system
with control input `u` if each phase derivative equals `delayedKuramotoRHS` at all times. -/
def IsDelayedKuramotoSol (p : KuramotoParams) (N : ℕ) (u : ℝ → ℝ)
    (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (j : Fin N), HasDerivAt (fun s ↦ θ s j) (delayedKuramotoRHS p N u θ t j) t

theorem isDelayedKuramotoSol_iff (p : KuramotoParams) (N : ℕ) (u : ℝ → ℝ)
    (θ : ℝ → Fin N → ℝ) :
    IsDelayedKuramotoSol p N u θ ↔
      ∀ (t : ℝ) (j : Fin N), HasDerivAt (fun s ↦ θ s j) (delayedKuramotoRHS p N u θ t j) t :=
  Iff.rfl

/-- Right-hand side of the delay-free higher-order approximation of the time-delayed Kuramoto
model retaining pairwise phase-lag terms and `O(ε² τ)` three-body interactions. -/
noncomputable def higherOrderKuramotoRHS (p : KuramotoParams) (N : ℕ) (u : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  p.ω₀ + (p.ε / (N : ℝ)) * ∑ k ∈ univ.erase j, Real.sin (θ k - θ j - p.ω₀ * p.τ) +
    (p.ε ^ 2 * p.τ / (2 * (N : ℝ) ^ 2)) *
      ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase k,
        (-Real.sin (θ l - θ j - 2 * p.ω₀ * p.τ) + Real.sin (2 * θ k - θ l - θ j)) +
    p.ε * Real.sin (θ j) * u

theorem higherOrderKuramotoRHS_def (p : KuramotoParams) (N : ℕ) (u : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    higherOrderKuramotoRHS p N u θ j =
      p.ω₀ + (p.ε / (N : ℝ)) * ∑ k ∈ univ.erase j, Real.sin (θ k - θ j - p.ω₀ * p.τ) +
        (p.ε ^ 2 * p.τ / (2 * (N : ℝ) ^ 2)) *
          ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase k,
            (-Real.sin (θ l - θ j - 2 * p.ω₀ * p.τ) + Real.sin (2 * θ k - θ l - θ j)) +
        p.ε * Real.sin (θ j) * u :=
  rfl

/-- Right-hand side of the conventional pairwise (Sakaguchi–Kuramoto) phase-lag approximation
obtained by neglecting `O(ε² τ)` higher-order interaction terms. -/
noncomputable def pairwiseKuramotoRHS (p : KuramotoParams) (N : ℕ) (u : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  p.ω₀ + (p.ε / (N : ℝ)) * ∑ k ∈ univ.erase j, Real.sin (θ k - θ j - p.ω₀ * p.τ) +
    p.ε * Real.sin (θ j) * u

theorem pairwiseKuramotoRHS_def (p : KuramotoParams) (N : ℕ) (u : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    pairwiseKuramotoRHS p N u θ j =
      p.ω₀ + (p.ε / (N : ℝ)) * ∑ k ∈ univ.erase j, Real.sin (θ k - θ j - p.ω₀ * p.τ) +
        p.ε * Real.sin (θ j) * u :=
  rfl

/-- Difference between the higher-order and pairwise delay-free oscillator vector fields isolates
the `O(ε² τ)` three-body interaction sum. -/
theorem higherOrderKuramotoRHS_sub_pairwiseKuramotoRHS (p : KuramotoParams) (N : ℕ)
    (u : ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    higherOrderKuramotoRHS p N u θ j - pairwiseKuramotoRHS p N u θ j =
      (p.ε ^ 2 * p.τ / (2 * (N : ℝ) ^ 2)) *
        ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase k,
          (-Real.sin (θ l - θ j - 2 * p.ω₀ * p.τ) + Real.sin (2 * θ k - θ l - θ j)) := by
  rw [higherOrderKuramotoRHS_def, pairwiseKuramotoRHS_def]
  ring

/-- Uniform phase translation invariance of the uncontrolled higher-order Kuramoto vector field. -/
theorem higherOrderKuramotoRHS_add_const_zero (p : KuramotoParams) (N : ℕ)
    (θ : Fin N → ℝ) (c : ℝ) (j : Fin N) :
    higherOrderKuramotoRHS p N 0 (fun i ↦ θ i + c) j = higherOrderKuramotoRHS p N 0 θ j := by
  simp only [higherOrderKuramotoRHS_def, mul_zero, add_zero]
  have h1 : ∑ k ∈ univ.erase j, Real.sin (θ k + c - (θ j + c) - p.ω₀ * p.τ) =
      ∑ k ∈ univ.erase j, Real.sin (θ k - θ j - p.ω₀ * p.τ) :=
    Finset.sum_congr rfl fun k _ ↦ by ring_nf
  have h2 : ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase k,
        (-Real.sin (θ l + c - (θ j + c) - 2 * p.ω₀ * p.τ) +
          Real.sin (2 * (θ k + c) - (θ l + c) - (θ j + c))) =
      ∑ k ∈ univ.erase j, ∑ l ∈ univ.erase k,
        (-Real.sin (θ l - θ j - 2 * p.ω₀ * p.τ) + Real.sin (2 * θ k - θ l - θ j)) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring_nf
  rw [h1, h2]

/-- Complex order parameter in polar coordinates `z = R exp(i Ψ)`. -/
noncomputable def polarOrderParam (R Ψ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * (Ψ : ℂ))

theorem polarOrderParam_def (R Ψ : ℝ) :
    polarOrderParam R Ψ = (R : ℂ) * Complex.exp (Complex.I * (Ψ : ℂ)) :=
  rfl

@[simp]
theorem norm_polarOrderParam {R : ℝ} (hR : 0 ≤ R) (Ψ : ℝ) :
    ‖polarOrderParam R Ψ‖ = R := by
  rw [polarOrderParam_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Every finite oscillator configuration has complex mean field `Dynamics.kuramotoMeanField`
represented in polar form by `Dynamics.kuramotoOrderParam` and its complex argument. -/
theorem kuramotoMeanField_eq_polarOrderParam (N : ℕ) (θ : Fin N → ℝ) :
    Dynamics.kuramotoMeanField N θ =
      polarOrderParam (Dynamics.kuramotoOrderParam N θ)
        (Complex.arg (Dynamics.kuramotoMeanField N θ)) := by
  rw [polarOrderParam_def, Dynamics.kuramotoOrderParam_def,
    mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

/-- Right-hand side of the Ott–Antonsen complex order-parameter ODE in the homogeneous
Lorentzian limit `γ → 0⁺` under control input `u`. -/
noncomputable def oaComplexRHS (p : KuramotoParams) (u : ℝ) (z : ℂ) : ℂ :=
  (Complex.I * (p.ω₀ : ℂ) +
      ((p.ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
      ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
      (((p.ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
          ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
          ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ)) * ((Complex.normSq z : ℝ) : ℂ) -
      ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ 2) * z +
    ((p.ε / 2 * u : ℝ) : ℂ) * (z ^ 2 - 1)

theorem oaComplexRHS_def (p : KuramotoParams) (u : ℝ) (z : ℂ) :
    oaComplexRHS p u z =
      (Complex.I * (p.ω₀ : ℂ) +
          ((p.ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
          ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
          (((p.ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
              ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
              ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ)) * ((Complex.normSq z : ℝ) : ℂ) -
          ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) * ((Complex.normSq z : ℝ) : ℂ) ^ 2) * z +
        ((p.ε / 2 * u : ℝ) : ℂ) * (z ^ 2 - 1) :=
  rfl

/-- Mean-field feedback control law `u = D(R) cos Ψ` modulated by the collective phase `Ψ`. -/
noncomputable def feedbackControl (D : ℝ → ℝ) (R Ψ : ℝ) : ℝ :=
  D R * Real.cos Ψ

theorem feedbackControl_def (D : ℝ → ℝ) (R Ψ : ℝ) :
    feedbackControl D R Ψ = D R * Real.cos Ψ :=
  rfl

/-- Radial Ott–Antonsen evolution equation `dR/dt` under mean-field feedback `u = D(R) cos Ψ`. -/
noncomputable def oaAmplitudeRHS (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) : ℝ :=
  ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) * R -
    ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.τ * p.ε ^ 2 / 4 -
      (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) * R ^ 3 -
    (p.τ * p.ε ^ 2 / 4) * R ^ 5 +
    (p.ε / 2) * D R * (R ^ 2 - 1) * Real.cos Ψ ^ 2

theorem oaAmplitudeRHS_def (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) :
    oaAmplitudeRHS p D R Ψ =
      ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
          (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) * R -
        ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.τ * p.ε ^ 2 / 4 -
          (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) * R ^ 3 -
        (p.τ * p.ε ^ 2 / 4) * R ^ 5 +
        (p.ε / 2) * D R * (R ^ 2 - 1) * Real.cos Ψ ^ 2 :=
  rfl

/-- Angular Ott–Antonsen evolution equation `dΨ/dt` for `R ≠ 0` under `u = D(R) cos Ψ`. -/
noncomputable def oaPhaseRHS (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) : ℝ :=
  p.ω₀ - (p.ε / 2) * Real.sin (p.ω₀ * p.τ) + (p.τ * p.ε ^ 2 / 4) * Real.sin (2 * p.ω₀ * p.τ) -
    ((p.ε / 2) * Real.sin (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.sin (2 * p.ω₀ * p.τ)) * R ^ 2 +
    (p.ε / (2 * R)) * D R * (R ^ 2 + 1) * Real.sin Ψ * Real.cos Ψ

theorem oaPhaseRHS_def (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) :
    oaPhaseRHS p D R Ψ =
      p.ω₀ - (p.ε / 2) * Real.sin (p.ω₀ * p.τ) +
          (p.τ * p.ε ^ 2 / 4) * Real.sin (2 * p.ω₀ * p.τ) -
        ((p.ε / 2) * Real.sin (p.ω₀ * p.τ) -
          (p.τ * p.ε ^ 2 / 4) * Real.sin (2 * p.ω₀ * p.τ)) * R ^ 2 +
        (p.ε / (2 * R)) * D R * (R ^ 2 + 1) * Real.sin Ψ * Real.cos Ψ :=
  rfl

private lemma normSq_polarOrderParam (R Ψ : ℝ) :
    Complex.normSq (polarOrderParam R Ψ) = R ^ 2 := by
  rw [polarOrderParam_def, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, sq]

/-- Exact polar decomposition of the complex Ott–Antonsen vector field `oaComplexRHS` along
`z = R exp(i Ψ)` for `R ≠ 0` under mean-field feedback control `u = D(R) cos Ψ`. -/
theorem oaComplexRHS_polar_eq (p : KuramotoParams) (D : ℝ → ℝ) {R : ℝ} (hR : R ≠ 0) (Ψ : ℝ) :
    oaComplexRHS p (feedbackControl D R Ψ) (polarOrderParam R Ψ) =
      ((oaAmplitudeRHS p D R Ψ : ℂ) + Complex.I * (R : ℂ) * (oaPhaseRHS p D R Ψ : ℂ)) *
        Complex.exp (Complex.I * (Ψ : ℂ)) := by
  have hexp_inv : Complex.exp (Complex.I * (Ψ : ℂ)) * Complex.exp (-Complex.I * (Ψ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  suffices hdiv :
      oaComplexRHS p (feedbackControl D R Ψ) (polarOrderParam R Ψ) *
        Complex.exp (-Complex.I * (Ψ : ℂ)) =
        (oaAmplitudeRHS p D R Ψ : ℂ) + Complex.I * (R : ℂ) * (oaPhaseRHS p D R Ψ : ℂ) by
    calc oaComplexRHS p (feedbackControl D R Ψ) (polarOrderParam R Ψ)
      _ = (oaComplexRHS p (feedbackControl D R Ψ) (polarOrderParam R Ψ) *
            Complex.exp (-Complex.I * (Ψ : ℂ))) * Complex.exp (Complex.I * (Ψ : ℂ)) := by
            rw [mul_assoc, mul_comm (Complex.exp (-Complex.I * (Ψ : ℂ))), hexp_inv, mul_one]
      _ = ((oaAmplitudeRHS p D R Ψ : ℂ) + Complex.I * (R : ℂ) * (oaPhaseRHS p D R Ψ : ℂ)) *
            Complex.exp (Complex.I * (Ψ : ℂ)) := by rw [hdiv]
  rw [oaComplexRHS_def, normSq_polarOrderParam, polarOrderParam_def, feedbackControl_def]
  have hmain :
      ((Complex.I * (p.ω₀ : ℂ) +
            ((p.ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
            ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
            (((p.ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
                ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
                ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ)) * ((R ^ 2 : ℝ) : ℂ) -
            ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) * ((R ^ 2 : ℝ) : ℂ) ^ 2) *
          ((R : ℂ) * Complex.exp (Complex.I * (Ψ : ℂ))) +
        ((p.ε / 2 * (D R * Real.cos Ψ) : ℝ) : ℂ) *
          (((R : ℂ) * Complex.exp (Complex.I * (Ψ : ℂ))) ^ 2 - 1)) *
        Complex.exp (-Complex.I * (Ψ : ℂ)) =
      (Complex.I * (p.ω₀ : ℂ) +
          ((p.ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
          ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
          (((p.ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
              ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
              ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ)) * ((R ^ 2 : ℝ) : ℂ) -
          ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) * ((R ^ 2 : ℝ) : ℂ) ^ 2) * (R : ℂ) +
        ((p.ε / 2 * (D R * Real.cos Ψ) : ℝ) : ℂ) *
          (((R ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Ψ : ℂ)) -
            Complex.exp (-Complex.I * (Ψ : ℂ))) := by
    calc _
      _ = (Complex.I * (p.ω₀ : ℂ) +
            ((p.ε / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
            ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
            (((p.ε / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((p.ω₀ * p.τ : ℝ) : ℂ)) -
                ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((2 * p.ω₀ * p.τ : ℝ) : ℂ)) -
                ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ)) * ((R ^ 2 : ℝ) : ℂ) -
            ((p.τ * p.ε ^ 2 / 4 : ℝ) : ℂ) * ((R ^ 2 : ℝ) : ℂ) ^ 2) * (R : ℂ) *
          (Complex.exp (Complex.I * (Ψ : ℂ)) * Complex.exp (-Complex.I * (Ψ : ℂ))) +
        ((p.ε / 2 * (D R * Real.cos Ψ) : ℝ) : ℂ) *
          (((R ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Ψ : ℂ)) *
              (Complex.exp (Complex.I * (Ψ : ℂ)) * Complex.exp (-Complex.I * (Ψ : ℂ))) -
            Complex.exp (-Complex.I * (Ψ : ℂ))) := by push_cast; ring
      _ = _ := by rw [hexp_inv, mul_one, mul_one]
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  rw [hmain, oaAmplitudeRHS_def, oaPhaseRHS_def]
  push_cast
  simp only [mul_comm Complex.I, show ∀ z : ℂ, -Complex.I * z = -z * Complex.I by intro z; ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  field_simp [hR_c]
  ring_nf

/-- Derivative of the polar curve `t ↦ R(t) exp(i Ψ(t))` in terms of `dR/dt` and `dΨ/dt`. -/
theorem hasDerivAt_polarOrderParam {R Ψ : ℝ → ℝ} {R' Ψ' t : ℝ}
    (hR : HasDerivAt R R' t) (hΨ : HasDerivAt Ψ Ψ' t) :
    HasDerivAt (fun s ↦ polarOrderParam (R s) (Ψ s))
      (((R' : ℂ) + Complex.I * (R t : ℂ) * (Ψ' : ℂ)) * Complex.exp (Complex.I * (Ψ t : ℂ))) t := by
  have hRc : HasDerivAt (fun s ↦ (R s : ℂ)) (R' : ℂ) t := hR.ofReal_comp
  have hΨc : HasDerivAt (fun s ↦ Complex.I * (Ψ s : ℂ)) (Complex.I * (Ψ' : ℂ)) t := by
    simpa using hΨ.ofReal_comp.const_mul Complex.I
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (Ψ s : ℂ)))
      (Complex.exp (Complex.I * (Ψ t : ℂ)) * (Complex.I * (Ψ' : ℂ))) t :=
    (Complex.hasDerivAt_exp _).comp t hΨc
  have hmul := hRc.mul hexp
  convert hmul using 1
  · ext s
    exact polarOrderParam_def (R s) (Ψ s)
  · ring

/-- Equivalence between the complex Ott–Antonsen ODE and the coupled polar `(R, Ψ)` ODEs
along trajectories with `R(t) ≠ 0`. -/
theorem hasDerivAt_polarOrderParam_oa_iff (p : KuramotoParams) (D : ℝ → ℝ)
    {R Ψ : ℝ → ℝ} {R' Ψ' t : ℝ} (hRt : R t ≠ 0)
    (hR : HasDerivAt R R' t) (hΨ : HasDerivAt Ψ Ψ' t) :
    HasDerivAt (fun s ↦ polarOrderParam (R s) (Ψ s))
      (oaComplexRHS p (feedbackControl D (R t) (Ψ t)) (polarOrderParam (R t) (Ψ t))) t ↔
      R' = oaAmplitudeRHS p D (R t) (Ψ t) ∧ Ψ' = oaPhaseRHS p D (R t) (Ψ t) := by
  have hpol := hasDerivAt_polarOrderParam hR hΨ
  rw [oaComplexRHS_polar_eq p D hRt (Ψ t)]
  constructor
  · intro hoa
    have heq := hpol.unique hoa
    have hexp_ne : Complex.exp (Complex.I * (Ψ t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hlin : (R' : ℂ) + Complex.I * (R t : ℂ) * (Ψ' : ℂ) =
        (oaAmplitudeRHS p D (R t) (Ψ t) : ℂ) +
          Complex.I * (R t : ℂ) * (oaPhaseRHS p D (R t) (Ψ t) : ℂ) :=
      mul_right_cancel₀ hexp_ne heq
    have hre := congrArg Complex.re hlin
    have him := congrArg Complex.im hlin
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at him
    exact ⟨by linarith, mul_left_cancel₀ hRt (by linarith)⟩
  · rintro ⟨hR', hΨ'⟩
    rwa [hR', hΨ'] at hpol

/-- First-order (`O(ε)`) slow radial vector field `F^{(1)}(R, Ψ)`. -/
noncomputable def slowAmpFirst (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) : ℝ :=
  ((1 - R ^ 2) / 2) * (Real.cos (p.ω₀ * p.τ) * R - D R * Real.cos Ψ ^ 2)

theorem slowAmpFirst_def (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) :
    slowAmpFirst p D R Ψ =
      ((1 - R ^ 2) / 2) * (Real.cos (p.ω₀ * p.τ) * R - D R * Real.cos Ψ ^ 2) :=
  rfl

/-- Second-order (`O(ε²)`) slow radial vector field `F^{(2)}(R)`. -/
noncomputable def slowAmpSecond (p : KuramotoParams) (R : ℝ) : ℝ :=
  -(p.τ / 4) * R * (1 - R ^ 2) * (Real.cos (2 * p.ω₀ * p.τ) - R ^ 2)

theorem slowAmpSecond_def (p : KuramotoParams) (R : ℝ) :
    slowAmpSecond p R = -(p.τ / 4) * R * (1 - R ^ 2) * (Real.cos (2 * p.ω₀ * p.τ) - R ^ 2) :=
  rfl

/-- First-order (`O(ε)`) fast phase vector field `G^{(1)}(R, Ψ)` for `R ≠ 0`. -/
noncomputable def fastPhaseFirst (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) : ℝ :=
  -((1 + R ^ 2) / 2) * (Real.sin (p.ω₀ * p.τ) - (D R / (2 * R)) * Real.sin (2 * Ψ))

theorem fastPhaseFirst_def (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) :
    fastPhaseFirst p D R Ψ =
      -((1 + R ^ 2) / 2) * (Real.sin (p.ω₀ * p.τ) - (D R / (2 * R)) * Real.sin (2 * Ψ)) :=
  rfl

/-- Second-order (`O(ε²)`) fast phase vector field `G^{(2)}(R)`. -/
noncomputable def fastPhaseSecond (p : KuramotoParams) (R : ℝ) : ℝ :=
  (p.τ / 4) * (1 + R ^ 2) * Real.sin (2 * p.ω₀ * p.τ)

theorem fastPhaseSecond_def (p : KuramotoParams) (R : ℝ) :
    fastPhaseSecond p R = (p.τ / 4) * (1 + R ^ 2) * Real.sin (2 * p.ω₀ * p.τ) :=
  rfl

/-- Slow-fast perturbation expansion `dR/dt = ε F^{(1)}(R, Ψ) + ε² F^{(2)}(R)`. -/
theorem oaAmplitudeRHS_eq_slowFast (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) :
    oaAmplitudeRHS p D R Ψ = p.ε * slowAmpFirst p D R Ψ + p.ε ^ 2 * slowAmpSecond p R := by
  rw [oaAmplitudeRHS_def, slowAmpFirst_def, slowAmpSecond_def]
  ring

/-- Slow-fast perturbation expansion `dΨ/dt = ω₀ + ε G^{(1)}(R, Ψ) + ε² G^{(2)}(R)`. -/
theorem oaPhaseRHS_eq_slowFast (p : KuramotoParams) (D : ℝ → ℝ) (R Ψ : ℝ) :
    oaPhaseRHS p D R Ψ = p.ω₀ + p.ε * fastPhaseFirst p D R Ψ + p.ε ^ 2 * fastPhaseSecond p R := by
  rw [oaPhaseRHS_def, fastPhaseFirst_def, fastPhaseSecond_def, Real.sin_two_mul]
  ring

end Papers.arxiv_2607_10759
