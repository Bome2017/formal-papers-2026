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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_02137.Defs

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Discrete Gaussian Rollout and L² Convergence to the ART-RL Exploratory ODE

Formalizes the discrete-time stochastic rollout of an ART-RL Gaussian policy with mean
`μ(t, x, ψ)` and variance `λ / ‖Q(x, ψ)‖` on `(Fin N → ℝ, gaussianNoiseMeasure N)`, its
prefix σ-algebra measurability and step-`k` independence, finite polynomial moments and `L^p`
membership, global `L²` convergence to the exploratory ODE via `discrete_gronwall`, and
convergence of expected Riemann sums.

## Main declarations

- `gaussianNoiseMeasure`: product `N(0, 1)^{\otimes N}` probability measure on `Fin N → ℝ`.
- `rolloutStep`, `rolloutState`, `rolloutControl`: discrete stochastic Euler transition step,
  recursive state rollout, and sampled step-`k` control.
- `measurable_rolloutState_prefix`, `indepFun_rolloutState_noise`: prefix σ-algebra measurability
  and independence of step-`k` state from innovation `ω_k`.
- `integrable_rolloutState_fst_norm_pow`, `integrable_rolloutState_snd_abs_pow`,
  `integrable_rolloutState_norm_pow`, `memLp_rolloutState`: finite moments of all orders and
  `L^p` membership.
- `rolloutState_l2_error_le`: `O(h)` mean-squared convergence to `IsExploratoryTrajectory` via
  `discrete_gronwall`.
- `tendsto_expectation_riemann_sum`: convergence of expected discrete-rollout Riemann sums to the
  exploratory-trajectory integral as `N → ∞`.

## Source correspondence

Formalizes the discrete-time simulation scheme of Section 4.1 (`\eqref{eq:gaussian_policy}`,
`\eqref{eq_auxiliary_dynamics}`) and Section 5.3 (`Algorithm 1`) of
`main_v1.tex` (`arXiv:2607.02137v1`), using only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal Topology

namespace Papers.arxiv_2607_02137

/-! ### 1. Product Gaussian Noise Space and Discrete Rollout Definitions -/

section RolloutDefs

/-- Product standard Gaussian probability measure `N(0, 1)^{\otimes N}` on `Fin N → ℝ`. -/
@[expose] noncomputable def gaussianNoiseMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)

lemma gaussianNoiseMeasure_def (N : ℕ) :
    gaussianNoiseMeasure N = Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1) := rfl

instance instIsProbabilityMeasureGaussianNoiseMeasure (N : ℕ) :
    IsProbabilityMeasure (gaussianNoiseMeasure N) := by
  rw [gaussianNoiseMeasure_def]; infer_instance

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- One discrete stochastic Euler transition step under Gaussian policy `(μ, λ)` driven by
standard normal innovation `z`. -/
@[expose] noncomputable def rolloutStep (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam s h : ℝ) (k : ℕ) (state : H × ℝ) (z : ℝ) : H × ℝ :=
  let σ := Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat state.1 state.2‖)
  let θ := μ (s + (k : ℝ) * h) state.1 state.2 + σ * z
  (state.1 + h • (θ • probFlowField T f g Shat state.1 state.2), state.2 + h * θ)

lemma rolloutStep_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam s h : ℝ) (k : ℕ) :
    rolloutStep T f g Shat μ lam s h k = fun state z ↦
      let σ := Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat state.1 state.2‖)
      let θ := μ (s + (k : ℝ) * h) state.1 state.2 + σ * z
      (state.1 + h • (θ • probFlowField T f g Shat state.1 state.2), state.2 + h * θ) := rfl

@[simp]
lemma rolloutStep_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam s h : ℝ) (k : ℕ) (state : H × ℝ) (z : ℝ) :
    rolloutStep T f g Shat μ lam s h k state z =
      (state.1 + h • ((μ (s + (k : ℝ) * h) state.1 state.2 +
          Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat state.1 state.2‖) * z) •
        probFlowField T f g Shat state.1 state.2),
        state.2 + h * (μ (s + (k : ℝ) * h) state.1 state.2 +
          Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat state.1 state.2‖) * z)) := rfl

/-- Recursive discrete-time rollout `(x_k, ψ_k)` starting from `(y, φ)` at step `k` driven by
noise sequence `ω : Fin N → ℝ`. -/
@[expose] noncomputable def rolloutState (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) :
    ℕ → (Fin N → ℝ) → H × ℝ
  | 0, _ => (y, φ)
  | k + 1, ω =>
    rolloutStep T f g Shat μ lam s h k
      (rolloutState T f g Shat μ lam s h N y φ k ω)
      (if hk : k < N then ω ⟨k, hk⟩ else 0)

@[simp]
lemma rolloutState_zero (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (ω : Fin N → ℝ) :
    rolloutState T f g Shat μ lam s h N y φ 0 ω = (y, φ) := rfl

@[simp]
lemma rolloutState_succ (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ) (ω : Fin N → ℝ) :
    rolloutState T f g Shat μ lam s h N y φ (k + 1) ω =
      rolloutStep T f g Shat μ lam s h k
        (rolloutState T f g Shat μ lam s h N y φ k ω)
        (if hk : k < N then ω ⟨k, hk⟩ else 0) := rfl

/-- Step-`k` randomized rate control `θ_k` sampled from
`N(μ(t_k, x_k, ψ_k), λ / ‖Q(x_k, ψ_k)‖)`. -/
@[expose] noncomputable def rolloutControl (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ)
    (ω : Fin N → ℝ) : ℝ :=
  let st := rolloutState T f g Shat μ lam s h N y φ k ω
  let σ := Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖)
  let z := if hk : k < N then ω ⟨k, hk⟩ else 0
  μ (s + (k : ℝ) * h) st.1 st.2 + σ * z

lemma rolloutControl_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ) :
    rolloutControl T f g Shat μ lam s h N y φ k = fun ω ↦
      let st := rolloutState T f g Shat μ lam s h N y φ k ω
      let σ := Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖)
      let z := if hk : k < N then ω ⟨k, hk⟩ else 0
      μ (s + (k : ℝ) * h) st.1 st.2 + σ * z := rfl

@[simp]
lemma rolloutControl_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ) (ω : Fin N → ℝ) :
    rolloutControl T f g Shat μ lam s h N y φ k ω =
      μ (s + (k : ℝ) * h) (rolloutState T f g Shat μ lam s h N y φ k ω).1
          (rolloutState T f g Shat μ lam s h N y φ k ω).2 +
        Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat
          (rolloutState T f g Shat μ lam s h N y φ k ω).1
          (rolloutState T f g Shat μ lam s h N y φ k ω).2‖) *
        (if hk : k < N then ω ⟨k, hk⟩ else 0) := rfl

lemma rolloutState_succ_eq_rolloutControl (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ)
    (ω : Fin N → ℝ) :
    rolloutState T f g Shat μ lam s h N y φ (k + 1) ω =
      ((rolloutState T f g Shat μ lam s h N y φ k ω).1 +
          h • (rolloutControl T f g Shat μ lam s h N y φ k ω •
            probFlowField T f g Shat (rolloutState T f g Shat μ lam s h N y φ k ω).1
              (rolloutState T f g Shat μ lam s h N y φ k ω).2),
        (rolloutState T f g Shat μ lam s h N y φ k ω).2 +
          h * rolloutControl T f g Shat μ lam s h N y φ k ω) := by
  simp [rolloutState_succ, rolloutStep_apply, rolloutControl_apply]

end RolloutDefs

/-! ### 2. Causality, Measurability, Step-k Independence, and Polynomial Moments -/

section CausalityMoments

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]

private lemma measurable_rolloutStep {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam s h : ℝ} {k : ℕ}
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : Measurable (fun p : H × ℝ ↦ μ (s + (k : ℝ) * h) p.1 p.2)) :
    Measurable (fun q : (H × ℝ) × ℝ ↦ rolloutStep T f g Shat μ lam s h k q.1 q.2) := by
  have hQnorm : Measurable (fun q : (H × ℝ) × ℝ ↦
      ‖eulerErrorCoeff T f g Shat q.1.1 q.1.2‖) :=
    continuous_norm.measurable.comp (hQ_meas.comp measurable_fst)
  have hσ : Measurable (fun q : (H × ℝ) × ℝ ↦
      Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat q.1.1 q.1.2‖)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.div hQnorm)
  have hθ : Measurable (fun q : (H × ℝ) × ℝ ↦
      μ (s + (k : ℝ) * h) q.1.1 q.1.2 +
        Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat q.1.1 q.1.2‖) * q.2) :=
    (hμ_meas.comp measurable_fst).add (hσ.mul measurable_snd)
  have hx := (measurable_fst.comp measurable_fst).add
    ((measurable_const : Measurable (fun _ : (H × ℝ) × ℝ ↦ h)).smul
      (hθ.smul (hF_meas.comp measurable_fst)))
  have hψ := (measurable_snd.comp measurable_fst).add
    ((measurable_const : Measurable (fun _ : (H × ℝ) × ℝ ↦ h)).mul hθ)
  have heq : (fun q : (H × ℝ) × ℝ ↦ rolloutStep T f g Shat μ lam s h k q.1 q.2) =
      fun q ↦ (q.1.1 + h • ((μ (s + (k : ℝ) * h) q.1.1 q.1.2 +
          Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat q.1.1 q.1.2‖) * q.2) •
        probFlowField T f g Shat q.1.1 q.1.2),
        q.1.2 + h * (μ (s + (k : ℝ) * h) q.1.1 q.1.2 +
          Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat q.1.1 q.1.2‖) * q.2)) :=
    funext fun q ↦ rolloutStep_apply T f g Shat μ lam s h k q.1 q.2
  rw [heq]; exact hx.prodMk hψ

/-- **Causality / prefix adaptedness**: step-`k` rollout state is measurable with respect to the
σ-algebra generated by the first `k` Gaussian coordinates `{i : Fin N | i.val < k}`. -/
theorem measurable_rolloutState_prefix {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ k : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (k : ℝ) * h) p.1 p.2))
    (k : ℕ) :
    Measurable[⨆ i : {i : Fin N // i.val < k},
        MeasurableSpace.comap (fun ω : Fin N → ℝ ↦ ω i) inferInstance]
      (rolloutState T f g Shat μ lam s h N y φ k) := by
  induction k with
  | zero =>
    rw [show rolloutState T f g Shat μ lam s h N y φ 0 = fun _ ↦ (y, φ) from
      funext fun ω ↦ rolloutState_zero T f g Shat μ lam s h N y φ ω]
    exact measurable_const
  | succ k ih =>
    let m : ℕ → MeasurableSpace (Fin N → ℝ) := fun n ↦
      ⨆ i : {i : Fin N // i.val < n},
        MeasurableSpace.comap (fun ω : Fin N → ℝ ↦ ω i) inferInstance
    have hm_mono : m k ≤ m (k + 1) := iSup_le fun i ↦
      le_iSup (fun j : {j : Fin N // j.val < k + 1} ↦
        MeasurableSpace.comap (fun ω : Fin N → ℝ ↦ ω j) inferInstance)
        ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hz : Measurable[m (k + 1)]
        (fun ω : Fin N → ℝ ↦ if hk : k < N then ω ⟨k, hk⟩ else 0) := by
      by_cases hk : k < N
      · simp only [hk, ↓reduceDIte]
        exact (comap_measurable (fun ω : Fin N → ℝ ↦ ω ⟨k, hk⟩)).mono
          (le_iSup (fun j : {j : Fin N // j.val < k + 1} ↦
            MeasurableSpace.comap (fun ω : Fin N → ℝ ↦ ω j) inferInstance)
            ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) le_rfl
      · simp only [hk, ↓reduceDIte]; exact measurable_const
    rw [show rolloutState T f g Shat μ lam s h N y φ (k + 1) = fun ω ↦
        rolloutStep T f g Shat μ lam s h k (rolloutState T f g Shat μ lam s h N y φ k ω)
          (if hk : k < N then ω ⟨k, hk⟩ else 0) from
      funext fun ω ↦ rolloutState_succ T f g Shat μ lam s h N y φ k ω]
    exact (measurable_rolloutStep hF_meas hQ_meas (hμ_meas k) (lam := lam)).comp
      ((ih.mono hm_mono le_rfl).prodMk hz)

/-- Measurability of `rolloutState` on `(Fin N → ℝ, MeasurableSpace.pi)`. -/
theorem measurable_rolloutState {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ k : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (k : ℝ) * h) p.1 p.2)) (k : ℕ) :
    Measurable (rolloutState T f g Shat μ lam s h N y φ k) :=
  (measurable_rolloutState_prefix lam s h N y φ hF_meas hQ_meas hμ_meas k).mono
    (iSup_le fun i ↦ (measurable_pi_apply i.1).comap_le) le_rfl

/-- Measurability of `rolloutControl` on `(Fin N → ℝ, MeasurableSpace.pi)`. -/
theorem measurable_rolloutControl {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ k : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (k : ℝ) * h) p.1 p.2)) (k : ℕ) :
    Measurable (rolloutControl T f g Shat μ lam s h N y φ k) := by
  let st := rolloutState T f g Shat μ lam s h N y φ k
  have hst := measurable_rolloutState lam s h N y φ hF_meas hQ_meas hμ_meas k
  have hσ : Measurable (fun ω ↦ Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat (st ω).1 (st ω).2‖)) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.div (continuous_norm.measurable.comp (hQ_meas.comp hst)))
  have hz : Measurable (fun ω : Fin N → ℝ ↦ if hk : k < N then ω ⟨k, hk⟩ else 0) := by
    by_cases hk : k < N
    · simp only [hk, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  rw [show rolloutControl T f g Shat μ lam s h N y φ k = fun ω ↦
      μ (s + (k : ℝ) * h) (st ω).1 (st ω).2 +
        Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat (st ω).1 (st ω).2‖) *
        (if hk : k < N then ω ⟨k, hk⟩ else 0) from
    funext fun ω ↦ rolloutControl_apply T f g Shat μ lam s h N y φ k ω]
  exact ((hμ_meas k).comp hst).add (hσ.mul hz)

/-- **Step-`k` independence**: for `k < N`, the step-`k` state `(x_k, ψ_k)` is independent of
the `k`-th Gaussian innovation `ω_k` under `gaussianNoiseMeasure N`. -/
theorem indepFun_rolloutState_noise {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) {N k : ℕ} (hk : k < N) (y : H) (φ : ℝ)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * h) p.1 p.2)) :
    (rolloutState T f g Shat μ lam s h N y φ k) ⟂ᵢ[gaussianNoiseMeasure N]
      (fun ω : Fin N → ℝ ↦ ω ⟨k, hk⟩) := by
  let m : Fin N → MeasurableSpace (Fin N → ℝ) := fun i ↦
    MeasurableSpace.comap (fun ω : Fin N → ℝ ↦ ω i) inferInstance
  have hiIndep : iIndep m (gaussianNoiseMeasure N) :=
    (gaussianNoiseMeasure_def N ▸ iIndepFun_pi (μ := fun _ : Fin N ↦ gaussianReal 0 1)
      (X := fun (_ : Fin N) (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)).iIndep
  have hST : Disjoint {i : Fin N | i.val < k} ({⟨k, hk⟩} : Set (Fin N)) := by
    rw [Set.disjoint_singleton_right]; exact Nat.lt_irrefl k
  have hIndep_sup :=
    indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hiIndep hST
  have hmeas_pre := measurable_rolloutState_prefix lam s h N y φ hF_meas hQ_meas hμ_meas k
  exact indep_of_indep_of_le hIndep_sup
    (hmeas_pre.comap_le.trans (iSup_le fun i ↦ le_biSup m i.2))
    (le_biSup m (Set.mem_singleton (⟨k, hk⟩ : Fin N)))

private lemma measurePreserving_eval_gaussianNoiseMeasure {N : ℕ} (i : Fin N) :
    MeasurePreserving (Function.eval i) (gaussianNoiseMeasure N) (gaussianReal 0 1) := by
  rw [gaussianNoiseMeasure_def]; exact measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i

private lemma integrable_pow_coord_gaussianNoiseMeasure {N : ℕ} (i : Fin N) (p : ℕ) :
    Integrable (fun ω : Fin N → ℝ ↦ |ω i| ^ p) (gaussianNoiseMeasure N) := by
  have hg : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, abs_pow] using (TauCeti.integrable_pow_gaussianReal 0 1 p).norm
  exact (measurePreserving_eval_gaussianNoiseMeasure i).integrable_comp_of_integrable hg

private lemma integral_coord_gaussianNoiseMeasure {N : ℕ} (i : Fin N) :
    ∫ ω : Fin N → ℝ, ω i ∂(gaussianNoiseMeasure N) = 0 := by
  have hmp := measurePreserving_eval_gaussianNoiseMeasure i
  have hid : ∫ ω : Fin N → ℝ, ω i ∂(gaussianNoiseMeasure N) =
      ∫ x : ℝ, x ∂Measure.map (Function.eval i) (gaussianNoiseMeasure N) :=
    (integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmp.map_eq]; exact measurable_id.aestronglyMeasurable)).symm
  rw [hid, hmp.map_eq]; exact integral_id_gaussianReal

private lemma integral_coord_sq_gaussianNoiseMeasure {N : ℕ} (i : Fin N) :
    ∫ ω : Fin N → ℝ, ω i ^ 2 ∂(gaussianNoiseMeasure N) = 1 := by
  have hmp := measurePreserving_eval_gaussianNoiseMeasure i
  have hsq : ∫ ω : Fin N → ℝ, ω i ^ 2 ∂(gaussianNoiseMeasure N) =
      ∫ x : ℝ, x ^ 2 ∂Measure.map (Function.eval i) (gaussianNoiseMeasure N) :=
    (integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmp.map_eq]; exact (measurable_id.pow_const 2).aestronglyMeasurable)).symm
  rw [hsq, hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal]; norm_num

private lemma integrable_rolloutNoise_abs_pow {N k : ℕ} (p : ℕ) :
    Integrable (fun ω : Fin N → ℝ ↦ |(if hk : k < N then ω ⟨k, hk⟩ else 0)| ^ p)
      (gaussianNoiseMeasure N) := by
  by_cases hk : k < N
  · simp only [hk, ↓reduceDIte]; exact integrable_pow_coord_gaussianNoiseMeasure ⟨k, hk⟩ p
  · simp only [hk, ↓reduceDIte, abs_zero]; exact integrable_const _

private lemma integrable_pow_of_le_linear_add {N : ℕ} {f g z : (Fin N → ℝ) → ℝ} (b c : ℝ)
    {p : ℕ} (hf_meas : Measurable f) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz_nonneg : ∀ ω, 0 ≤ z ω)
    (hg_int : Integrable (fun ω ↦ g ω ^ p) (gaussianNoiseMeasure N))
    (hz_int : Integrable (fun ω ↦ z ω ^ p) (gaussianNoiseMeasure N))
    (hle : ∀ ω, f ω ≤ (g ω + b) + c * z ω) :
    Integrable (fun ω ↦ f ω ^ p) (gaussianNoiseMeasure N) := by
  have hmaj : Integrable (fun ω ↦
      (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (p - 1) * (g ω ^ p + b ^ p) + c ^ p * z ω ^ p))
      (gaussianNoiseMeasure N) :=
    (((hg_int.add (integrable_const _)).const_mul _).add (hz_int.const_mul _)).const_mul _
  refine hmaj.mono' (hf_meas.pow_const p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (hf_nonneg ω) p)]
  have hp1 := pow_le_pow_left₀ (hf_nonneg ω) (hle ω) p
  have hp2 := add_pow_le (add_nonneg (hg_nonneg ω) hb) (mul_nonneg hc (hz_nonneg ω)) p
  have hp3 := add_pow_le (hg_nonneg ω) hb p
  rw [mul_pow] at hp2
  calc f ω ^ p ≤ 2 ^ (p - 1) * ((g ω + b) ^ p + c ^ p * z ω ^ p) := hp1.trans hp2
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (g ω ^ p + b ^ p) + c ^ p * z ω ^ p) := by gcongr

private lemma integrable_rolloutState_components_pow {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ)
    {M_F M_μ M_σ : ℝ}
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * h) p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ) (k p : ℕ) :
    Integrable (fun ω ↦ ‖(rolloutState T f g Shat μ lam s h N y φ k ω).1‖ ^ p)
        (gaussianNoiseMeasure N) ∧
      Integrable (fun ω ↦ |(rolloutState T f g Shat μ lam s h N y φ k ω).2| ^ p)
        (gaussianNoiseMeasure N) := by
  have hM_F : 0 ≤ M_F := (norm_nonneg _).trans (hF_bd y φ)
  have hM_μ : 0 ≤ M_μ := (abs_nonneg _).trans (hμ_bd 0 y φ)
  have hM_σ : 0 ≤ M_σ := (Real.sqrt_nonneg _).trans (hσ_bd y φ)
  induction k with
  | zero => simp only [rolloutState_zero]; exact ⟨integrable_const _, integrable_const _⟩
  | succ k ih =>
    have hst_meas := measurable_rolloutState lam s h N y φ hF_meas hQ_meas hμ_meas (k + 1)
    have hz_int := integrable_rolloutNoise_abs_pow (N := N) (k := k) p
    let z : (Fin N → ℝ) → ℝ := fun ω ↦ if hk : k < N then ω ⟨k, hk⟩ else 0
    have hθ_bd : ∀ (st : H × ℝ) (ω : Fin N → ℝ),
        |μ (s + (k : ℝ) * h) st.1 st.2 +
          Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖) * z ω| ≤
          M_μ + M_σ * |z ω| := fun st ω ↦ by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add (hμ_bd _ _ _) (mul_le_mul_of_nonneg_right (hσ_bd _ _) (abs_nonneg _))
    have hx : Integrable (fun ω ↦ ‖(rolloutState T f g Shat μ lam s h N y φ (k + 1) ω).1‖ ^ p)
        (gaussianNoiseMeasure N) :=
      integrable_pow_of_le_linear_add (|h| * M_μ * M_F) (|h| * M_σ * M_F)
        (continuous_norm.measurable.comp (continuous_fst.measurable.comp hst_meas))
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (by positivity) (by positivity)
        (fun _ ↦ abs_nonneg _) ih.1 hz_int fun ω ↦ by
          rw [rolloutState_succ, rolloutStep_apply]
          let st := rolloutState T f g Shat μ lam s h N y φ k ω
          have hsmul : ‖h • ((μ (s + (k : ℝ) * h) st.1 st.2 +
                Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖) * z ω) •
                probFlowField T f g Shat st.1 st.2)‖ ≤ |h| * (M_μ + M_σ * |z ω|) * M_F := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hθ_bd st ω)
              (abs_nonneg _)) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (hF_bd _ _) (by positivity))
          exact (norm_add_le _ _).trans (add_le_add le_rfl hsmul) |>.trans_eq (by ring)
    have hψ : Integrable (fun ω ↦ |(rolloutState T f g Shat μ lam s h N y φ (k + 1) ω).2| ^ p)
        (gaussianNoiseMeasure N) :=
      integrable_pow_of_le_linear_add (|h| * M_μ) (|h| * M_σ)
        (continuous_abs.measurable.comp (continuous_snd.measurable.comp hst_meas))
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (by positivity) (by positivity)
        (fun _ ↦ abs_nonneg _) ih.2 hz_int fun ω ↦ by
          rw [rolloutState_succ, rolloutStep_apply]
          let st := rolloutState T f g Shat μ lam s h N y φ k ω
          refine (abs_add_le _ _).trans ?_; rw [abs_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hθ_bd st ω) (abs_nonneg _))
            |>.trans_eq (by ring)
    exact ⟨hx, hψ⟩

/-- Integrability of `ω ↦ ‖(rolloutState ... k ω).1‖ ^ p` for every moment order `p : ℕ`. -/
theorem integrable_rolloutState_fst_norm_pow {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) {M_F M_μ M_σ : ℝ}
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * h) p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ) (k p : ℕ) :
    Integrable (fun ω ↦ ‖(rolloutState T f g Shat μ lam s h N y φ k ω).1‖ ^ p)
      (gaussianNoiseMeasure N) :=
  (integrable_rolloutState_components_pow lam s h N y φ hF_meas hQ_meas hμ_meas
    hF_bd hμ_bd hσ_bd k p).1

/-- Integrability of `ω ↦ |(rolloutState ... k ω).2| ^ p` for every moment order `p : ℕ`. -/
theorem integrable_rolloutState_snd_abs_pow {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) {M_F M_μ M_σ : ℝ}
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * h) p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ) (k p : ℕ) :
    Integrable (fun ω ↦ |(rolloutState T f g Shat μ lam s h N y φ k ω).2| ^ p)
      (gaussianNoiseMeasure N) :=
  (integrable_rolloutState_components_pow lam s h N y φ hF_meas hQ_meas hμ_meas
    hF_bd hμ_bd hσ_bd k p).2

/-- Integrability of `ω ↦ ‖rolloutState ... k ω‖ ^ p` on `H × ℝ` for every `p : ℕ`. -/
theorem integrable_rolloutState_norm_pow {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) {M_F M_μ M_σ : ℝ}
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * h) p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ) (k p : ℕ) :
    Integrable (fun ω ↦ ‖rolloutState T f g Shat μ lam s h N y φ k ω‖ ^ p)
      (gaussianNoiseMeasure N) := by
  have hcomp := integrable_rolloutState_components_pow lam s h N y φ hF_meas hQ_meas hμ_meas
    hF_bd hμ_bd hσ_bd k p
  have hst := measurable_rolloutState lam s h N y φ hF_meas hQ_meas hμ_meas k
  refine ((hcomp.1.add hcomp.2).const_mul ((2 : ℝ) ^ (p - 1))).mono'
    ((continuous_norm.pow p).measurable.comp hst).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
  have hle : ‖rolloutState T f g Shat μ lam s h N y φ k ω‖ ≤
      ‖(rolloutState T f g Shat μ lam s h N y φ k ω).1‖ +
        |(rolloutState T f g Shat μ lam s h N y φ k ω).2| := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle p).trans (add_pow_le (norm_nonneg _) (abs_nonneg _) p)

/-- Every discrete rollout state lies in `L^p(gaussianNoiseMeasure N)` for all `p : ℕ`. -/
theorem memLp_rolloutState {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} (lam s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) {M_F M_μ M_σ : ℝ}
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ j : ℕ, Measurable (fun p : H × ℝ ↦ μ (s + (j : ℝ) * h) p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ) (k p : ℕ) :
    MemLp (rolloutState T f g Shat μ lam s h N y φ k) p (gaussianNoiseMeasure N) := by
  have hst := measurable_rolloutState lam s h N y φ hF_meas hQ_meas hμ_meas k
  rcases eq_or_ne p 0 with rfl | hp
  · simpa only [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable] using hst.aestronglyMeasurable
  · have hp_ne_zero : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
    have hint := integrable_rolloutState_norm_pow lam s h N y φ hF_meas hQ_meas hμ_meas
      hF_bd hμ_bd hσ_bd k p
    rw [← integrable_norm_rpow_iff hst.aestronglyMeasurable hp_ne_zero (by simp)]
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hint

end CausalityMoments

/-! ### 3. Lipschitz ODE Estimates and Helper Lemmas -/

section Helpers

private lemma sq_euler_drift_bound {a e d h D L C : ℝ} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (hhD : h ≤ D) (hL : 0 ≤ L) (hle : a ≤ e + (h * L * (e + d) + C * h ^ 2)) :
    a ^ 2 ≤ e ^ 2 + (3 * L + 1 + 4 * L ^ 2 * D) * h * (e ^ 2 + d ^ 2) +
      (C ^ 2 * D + 2 * C ^ 2 * D ^ 2) * h ^ 2 := by
  have hp1 := pow_le_pow_left₀ ha hle 2
  have h2ed : 2 * e * d ≤ e ^ 2 + d ^ 2 := by nlinarith [sq_nonneg (e - d)]
  have hed2 : (e + d) ^ 2 ≤ 2 * (e ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (e - d)]
  have hp2 : (h * L * (e + d) + C * h ^ 2) ^ 2 ≤
      2 * (h * L * (e + d)) ^ 2 + 2 * (C * h ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (h * L * (e + d) - C * h ^ 2)]
  have hD : 0 ≤ D := hh.trans hhD
  have hp4 : h ^ 2 ≤ D * h := by nlinarith
  have hp5 : h ^ 3 ≤ D * h ^ 2 := by nlinarith [sq_nonneg h]
  have hp6 : h ^ 4 ≤ D ^ 2 * h ^ 2 := by nlinarith [sq_nonneg h, sq_nonneg D]
  have hcross1 : 2 * e * (h * L * (e + d)) ≤ 3 * L * h * (e ^ 2 + d ^ 2) := by
    have h3 : 2 * e * (e + d) ≤ 3 * (e ^ 2 + d ^ 2) := by nlinarith [sq_nonneg e]
    exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg hL hh)).trans_eq' (by ring)
      |>.trans_eq (by ring)
  have hcross2 : 2 * e * (C * h ^ 2) ≤ h * (e ^ 2 + d ^ 2) + C ^ 2 * D * h ^ 2 := by
    have hsq : 2 * e * (C * h) ≤ e ^ 2 + (C * h) ^ 2 := by nlinarith [sq_nonneg (e - C * h)]
    calc 2 * e * (C * h ^ 2) = h * (2 * e * (C * h)) := by ring
      _ ≤ h * (e ^ 2 + (C * h) ^ 2) := mul_le_mul_of_nonneg_left hsq hh
      _ = h * e ^ 2 + C ^ 2 * h ^ 3 := by ring
      _ ≤ h * (e ^ 2 + d ^ 2) + C ^ 2 * (D * h ^ 2) := add_le_add
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg d)) hh)
          (mul_le_mul_of_nonneg_left hp5 (sq_nonneg C))
      _ = h * (e ^ 2 + d ^ 2) + C ^ 2 * D * h ^ 2 := by ring
  have hhL : 2 * (h * L * (e + d)) ^ 2 ≤ 4 * L ^ 2 * D * h * (e ^ 2 + d ^ 2) := by
    calc 2 * (h * L * (e + d)) ^ 2 = (4 * L ^ 2 * (e + d) ^ 2 / 2) * h ^ 2 := by ring
      _ ≤ (4 * L ^ 2 * (2 * (e ^ 2 + d ^ 2)) / 2) * (D * h) := by gcongr
      _ = 4 * L ^ 2 * D * h * (e ^ 2 + d ^ 2) := by ring
  have hc4 : 2 * (C * h ^ 2) ^ 2 ≤ 2 * C ^ 2 * D ^ 2 * h ^ 2 := by
    calc 2 * (C * h ^ 2) ^ 2 = (2 * C ^ 2) * h ^ 4 := by ring
      _ ≤ (2 * C ^ 2) * (D ^ 2 * h ^ 2) := mul_le_mul_of_nonneg_left hp6 (by positivity)
      _ = 2 * C ^ 2 * D ^ 2 * h ^ 2 := by ring
  calc a ^ 2 ≤ (e + (h * L * (e + d) + C * h ^ 2)) ^ 2 := hp1
    _ = e ^ 2 + 2 * e * (h * L * (e + d)) + 2 * e * (C * h ^ 2) +
          (h * L * (e + d) + C * h ^ 2) ^ 2 := by ring
    _ ≤ e ^ 2 + 3 * L * h * (e ^ 2 + d ^ 2) + (h * (e ^ 2 + d ^ 2) + C ^ 2 * D * h ^ 2) +
          (4 * L ^ 2 * D * h * (e ^ 2 + d ^ 2) + 2 * C ^ 2 * D ^ 2 * h ^ 2) := by linarith
    _ = e ^ 2 + (3 * L + 1 + 4 * L ^ 2 * D) * h * (e ^ 2 + d ^ 2) +
          (C ^ 2 * D + 2 * C ^ 2 * D ^ 2) * h ^ 2 := by ring

private lemma integrable_sq_of_le_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (f g : Ω → ℝ) (c : ℝ) (hf_meas : Measurable f)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hg_nonneg : ∀ ω, 0 ≤ g ω) (hc : 0 ≤ c)
    (hg_int : Integrable (fun ω ↦ g ω ^ 2) P) (hle : ∀ ω, f ω ≤ g ω + c) :
    Integrable (fun ω ↦ f ω ^ 2) P := by
  refine ((hg_int.add (integrable_const (c ^ 2))).const_mul 2).mono'
    (hf_meas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := add_pow_le (hg_nonneg ω) hc 2
  simp only [Nat.add_one_sub_one, pow_one] at hsq
  exact (pow_le_pow_left₀ (hf_nonneg ω) (hle ω) 2).trans hsq

private lemma measurable_of_lipschitz_state {E H : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {Φ : H → ℝ → E} {L : ℝ}
    (hLip : ∀ x₁ x₂ ψ₁ ψ₂, ‖Φ x₁ ψ₁ - Φ x₂ ψ₂‖ ≤ L * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Measurable (fun p : H × ℝ ↦ Φ p.1 p.2) := by
  have hcont : Continuous (fun p : H × ℝ ↦ Φ p.1 p.2) := by
    rw [Metric.continuous_iff]; intro p ε hε
    refine ⟨ε / (2 * max L 1), div_pos hε (by positivity), fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hq
    have hsum : ‖q.1 - p.1‖ + |q.2 - p.2| < 2 * (ε / (2 * max L 1)) := by linarith [hq.1, hq.2]
    have hL_le : L ≤ max L 1 := le_max_left _ _
    have hpos : (0 : ℝ) < max L 1 := by positivity
    rw [dist_eq_norm]
    calc ‖Φ q.1 q.2 - Φ p.1 p.2‖ ≤ L * (‖q.1 - p.1‖ + |q.2 - p.2|) := hLip q.1 p.1 q.2 p.2
      _ ≤ max L 1 * (‖q.1 - p.1‖ + |q.2 - p.2|) := by gcongr
      _ < max L 1 * (2 * (ε / (2 * max L 1))) := by gcongr
      _ = ε := by field_simp [hpos.ne']
  exact hcont.measurable

private lemma continuous_of_lipschitz_triple {H : Type*} [NormedAddCommGroup H]
    {G : ℝ × H × ℝ → ℝ} {L_G : ℝ}
    (hG_lip : ∀ p₁ p₂ : ℝ × H × ℝ,
      |G p₁ - G p₂| ≤ L_G * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|)) :
    Continuous G := by
  rw [Metric.continuous_iff]; intro p ε hε
  refine ⟨ε / (3 * max L_G 1), div_pos hε (by positivity), fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Prod.dist_eq, max_lt_iff,
    dist_eq_norm, Real.dist_eq] at hq
  have hsum : |q.1 - p.1| + ‖q.2.1 - p.2.1‖ + |q.2.2 - p.2.2| <
      3 * (ε / (3 * max L_G 1)) := by linarith [hq.1, hq.2.1, hq.2.2]
  have hpos : (0 : ℝ) < max L_G 1 := by positivity
  rw [Real.dist_eq]
  calc |G q - G p| ≤ L_G * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + |q.2.2 - p.2.2|) := hG_lip q p
    _ ≤ max L_G 1 * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + |q.2.2 - p.2.2|) := by
        gcongr; exact le_max_left _ _
    _ < max L_G 1 * (3 * (ε / (3 * max L_G 1))) := by gcongr
    _ = ε := by field_simp [hpos.ne']

end Helpers

section LipschitzODE

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private lemma exploratoryTrajectory_lip_time {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {s : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ} {M_F M_μ : ℝ}
    (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar)
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    {t₁ t₂ : ℝ} (hs1 : s ≤ t₁) (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) :
    ‖xStar t₂ - xStar t₁‖ ≤ (M_μ * M_F) * (t₂ - t₁) ∧
      |ψStar t₂ - ψStar t₁| ≤ M_μ * (t₂ - t₁) := by
  rw [isExploratoryTrajectory_iff, isArtTrajectory_iff] at htraj
  obtain ⟨hx_cont, hψ_cont, hx_int, hψ_int, hderiv⟩ := htraj
  have hsub_Icc : Icc t₁ t₂ ⊆ Icc s T := fun t ht ↦ ⟨hs1.trans ht.1, ht.2.trans h2T⟩
  have hsub_uIcc : uIcc t₁ t₂ ⊆ uIcc s T := by
    rw [uIcc_of_le h12, uIcc_of_le (hs1.trans (h12.trans h2T))]; exact hsub_Icc
  have hx_eq : xStar t₂ - xStar t₁ =
      ∫ τ in t₁..t₂, μ τ (xStar τ) (ψStar τ) • probFlowField T f g Shat (xStar τ) (ψStar τ) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 (hx_cont.mono hsub_Icc)
      (fun t ht ↦ (hderiv t ⟨hs1.trans_lt ht.1, ht.2.trans_le h2T⟩).1)
      (hx_int.mono_set hsub_uIcc)).symm
  have hψ_eq : ψStar t₂ - ψStar t₁ = ∫ τ in t₁..t₂, μ τ (xStar τ) (ψStar τ) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 (hψ_cont.mono hsub_Icc)
      (fun t ht ↦ (hderiv t ⟨hs1.trans_lt ht.1, ht.2.trans_le h2T⟩).2)
      (hψ_int.mono_set hsub_uIcc)).symm
  refine ⟨?_, ?_⟩
  · rw [hx_eq]
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (f := fun τ ↦ μ τ (xStar τ) (ψStar τ) • probFlowField T f g Shat (xStar τ) (ψStar τ))
      (C := M_μ * M_F) fun τ _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hμ_bd _ _ _) (hF_bd _ _) (norm_nonneg _)
          ((abs_nonneg _).trans (hμ_bd 0 (xStar 0) 0))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] using hconst
  · rw [hψ_eq, ← Real.norm_eq_abs]
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (f := fun τ ↦ μ τ (xStar τ) (ψStar τ)) (C := M_μ) fun τ _ ↦ hμ_bd _ _ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] using hconst

private lemma exploratoryTrajectory_euler_residual_bound {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {μ : ℝ → H → ℝ → ℝ} {s : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {M_F L_F M_μ L_μ L_t : ℝ}
    (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar) (hL_t : 0 ≤ L_t)
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂, |μ t x₁ ψ₁ - μ t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    {t h : ℝ} (hst : s ≤ t) (hh : 0 ≤ h) (htT : t + h ≤ T) :
    ‖xStar (t + h) - (xStar t +
        h • (μ t (xStar t) (ψStar t) • probFlowField T f g Shat (xStar t) (ψStar t)))‖ ≤
      (L_t * M_F + (M_μ * L_F + L_μ * M_F) * (M_μ * M_F + M_μ)) * h ^ 2 ∧
    |ψStar (t + h) - (ψStar t + h * μ t (xStar t) (ψStar t))| ≤
      (L_t + L_μ * (M_μ * M_F + M_μ)) * h ^ 2 := by
  have htraj' := htraj
  rw [isExploratoryTrajectory_iff, isArtTrajectory_iff] at htraj'
  obtain ⟨hx_cont, hψ_cont, hx_int, hψ_int, hderiv⟩ := htraj'
  have h12 : t ≤ t + h := le_add_of_nonneg_right hh
  have hsub_Icc : Icc t (t + h) ⊆ Icc s T := fun τ hτ ↦ ⟨hst.trans hτ.1, hτ.2.trans htT⟩
  have hsub_uIcc : uIcc t (t + h) ⊆ uIcc s T := by
    rw [uIcc_of_le h12, uIcc_of_le (hst.trans (h12.trans htT))]; exact hsub_Icc
  have hM_F : 0 ≤ M_F := (norm_nonneg _).trans (hF_bd (xStar s) (ψStar s))
  have hM_μ : 0 ≤ M_μ := (abs_nonneg _).trans (hμ_bd s (xStar s) (ψStar s))
  have hL_F : 0 ≤ L_F := by
    simpa only [sub_self, norm_zero, zero_sub, abs_neg, abs_one, zero_add, mul_one] using
      (norm_nonneg _).trans (hF_lip (xStar s) (xStar s) 0 1)
  have hL_μ : 0 ≤ L_μ := by
    simpa only [sub_self, norm_zero, zero_sub, abs_neg, abs_one, zero_add, mul_one] using
      (abs_nonneg _).trans (hμ_lip_state s (xStar s) (xStar s) 0 1)
  let Gx : ℝ → H := fun τ ↦ μ τ (xStar τ) (ψStar τ) • probFlowField T f g Shat (xStar τ) (ψStar τ)
  have hx_eq : xStar (t + h) - (xStar t + h • Gx t) = ∫ τ in t..(t + h), (Gx τ - Gx t) := by
    have hint1 := hx_int.mono_set hsub_uIcc
    have hint_eq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
      (hx_cont.mono hsub_Icc)
      (fun τ hτ ↦ (hderiv τ ⟨hst.trans_lt hτ.1, hτ.2.trans_le htT⟩).1) hint1).symm
    have hconst : ∫ _ in t..(t + h), Gx t = h • Gx t := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left]
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, hconst, ← hint_eq]; abel
  have hψ_eq : ψStar (t + h) - (ψStar t + h * μ t (xStar t) (ψStar t)) =
      ∫ τ in t..(t + h), (μ τ (xStar τ) (ψStar τ) - μ t (xStar t) (ψStar t)) := by
    have hint1 := hψ_int.mono_set hsub_uIcc
    have hint_eq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
      (hψ_cont.mono hsub_Icc)
      (fun τ hτ ↦ (hderiv τ ⟨hst.trans_lt hτ.1, hτ.2.trans_le htT⟩).2) hint1).symm
    have hconst : ∫ _ in t..(t + h), μ t (xStar t) (ψStar t) = h * μ t (xStar t) (ψStar t) := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, hconst, ← hint_eq]; ring
  have hsum_lip : ∀ τ ∈ uIoc t (t + h),
      ‖xStar τ - xStar t‖ + |ψStar τ - ψStar t| ≤ (M_μ * M_F + M_μ) * h := fun τ hτ ↦ by
    rw [uIoc_of_le h12] at hτ
    have hlip := exploratoryTrajectory_lip_time htraj hF_bd hμ_bd hst hτ.1.le (hτ.2.trans htT)
    calc ‖xStar τ - xStar t‖ + |ψStar τ - ψStar t|
      _ ≤ (M_μ * M_F) * (τ - t) + M_μ * (τ - t) := add_le_add hlip.1 hlip.2
      _ = (M_μ * M_F + M_μ) * (τ - t) := by ring
      _ ≤ (M_μ * M_F + M_μ) * h := by gcongr; linarith [hτ.2]
  refine ⟨?_, ?_⟩
  · rw [hx_eq]
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
      (f := fun τ ↦ Gx τ - Gx t)
      (C := (L_t * M_F + (M_μ * L_F + L_μ * M_F) * (M_μ * M_F + M_μ)) * h) fun τ hτ ↦ by
        have hsl := hsum_lip τ hτ; rw [uIoc_of_le h12] at hτ
        let Fτ := probFlowField T f g Shat (xStar τ) (ψStar τ)
        let Ft := probFlowField T f g Shat (xStar t) (ψStar t)
        let μτ := μ τ (xStar τ) (ψStar τ)
        let μtτ := μ t (xStar τ) (ψStar τ)
        let μt := μ t (xStar t) (ψStar t)
        have htime_μ : |μτ - μtτ| ≤ L_t * h := calc
          |μτ - μtτ| ≤ L_t * |τ - t| := hμ_lip_time τ t _ _
          _ = L_t * (τ - t) := by rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
          _ ≤ L_t * h := by gcongr; linarith [hτ.2]
        have hsplit : Gx τ - Gx t = (μτ - μtτ) • Fτ + (μtτ • (Fτ - Ft) + (μtτ - μt) • Ft) := by
          dsimp only [Gx, μτ, μtτ, μt, Fτ, Ft]; rw [sub_smul, smul_sub, sub_smul]; abel
        have h1 : ‖(μτ - μtτ) • Fτ‖ ≤ (L_t * h) * M_F := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul htime_μ (hF_bd _ _) (norm_nonneg _) (by positivity)
        have h2 : ‖μtτ • (Fτ - Ft)‖ ≤ M_μ * (L_F * (‖xStar τ - xStar t‖ + |ψStar τ - ψStar t|)) :=
          by rw [norm_smul, Real.norm_eq_abs]
             exact mul_le_mul (hμ_bd _ _ _) (hF_lip _ _ _ _) (norm_nonneg _) hM_μ
        have h3 : ‖(μtτ - μt) • Ft‖ ≤ (L_μ * (‖xStar τ - xStar t‖ + |ψStar τ - ψStar t|)) * M_F :=
          by rw [norm_smul, Real.norm_eq_abs]
             exact mul_le_mul (hμ_lip_state _ _ _ _ _) (hF_bd _ _) (norm_nonneg _)
               (mul_nonneg hL_μ (add_nonneg (norm_nonneg _) (abs_nonneg _)))
        rw [hsplit]
        calc ‖(μτ - μtτ) • Fτ + (μtτ • (Fτ - Ft) + (μtτ - μt) • Ft)‖
          _ ≤ ‖(μτ - μtτ) • Fτ‖ + (‖μtτ • (Fτ - Ft)‖ + ‖(μtτ - μt) • Ft‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
          _ ≤ (L_t * h) * M_F + (M_μ * (L_F * (‖xStar τ - xStar t‖ + |ψStar τ - ψStar t|)) +
                (L_μ * (‖xStar τ - xStar t‖ + |ψStar τ - ψStar t|)) * M_F) :=
              add_le_add h1 (add_le_add h2 h3)
          _ = (L_t * M_F) * h +
                (M_μ * L_F + L_μ * M_F) * (‖xStar τ - xStar t‖ + |ψStar τ - ψStar t|) := by ring
          _ ≤ (L_t * M_F) * h + (M_μ * L_F + L_μ * M_F) * ((M_μ * M_F + M_μ) * h) := by gcongr
          _ = (L_t * M_F + (M_μ * L_F + L_μ * M_F) * (M_μ * M_F + M_μ)) * h := by ring
    simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh, sq, mul_assoc] using hconst
  · rw [hψ_eq, ← Real.norm_eq_abs]
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
      (f := fun τ ↦ μ τ (xStar τ) (ψStar τ) - μ t (xStar t) (ψStar t))
      (C := (L_t + L_μ * (M_μ * M_F + M_μ)) * h) fun τ hτ ↦ by
        have hsl := hsum_lip τ hτ; rw [uIoc_of_le h12] at hτ; rw [Real.norm_eq_abs]
        calc |μ τ (xStar τ) (ψStar τ) - μ t (xStar t) (ψStar t)|
          _ ≤ |μ τ (xStar τ) (ψStar τ) - μ t (xStar τ) (ψStar τ)| +
                |μ t (xStar τ) (ψStar τ) - μ t (xStar t) (ψStar t)| := abs_sub_le _ _ _
          _ ≤ L_t * |τ - t| + L_μ * (‖xStar τ - xStar t‖ + |ψStar τ - ψStar t|) :=
              add_le_add (hμ_lip_time _ _ _ _) (hμ_lip_state _ _ _ _ _)
          _ ≤ L_t * h + L_μ * ((M_μ * M_F + M_μ) * h) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]; gcongr; linarith [hτ.2]
          _ = (L_t + L_μ * (M_μ * M_F + M_μ)) * h := by ring
    simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh, sq, mul_assoc] using hconst

private lemma riemann_sum_det_gap {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {s : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {M_F M_μ : ℝ} {G : ℝ × H × ℝ → ℝ} {L_G : ℝ}
    (hsT : s < T) (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar)
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hG_lip : ∀ p₁ p₂ : ℝ × H × ℝ,
      |G p₁ - G p₂| ≤ L_G * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|))
    (hL_G : 0 ≤ L_G) (hM_F : 0 ≤ M_F) (hM_μ : 0 ≤ M_μ) {N : ℕ} (hN_pos : 0 < N) :
    |(∑ k : Fin N, ((T - s) / N) * G (s + (k.1 : ℝ) * ((T - s) / N),
        xStar (s + (k.1 : ℝ) * ((T - s) / N)), ψStar (s + (k.1 : ℝ) * ((T - s) / N)))) -
      ∫ t in s..T, G (t, xStar t, ψStar t)| ≤
      L_G * (1 + M_μ * M_F + M_μ) * (T - s) * ((T - s) / N) := by
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (T - s) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hsT) hN_real_pos
  have htraj' := htraj; rw [isExploratoryTrajectory_iff, isArtTrajectory_iff] at htraj'
  obtain ⟨hx_cont, hψ_cont, _, _, _⟩ := htraj'
  let gstar : ℝ → ℝ := fun t ↦ G (t, xStar t, ψStar t)
  have hcomp_cont : ContinuousOn gstar (Icc s T) :=
    (continuous_of_lipschitz_triple hG_lip).comp_continuousOn
      (continuousOn_id.prodMk (hx_cont.prodMk hψ_cont))
  let a : ℕ → ℝ := fun k ↦ s + (k : ℝ) * h
  have ha0 : a 0 = s := by simp [a]
  have haN : a N = T := by dsimp only [a, h]; field_simp [hN_real_pos.ne']; ring
  have hdiff : ∀ k : ℕ, a (k + 1) - a k = h := fun k ↦ by dsimp only [a]; push_cast; ring
  have h_bds : ∀ k < N, s ≤ a k ∧ a k ≤ a (k + 1) ∧ a (k + 1) ≤ T := fun k hk ↦ by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le),
      by linarith [hdiff k], ?_⟩
    calc a (k + 1) = s + ((k + 1 : ℕ) : ℝ) * h := rfl
      _ ≤ s + (N : ℝ) * h := by gcongr
      _ = T := haN
  have hsub_int : ∀ k < N, IntervalIntegrable gstar volume (a k) (a (k + 1)) := fun k hk ↦ by
    obtain ⟨hs1, h12, h2T⟩ := h_bds k hk
    have hsub : Icc (a k) (a (k + 1)) ⊆ Icc s T := fun t ht ↦ ⟨hs1.trans ht.1, ht.2.trans h2T⟩
    exact (hcomp_cont.mono hsub).intervalIntegrable_of_Icc h12
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (n := N) hsub_int
  rw [ha0, haN] at hsum_adj
  have hI_sum : ∫ t in s..T, gstar t = ∑ k : Fin N, ∫ t in a k.1..a (k.1 + 1), gstar t := by
    rw [← hsum_adj, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), gstar t)]
  have hR_sum : (∑ k : Fin N, h * gstar (a k.1)) =
      ∑ k : Fin N, ∫ _ in a k.1..a (k.1 + 1), gstar (a k.1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul, hdiff k.1]
  change |(∑ k : Fin N, h * gstar (a k.1)) - ∫ t in s..T, gstar t| ≤ _
  rw [hI_sum, hR_sum, ← Finset.sum_sub_distrib]
  have hk_err : ∀ k : Fin N, |(∫ _ in a k.1..a (k.1 + 1), gstar (a k.1)) -
        (∫ t in a k.1..a (k.1 + 1), gstar t)| ≤ L_G * (1 + M_μ * M_F + M_μ) * h ^ 2 := fun k ↦ by
    obtain ⟨hs1, h12, h2T⟩ := h_bds k.1 k.2
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hsub_int k.1 k.2),
      ← Real.norm_eq_abs]
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k.1)
      (b := a (k.1 + 1)) (f := fun t ↦ gstar (a k.1) - gstar t)
      (C := L_G * (1 + M_μ * M_F + M_μ) * h) fun t ht ↦ by
        rw [uIoc_of_le h12] at ht
        have hlip := exploratoryTrajectory_lip_time htraj hF_bd hμ_bd hs1 ht.1.le (ht.2.trans h2T)
        have htdiff : t - a k.1 ≤ h := by linarith [ht.2, hdiff k.1]
        rw [Real.norm_eq_abs]
        calc |gstar (a k.1) - gstar t|
          _ ≤ L_G * (|a k.1 - t| + ‖xStar (a k.1) - xStar t‖ + |ψStar (a k.1) - ψStar t|) :=
              hG_lip _ _
          _ = L_G * ((t - a k.1) + ‖xStar t - xStar (a k.1)‖ + |ψStar t - ψStar (a k.1)|) := by
              rw [abs_sub_comm (a k.1) t, abs_of_nonneg (sub_nonneg.mpr ht.1.le),
                norm_sub_rev, abs_sub_comm (ψStar (a k.1)) (ψStar t)]
          _ ≤ L_G * ((t - a k.1) + (M_μ * M_F) * (t - a k.1) + M_μ * (t - a k.1)) :=
              mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hlip.1) hlip.2) hL_G
          _ = L_G * (1 + M_μ * M_F + M_μ) * (t - a k.1) := by ring
          _ ≤ L_G * (1 + M_μ * M_F + M_μ) * h := by gcongr
    simpa only [hdiff k.1, abs_of_nonneg hh_pos.le, sq, mul_assoc] using hconst
  calc |∑ k : Fin N, ((∫ _ in a k.1..a (k.1 + 1), gstar (a k.1)) -
          (∫ t in a k.1..a (k.1 + 1), gstar t))|
    _ ≤ ∑ k : Fin N, |(∫ _ in a k.1..a (k.1 + 1), gstar (a k.1)) -
          (∫ t in a k.1..a (k.1 + 1), gstar t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin N, L_G * (1 + M_μ * M_F + M_μ) * h ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hk_err k
    _ = L_G * (1 + M_μ * M_F + M_μ) * (T - s) * h := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hNh : (N : ℝ) * h = T - s := by dsimp only [h]; field_simp [hN_real_pos.ne']
        calc (N : ℝ) * (L_G * (1 + M_μ * M_F + M_μ) * h ^ 2) =
              ((N : ℝ) * h) * (L_G * (1 + M_μ * M_F + M_μ) * h) := by ring
          _ = L_G * (1 + M_μ * M_F + M_μ) * (T - s) * h := by rw [hNh]; ring

end LipschitzODE

/-! ### 4. Global L² Error Bound and Riemann-Sum Convergence -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma rollout_step_l2_rec {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam s : ℝ} {y : H} {φ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {M_F L_F M_μ L_μ L_t M_σ : ℝ} (hsT : s < T)
    (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂, |μ t x₁ ψ₁ - μ t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ)
    (hM_F : 0 ≤ M_F) (hM_μ : 0 ≤ M_μ) (hM_σ : 0 ≤ M_σ) (hL_μ : 0 ≤ L_μ) (hL_t : 0 ≤ L_t)
    (hL_μF : 0 ≤ M_μ * L_F + L_μ * M_F) {N j : ℕ} (hjN : j < N) :
    let h := (T - s) / N
    let L_μF := M_μ * L_F + L_μ * M_F
    let C_ode := max (L_t * M_F + L_μF * (M_μ * M_F + M_μ)) (L_t + L_μ * (M_μ * M_F + M_μ))
    let K₁ := 3 * L_μF + 3 * L_μ + 2 + 4 * (L_μF ^ 2 + L_μ ^ 2) * (T - s)
    let K₂ := M_σ ^ 2 * (M_F ^ 2 + 1) + 2 * C_ode ^ 2 * (T - s) + 4 * C_ode ^ 2 * (T - s) ^ 2
    (∫ ω, (‖(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).1 -
          xStar (s + ((j + 1 : ℕ) : ℝ) * h)‖ ^ 2 +
        |(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).2 -
          ψStar (s + ((j + 1 : ℕ) : ℝ) * h)| ^ 2) ∂(gaussianNoiseMeasure N)) ≤
      (1 + K₁ * h) * (∫ ω, (‖(rolloutState T f g Shat μ lam s h N y φ j ω).1 -
            xStar (s + (j : ℝ) * h)‖ ^ 2 +
          |(rolloutState T f g Shat μ lam s h N y φ j ω).2 -
            ψStar (s + (j : ℝ) * h)| ^ 2) ∂(gaussianNoiseMeasure N)) +
        K₂ * h ^ 2 := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt hjN
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (T - s) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hsT) hN_real_pos
  have hh_le : h ≤ T - s := div_le_self (sub_pos.mpr hsT).le (by exact_mod_cast hN_pos)
  let L_μF := M_μ * L_F + L_μ * M_F
  let C_ode := max (L_t * M_F + L_μF * (M_μ * M_F + M_μ)) (L_t + L_μ * (M_μ * M_F + M_μ))
  let K₁ := 3 * L_μF + 3 * L_μ + 2 + 4 * (L_μF ^ 2 + L_μ ^ 2) * (T - s)
  let P := gaussianNoiseMeasure N
  let st : (Fin N → ℝ) → H × ℝ := rolloutState T f g Shat μ lam s h N y φ j
  let tj : ℝ := s + (j : ℝ) * h
  have hst_meas := measurable_rolloutState lam s h N y φ hF_meas hQ_meas (fun _ ↦ hμ_meas _) j
  have hindep := indepFun_rolloutState_noise lam s h hjN y φ hF_meas hQ_meas (fun _ ↦ hμ_meas _)
  have hst_int := fun p ↦ integrable_rolloutState_fst_norm_pow lam s h N y φ hF_meas hQ_meas
    (fun _ ↦ hμ_meas _) hF_bd hμ_bd hσ_bd j p
  have hψ_int := fun p ↦ integrable_rolloutState_snd_abs_pow lam s h N y φ hF_meas hQ_meas
    (fun _ ↦ hμ_meas _) hF_bd hμ_bd hσ_bd j p
  let xjStar := xStar tj
  let ψjStar := ψStar tj
  let xj1Star := xStar (s + ((j + 1 : ℕ) : ℝ) * h)
  let ψj1Star := ψStar (s + ((j + 1 : ℕ) : ℝ) * h)
  have htj_eq : s + ((j + 1 : ℕ) : ℝ) * h = tj + h := by push_cast; simp only [tj]; ring
  have hst_j : s ≤ tj := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)
  have htj_T : tj + h ≤ T := by
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
    calc tj + h = s + ((j + 1 : ℕ) : ℝ) * ((T - s) / N) := by rw [← htj_eq]
      _ ≤ s + (N : ℝ) * ((T - s) / N) := by gcongr
      _ = T := by field_simp [hN_real_pos.ne']; ring
  have hres := exploratoryTrajectory_euler_residual_bound htraj hL_t hF_bd hF_lip
    hμ_bd hμ_lip_state hμ_lip_time hst_j hh_pos.le htj_T
  let rx := xj1Star - (xjStar + h • (μ tj xjStar ψjStar •
    probFlowField T f g Shat xjStar ψjStar))
  let rψ := ψj1Star - (ψjStar + h * μ tj xjStar ψjStar)
  have hrx1 : ‖rx‖ ≤ (L_t * M_F + L_μF * (M_μ * M_F + M_μ)) * h ^ 2 := by
    simpa only [rx, xj1Star, htj_eq, xjStar, ψjStar, L_μF] using hres.1
  have hrψ1 : |rψ| ≤ (L_t + L_μ * (M_μ * M_F + M_μ)) * h ^ 2 := by
    simpa only [rψ, ψj1Star, htj_eq, xjStar, ψjStar] using hres.2
  have hrx : ‖rx‖ ≤ C_ode * h ^ 2 :=
    hrx1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hrψ : |rψ| ≤ C_ode * h ^ 2 :=
    hrψ1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hC_ode : 0 ≤ C_ode :=
    nonneg_of_mul_nonneg_left ((norm_nonneg rx).trans hrx) (pow_pos hh_pos 2)
  let ΦA : H × ℝ → H := fun p ↦ (p.1 - xjStar) + h • (μ tj p.1 p.2 •
    probFlowField T f g Shat p.1 p.2 - μ tj xjStar ψjStar •
    probFlowField T f g Shat xjStar ψjStar) - rx
  let ΦB : H × ℝ → H := fun p ↦
    (h * Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat p.1 p.2‖)) •
      probFlowField T f g Shat p.1 p.2
  let φa : H × ℝ → ℝ := fun p ↦ (p.2 - ψjStar) + h * (μ tj p.1 p.2 - μ tj xjStar ψjStar) - rψ
  let φb : H × ℝ → ℝ := fun p ↦ h * Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat p.1 p.2‖)
  have hΦA_meas : Measurable ΦA := ((measurable_fst.sub measurable_const).add
    (measurable_const.smul (((hμ_meas tj).smul hF_meas).sub measurable_const))).sub
    measurable_const
  have hΦB_meas : Measurable ΦB := (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (measurable_const.div (continuous_norm.measurable.comp hQ_meas)))).smul hF_meas
  have hφa_meas : Measurable φa := ((measurable_snd.sub measurable_const).add
    (measurable_const.mul ((hμ_meas tj).sub measurable_const))).sub measurable_const
  have hφb_meas : Measurable φb := measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (measurable_const.div (continuous_norm.measurable.comp hQ_meas)))
  let z : (Fin N → ℝ) → ℝ := fun ω ↦ ω ⟨j, hjN⟩
  have hz_int1 : Integrable z P := by
    refine (integrable_pow_coord_gaussianNoiseMeasure (N := N) ⟨j, hjN⟩ 1).mono'
      (measurable_pi_apply _).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [z, pow_one, Real.norm_eq_abs, le_refl]
  have hz_int2 : Integrable (fun ω ↦ z ω ^ 2) P := by
    simpa only [sq_abs] using integrable_pow_coord_gaussianNoiseMeasure (N := N) ⟨j, hjN⟩ 2
  have hx_split : ∀ ω, (rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).1 - xj1Star =
      ΦA (st ω) + z ω • ΦB (st ω) := fun ω ↦ by
    rw [rolloutState_succ, rolloutStep_apply]
    simp only [hjN, ↓reduceDIte, ΦA, ΦB, rx, xj1Star, xjStar, ψjStar, tj, z, st,
      add_smul, smul_add, smul_sub, smul_smul]
    let σp := Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat (rolloutState T f g Shat μ lam s h N
      y φ j ω).1 (rolloutState T f g Shat μ lam s h N y φ j ω).2‖)
    rw [show h * (σp * ω ⟨j, hjN⟩) = ω ⟨j, hjN⟩ * (h * σp) by ring]; abel
  have hψ_split : ∀ ω, (rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).2 - ψj1Star =
      φa (st ω) + z ω * φb (st ω) := fun ω ↦ by
    rw [rolloutState_succ, rolloutStep_apply]
    simp only [hjN, ↓reduceDIte, φa, φb, rψ, ψj1Star, xjStar, ψjStar, tj, z, st]; ring
  have hΦB_bd : ∀ p, ‖ΦB p‖ ≤ h * M_σ * M_F := fun p ↦ by
    simp only [ΦB, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh_pos.le,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ_bd _ _) hh_pos.le)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hF_bd _ _) (by positivity))
  have hφb_bd : ∀ p, |φb p| ≤ h * M_σ := fun p ↦ by
    simp only [φb, abs_mul, abs_of_nonneg hh_pos.le, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr; exact hσ_bd _ _
  have hΦA_bound : ∀ ω, ‖ΦA (st ω)‖ ≤ ‖(st ω).1‖ + (‖xjStar‖ + h * (2 * (M_μ * M_F)) + ‖rx‖) :=
    fun ω ↦ by
      let δF := μ tj (st ω).1 (st ω).2 • probFlowField T f g Shat (st ω).1 (st ω).2 -
        μ tj xjStar ψjStar • probFlowField T f g Shat xjStar ψjStar
      have hF1 : ‖δF‖ ≤ 2 * (M_μ * M_F) := by
        refine (norm_sub_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs]
        linarith [mul_le_mul (hμ_bd tj (st ω).1 (st ω).2) (hF_bd (st ω).1 (st ω).2)
            (norm_nonneg _) hM_μ,
          mul_le_mul (hμ_bd tj xjStar ψjStar) (hF_bd xjStar ψjStar) (norm_nonneg _) hM_μ]
      calc ‖ΦA (st ω)‖ = ‖(st ω).1 - xjStar + h • δF - rx‖ := rfl
        _ ≤ ‖(st ω).1 - xjStar‖ + ‖h • δF‖ + ‖rx‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (‖(st ω).1‖ + ‖xjStar‖) + h * (2 * (M_μ * M_F)) + ‖rx‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh_pos.le]
            exact add_le_add (add_le_add (norm_sub_le _ _)
              (mul_le_mul_of_nonneg_left hF1 hh_pos.le)) le_rfl
        _ = ‖(st ω).1‖ + (‖xjStar‖ + h * (2 * (M_μ * M_F)) + ‖rx‖) := by ring
  have hφa_bound : ∀ ω, |φa (st ω)| ≤ |(st ω).2| + (|ψjStar| + h * (2 * M_μ) + |rψ|) :=
    fun ω ↦ by
      let δμ := μ tj (st ω).1 (st ω).2 - μ tj xjStar ψjStar
      have hμsub : |δμ| ≤ 2 * M_μ :=
        (abs_sub _ _).trans (add_le_add (hμ_bd _ _ _) (hμ_bd _ _ _)) |>.trans_eq (by ring)
      calc |φa (st ω)| = |(st ω).2 - ψjStar + h * δμ - rψ| := rfl
        _ ≤ |(st ω).2 - ψjStar| + |h * δμ| + |rψ| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (|(st ω).2| + |ψjStar|) + h * (2 * M_μ) + |rψ| := by
            rw [abs_mul, abs_of_nonneg hh_pos.le]
            exact add_le_add (add_le_add (abs_sub _ _)
              (mul_le_mul_of_nonneg_left hμsub hh_pos.le)) le_rfl
        _ = |(st ω).2| + (|ψjStar| + h * (2 * M_μ) + |rψ|) := by ring
  have hΦA_int1 : Integrable (fun ω ↦ ‖ΦA (st ω)‖) P := by
    refine ((hst_int 1).add (integrable_const (‖xjStar‖ + h * (2 * (M_μ * M_F)) + ‖rx‖))).mono'
      (continuous_norm.measurable.comp (hΦA_meas.comp hst_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simpa only [pow_one, Pi.add_apply] using hΦA_bound ω)
  have hΦA_int2 : Integrable (fun ω ↦ ‖ΦA (st ω)‖ ^ 2) P :=
    integrable_sq_of_le_add_const (fun ω ↦ ‖ΦA (st ω)‖) (fun ω ↦ ‖(st ω).1‖)
      (‖xjStar‖ + h * (2 * (M_μ * M_F)) + ‖rx‖)
      (continuous_norm.measurable.comp (hΦA_meas.comp hst_meas))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (by positivity) (hst_int 2) hΦA_bound
  have hφa_int1 : Integrable (fun ω ↦ |φa (st ω)|) P := by
    refine ((hψ_int 1).add (integrable_const (|ψjStar| + h * (2 * M_μ) + |rψ|))).mono'
      (continuous_abs.measurable.comp (hφa_meas.comp hst_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        simpa only [pow_one, Pi.add_apply] using hφa_bound ω)
  have hφa_int2 : Integrable (fun ω ↦ φa (st ω) ^ 2) P := by
    have h_abs : Integrable (fun ω ↦ |φa (st ω)| ^ 2) P :=
      integrable_sq_of_le_add_const (fun ω ↦ |φa (st ω)|) (fun ω ↦ |(st ω).2|)
        (|ψjStar| + h * (2 * M_μ) + |rψ|)
        (continuous_abs.measurable.comp (hφa_meas.comp hst_meas))
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (by positivity) (hψ_int 2) hφa_bound
    simpa only [sq_abs] using h_abs
  have hcross_x_meas : Measurable (fun p : H × ℝ ↦ 2 * inner ℝ (ΦA p) (ΦB p)) :=
    measurable_const.mul (continuous_inner.measurable.comp (hΦA_meas.prodMk hΦB_meas))
  have hcross_x_int0 : Integrable (fun ω ↦ 2 * inner ℝ (ΦA (st ω)) (ΦB (st ω))) P := by
    refine (hΦA_int1.const_mul (2 * (h * M_σ * M_F))).mono'
      (hcross_x_meas.comp hst_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    calc 2 * ‖inner ℝ (ΦA (st ω)) (ΦB (st ω))‖ ≤ 2 * (‖ΦA (st ω)‖ * ‖ΦB (st ω)‖) := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ 2 * (‖ΦA (st ω)‖ * (h * M_σ * M_F)) := by gcongr; exact hΦB_bd _
      _ = 2 * (h * M_σ * M_F) * ‖ΦA (st ω)‖ := by ring
  have hcross_ψ_meas : Measurable (fun p : H × ℝ ↦ 2 * (φa p * φb p)) :=
    measurable_const.mul (hφa_meas.mul hφb_meas)
  have hcross_ψ_int0 : Integrable (fun ω ↦ 2 * (φa (st ω) * φb (st ω))) P := by
    refine (hφa_int1.const_mul (2 * (h * M_σ))).mono'
      (hcross_ψ_meas.comp hst_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul]
    calc 2 * (|φa (st ω)| * |φb (st ω)|) ≤ 2 * (|φa (st ω)| * (h * M_σ)) := by
          gcongr; exact hφb_bd _
      _ = 2 * (h * M_σ) * |φa (st ω)| := by ring
  have hB_sq_int : Integrable (fun ω ↦ ‖ΦB (st ω)‖ ^ 2) P :=
    .of_bound
      ((continuous_norm.pow 2).measurable.comp (hΦB_meas.comp hst_meas)).aestronglyMeasurable
      ((h * M_σ * M_F) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hΦB_bd _) 2)
  have hb_sq_int : Integrable (fun ω ↦ φb (st ω) ^ 2) P :=
    .of_bound ((hφb_meas.comp hst_meas).pow_const 2).aestronglyMeasurable ((h * M_σ) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hφb_bd _) 2)
  have hind_cx : (fun ω ↦ 2 * inner ℝ (ΦA (st ω)) (ΦB (st ω))) ⟂ᵢ[P] z :=
    hindep.comp hcross_x_meas measurable_id
  have hind_cψ : (fun ω ↦ 2 * (φa (st ω) * φb (st ω))) ⟂ᵢ[P] z :=
    hindep.comp hcross_ψ_meas measurable_id
  have hind_Bx : (fun ω ↦ ‖ΦB (st ω)‖ ^ 2) ⟂ᵢ[P] (fun ω ↦ z ω ^ 2) :=
    hindep.comp ((continuous_norm.pow 2).measurable.comp hΦB_meas) (measurable_id.pow_const 2)
  have hind_bψ : (fun ω ↦ φb (st ω) ^ 2) ⟂ᵢ[P] (fun ω ↦ z ω ^ 2) :=
    hindep.comp (hφb_meas.pow_const 2) (measurable_id.pow_const 2)
  have hcross_x_zero : ∫ ω, (2 * inner ℝ (ΦA (st ω)) (ΦB (st ω))) * z ω ∂P = 0 := by
    rw [hind_cx.integral_fun_mul_eq_mul_integral
      hcross_x_int0.aestronglyMeasurable hz_int1.aestronglyMeasurable]
    change (∫ ω, 2 * inner ℝ (ΦA (st ω)) (ΦB (st ω)) ∂P) * (∫ ω, z ω ∂P) = 0
    rw [integral_coord_gaussianNoiseMeasure, mul_zero]
  have hcross_ψ_zero : ∫ ω, (2 * (φa (st ω) * φb (st ω))) * z ω ∂P = 0 := by
    rw [hind_cψ.integral_fun_mul_eq_mul_integral
      hcross_ψ_int0.aestronglyMeasurable hz_int1.aestronglyMeasurable]
    change (∫ ω, 2 * (φa (st ω) * φb (st ω)) ∂P) * (∫ ω, z ω ∂P) = 0
    rw [integral_coord_gaussianNoiseMeasure, mul_zero]
  have hBz_eq : ∫ ω, ‖ΦB (st ω)‖ ^ 2 * z ω ^ 2 ∂P = ∫ ω, ‖ΦB (st ω)‖ ^ 2 ∂P := by
    rw [hind_Bx.integral_fun_mul_eq_mul_integral
      hB_sq_int.aestronglyMeasurable hz_int2.aestronglyMeasurable]
    change (∫ ω, ‖ΦB (st ω)‖ ^ 2 ∂P) * (∫ ω, z ω ^ 2 ∂P) = _
    rw [integral_coord_sq_gaussianNoiseMeasure, mul_one]
  have hbz_eq : ∫ ω, φb (st ω) ^ 2 * z ω ^ 2 ∂P = ∫ ω, φb (st ω) ^ 2 ∂P := by
    rw [hind_bψ.integral_fun_mul_eq_mul_integral
      hb_sq_int.aestronglyMeasurable hz_int2.aestronglyMeasurable]
    change (∫ ω, φb (st ω) ^ 2 ∂P) * (∫ ω, z ω ^ 2 ∂P) = _
    rw [integral_coord_sq_gaussianNoiseMeasure, mul_one]
  have hcongr : (fun ω ↦ ‖(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).1 - xj1Star‖ ^ 2 +
        |(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).2 - ψj1Star| ^ 2) =
      (fun ω ↦ (‖ΦA (st ω)‖ ^ 2 + ‖ΦB (st ω)‖ ^ 2 * z ω ^ 2 +
          (2 * inner ℝ (ΦA (st ω)) (ΦB (st ω))) * z ω) +
        (φa (st ω) ^ 2 + φb (st ω) ^ 2 * z ω ^ 2 + (2 * (φa (st ω) * φb (st ω))) * z ω)) := by
    funext ω
    rw [hx_split ω, hψ_split ω, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, sq_abs]; ring
  have hu_succ_eq : ∫ ω, (‖(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).1 - xj1Star‖ ^ 2 +
        |(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).2 - ψj1Star| ^ 2) ∂P =
      ∫ ω, (‖ΦA (st ω)‖ ^ 2 + φa (st ω) ^ 2) ∂P +
        (∫ ω, ‖ΦB (st ω)‖ ^ 2 ∂P + ∫ ω, φb (st ω) ^ 2 ∂P) := by
    have hBz_int : Integrable (fun ω ↦ ‖ΦB (st ω)‖ ^ 2 * z ω ^ 2) P :=
      hind_Bx.integrable_mul hB_sq_int hz_int2
    have hbz_int : Integrable (fun ω ↦ φb (st ω) ^ 2 * z ω ^ 2) P :=
      hind_bψ.integrable_mul hb_sq_int hz_int2
    have hcx_int : Integrable (fun ω ↦ (2 * inner ℝ (ΦA (st ω)) (ΦB (st ω))) * z ω) P :=
      hind_cx.integrable_mul hcross_x_int0 hz_int1
    have hcψ_int : Integrable (fun ω ↦ (2 * (φa (st ω) * φb (st ω))) * z ω) P :=
      hind_cψ.integrable_mul hcross_ψ_int0 hz_int1
    have hx12 : Integrable (fun ω ↦ ‖ΦA (st ω)‖ ^ 2 + ‖ΦB (st ω)‖ ^ 2 * z ω ^ 2) P :=
      hΦA_int2.add hBz_int
    have hx123 : Integrable (fun ω ↦ ‖ΦA (st ω)‖ ^ 2 + ‖ΦB (st ω)‖ ^ 2 * z ω ^ 2 +
        (2 * inner ℝ (ΦA (st ω)) (ΦB (st ω))) * z ω) P := hx12.add hcx_int
    have hψ12 : Integrable (fun ω ↦ φa (st ω) ^ 2 + φb (st ω) ^ 2 * z ω ^ 2) P :=
      hφa_int2.add hbz_int
    have hψ123 : Integrable (fun ω ↦ φa (st ω) ^ 2 + φb (st ω) ^ 2 * z ω ^ 2 +
        (2 * (φa (st ω) * φb (st ω))) * z ω) P := hψ12.add hcψ_int
    rw [hcongr, integral_add hx123 hψ123, integral_add hx12 hcx_int, integral_add hΦA_int2 hBz_int,
      integral_add hψ12 hcψ_int, integral_add hφa_int2 hbz_int, hcross_x_zero, hcross_ψ_zero,
      add_zero, add_zero, hBz_eq, hbz_eq, integral_add hΦA_int2 hφa_int2]
    ring
  have hB_bound : ∫ ω, ‖ΦB (st ω)‖ ^ 2 ∂P + ∫ ω, φb (st ω) ^ 2 ∂P ≤
      M_σ ^ 2 * (M_F ^ 2 + 1) * h ^ 2 := by
    have h1 : ∫ ω, ‖ΦB (st ω)‖ ^ 2 ∂P ≤ (h * M_σ * M_F) ^ 2 := by
      simpa only [integral_const, probReal_univ, one_smul] using integral_mono_of_nonneg (μ := P)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_const ((h * M_σ * M_F) ^ 2))
        (Filter.Eventually.of_forall fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hΦB_bd _) 2)
    have h2 : ∫ ω, φb (st ω) ^ 2 ∂P ≤ (h * M_σ) ^ 2 := by
      simpa only [integral_const, probReal_univ, one_smul] using integral_mono_of_nonneg (μ := P)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_const ((h * M_σ) ^ 2))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [← sq_abs (φb (st ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hφb_bd _) 2)
    linarith
  have hpw : ∀ ω, ‖ΦA (st ω)‖ ^ 2 + φa (st ω) ^ 2 ≤
      (1 + K₁ * h) * (‖(st ω).1 - xjStar‖ ^ 2 + |(st ω).2 - ψjStar| ^ 2) +
        (2 * C_ode ^ 2 * (T - s) + 4 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2 := fun ω ↦ by
    let e := ‖(st ω).1 - xjStar‖
    let d := |(st ω).2 - ψjStar|
    let F₁ := probFlowField T f g Shat (st ω).1 (st ω).2
    let F₀ := probFlowField T f g Shat xjStar ψjStar
    let μ₁ := μ tj (st ω).1 (st ω).2
    let μ₀ := μ tj xjStar ψjStar
    have hμF_lip : ‖μ₁ • F₁ - μ₀ • F₀‖ ≤ L_μF * (e + d) := by
      have hsplit : μ₁ • F₁ - μ₀ • F₀ = μ₁ • (F₁ - F₀) + (μ₁ - μ₀) • F₀ := by
        rw [smul_sub, sub_smul]; abel
      have h1 : ‖μ₁ • (F₁ - F₀)‖ ≤ M_μ * (L_F * (e + d)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hμ_bd _ _ _) (hF_lip _ _ _ _) (norm_nonneg _) hM_μ
      have h2 : ‖(μ₁ - μ₀) • F₀‖ ≤ (L_μ * (e + d)) * M_F := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hμ_lip_state _ _ _ _ _) (hF_bd _ _) (norm_nonneg _)
          (mul_nonneg hL_μ (add_nonneg (norm_nonneg _) (abs_nonneg _)))
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add h1 h2) |>.trans_eq (by dsimp only [L_μF]; ring)
    have hΦA_norm : ‖ΦA (st ω)‖ ≤ e + (h * L_μF * (e + d) + C_ode * h ^ 2) := by
      dsimp only [ΦA]; rw [add_sub_assoc]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      calc ‖h • (μ₁ • F₁ - μ₀ • F₀) - rx‖ ≤ ‖h • (μ₁ • F₁ - μ₀ • F₀)‖ + ‖rx‖ := norm_sub_le _ _
        _ ≤ h * (L_μF * (e + d)) + C_ode * h ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh_pos.le]
            exact add_le_add (mul_le_mul_of_nonneg_left hμF_lip hh_pos.le) hrx
        _ = h * L_μF * (e + d) + C_ode * h ^ 2 := by ring
    have hφa_abs : |φa (st ω)| ≤ d + (h * L_μ * (e + d) + C_ode * h ^ 2) := by
      dsimp only [φa]; rw [add_sub_assoc]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      calc |h * (μ₁ - μ₀) - rψ| ≤ |h * (μ₁ - μ₀)| + |rψ| := abs_sub _ _
        _ ≤ h * (L_μ * (e + d)) + C_ode * h ^ 2 := by
            rw [abs_mul, abs_of_nonneg hh_pos.le]
            exact add_le_add (mul_le_mul_of_nonneg_left (hμ_lip_state _ _ _ _ _) hh_pos.le) hrψ
        _ = h * L_μ * (e + d) + C_ode * h ^ 2 := by ring
    have hΦA_sq := sq_euler_drift_bound (norm_nonneg _) hh_pos.le hh_le hL_μF hΦA_norm
    have hφa_sq := sq_euler_drift_bound (abs_nonneg _) hh_pos.le hh_le hL_μ
      (by simpa only [add_comm e d] using hφa_abs)
    rw [sq_abs] at hφa_sq
    calc ‖ΦA (st ω)‖ ^ 2 + φa (st ω) ^ 2
      _ ≤ (e ^ 2 + (3 * L_μF + 1 + 4 * L_μF ^ 2 * (T - s)) * h * (e ^ 2 + d ^ 2) +
            (C_ode ^ 2 * (T - s) + 2 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2) +
          (d ^ 2 + (3 * L_μ + 1 + 4 * L_μ ^ 2 * (T - s)) * h * (d ^ 2 + e ^ 2) +
            (C_ode ^ 2 * (T - s) + 2 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2) :=
          add_le_add hΦA_sq hφa_sq
      _ = (1 + K₁ * h) * (e ^ 2 + d ^ 2) +
          (2 * C_ode ^ 2 * (T - s) + 4 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2 := by
          dsimp only [K₁]; ring
  have he_int : Integrable (fun ω ↦ ‖(st ω).1 - xjStar‖ ^ 2) P :=
    integrable_sq_of_le_add_const (fun ω ↦ ‖(st ω).1 - xjStar‖) (fun ω ↦ ‖(st ω).1‖) ‖xjStar‖
      ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable.comp hst_meas)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (norm_nonneg _) (hst_int 2)
      (fun _ ↦ norm_sub_le _ _)
  have hd_int : Integrable (fun ω ↦ |(st ω).2 - ψjStar| ^ 2) P :=
    integrable_sq_of_le_add_const (fun ω ↦ |(st ω).2 - ψjStar|) (fun ω ↦ |(st ω).2|) |ψjStar|
      ((continuous_abs.comp (continuous_snd.sub continuous_const)).measurable.comp hst_meas)
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (abs_nonneg _) (hψ_int 2)
      (fun _ ↦ abs_sub _ _)
  have hint_ed : Integrable (fun ω ↦ ‖(st ω).1 - xjStar‖ ^ 2 + |(st ω).2 - ψjStar| ^ 2) P :=
    he_int.add hd_int
  have h_lhs : Integrable (fun ω ↦ ‖ΦA (st ω)‖ ^ 2 + φa (st ω) ^ 2) P := hΦA_int2.add hφa_int2
  have h_rhs : Integrable (fun ω ↦
      (1 + K₁ * h) * (‖(st ω).1 - xjStar‖ ^ 2 + |(st ω).2 - ψjStar| ^ 2) +
        (2 * C_ode ^ 2 * (T - s) + 4 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2) P :=
    (hint_ed.const_mul (1 + K₁ * h)).add (integrable_const _)
  have hA_bound : ∫ ω, (‖ΦA (st ω)‖ ^ 2 + φa (st ω) ^ 2) ∂P ≤
      (1 + K₁ * h) * (∫ ω, (‖(st ω).1 - xjStar‖ ^ 2 + |(st ω).2 - ψjStar| ^ 2) ∂P) +
        (2 * C_ode ^ 2 * (T - s) + 4 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2 := by
    have hmono := integral_mono h_lhs h_rhs hpw
    rw [integral_add (hint_ed.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    exact hmono
  dsimp only
  calc ∫ ω, (‖(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).1 - xj1Star‖ ^ 2 +
          |(rolloutState T f g Shat μ lam s h N y φ (j + 1) ω).2 - ψj1Star| ^ 2) ∂P
    _ = ∫ ω, (‖ΦA (st ω)‖ ^ 2 + φa (st ω) ^ 2) ∂P +
          (∫ ω, ‖ΦB (st ω)‖ ^ 2 ∂P + ∫ ω, φb (st ω) ^ 2 ∂P) := hu_succ_eq
    _ ≤ ((1 + K₁ * h) * (∫ ω, (‖(st ω).1 - xjStar‖ ^ 2 + |(st ω).2 - ψjStar| ^ 2) ∂P) +
          (2 * C_ode ^ 2 * (T - s) + 4 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2) +
          M_σ ^ 2 * (M_F ^ 2 + 1) * h ^ 2 := add_le_add hA_bound hB_bound
    _ = (1 + K₁ * h) * (∫ ω, (‖(st ω).1 - xjStar‖ ^ 2 + |(st ω).2 - ψjStar| ^ 2) ∂P) +
          (M_σ ^ 2 * (M_F ^ 2 + 1) + 2 * C_ode ^ 2 * (T - s) +
            4 * C_ode ^ 2 * (T - s) ^ 2) * h ^ 2 := by ring

/-- **Global `L²` convergence of discrete Gaussian rollout to the exploratory ODE**:
under globally Lipschitz bounded `F` and `μ`, uniformly lower-bounded `0 < c_Q ≤ ‖Q‖`, and
measurable `Q`, the mean squared error on a uniform grid `h = (T - s) / N` satisfies `O(h)`
uniformly across all `k ≤ N` via step-`k` independence and `discrete_gronwall`. -/
theorem rolloutState_l2_error_le {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam s : ℝ} {y : H} {φ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {M_F L_F M_μ L_μ L_t c_Q : ℝ}
    (hsT : s < T) (hlam : 0 ≤ lam) (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂, |μ t x₁ ψ₁ - μ t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ (N k : ℕ), k ≤ N →
        ∫ ω,
          (‖(rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k ω).1 -
              xStar (s + (k : ℝ) * ((T - s) / N))‖ ^ 2 +
            |(rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k ω).2 -
              ψStar (s + (k : ℝ) * ((T - s) / N))| ^ 2)
          ∂(gaussianNoiseMeasure N) ≤ C_err * ((T - s) / N) := by
  have hM_F : 0 ≤ M_F := (norm_nonneg _).trans (hF_bd y φ)
  have hM_μ : 0 ≤ M_μ := (abs_nonneg _).trans (hμ_bd s y φ)
  let M_σ := Real.sqrt (lam / c_Q); have hM_σ : 0 ≤ M_σ := Real.sqrt_nonneg _
  have hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ :=
    fun x ψ ↦ Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlam hc_Q (hQ_lb x ψ))
  have hL_F : 0 ≤ L_F := by
    simpa only [sub_self, norm_zero, zero_sub, abs_neg, abs_one, zero_add, mul_one] using
      (norm_nonneg _).trans (hF_lip y y 0 1)
  have hL_μ : 0 ≤ L_μ := by
    simpa only [sub_self, norm_zero, zero_sub, abs_neg, abs_one, zero_add, mul_one] using
      (abs_nonneg _).trans (hμ_lip_state s y y 0 1)
  have hL_t : 0 ≤ L_t := by
    simpa only [zero_sub, abs_neg, abs_one, mul_one] using
      (abs_nonneg _).trans (hμ_lip_time 0 1 y φ)
  have hF_meas := measurable_of_lipschitz_state hF_lip
  have hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2) :=
    fun t ↦ measurable_of_lipschitz_state (hμ_lip_state t)
  let L_μF := M_μ * L_F + L_μ * M_F
  let C_ode := max (L_t * M_F + L_μF * (M_μ * M_F + M_μ)) (L_t + L_μ * (M_μ * M_F + M_μ))
  let K₁ := 3 * L_μF + 3 * L_μ + 2 + 4 * (L_μF ^ 2 + L_μ ^ 2) * (T - s)
  let K₂ := M_σ ^ 2 * (M_F ^ 2 + 1) + 2 * C_ode ^ 2 * (T - s) + 4 * C_ode ^ 2 * (T - s) ^ 2
  have hTs_pos : 0 < T - s := sub_pos.mpr hsT
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨(T - s) * K₂ * Real.exp (K₁ * (T - s)), by positivity, fun N k hkN ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · obtain rfl : k = 0 := Nat.le_zero.mp hkN; simp [hx0, hψ0]
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (T - s) / N
  have hh_pos : 0 < h := div_pos hTs_pos hN_real_pos
  let u : ℕ → ℝ := fun j ↦
    ∫ ω, (‖(rolloutState T f g Shat μ lam s h N y φ j ω).1 - xStar (s + (j : ℝ) * h)‖ ^ 2 +
      |(rolloutState T f g Shat μ lam s h N y φ j ω).2 - ψStar (s + (j : ℝ) * h)| ^ 2)
      ∂(gaussianNoiseMeasure N)
  have hu_nonneg : ∀ j, 0 ≤ u j :=
    fun j ↦ integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu0 : u 0 = 0 := by simp [u, hx0, hψ0]
  let u' : ℕ → ℝ := fun j ↦ u (min j N)
  have hrec' : ∀ j ≥ 0, u' (j + 1) ≤ (1 + K₁ * h) * u' j + K₂ * h ^ 2 := fun j _ ↦ by
    by_cases hjN : j < N
    · have h1 : min (j + 1) N = j + 1 := min_eq_left hjN
      have h2 : min j N = j := min_eq_left hjN.le
      simpa only [u', u, h1, h2] using rollout_step_l2_rec (y := y) (φ := φ) hsT htraj hQ_meas
        hF_meas hμ_meas hF_bd hF_lip hμ_bd hμ_lip_state hμ_lip_time hσ_bd hM_F hM_μ hM_σ hL_μ hL_t
        (by positivity) hjN
    · have hNj : N ≤ j := Nat.le_of_not_lt hjN
      simp only [u', min_eq_right (Nat.le_succ_of_le hNj), min_eq_right hNj]
      have huN : 0 ≤ u N := hu_nonneg N
      have hkh : 0 ≤ K₁ * h := mul_nonneg hK₁ hh_pos.le
      have hbh : 0 ≤ K₂ * h ^ 2 := mul_nonneg hK₂ (sq_nonneg _)
      nlinarith
  have hgron := discrete_gronwall (u := u') (n₀ := 0) (hu_nonneg _) hrec'
    (fun _ _ ↦ mul_nonneg hK₁ hh_pos.le) (fun _ _ ↦ mul_nonneg hK₂ (sq_nonneg _)) (Nat.zero_le k)
  rw [show u' k = u k by simp [u', min_eq_left hkN],
    show u' 0 = 0 by simp [u', hu0], zero_add] at hgron
  simp only [Finset.sum_const, Nat.card_Ico, tsub_zero, nsmul_eq_mul] at hgron
  have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
  have hkh_le : (k : ℝ) * h ≤ T - s := calc
    (k : ℝ) * h ≤ (N : ℝ) * ((T - s) / N) := by gcongr
    _ = T - s := by field_simp [hN_real_pos.ne']
  have hsum_b : (k : ℝ) * (K₂ * h ^ 2) ≤ (T - s) * K₂ * h := calc
    (k : ℝ) * (K₂ * h ^ 2) = ((k : ℝ) * h) * K₂ * h := by ring
    _ ≤ (T - s) * K₂ * h := by gcongr
  have hexp_le : Real.exp ((k : ℝ) * (K₁ * h)) ≤ Real.exp (K₁ * (T - s)) :=
    Real.exp_le_exp.mpr <| calc (k : ℝ) * (K₁ * h) = K₁ * ((k : ℝ) * h) := by ring
      _ ≤ K₁ * (T - s) := by gcongr
  calc u k ≤ (k : ℝ) * (K₂ * h ^ 2) * Real.exp ((k : ℝ) * (K₁ * h)) := hgron
    _ ≤ ((T - s) * K₂ * h) * Real.exp (K₁ * (T - s)) := by gcongr
    _ = ((T - s) * K₂ * Real.exp (K₁ * (T - s))) * h := by ring

omit [CompleteSpace H] in
private lemma riemann_sum_l2_gap {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam s : ℝ} {y : H} {φ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {M_F M_μ M_σ C_err : ℝ} {G : ℝ × H × ℝ → ℝ} {M_G L_G : ℝ} (hsT : s < T)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F) (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤ M_σ)
    (hG_meas : Measurable G) (hG_bd : ∀ p, |G p| ≤ M_G)
    (hG_lip : ∀ p₁ p₂ : ℝ × H × ℝ,
      |G p₁ - G p₂| ≤ L_G * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|))
    (hL_G : 0 ≤ L_G)
    (hl2 : ∀ (N k : ℕ), k ≤ N →
      ∫ ω, (‖(rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k ω).1 -
            xStar (s + (k : ℝ) * ((T - s) / N))‖ ^ 2 +
          |(rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k ω).2 -
            ψStar (s + (k : ℝ) * ((T - s) / N))| ^ 2) ∂(gaussianNoiseMeasure N) ≤
        C_err * ((T - s) / N))
    {N : ℕ} (hN_pos : 0 < N) :
    |(∫ ω, ∑ k : Fin N, ((T - s) / N) * G (s + (k.1 : ℝ) * ((T - s) / N),
          rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω)
        ∂(gaussianNoiseMeasure N)) -
      (∑ k : Fin N, ((T - s) / N) * G (s + (k.1 : ℝ) * ((T - s) / N),
        xStar (s + (k.1 : ℝ) * ((T - s) / N)), ψStar (s + (k.1 : ℝ) * ((T - s) / N))))| ≤
      (T - s) * L_G * Real.sqrt (2 * C_err * ((T - s) / N)) := by
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (T - s) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hsT) hN_real_pos
  let P := gaussianNoiseMeasure N
  let xω : Fin N → (Fin N → ℝ) → H × ℝ := fun k ↦ rolloutState T f g Shat μ lam s h N y φ k.1
  have h_pair_meas : ∀ k : Fin N, Measurable (fun ω ↦ (s + (k.1 : ℝ) * h, xω k ω)) := fun k ↦
    (measurable_const : Measurable (fun _ : Fin N → ℝ ↦ s + (k.1 : ℝ) * h)).prodMk
      (measurable_rolloutState lam s h N y φ hF_meas hQ_meas (fun _ ↦ hμ_meas _) k.1)
  have hG_int_k : ∀ k : Fin N, Integrable (fun ω ↦ G (s + (k.1 : ℝ) * h, xω k ω)) P := fun k ↦
    .of_bound (hG_meas.comp (h_pair_meas k)).aestronglyMeasurable M_G
      (Filter.Eventually.of_forall fun _ ↦ hG_bd _)
  have hI_eq : ∫ ω, ∑ k : Fin N, h * G (s + (k.1 : ℝ) * h, xω k ω) ∂P =
      ∑ k : Fin N, h * ∫ ω, G (s + (k.1 : ℝ) * h, xω k ω) ∂P := by
    rw [integral_finsetSum _ fun k _ ↦ (hG_int_k k).const_mul h]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  let g_k : Fin N → (Fin N → ℝ) → ℝ := fun k ω ↦
    G (s + (k.1 : ℝ) * h, xω k ω) -
      G (s + (k.1 : ℝ) * h, xStar (s + (k.1 : ℝ) * h), ψStar (s + (k.1 : ℝ) * h))
  have hg_int : ∀ k : Fin N, Integrable (g_k k) P := fun k ↦ (hG_int_k k).sub (integrable_const _)
  have hdiff_sum :
      (∑ k : Fin N, h * ∫ ω, G (s + (k.1 : ℝ) * h, xω k ω) ∂P) -
        (∑ k : Fin N, h * G (s + (k.1 : ℝ) * h, xStar (s + (k.1 : ℝ) * h),
          ψStar (s + (k.1 : ℝ) * h))) = ∑ k : Fin N, h * ∫ ω, g_k k ω ∂P := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, integral_sub (hG_int_k k) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hk_bd : ∀ k : Fin N, |∫ ω, g_k k ω ∂P| ≤ L_G * Real.sqrt (2 * C_err * h) := fun k ↦ by
    let tk := s + (k.1 : ℝ) * h
    let Δ : (Fin N → ℝ) → ℝ := fun ω ↦ ‖(xω k ω).1 - xStar tk‖ + |(xω k ω).2 - ψStar tk|
    have hst_meas := measurable_rolloutState lam s h N y φ hF_meas hQ_meas (fun _ ↦ hμ_meas _) k.1
    have hΔ_meas : Measurable Δ :=
      (continuous_norm.measurable.comp ((continuous_fst.measurable.comp hst_meas).sub
        measurable_const)).add
        (continuous_abs.measurable.comp ((continuous_snd.measurable.comp hst_meas).sub
          measurable_const))
    have hst1 : Integrable (fun ω ↦ ‖(xω k ω).1‖) P := by
      simpa only [pow_one] using integrable_rolloutState_fst_norm_pow lam s h N y φ hF_meas
        hQ_meas (fun _ ↦ hμ_meas _) hF_bd hμ_bd hσ_bd k.1 1
    have hst2 := integrable_rolloutState_fst_norm_pow lam s h N y φ hF_meas hQ_meas
      (fun _ ↦ hμ_meas _) hF_bd hμ_bd hσ_bd k.1 2
    have hψ1 : Integrable (fun ω ↦ |(xω k ω).2|) P := by
      simpa only [pow_one] using integrable_rolloutState_snd_abs_pow lam s h N y φ hF_meas
        hQ_meas (fun _ ↦ hμ_meas _) hF_bd hμ_bd hσ_bd k.1 1
    have hψ2 := integrable_rolloutState_snd_abs_pow lam s h N y φ hF_meas hQ_meas
      (fun _ ↦ hμ_meas _) hF_bd hμ_bd hσ_bd k.1 2
    have h_dom1 : Integrable (fun ω ↦ (‖(xω k ω).1‖ + ‖xStar tk‖) + (|(xω k ω).2| + |ψStar tk|))
        P := (hst1.add (integrable_const _)).add (hψ1.add (integrable_const _))
    have hΔ_int1 : Integrable Δ P :=
      h_dom1.mono' hΔ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact add_le_add (norm_sub_le _ _) (abs_sub _ _))
    have he_int : Integrable (fun ω ↦ ‖(xω k ω).1 - xStar tk‖ ^ 2) P :=
      integrable_sq_of_le_add_const (fun ω ↦ ‖(xω k ω).1 - xStar tk‖) (fun ω ↦ ‖(xω k ω).1‖)
        ‖xStar tk‖ (continuous_norm.measurable.comp ((continuous_fst.measurable.comp hst_meas).sub
          measurable_const)) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (norm_nonneg _)
        hst2 (fun _ ↦ norm_sub_le _ _)
    have hd_int : Integrable (fun ω ↦ |(xω k ω).2 - ψStar tk| ^ 2) P :=
      integrable_sq_of_le_add_const (fun ω ↦ |(xω k ω).2 - ψStar tk|) (fun ω ↦ |(xω k ω).2|)
        |ψStar tk| (continuous_abs.measurable.comp ((continuous_snd.measurable.comp hst_meas).sub
          measurable_const)) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (abs_nonneg _)
        hψ2 (fun _ ↦ abs_sub _ _)
    have h_sum_int : Integrable (fun ω ↦ ‖(xω k ω).1 - xStar tk‖ ^ 2 + |(xω k ω).2 - ψStar tk| ^ 2)
        P := he_int.add hd_int
    have hpw_sq : ∀ ω, Δ ω ^ 2 ≤ 2 * (‖(xω k ω).1 - xStar tk‖ ^ 2 + |(xω k ω).2 - ψStar tk| ^ 2) :=
      fun ω ↦ by
        have hsq := add_pow_le (norm_nonneg ((xω k ω).1 - xStar tk))
          (abs_nonneg ((xω k ω).2 - ψStar tk)) 2
        simpa only [Nat.add_one_sub_one, pow_one] using hsq
    have hΔ_int2 : Integrable (fun ω ↦ Δ ω ^ 2) P :=
      (h_sum_int.const_mul 2).mono' (hΔ_meas.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw_sq ω)
    have hΔ_memLp2 : MemLp Δ 2 P := by
      rw [← integrable_norm_rpow_iff hΔ_meas.aestronglyMeasurable (by simp) (by simp)]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hΔ_int2
    have hvar := variance_nonneg Δ P
    rw [variance_eq_sub hΔ_memLp2] at hvar
    have hΔ_sq_le : ∫ ω, Δ ω ^ 2 ∂P ≤ 2 * C_err * h :=
      ((integral_mono hΔ_int2 (h_sum_int.const_mul 2) hpw_sq).trans_eq
        (integral_const_mul _ _)).trans
          (mul_le_mul_of_nonneg_left (hl2 N k.1 k.2.le) (by norm_num)) |>.trans_eq (by ring)
    have hΔ_int_le : ∫ ω, Δ ω ∂P ≤ Real.sqrt (2 * C_err * h) := by
      have h0 : 0 ≤ ∫ ω, Δ ω ∂P :=
        integral_nonneg fun _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _)
      rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt ((sub_nonneg.mp hvar).trans hΔ_sq_le)
    calc |∫ ω, g_k k ω ∂P| ≤ ∫ ω, |g_k k ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, L_G * Δ ω ∂P := by
          refine integral_mono (hg_int k).abs (hΔ_int1.const_mul L_G) fun ω ↦ ?_
          simpa only [g_k, tk, xω, sub_self, abs_zero, zero_add] using
            hG_lip (tk, xω k ω) (tk, xStar tk, ψStar tk)
      _ = L_G * ∫ ω, Δ ω ∂P := integral_const_mul _ _
      _ ≤ L_G * Real.sqrt (2 * C_err * h) := by gcongr
  rw [hI_eq, hdiff_sum]
  calc |∑ k : Fin N, h * ∫ ω, g_k k ω ∂P|
    _ ≤ ∑ k : Fin N, |h * ∫ ω, g_k k ω ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin N, h * |∫ ω, g_k k ω ∂P| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg hh_pos.le]
    _ ≤ ∑ _k : Fin N, h * (L_G * Real.sqrt (2 * C_err * h)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_bd k) hh_pos.le
    _ = (T - s) * L_G * Real.sqrt (2 * C_err * h) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hNh : (N : ℝ) * h = T - s := by dsimp only [h]; field_simp [hN_real_pos.ne']
        rw [← mul_assoc, ← mul_assoc, hNh]

/-- **Riemann-sum convergence of expected discrete Gaussian rollout**: for uniformly bounded
Lipschitz `F`, `μ`, `G`, measurable `Q`, and `0 < c_Q ≤ ‖Q‖`, the expected Riemann sum along the
discrete Gaussian rollout converges to the integral along `(xStar, ψStar)` as `N → ∞`. -/
theorem tendsto_expectation_riemann_sum {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam s : ℝ} {y : H} {φ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {M_F L_F M_μ L_μ L_t c_Q : ℝ}
    (hsT : s < T) (hlam : 0 ≤ lam) (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μ s xStar ψStar)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂, |μ t x₁ ψ₁ - μ t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    {G : ℝ × H × ℝ → ℝ} {M_G L_G : ℝ} (hG_bd : ∀ p, |G p| ≤ M_G)
    (hG_lip : ∀ p₁ p₂ : ℝ × H × ℝ,
      |G p₁ - G p₂| ≤ L_G * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, ∑ k : Fin N, ((T - s) / N) *
        G (s + (k.1 : ℝ) * ((T - s) / N),
          rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω)
        ∂(gaussianNoiseMeasure N))
      atTop (𝓝 (∫ t in s..T, G (t, xStar t, ψStar t))) := by
  obtain ⟨C_err, _, hl2⟩ := rolloutState_l2_error_le hsT hlam hx0 hψ0 htraj hQ_meas
    hF_bd hF_lip hμ_bd hμ_lip_state hμ_lip_time hc_Q hQ_lb
  have hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤
      Real.sqrt (lam / c_Q) :=
    fun x ψ ↦ Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlam hc_Q (hQ_lb x ψ))
  have hM_F : 0 ≤ M_F := (norm_nonneg _).trans (hF_bd y φ)
  have hM_μ : 0 ≤ M_μ := (abs_nonneg _).trans (hμ_bd s y φ)
  have hL_G : 0 ≤ L_G := by
    simpa only [zero_sub, abs_neg, abs_one, sub_self, norm_zero, abs_zero, add_zero, mul_one] using
      (abs_nonneg _).trans (hG_lip (0, y, 0) (1, y, 0))
  have hF_meas := measurable_of_lipschitz_state hF_lip
  have hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2) :=
    fun t ↦ measurable_of_lipschitz_state (hμ_lip_state t)
  have hG_meas : Measurable G := (continuous_of_lipschitz_triple hG_lip).measurable
  let bound : ℕ → ℝ := fun N ↦ (T - s) * L_G * Real.sqrt (2 * C_err * ((T - s) / N)) +
    L_G * (1 + M_μ * M_F + M_μ) * (T - s) * ((T - s) / N)
  have h_diff_bound : ∀ᶠ N : ℕ in atTop, ‖(∫ ω, ∑ k : Fin N, ((T - s) / N) *
        G (s + (k.1 : ℝ) * ((T - s) / N),
          rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω)
        ∂(gaussianNoiseMeasure N)) - ∫ t in s..T, G (t, xStar t, ψStar t)‖ ≤ bound N := by
    rw [eventually_atTop]; refine ⟨1, fun N hN ↦ ?_⟩
    have hIR := riemann_sum_l2_gap hsT hF_meas hQ_meas hμ_meas hF_bd hμ_bd hσ_bd hG_meas
      hG_bd hG_lip hL_G hl2 hN
    have hRI := riemann_sum_det_gap hsT htraj hF_bd hμ_bd hG_lip hL_G hM_F hM_μ hN
    rw [Real.norm_eq_abs]; exact (abs_sub_le _ _ _).trans (add_le_add hIR hRI)
  have h_h_tendsto : Tendsto (fun N : ℕ ↦ (T - s) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_bound_tendsto : Tendsto bound atTop (𝓝 0) := by
    have harg : Tendsto (fun N : ℕ ↦ 2 * C_err * ((T - s) / (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h_h_tendsto
    have hsq : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * C_err * ((T - s) / (N : ℝ)))) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp harg
    have h1 : Tendsto (fun N : ℕ ↦ (T - s) * L_G * Real.sqrt (2 * C_err * ((T - s) / N)))
        atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hsq
    have h2 : Tendsto (fun N : ℕ ↦ L_G * (1 + M_μ * M_F + M_μ) * (T - s) * ((T - s) / N))
        atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul h_h_tendsto
    simpa only [bound, add_zero] using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    h_diff_bound h_bound_tendsto

end Convergence

end Papers.arxiv_2607_02137

end
