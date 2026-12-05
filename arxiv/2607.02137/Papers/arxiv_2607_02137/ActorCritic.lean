/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v5),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2607_02137.VectorMomentConditions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Actor--Critic Update Rules, Convergence, and Algorithm 1 for ART-RL

Formalization of Sections 5.2–5.3 and Algorithm 1 (`alg:art-rl-actor-critic`) of
`main.tex` (`arXiv:2607.02137v5`):
- Continuous-time (`\eqref{eq_updating_rules}`, `\eqref{eq_updating_alpha}`) and time-discretized
  (`\eqref{eq_disc_updating_rules}`, `\eqref{eq_disc_updating_alpha}`) stochastic approximation
  update rules and multi-episode Algorithm 1 loop `artRlActorCritic` via `Dynamics.stateRollout`.
- The `ε`-clamped Algorithm 1 rollout (`q_{n,k} = |Q(x_n(t_k), ψ_n(t_k))| ∨ ε`),
  `clampedRolloutStep`/`State`/`Control`, `artRlStepClamped`, and `artRlActorCriticClamped`,
  together with exact agreement when `ε ≤ ‖Q‖` (or `ε = 0`) and variance safety for `0 < ε`.
- Equivalence with vector moment conditions, Riemann convergence from discrete to continuous
  updates, zero-bias/policy-gradient expectation limits, and `λ = 0` deterministic degeneracy.
- Concrete 2D `EuclideanSpace ℝ (Fin 2)` + `twoLayerAnn` + Robbins-Monro step-size instantiation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal Topology

namespace Papers.arxiv_2607_02137

/-! ### 3. Continuous & Discretized Actor-Critic Update Rules and Algorithm 1 -/

section UpdateRules

variable {H Θc Θa : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc]
  [NormedAddCommGroup Θa] [InnerProductSpace ℝ Θa] [CompleteSpace Θa]

/-- Critic parameter gradient `∂_{θ_c} NN_c(θ_c, t, x, ψ)`. -/
noncomputable def criticTestGrad (NN_c : Θc → ℝ → H → ℝ → ℝ) (θc : Θc)
    (t : ℝ) (x : H) (ψ : ℝ) : Θc :=
  gradient (fun θ ↦ NN_c θ t x ψ) θc

/-- Actor parameter gradient `∂_{θ_a} NN_a(θ_a, t, x, ψ)`. -/
noncomputable def actorTestGrad (NN_a : Θa → ℝ → H → ℝ → ℝ) (θa : Θa)
    (t : ℝ) (x : H) (ψ : ℝ) : Θa :=
  gradient (fun θ ↦ NN_a θ t x ψ) θa

/-- Continuous-time temporal-difference integrand density along `(x, ψ, θ)`:
`d/dt Vhat^{θ_c}(t, x(t), ψ(t)) - (‖Q(x(t), ψ(t))‖ θ(t)^2 + γ θ(t))`. -/
noncomputable def contCriticTDIntegrand (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc)
    (x : ℝ → H) (ψ θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ)) t -
    (‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 + γ * θ t)

/-- Continuous-time critic parameter increment
`\int_0^T ∂_{θc} NN_c * [d Vhat - (‖Q‖ θ^2 + γ θ) dt]`. -/
noncomputable def contCriticIncrement (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc)
    (x : ℝ → H) (ψ θ : ℝ → ℝ) : Θc :=
  ∫ t in (0 : ℝ)..T, contCriticTDIntegrand T f g Shat NN_c lam γ θc x ψ θ t •
    criticTestGrad NN_c θc t (x t) (ψ t)

/-- Continuous-time actor parameter policy-gradient increment along `(x, ψ, θ)`. -/
noncomputable def contActorIncrement (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc) (θa : Θa)
    (x : ℝ → H) (ψ θ : ℝ → ℝ) : Θa :=
  ∫ t in (0 : ℝ)..T, ((θ t - NN_a θa t (x t) (ψ t)) *
      contCriticTDIntegrand T f g Shat NN_c lam γ θc x ψ θ t) •
    actorTestGrad NN_a θa t (x t) (ψ t)

/-- Continuous-time critic parameter update `θ_{c,n+1} = θ_{c,n} + a_n • Δ_c`. -/
noncomputable def contCriticUpdate (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam γ a : ℝ) (θc : Θc)
    (x : ℝ → H) (ψ θ : ℝ → ℝ) : Θc :=
  θc + a • contCriticIncrement T f g Shat NN_c lam γ θc x ψ θ

/-- Continuous-time actor parameter update `θ_{a,n+1} = θ_{a,n} + a_n • Δ_a`. -/
noncomputable def contActorUpdate (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam γ a : ℝ) (θc : Θc) (θa : Θa)
    (x : ℝ → H) (ψ θ : ℝ → ℝ) : Θa :=
  θa + a • contActorIncrement T f g Shat NN_c NN_a lam γ θc θa x ψ θ

/-- Discrete-time TD residual on a uniform `K`-step grid `t_k = k * Δt` (`Δt = T / K`) along
trajectory `(x, ψ, θ)`:
`(Vhat_{k+1} - Vhat_k) - (‖Q(x_k, ψ_k)‖ θ_k^2 + γ θ_k) Δt`. -/
noncomputable def discTDError (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc)
    (K : ℕ) (x : ℕ → H) (ψ θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  let Δt := T / (K : ℝ)
  paramValue NN_c lam θc ((k + 1 : ℕ) * Δt) (x (k + 1)) (ψ (k + 1)) -
    paramValue NN_c lam θc ((k : ℝ) * Δt) (x k) (ψ k) -
    (‖eulerErrorCoeff T f g Shat (x k) (ψ k)‖ * θ k ^ 2 + γ * θ k) * Δt

omit [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc] in
lemma discTDError_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc)
    (K : ℕ) (x : ℕ → H) (ψ θ : ℕ → ℝ) (k : ℕ) :
    discTDError T f g Shat NN_c lam γ θc K x ψ θ k =
      paramValue NN_c lam θc ((k + 1 : ℕ) * (T / (K : ℝ))) (x (k + 1)) (ψ (k + 1)) -
        paramValue NN_c lam θc ((k : ℝ) * (T / (K : ℝ))) (x k) (ψ k) -
        (‖eulerErrorCoeff T f g Shat (x k) (ψ k)‖ * θ k ^ 2 + γ * θ k) * (T / (K : ℝ)) := by rfl

/-- Time-discretized critic gradient increment over a uniform `K`-step grid. -/
noncomputable def discCriticIncrement (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc)
    (K : ℕ) (x : ℕ → H) (ψ θ : ℕ → ℝ) : Θc :=
  ∑ k : Fin K, discTDError T f g Shat NN_c lam γ θc K x ψ θ k.1 •
    criticTestGrad NN_c θc ((k.1 : ℝ) * (T / (K : ℝ))) (x k.1) (ψ k.1)

/-- Time-discretized actor policy-gradient increment over a uniform `K`-step grid. -/
noncomputable def discActorIncrement (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc) (θa : Θa)
    (K : ℕ) (x : ℕ → H) (ψ θ : ℕ → ℝ) : Θa :=
  ∑ k : Fin K, ((θ k.1 - NN_a θa ((k.1 : ℝ) * (T / (K : ℝ))) (x k.1) (ψ k.1)) *
      discTDError T f g Shat NN_c lam γ θc K x ψ θ k.1) •
    actorTestGrad NN_a θa ((k.1 : ℝ) * (T / (K : ℝ))) (x k.1) (ψ k.1)

/-- Time-discretized critic parameter update `θc + a • discCriticIncrement ...`. -/
noncomputable def discCriticUpdate (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam γ a : ℝ) (θc : Θc)
    (K : ℕ) (x : ℕ → H) (ψ θ : ℕ → ℝ) : Θc :=
  θc + a • discCriticIncrement T f g Shat NN_c lam γ θc K x ψ θ

/-- Time-discretized actor parameter update `θa + a • discActorIncrement ...`. -/
noncomputable def discActorUpdate (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam γ a : ℝ) (θc : Θc) (θa : Θa)
    (K : ℕ) (x : ℕ → H) (ψ θ : ℕ → ℝ) : Θa :=
  θa + a • discActorIncrement T f g Shat NN_c NN_a lam γ θc θa K x ψ θ

/-- Lagrange multiplier update `γ_{n+1} = γ_n + a_n * (ψ_n(T) - T)`. -/
@[expose] def multiplierUpdate (T γ a ψ_T : ℝ) : ℝ :=
  γ + a * (ψ_T - T)

@[simp]
lemma multiplierUpdate_apply (T γ a ψ_T : ℝ) :
    multiplierUpdate T γ a ψ_T = γ + a * (ψ_T - T) := by rfl

/-- Stationary condition for the Lagrange multiplier: when `a ≠ 0`, `multiplierUpdate T γ a ψ_T = γ`
iff the terminal time-budget constraint `ψ_T = T` holds. -/
theorem multiplierUpdate_fixed_iff {T γ a ψ_T : ℝ} (ha : a ≠ 0) :
    multiplierUpdate T γ a ψ_T = γ ↔ ψ_T = T := by
  simp only [multiplierUpdate_apply, add_eq_left, mul_eq_zero, ha, false_or, sub_eq_zero]

/-- One outer actor--critic iteration: simulate the `K`-step Gaussian policy rollout from
`(x₀, ψ₀)` with noise `ω : Fin K → ℝ`, then update `(θc, θa, γ)`. -/
noncomputable def artRlStep (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (K : ℕ)
    (a : ℝ) (state : Θc × Θa × ℝ) (x₀ : H) (ψ₀ : ℝ) (ω : Fin K → ℝ) : Θc × Θa × ℝ :=
  let h := T / (K : ℝ)
  let st := fun k ↦ rolloutState T f g Shat (NN_a state.2.1) lam 0 h K x₀ ψ₀ k ω
  let x := fun k ↦ (st k).1
  let ψ := fun k ↦ (st k).2
  let θ := fun k ↦ rolloutControl T f g Shat (NN_a state.2.1) lam 0 h K x₀ ψ₀ k ω
  (discCriticUpdate T f g Shat NN_c lam state.2.2 a state.1 K x ψ θ,
   discActorUpdate T f g Shat NN_c NN_a lam state.2.2 a state.1 state.2.1 K x ψ θ,
   multiplierUpdate T state.2.2 a (ψ K))

/-- **Multi-episode ART-RL actor--critic loop**: outer iteration over `n : ℕ` via
`Dynamics.stateRollout`, updating `(θc_n, θa_n, γ_n)` from `(θc₀, θa₀, γ₀)`. -/
noncomputable def artRlActorCritic (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (K : ℕ)
    (a : ℕ → ℝ) (initState : ℕ → H × ℝ) (noise : ℕ → Fin K → ℝ)
    (θ₀ : Θc × Θa × ℝ) : ℕ → Θc × Θa × ℝ :=
  PaperLib.Dynamics.stateRollout
    (fun n params inp ↦
      artRlStep T f g Shat NN_c NN_a lam K (a n) params inp.1.1 inp.1.2 inp.2)
    θ₀ (fun n ↦ (initState n, noise n))

@[simp]
lemma artRlActorCritic_zero (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (K : ℕ)
    (a : ℕ → ℝ) (initState : ℕ → H × ℝ) (noise : ℕ → Fin K → ℝ)
    (θ₀ : Θc × Θa × ℝ) :
    artRlActorCritic T f g Shat NN_c NN_a lam K a initState noise θ₀ 0 = θ₀ := by
  simp [artRlActorCritic]

@[simp]
lemma artRlActorCritic_succ (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (K : ℕ)
    (a : ℕ → ℝ) (initState : ℕ → H × ℝ) (noise : ℕ → Fin K → ℝ)
    (θ₀ : Θc × Θa × ℝ) (n : ℕ) :
    artRlActorCritic T f g Shat NN_c NN_a lam K a initState noise θ₀ (n + 1) =
      artRlStep T f g Shat NN_c NN_a lam K (a n)
        (artRlActorCritic T f g Shat NN_c NN_a lam K a initState noise θ₀ n)
        (initState n).1 (initState n).2 (noise n) := by
  simp [artRlActorCritic]

/-- One discrete stochastic Euler transition step under the `ε`-clamped Gaussian policy with
variance `λ / (‖Q(x, ψ)‖ ∨ ε)` driven by standard normal innovation `z`. -/
@[expose] noncomputable def clampedRolloutStep (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam ε s h : ℝ) (k : ℕ) (state : H × ℝ) (z : ℝ) : H × ℝ :=
  let q := max ‖eulerErrorCoeff T f g Shat state.1 state.2‖ ε
  let σ := Real.sqrt (lam / q)
  let θ := μ (s + (k : ℝ) * h) state.1 state.2 + σ * z
  (state.1 + h • (θ • probFlowField T f g Shat state.1 state.2), state.2 + h * θ)

lemma clampedRolloutStep_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam ε s h : ℝ) (k : ℕ) :
    clampedRolloutStep T f g Shat μ lam ε s h k = fun state z ↦
      let q := max ‖eulerErrorCoeff T f g Shat state.1 state.2‖ ε
      let σ := Real.sqrt (lam / q)
      let θ := μ (s + (k : ℝ) * h) state.1 state.2 + σ * z
      (state.1 + h • (θ • probFlowField T f g Shat state.1 state.2), state.2 + h * θ) := rfl

@[simp]
lemma clampedRolloutStep_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam ε s h : ℝ) (k : ℕ) (state : H × ℝ) (z : ℝ) :
    clampedRolloutStep T f g Shat μ lam ε s h k state z =
      (state.1 + h • ((μ (s + (k : ℝ) * h) state.1 state.2 +
          Real.sqrt (lam / max ‖eulerErrorCoeff T f g Shat state.1 state.2‖ ε) * z) •
        probFlowField T f g Shat state.1 state.2),
        state.2 + h * (μ (s + (k : ℝ) * h) state.1 state.2 +
          Real.sqrt (lam / max ‖eulerErrorCoeff T f g Shat state.1 state.2‖ ε) * z)) := rfl

/-- Recursive `ε`-clamped discrete-time rollout `(x_k, ψ_k)` starting from `(y, φ)` at step `k`
driven by noise sequence `ω : Fin N → ℝ`. -/
@[expose] noncomputable def clampedRolloutState (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam ε s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) :
    ℕ → (Fin N → ℝ) → H × ℝ
  | 0, _ => (y, φ)
  | k + 1, ω =>
    clampedRolloutStep T f g Shat μ lam ε s h k
      (clampedRolloutState T f g Shat μ lam ε s h N y φ k ω)
      (if hk : k < N then ω ⟨k, hk⟩ else 0)

@[simp]
lemma clampedRolloutState_zero (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam ε s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (ω : Fin N → ℝ) :
    clampedRolloutState T f g Shat μ lam ε s h N y φ 0 ω = (y, φ) := rfl

@[simp]
lemma clampedRolloutState_succ (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam ε s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ) (ω : Fin N → ℝ) :
    clampedRolloutState T f g Shat μ lam ε s h N y φ (k + 1) ω =
      clampedRolloutStep T f g Shat μ lam ε s h k
        (clampedRolloutState T f g Shat μ lam ε s h N y φ k ω)
        (if hk : k < N then ω ⟨k, hk⟩ else 0) := rfl

/-- Step-`k` randomized rate control `θ_k` sampled from
`N(μ(t_k, x_k, ψ_k), λ / (‖Q(x_k, ψ_k)‖ ∨ ε))`. -/
@[expose] noncomputable def clampedRolloutControl (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam ε s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ)
    (ω : Fin N → ℝ) : ℝ :=
  let st := clampedRolloutState T f g Shat μ lam ε s h N y φ k ω
  let σ := Real.sqrt (lam / max ‖eulerErrorCoeff T f g Shat st.1 st.2‖ ε)
  let z := if hk : k < N then ω ⟨k, hk⟩ else 0
  μ (s + (k : ℝ) * h) st.1 st.2 + σ * z

lemma clampedRolloutControl_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam ε s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ) :
    clampedRolloutControl T f g Shat μ lam ε s h N y φ k = fun ω ↦
      let st := clampedRolloutState T f g Shat μ lam ε s h N y φ k ω
      let σ := Real.sqrt (lam / max ‖eulerErrorCoeff T f g Shat st.1 st.2‖ ε)
      let z := if hk : k < N then ω ⟨k, hk⟩ else 0
      μ (s + (k : ℝ) * h) st.1 st.2 + σ * z := rfl

@[simp]
lemma clampedRolloutControl_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (μ : ℝ → H → ℝ → ℝ)
    (lam ε s h : ℝ) (N : ℕ) (y : H) (φ : ℝ) (k : ℕ) (ω : Fin N → ℝ) :
    clampedRolloutControl T f g Shat μ lam ε s h N y φ k ω =
      μ (s + (k : ℝ) * h) (clampedRolloutState T f g Shat μ lam ε s h N y φ k ω).1
          (clampedRolloutState T f g Shat μ lam ε s h N y φ k ω).2 +
        Real.sqrt (lam / max ‖eulerErrorCoeff T f g Shat
          (clampedRolloutState T f g Shat μ lam ε s h N y φ k ω).1
          (clampedRolloutState T f g Shat μ lam ε s h N y φ k ω).2‖ ε) *
        (if hk : k < N then ω ⟨k, hk⟩ else 0) := rfl

/-- One outer `ε`-clamped actor--critic iteration: simulate the `K`-step Gaussian policy
rollout with clamped variance `λ / (‖Q‖ ∨ ε)` from `(x₀, ψ₀)` with noise `ω : Fin K → ℝ`,
then update `(θc, θa, γ)`. -/
noncomputable def artRlStepClamped (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam ε : ℝ) (K : ℕ)
    (a : ℝ) (state : Θc × Θa × ℝ) (x₀ : H) (ψ₀ : ℝ) (ω : Fin K → ℝ) : Θc × Θa × ℝ :=
  let h := T / (K : ℝ)
  let st := fun k ↦ clampedRolloutState T f g Shat (NN_a state.2.1) lam ε 0 h K x₀ ψ₀ k ω
  let x := fun k ↦ (st k).1
  let ψ := fun k ↦ (st k).2
  let θ := fun k ↦ clampedRolloutControl T f g Shat (NN_a state.2.1) lam ε 0 h K x₀ ψ₀ k ω
  (discCriticUpdate T f g Shat NN_c lam state.2.2 a state.1 K x ψ θ,
   discActorUpdate T f g Shat NN_c NN_a lam state.2.2 a state.1 state.2.1 K x ψ θ,
   multiplierUpdate T state.2.2 a (ψ K))

/-- **Multi-episode `ε`-clamped ART-RL actor--critic loop**: outer iteration over `n : ℕ` via
`Dynamics.stateRollout`, updating `(θc_n, θa_n, γ_n)` from `(θc₀, θa₀, γ₀)`. -/
noncomputable def artRlActorCriticClamped (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam ε : ℝ) (K : ℕ)
    (a : ℕ → ℝ) (initState : ℕ → H × ℝ) (noise : ℕ → Fin K → ℝ)
    (θ₀ : Θc × Θa × ℝ) : ℕ → Θc × Θa × ℝ :=
  PaperLib.Dynamics.stateRollout
    (fun n params inp ↦
      artRlStepClamped T f g Shat NN_c NN_a lam ε K (a n) params inp.1.1 inp.1.2 inp.2)
    θ₀ (fun n ↦ (initState n, noise n))

@[simp]
lemma artRlActorCriticClamped_zero (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam ε : ℝ) (K : ℕ)
    (a : ℕ → ℝ) (initState : ℕ → H × ℝ) (noise : ℕ → Fin K → ℝ)
    (θ₀ : Θc × Θa × ℝ) :
    artRlActorCriticClamped T f g Shat NN_c NN_a lam ε K a initState noise θ₀ 0 = θ₀ := by
  simp [artRlActorCriticClamped]

@[simp]
lemma artRlActorCriticClamped_succ (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam ε : ℝ) (K : ℕ)
    (a : ℕ → ℝ) (initState : ℕ → H × ℝ) (noise : ℕ → Fin K → ℝ)
    (θ₀ : Θc × Θa × ℝ) (n : ℕ) :
    artRlActorCriticClamped T f g Shat NN_c NN_a lam ε K a initState noise θ₀ (n + 1) =
      artRlStepClamped T f g Shat NN_c NN_a lam ε K (a n)
        (artRlActorCriticClamped T f g Shat NN_c NN_a lam ε K a initState noise θ₀ n)
        (initState n).1 (initState n).2 (noise n) := by
  simp [artRlActorCriticClamped]

/-- When `ε ≤ ‖Q(state.1, state.2)‖`, `clampedRolloutStep` agrees identically with
`rolloutStep`. -/
theorem clampedRolloutStep_eq_rolloutStep_of_le {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam ε s h : ℝ} {k : ℕ} {state : H × ℝ} {z : ℝ}
    (hε : ε ≤ ‖eulerErrorCoeff T f g Shat state.1 state.2‖) :
    clampedRolloutStep T f g Shat μ lam ε s h k state z =
      rolloutStep T f g Shat μ lam s h k state z := by
  simp only [clampedRolloutStep_apply, rolloutStep_apply, max_eq_left hε]

/-- When `ε ≤ ‖Q(x, ψ)‖` everywhere, `clampedRolloutState` agrees identically with
`rolloutState`. -/
theorem clampedRolloutState_eq_rolloutState_of_le {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam ε s h : ℝ} {N : ℕ} {y : H} {φ : ℝ}
    (hε : ∀ x ψ, ε ≤ ‖eulerErrorCoeff T f g Shat x ψ‖) :
    clampedRolloutState T f g Shat μ lam ε s h N y φ =
      rolloutState T f g Shat μ lam s h N y φ := by
  funext k ω
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clampedRolloutState_succ, rolloutState_succ, ih]
    exact clampedRolloutStep_eq_rolloutStep_of_le (hε _ _)

/-- When `ε ≤ ‖Q(x, ψ)‖` everywhere, `clampedRolloutControl` agrees identically with
`rolloutControl`. -/
theorem clampedRolloutControl_eq_rolloutControl_of_le {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {lam ε s h : ℝ} {N : ℕ} {y : H} {φ : ℝ}
    (hε : ∀ x ψ, ε ≤ ‖eulerErrorCoeff T f g Shat x ψ‖) :
    clampedRolloutControl T f g Shat μ lam ε s h N y φ =
      rolloutControl T f g Shat μ lam s h N y φ := by
  funext k ω
  rw [clampedRolloutControl_apply, rolloutControl_apply,
    clampedRolloutState_eq_rolloutState_of_le hε]
  rw [max_eq_left (hε _ _)]

/-- When `ε ≤ ‖Q(x, ψ)‖` everywhere, `artRlStepClamped` agrees identically with `artRlStep`. -/
theorem artRlStepClamped_eq_artRlStep_of_le {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {NN_c : Θc → ℝ → H → ℝ → ℝ} {NN_a : Θa → ℝ → H → ℝ → ℝ} {lam ε : ℝ} {K : ℕ}
    (hε : ∀ x ψ, ε ≤ ‖eulerErrorCoeff T f g Shat x ψ‖) :
    artRlStepClamped T f g Shat NN_c NN_a lam ε K =
      artRlStep T f g Shat NN_c NN_a lam K := by
  funext a state x₀ ψ₀ ω
  simp only [artRlStepClamped, artRlStep, clampedRolloutState_eq_rolloutState_of_le hε,
    clampedRolloutControl_eq_rolloutControl_of_le hε]

/-- When `ε ≤ ‖Q(x, ψ)‖` everywhere, `artRlActorCriticClamped` agrees identically with
`artRlActorCritic`. -/
theorem artRlActorCriticClamped_eq_of_le {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {NN_c : Θc → ℝ → H → ℝ → ℝ} {NN_a : Θa → ℝ → H → ℝ → ℝ} {lam ε : ℝ} {K : ℕ}
    {a : ℕ → ℝ} {initState : ℕ → H × ℝ} {noise : ℕ → Fin K → ℝ} {θ₀ : Θc × Θa × ℝ}
    (hε : ∀ x ψ, ε ≤ ‖eulerErrorCoeff T f g Shat x ψ‖) :
    artRlActorCriticClamped T f g Shat NN_c NN_a lam ε K a initState noise θ₀ =
      artRlActorCritic T f g Shat NN_c NN_a lam K a initState noise θ₀ := by
  funext n
  induction n with
  | zero => simp only [artRlActorCriticClamped_zero, artRlActorCritic_zero]
  | succ n ih =>
    rw [artRlActorCriticClamped_succ, artRlActorCritic_succ, ih,
      artRlStepClamped_eq_artRlStep_of_le hε]

/-- At `ε = 0`, `artRlStepClamped` reduces identically to `artRlStep` since `0 ≤ ‖Q(x, ψ)‖`. -/
theorem artRlStepClamped_zero_eps (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (K : ℕ)
    (a : ℝ) (state : Θc × Θa × ℝ) (x₀ : H) (ψ₀ : ℝ) (ω : Fin K → ℝ) :
    artRlStepClamped T f g Shat NN_c NN_a lam 0 K a state x₀ ψ₀ ω =
      artRlStep T f g Shat NN_c NN_a lam K a state x₀ ψ₀ ω := by
  rw [artRlStepClamped_eq_artRlStep_of_le (fun _ _ ↦ norm_nonneg _)]

/-- **Variance safety under `ε`-clamping**: when `0 < ε` and `0 ≤ λ`, the clamped denominator
`‖Q(x, ψ)‖ ∨ ε` is strictly positive and the sampling variance `λ / (‖Q(x, ψ)‖ ∨ ε)` is
uniformly bounded above by `λ / ε`. -/
theorem clampedVariance_pos_and_le {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {lam ε : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (x : H) (ψ : ℝ) :
    0 < max ‖eulerErrorCoeff T f g Shat x ψ‖ ε ∧
      lam / max ‖eulerErrorCoeff T f g Shat x ψ‖ ε ≤ lam / ε :=
  ⟨lt_max_of_lt_right hε, div_le_div_of_nonneg_left hlam hε (le_max_right _ _)⟩

end UpdateRules

/-! ### 4. Equivalence of Discrete Updates with Martingale Orthogonality and Riemann Limits -/

section ConvergenceAndDegeneracy

variable {H Θc Θa : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc]
  [NormedAddCommGroup Θa] [InnerProductSpace ℝ Θa] [CompleteSpace Θa]

omit [CompleteSpace H] in
/-- Expectation of `discCriticIncrement` along `rolloutState` equals `vecCriticOrthoSum` at
`s = 0`. -/
theorem discCriticIncrement_integral_eq (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (μ : ℝ → H → ℝ → ℝ) (lam γ : ℝ) (θc : Θc)
    (K : ℕ) (x₀ : H) (ψ₀ : ℝ) :
    (∫ ω : Fin K → ℝ, discCriticIncrement T f g Shat NN_c lam γ θc K
        (fun k ↦ (rolloutState T f g Shat μ lam 0 (T / K) K x₀ ψ₀ k ω).1)
        (fun k ↦ (rolloutState T f g Shat μ lam 0 (T / K) K x₀ ψ₀ k ω).2)
        (fun k ↦ rolloutControl T f g Shat μ lam 0 (T / K) K x₀ ψ₀ k ω)
        ∂(gaussianNoiseMeasure K)) =
      vecCriticOrthoSum T f g Shat γ μ lam (paramValue NN_c lam θc)
        (criticTestGrad NN_c θc) 0 K x₀ ψ₀ := by
  rw [vecCriticOrthoSum_def]
  simp only [discCriticIncrement, discTDError_apply, zero_add, sub_zero]

omit [CompleteSpace H] [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc] in
/-- Expectation of `discActorIncrement` along `rolloutState` equals `vecActorOrthoSum` at
`s = 0`. -/
theorem discActorIncrement_integral_eq (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam γ : ℝ)
    (θc : Θc) (θa : Θa) (K : ℕ) (x₀ : H) (ψ₀ : ℝ) :
    (∫ ω : Fin K → ℝ, discActorIncrement T f g Shat NN_c NN_a lam γ θc θa K
        (fun k ↦ (rolloutState T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω).1)
        (fun k ↦ (rolloutState T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω).2)
        (fun k ↦ rolloutControl T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω)
        ∂(gaussianNoiseMeasure K)) =
      vecActorOrthoSum T f g Shat γ (NN_a θa) lam (paramValue NN_c lam θc)
        (actorTestGrad NN_a θa) 0 K x₀ ψ₀ := by
  rw [vecActorOrthoSum_def]
  simp only [discActorIncrement, discTDError_apply, zero_add, sub_zero]

omit [CompleteSpace H] in
/-- **Deterministic policy degeneracy (`λ = 0`)**: at `λ = 0`, `actorOrthogonalitySum` vanishes
identically for every candidate mean `μhat`, critic `J`, and test function `η`, showing why
stochastic Gaussian policies (`0 < λ`) are necessary for actor identification. -/
theorem actorOrthogonalitySum_zero_lam (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μhat J η : ℝ → H → ℝ → ℝ) (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) :
    actorOrthogonalitySum T f g Shat γ μhat 0 J η s N y φ = 0 := by
  rw [actorOrthogonalitySum_apply]
  have hzero : ∀ (k : Fin N) (ω : Fin N → ℝ),
      rolloutControl T f g Shat μhat 0 s ((T - s) / N) N y φ k.1 ω -
        μhat (s + (k.1 : ℝ) * ((T - s) / N))
          (rolloutState T f g Shat μhat 0 s ((T - s) / N) N y φ k.1 ω).1
          (rolloutState T f g Shat μhat 0 s ((T - s) / N) N y φ k.1 ω).2 = 0 := by
    intro k ω; rw [rolloutControl_apply]; simp [k.2]
  simp_rw [hzero, mul_zero, zero_mul, Finset.sum_const_zero, integral_zero]

omit [CompleteSpace H] [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc] in
/-- **Discrete actor increment degeneracy (`λ = 0`)**: along a rollout with `λ = 0`,
`discActorIncrement` vanishes identically (`0 : Θa`). -/
theorem discActorIncrement_zero_lam (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_c : Θc → ℝ → H → ℝ → ℝ) (NN_a : Θa → ℝ → H → ℝ → ℝ) (γ : ℝ)
    (θc : Θc) (θa : Θa) (K : ℕ) (x₀ : H) (ψ₀ : ℝ) (ω : Fin K → ℝ) :
    discActorIncrement T f g Shat NN_c NN_a 0 γ θc θa K
        (fun k ↦ (rolloutState T f g Shat (NN_a θa) 0 0 (T / K) K x₀ ψ₀ k ω).1)
        (fun k ↦ (rolloutState T f g Shat (NN_a θa) 0 0 (T / K) K x₀ ψ₀ k ω).2)
        (fun k ↦ rolloutControl T f g Shat (NN_a θa) 0 0 (T / K) K x₀ ψ₀ k ω) = 0 := by
  dsimp only [discActorIncrement]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : rolloutControl T f g Shat (NN_a θa) 0 0 (T / K) K x₀ ψ₀ k.1 ω -
      NN_a θa ((k.1 : ℝ) * (T / K))
        (rolloutState T f g Shat (NN_a θa) 0 0 (T / K) K x₀ ψ₀ k.1 ω).1
        (rolloutState T f g Shat (NN_a θa) 0 0 (T / K) K x₀ ψ₀ k.1 ω).2 = 0 := by
    rw [rolloutControl_apply]; simp [k.2]
  rw [hk, zero_mul, zero_smul]

private lemma tendsto_td_riemann_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 < T) {V c : ℝ → ℝ} {w : ℝ → E}
    (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt V (deriv V t) t)
    (hdV_cont : ContinuousOn (deriv V) (Icc 0 T))
    (hc_cont : ContinuousOn c (Icc 0 T)) (hw_cont : ContinuousOn w (Icc 0 T)) :
    Tendsto (fun K : ℕ ↦
      ∑ k : Fin K, ((V ((k.1 + 1 : ℕ) * (T / K)) - V ((k.1 : ℝ) * (T / K))) -
        c ((k.1 : ℝ) * (T / K)) * (T / K)) • w ((k.1 : ℝ) * (T / K)))
      atTop (𝓝 (∫ t in (0 : ℝ)..T, (deriv V t - c t) • w t)) := by
  have hint : IntervalIntegrable (fun t ↦ (deriv V t - c t) • w t) volume 0 T :=
    ((hdV_cont.sub hc_cont).smul hw_cont).intervalIntegrable_of_Icc hT.le
  obtain ⟨M_dV, hM_dV⟩ := isCompact_Icc.bddAbove_image hdV_cont.norm
  obtain ⟨M_c, hM_c⟩ := isCompact_Icc.bddAbove_image hc_cont.norm
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.bddAbove_image hw_cont.norm
  let M_g : ℝ := M_dV + M_c
  have hM_w0 : 0 ≤ M_w :=
    (norm_nonneg (w 0)).trans (hM_w ⟨0, left_mem_Icc.mpr hT.le, rfl⟩)
  have hM_g0 : 0 ≤ M_g := add_nonneg
    ((norm_nonneg (deriv V 0)).trans (hM_dV ⟨0, left_mem_Icc.mpr hT.le, rfl⟩))
    ((norm_nonneg (c 0)).trans (hM_c ⟨0, left_mem_Icc.mpr hT.le, rfl⟩))
  have hdV_uc := isCompact_Icc.uniformContinuousOn_of_continuous hdV_cont
  have hc_uc := isCompact_Icc.uniformContinuousOn_of_continuous hc_cont
  have hw_uc := isCompact_Icc.uniformContinuousOn_of_continuous hw_cont
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_scale : ℝ := T * (2 * M_w + M_g + 1)
  have hM_scale : 0 < M_scale := mul_pos hT (by positivity)
  let ε' : ℝ := ε / (2 * M_scale)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hdV_uc hc_uc hw_uc
  obtain ⟨δ₁, hδ₁, huc₁⟩ := hdV_uc ε' hε'
  obtain ⟨δ₂, hδ₂, huc₂⟩ := hc_uc ε' hε'
  obtain ⟨δ₃, hδ₃, huc₃⟩ := hw_uc ε' hε'
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (T / δ)
  refine ⟨max K₀ 1, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hK))
  let Δt : ℝ := T / (K : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hT hK_pos
  have hΔt_lt : Δt < δ := by
    have hK_gt : T / δ < K := hK₀.trans_le (Nat.cast_le.mpr (le_of_max_le_left hK))
    exact (div_lt_iff₀ hK_pos).mpr ((div_lt_iff₀ hδ).mp hK_gt |>.trans_eq (mul_comm _ _))
  have hsum_int : ∫ t in (0 : ℝ)..T, (deriv V t - c t) • w t =
      ∑ k : Fin K, ∫ t in ((k.1 : ℝ) * Δt)..((k.1 + 1 : ℕ) * Δt), (deriv V t - c t) • w t := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ∫ t in ((k : ℝ) * Δt)..((k + 1 : ℕ) * Δt), (deriv V t - c t) • w t)]
    have hmem_k : ∀ j ≤ K, (j : ℝ) * Δt ∈ Icc 0 T := fun j hj ↦
      ⟨mul_nonneg (Nat.cast_nonneg _) hΔt_pos.le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hΔt_pos.le).trans_eq
          (by dsimp only [Δt]; field_simp [hK_pos.ne'])⟩
    have hsub_uIcc : ∀ k < K, uIcc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt) ⊆ uIcc 0 T := by
      intro k hk
      rw [uIcc_of_le hT.le]
      exact uIcc_subset_Icc (hmem_k k hk.le) (hmem_k (k + 1) hk)
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) * Δt)
      (n := K) fun k hk ↦ hint.mono_set (hsub_uIcc k hk)
    have hKΔ : (K : ℝ) * Δt = T := by dsimp only [Δt]; field_simp [hK_pos.ne']
    rw [Nat.cast_zero, zero_mul, hKΔ] at hadj
    exact hadj.symm
  rw [dist_eq_norm, hsum_int, ← Finset.sum_sub_distrib]
  have hstep : ∀ k : Fin K,
      ‖((V ((k.1 + 1 : ℕ) * Δt) - V ((k.1 : ℝ) * Δt)) - c ((k.1 : ℝ) * Δt) * Δt) •
          w ((k.1 : ℝ) * Δt) -
        ∫ t in ((k.1 : ℝ) * Δt)..((k.1 + 1 : ℕ) * Δt), (deriv V t - c t) • w t‖ ≤
      Δt * ((2 * M_w + M_g) * ε') := by
    intro k
    let tk : ℝ := (k.1 : ℝ) * Δt
    let tk1 : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Δt
    have htk_lt : tk < tk1 := by
      dsimp only [tk, tk1]; push_cast; nlinarith [hΔt_pos]
    have htk_mem : tk ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hΔt_pos.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.2.le) hΔt_pos.le).trans_eq
        (by dsimp only [Δt]; field_simp [hK_pos.ne'])⟩
    have htk1_mem : tk1 ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hΔt_pos.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.2) hΔt_pos.le).trans_eq
        (by dsimp only [Δt]; field_simp [hK_pos.ne'])⟩
    have hsub_mem : Icc tk tk1 ⊆ Icc 0 T := Icc_subset_Icc htk_mem.1 htk1_mem.2
    obtain ⟨ξk, hξk_mem, hξk_slope⟩ := exists_hasDerivAt_eq_slope V (deriv V) htk_lt
      (hV_cont.mono hsub_mem) (fun t ht ↦ hV_deriv t ⟨htk_mem.1.trans_lt ht.1, ht.2.trans_le
        htk1_mem.2⟩)
    have htk1_sub : tk1 - tk = Δt := by dsimp only [tk, tk1]; push_cast; ring
    have hmvt : V tk1 - V tk = Δt * deriv V ξk := by
      rw [← htk1_sub, ← mul_div_cancel₀ (V tk1 - V tk) (sub_ne_zero.mpr htk_lt.ne'),
        hξk_slope, mul_comm]
    let v₀ : E := (deriv V ξk - c tk) • w tk
    have hconst : ((V tk1 - V tk) - c tk * Δt) • w tk = ∫ _t in tk..tk1, v₀ := by
      rw [intervalIntegral.integral_const, htk1_sub, hmvt]; dsimp only [v₀]
      rw [mul_comm (c tk) Δt, ← mul_sub, mul_smul]
    have hint_k : IntervalIntegrable (fun t ↦ (deriv V t - c t) • w t) volume tk tk1 :=
      hint.mono_set ((uIcc_of_le htk_lt.le).symm ▸ hsub_mem.trans (uIcc_of_le hT.le).symm.subset)
    rw [show ((V tk1 - V tk) - c tk * Δt) • w tk -
        ∫ t in tk..tk1, (deriv V t - c t) • w t =
        ∫ t in tk..tk1, (v₀ - (deriv V t - c t) • w t) from by
      rw [hconst, intervalIntegral.integral_sub intervalIntegrable_const hint_k]]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := tk) (b := tk1)
      (C := (2 * M_w + M_g) * ε') fun t ht ↦ ?_).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr htk_lt.le), htk1_sub, mul_comm])
    rw [uIoc_of_le htk_lt.le] at ht
    have ht_icc : t ∈ Icc 0 T := hsub_mem ⟨ht.1.le, ht.2⟩
    have hξ_icc : ξk ∈ Icc 0 T := hsub_mem (Ioo_subset_Icc_self hξk_mem)
    have hξt : dist ξk t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξk_mem.1, hξk_mem.2, ht.1, ht.2,
        htk1_sub, hΔt_lt]
    have htkt : dist tk t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, htk1_sub, hΔt_lt]
    have hdV_diff : ‖deriv V ξk - deriv V t‖ < ε' := by
      simpa [Real.dist_eq] using huc₁ ξk hξ_icc t ht_icc (hξt.trans_le (min_le_left _ _))
    have hc_diff : ‖c tk - c t‖ < ε' := by
      simpa [Real.dist_eq] using huc₂ tk htk_mem t ht_icc (htkt.trans_le
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hw_diff : ‖w tk - w t‖ < ε' := by
      rw [← dist_eq_norm]
      exact huc₃ tk htk_mem t ht_icc (htkt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hwtk : ‖w tk‖ ≤ M_w := hM_w ⟨tk, htk_mem, rfl⟩
    have hgt : |deriv V t - c t| ≤ M_g := (abs_sub _ _).trans (add_le_add
      (hM_dV ⟨t, ht_icc, rfl⟩) (hM_c ⟨t, ht_icc, rfl⟩))
    have hsplit : v₀ - (deriv V t - c t) • w t =
        ((deriv V ξk - deriv V t) - (c tk - c t)) • w tk +
          (deriv V t - c t) • (w tk - w t) := by dsimp only [v₀]; module
    rw [hsplit]
    calc ‖((deriv V ξk - deriv V t) - (c tk - c t)) • w tk + (deriv V t - c t) • (w tk - w t)‖
      _ ≤ ‖((deriv V ξk - deriv V t) - (c tk - c t)) • w tk‖ +
            ‖(deriv V t - c t) • (w tk - w t)‖ := norm_add_le _ _
      _ ≤ (‖deriv V ξk - deriv V t‖ + ‖c tk - c t‖) * ‖w tk‖ + |deriv V t - c t| * ‖w tk - w t‖ :=
          by rw [norm_smul, norm_smul, Real.norm_eq_abs (deriv V t - c t)]
             gcongr; exact norm_sub_le _ _
      _ ≤ (ε' + ε') * M_w + M_g * ε' := add_le_add
          (mul_le_mul (add_le_add hdV_diff.le hc_diff.le) hwtk (norm_nonneg _) (by positivity))
          (mul_le_mul hgt hw_diff.le (norm_nonneg _) hM_g0)
      _ = (2 * M_w + M_g) * ε' := by ring
  calc ‖∑ k : Fin K, _‖ ≤ ∑ k : Fin K, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin K, Δt * ((2 * M_w + M_g) * ε') := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = T * (2 * M_w + M_g) * ε' := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc]; dsimp only [Δt]; field_simp [hK_pos.ne']
    _ < ε := by
        have h2 : 2 * M_w + M_g ≤ 2 * M_w + M_g + 1 := le_add_of_nonneg_right zero_le_one
        have hlt : T * (2 * M_w + M_g) * ε' ≤ T * (2 * M_w + M_g + 1) * ε' := by gcongr
        have heq : T * (2 * M_w + M_g + 1) * ε' = ε / 2 := by
          dsimp only [ε', M_scale]; field_simp [hM_scale.ne']
        linarith

omit [CompleteSpace H] in
/-- **Riemann convergence of the discrete critic update**: along any trajectory `(x, ψ)` and
control `θ` for which `t ↦ Vhat` is `C¹` and `Q, θ, ∂_{θ_c} NN_c` are continuous on `[0, T]`,
`discCriticIncrement` converges to `contCriticIncrement` as `K → ∞`. -/
theorem tendsto_discCriticIncrement_cont {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {NN_c : Θc → ℝ → H → ℝ → ℝ} {lam γ : ℝ} {θc : Θc} {x : ℝ → H} {ψ θ : ℝ → ℝ}
    (hV_cont : ContinuousOn (fun t ↦ paramValue NN_c lam θc t (x t) (ψ t)) (Icc 0 T))
    (hV_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ))
        (deriv (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ)) t) t)
    (hdV_cont : ContinuousOn
      (fun t ↦ deriv (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ)) t) (Icc 0 T))
    (hc_cont : ContinuousOn
      (fun t ↦ ‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 + γ * θ t) (Icc 0 T))
    (hξ_cont : ContinuousOn
      (fun t ↦ criticTestGrad NN_c θc t (x t) (ψ t)) (Icc 0 T)) :
    Tendsto (fun K : ℕ ↦ discCriticIncrement T f g Shat NN_c lam γ θc K
        (fun k ↦ x ((k : ℝ) * (T / K))) (fun k ↦ ψ ((k : ℝ) * (T / K)))
        (fun k ↦ θ ((k : ℝ) * (T / K))))
      atTop (𝓝 (contCriticIncrement T f g Shat NN_c lam γ θc x ψ θ)) := by
  simpa only [discCriticIncrement, discTDError_apply, Nat.cast_add, Nat.cast_one,
    contCriticIncrement, contCriticTDIntegrand] using
    tendsto_td_riemann_sum hT hV_cont hV_deriv hdV_cont hc_cont hξ_cont

omit [CompleteSpace H] [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc] in
/-- **Riemann convergence of the discrete actor update**: along any trajectory `(x, ψ)` and
control `θ` for which `t ↦ Vhat` is `C¹` and `Q, θ, NN_a, ∂_{θ_a} NN_a` are continuous on
`[0, T]`, `discActorIncrement` converges to `contActorIncrement` as `K → ∞`. -/
theorem tendsto_discActorIncrement_cont {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {NN_c : Θc → ℝ → H → ℝ → ℝ} {NN_a : Θa → ℝ → H → ℝ → ℝ} {lam γ : ℝ}
    {θc : Θc} {θa : Θa} {x : ℝ → H} {ψ θ : ℝ → ℝ}
    (hV_cont : ContinuousOn (fun t ↦ paramValue NN_c lam θc t (x t) (ψ t)) (Icc 0 T))
    (hV_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ))
        (deriv (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ)) t) t)
    (hdV_cont : ContinuousOn
      (fun t ↦ deriv (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ)) t) (Icc 0 T))
    (hc_cont : ContinuousOn
      (fun t ↦ ‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 + γ * θ t) (Icc 0 T))
    (hη_cont : ContinuousOn
      (fun t ↦ (θ t - NN_a θa t (x t) (ψ t)) • actorTestGrad NN_a θa t (x t) (ψ t)) (Icc 0 T)) :
    Tendsto (fun K : ℕ ↦ discActorIncrement T f g Shat NN_c NN_a lam γ θc θa K
        (fun k ↦ x ((k : ℝ) * (T / K))) (fun k ↦ ψ ((k : ℝ) * (T / K)))
        (fun k ↦ θ ((k : ℝ) * (T / K))))
      atTop (𝓝 (contActorIncrement T f g Shat NN_c NN_a lam γ θc θa x ψ θ)) := by
  have hR := tendsto_td_riemann_sum hT hV_cont hV_deriv hdV_cont hc_cont hη_cont
  have hL : (fun K : ℕ ↦ ∑ k : Fin K,
      ((paramValue NN_c lam θc (((k.1 + 1 : ℕ) : ℝ) * (T / K))
            (x (((k.1 + 1 : ℕ) : ℝ) * (T / K))) (ψ (((k.1 + 1 : ℕ) : ℝ) * (T / K))) -
          paramValue NN_c lam θc ((k.1 : ℝ) * (T / K))
            (x ((k.1 : ℝ) * (T / K))) (ψ ((k.1 : ℝ) * (T / K)))) -
        (‖eulerErrorCoeff T f g Shat (x ((k.1 : ℝ) * (T / K))) (ψ ((k.1 : ℝ) * (T / K)))‖ *
            θ ((k.1 : ℝ) * (T / K)) ^ 2 +
          γ * θ ((k.1 : ℝ) * (T / K))) * (T / K)) •
        ((θ ((k.1 : ℝ) * (T / K)) -
            NN_a θa ((k.1 : ℝ) * (T / K)) (x ((k.1 : ℝ) * (T / K))) (ψ ((k.1 : ℝ) * (T / K)))) •
          actorTestGrad NN_a θa ((k.1 : ℝ) * (T / K))
            (x ((k.1 : ℝ) * (T / K))) (ψ ((k.1 : ℝ) * (T / K))))) =
      fun K : ℕ ↦ discActorIncrement T f g Shat NN_c NN_a lam γ θc θa K
        (fun k ↦ x ((k : ℝ) * (T / K))) (fun k ↦ ψ ((k : ℝ) * (T / K)))
        (fun k ↦ θ ((k : ℝ) * (T / K))) := by
    funext K
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [discTDError_apply, smul_smul]; congr 1; ring
  have hInt : (∫ t in (0 : ℝ)..T, (deriv (fun τ ↦ paramValue NN_c lam θc τ (x τ) (ψ τ)) t -
        (‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 + γ * θ t)) •
        ((θ t - NN_a θa t (x t) (ψ t)) • actorTestGrad NN_a θa t (x t) (ψ t))) =
      contActorIncrement T f g Shat NN_c NN_a lam γ θc θa x ψ θ := by
    rw [contActorIncrement]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [contCriticTDIntegrand, smul_smul]; congr 1; ring
  rw [← hL, ← hInt]
  simpa only [Nat.cast_add, Nat.cast_one] using hR

section ExpectedIncrements

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Unbiased discrete critic increment limit**: when `NN_c θc` solves `IsPolicyEvalPDESolution`
with bounded Lipschitz partials and bounded Lipschitz parameter gradient `criticTestGrad NN_c θc`,
the expected discrete critic increment converges to `0` as `K → ∞`. -/
theorem tendsto_expected_discCriticIncrement_eq_zero [FiniteDimensional ℝ Θc]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {NN_c : Θc → ℝ → H → ℝ → ℝ} {μ : ℝ → H → ℝ → ℝ} {lam : ℝ} {θc : Θc}
    {x₀ : H} {ψ₀ : ℝ} {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ L_t M_ξ L_ξ : ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ 0 (NN_c θc))
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hvt_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ NN_c θc τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ NN_c θc t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ NN_c θc t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ NN_c θc τ x₁ ψ₁) t₁ - deriv (fun τ ↦ NN_c θc τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ NN_c θc t₁ y ψ₁) x₁ - gradient (fun y ↦ NN_c θc t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ NN_c θc t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ NN_c θc t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hξ_bd : ∀ t (x : H) (ψ : ℝ), ‖criticTestGrad NN_c θc t x ψ‖ ≤ M_ξ)
    (hξ_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖criticTestGrad NN_c θc t₁ x₁ ψ₁ - criticTestGrad NN_c θc t₂ x₂ ψ₂‖ ≤
        L_ξ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Tendsto (fun K : ℕ ↦
        ∫ ω : Fin K → ℝ, discCriticIncrement T f g Shat NN_c lam γ θc K
          (fun k ↦ (rolloutState T f g Shat μ lam 0 (T / K) K x₀ ψ₀ k ω).1)
          (fun k ↦ (rolloutState T f g Shat μ lam 0 (T / K) K x₀ ψ₀ k ω).2)
          (fun k ↦ rolloutControl T f g Shat μ lam 0 (T / K) K x₀ ψ₀ k ω)
          ∂(gaussianNoiseMeasure K))
      atTop (𝓝 (0 : Θc)) := by
  simp_rw [discCriticIncrement_integral_eq]
  exact tendsto_vecCriticOrthoSum_eq_zero le_rfl hT hlam hv hc_Q hQ_lb hQ_bd hQ_meas hF_bd
    hF_meas hμ_bd hμ_meas hμ_lip_time hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip
    hξ_bd hξ_lip

omit [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc] in
/-- **Expected actor gradient convergence**: as `K → ∞`, the expected `discActorIncrement`
converges to the policy-gradient integral along `(xStar, ψStar)`. -/
theorem tendsto_expected_discActorIncrement [FiniteDimensional ℝ Θa]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {NN_c : Θc → ℝ → H → ℝ → ℝ} {NN_a : Θa → ℝ → H → ℝ → ℝ} {lam : ℝ} {θc : Θc} {θa : Θa}
    {x₀ : H} {ψ₀ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t M_vt M_vx M_vψ L_vt L_vx L_vψ M_η L_η : ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam) (hx0 : xStar 0 = x₀) (hψ0 : ψStar 0 = ψ₀)
    (htraj : IsExploratoryTrajectory T f g Shat (NN_a θa) 0 xStar ψStar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |NN_a θa t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂,
      |NN_a θa t x₁ ψ₁ - NN_a θa t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |NN_a θa t₁ x ψ - NN_a θa t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hv_c1 : IsStateTimeC1 0 T (NN_c θc))
    (hvt_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ NN_c θc τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ NN_c θc t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ NN_c θc t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ NN_c θc τ x₁ ψ₁) t₁ - deriv (fun τ ↦ NN_c θc τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ NN_c θc t₁ y ψ₁) x₁ - gradient (fun y ↦ NN_c θc t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ NN_c θc t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ NN_c θc t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hη_bd : ∀ t (x : H) (ψ : ℝ), ‖actorTestGrad NN_a θa t x ψ‖ ≤ M_η)
    (hη_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖actorTestGrad NN_a θa t₁ x₁ ψ₁ - actorTestGrad NN_a θa t₂ x₂ ψ₂‖ ≤
        L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Tendsto (fun K : ℕ ↦
        ∫ ω : Fin K → ℝ, discActorIncrement T f g Shat NN_c NN_a lam γ θc θa K
          (fun k ↦ (rolloutState T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω).1)
          (fun k ↦ (rolloutState T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω).2)
          (fun k ↦ rolloutControl T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω)
          ∂(gaussianNoiseMeasure K))
      atTop
      (𝓝 (∫ t in (0 : ℝ)..T,
        ((lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
          (inner ℝ (gradient (fun y' ↦ NN_c θc t y' (ψStar t)) (xStar t))
              (probFlowField T f g Shat (xStar t) (ψStar t)) +
            deriv (fun ψ' ↦ NN_c θc t (xStar t) ψ') (ψStar t) - γ -
            2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
              NN_a θa t (xStar t) (ψStar t))) •
          actorTestGrad NN_a θa t (xStar t) (ψStar t))) := by
  simp_rw [discActorIncrement_integral_eq]
  exact tendsto_vecActorOrthoSum le_rfl hT hlam hx0 hψ0 htraj hc_Q hQ_lb hQ_bd hQ_lip
    hF_bd hF_lip hμ_bd hμ_lip_state hμ_lip_time hv_c1 hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip
    hvψ_lip hη_bd hη_lip

omit [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc] in
/-- **Stationary actor point under policy improvement**: when `NN_a θa = improvedPolicyMean` for
the critic `NN_c θc`, the expected `discActorIncrement` converges to `0 : Θa` as `K → ∞`. -/
theorem tendsto_expected_discActorIncrement_eq_zero_of_improved [FiniteDimensional ℝ Θa]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {NN_c : Θc → ℝ → H → ℝ → ℝ} {NN_a : Θa → ℝ → H → ℝ → ℝ} {lam : ℝ} {θc : Θc} {θa : Θa}
    {x₀ : H} {ψ₀ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t M_vt M_vx M_vψ L_vt L_vx L_vψ M_η L_η : ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam) (hx0 : xStar 0 = x₀) (hψ0 : ψStar 0 = ψ₀)
    (htraj : IsExploratoryTrajectory T f g Shat (NN_a θa) 0 xStar ψStar)
    (himpr : ∀ t ∈ Icc 0 T, ∀ x ψ,
      NN_a θa t x ψ = improvedPolicyMean T f g Shat γ (NN_c θc) t x ψ)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |NN_a θa t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂,
      |NN_a θa t x₁ ψ₁ - NN_a θa t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |NN_a θa t₁ x ψ - NN_a θa t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hv_c1 : IsStateTimeC1 0 T (NN_c θc))
    (hvt_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ NN_c θc τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ NN_c θc t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc 0 T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ NN_c θc t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ NN_c θc τ x₁ ψ₁) t₁ - deriv (fun τ ↦ NN_c θc τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ NN_c θc t₁ y ψ₁) x₁ - gradient (fun y ↦ NN_c θc t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ NN_c θc t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ NN_c θc t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hη_bd : ∀ t (x : H) (ψ : ℝ), ‖actorTestGrad NN_a θa t x ψ‖ ≤ M_η)
    (hη_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖actorTestGrad NN_a θa t₁ x₁ ψ₁ - actorTestGrad NN_a θa t₂ x₂ ψ₂‖ ≤
        L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Tendsto (fun K : ℕ ↦
        ∫ ω : Fin K → ℝ, discActorIncrement T f g Shat NN_c NN_a lam γ θc θa K
          (fun k ↦ (rolloutState T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω).1)
          (fun k ↦ (rolloutState T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω).2)
          (fun k ↦ rolloutControl T f g Shat (NN_a θa) lam 0 (T / K) K x₀ ψ₀ k ω)
          ∂(gaussianNoiseMeasure K))
      atTop (𝓝 (0 : Θa)) := by
  have hlim := tendsto_expected_discActorIncrement (γ := γ) (θc := θc) hT hlam hx0 hψ0 htraj
    hc_Q hQ_lb hQ_bd hQ_lip hF_bd hF_lip hμ_bd hμ_lip_state hμ_lip_time hv_c1 hvt_bd hvx_bd
    hvψ_bd hvt_lip hvx_lip hvψ_lip hη_bd hη_lip
  have hzero : (∫ t in (0 : ℝ)..T,
      ((lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
        (inner ℝ (gradient (fun y' ↦ NN_c θc t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ NN_c θc t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
            NN_a θa t (xStar t) (ψStar t))) •
        actorTestGrad NN_a θa t (xStar t) (ψStar t)) = 0 := by
    have hcongr : (Icc 0 T).EqOn (fun t ↦
        ((lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
          (inner ℝ (gradient (fun y' ↦ NN_c θc t y' (ψStar t)) (xStar t))
              (probFlowField T f g Shat (xStar t) (ψStar t)) +
            deriv (fun ψ' ↦ NN_c θc t (xStar t) ψ') (ψStar t) - γ -
            2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
              NN_a θa t (xStar t) (ψStar t))) •
          actorTestGrad NN_a θa t (xStar t) (ψStar t)) (fun _ ↦ (0 : Θa)) := by
      intro t ht
      dsimp only
      rw [himpr t ht (xStar t) (ψStar t), improvedPolicyMean_apply]
      have hq : ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ ≠ 0 :=
        (hc_Q.trans_le (hQ_lb (xStar t) (ψStar t))).ne'
      have hs0 : inner ℝ (gradient (fun y' ↦ NN_c θc t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ NN_c θc t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
            ((inner ℝ (gradient (fun y' ↦ NN_c θc t y' (ψStar t)) (xStar t))
                (probFlowField T f g Shat (xStar t) (ψStar t)) +
              deriv (fun ψ' ↦ NN_c θc t (xStar t) ψ') (ψStar t) - γ) /
              (2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖)) = 0 := by
        field_simp [hq]; ring
      rw [hs0, mul_zero, zero_smul]
    rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hcongr), intervalIntegral.integral_zero]
  rwa [hzero] at hlim

end ExpectedIncrements

end ConvergenceAndDegeneracy

/-! ### 5. Concrete `NeuralNetwork.ANN` and Robbins-Monro Instantiation -/

section ConcreteANNWitness

/-- Non-degenerate non-vacuity witness instantiating `twoLayerAnn` (`ℝ⁴ → ℝ³ → ℝ`), `HasPosDims`,
`annScalarEval`, `paramValue`, `paramPolicy`, and `ProbabilityTheory.IsRobbinsMonroStepSize` on
`EuclideanSpace ℝ (Fin 2)` with non-zero weights and non-constant network. -/
theorem exists_twoLayerAnn_actorCritic_witness :
    ∃ (L_c L_a : NeuralNetwork.AffineLayer 4 3)
      (a : ℕ → ℝ) (θc₀ θa₀ : EuclideanSpace ℝ (Fin 4)),
      θc₀ ≠ 0 ∧ θa₀ ≠ 0 ∧
      ProbabilityTheory.IsRobbinsMonroStepSize a ∧
      (∀ θc, (twoLayerAnn L_c θc).HasPosDims) ∧
      (∀ θa, (twoLayerAnn L_a θa).HasPosDims) ∧
      paramValue (fun θc t (x : EuclideanSpace ℝ (Fin 2)) ψ ↦
        annScalarEval (twoLayerAnn L_c θc) Real.tanh rfl rfl t x ψ) 1 θc₀ 0 0 0 = 1 ∧
      1 < paramValue (fun θc t (x : EuclideanSpace ℝ (Fin 2)) ψ ↦
        annScalarEval (twoLayerAnn L_c θc) Real.tanh rfl rfl t x ψ) 1 θc₀ 1 0 0 ∧
      IsProbabilityMeasure (paramPolicy 1 (fun _ ↦ 0) (fun _ ↦ Real.sqrt 2)
        (fun τ _ ↦ Real.cos τ • EuclideanSpace.single 0 1 +
          Real.sin τ • EuclideanSpace.single 1 1)
        (fun θa t x ψ ↦ annScalarEval (twoLayerAnn L_a θa) Real.tanh rfl rfl t x ψ)
        1 θa₀ 0 0 0) := by
  let L₁ : NeuralNetwork.AffineLayer 4 3 := ⟨Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ 0⟩
  let θ₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hθ0_ne : θ₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
    simp [θ₀] at h0
  have hL_eval : ∀ (t : ℝ) (j : Fin 3),
      L₁.eval (stateTimeToEuclid t (0 : EuclideanSpace ℝ (Fin 2)) 0).ofLp j = t := by
    intro t j
    rw [NeuralNetwork.AffineLayer.eval_apply, ofLp_stateTimeToEuclid]
    change (∑ i : Fin 4, (1 : ℝ) *
      Fin.snoc (α := fun _ ↦ ℝ)
        (Fin.cons (α := fun _ ↦ ℝ) t (0 : EuclideanSpace ℝ (Fin 2)).ofLp) 0 i) + 0 = t
    rw [Fin.sum_univ_four]
    simp only [Nat.reduceAdd, WithLp.ofLp_zero, Fin.isValue, Fin.snoc_apply_zero,
      Fin.cons_zero, one_mul, add_zero]
    change t + 0 + 0 + 0 = t
    ring
  have hθ0_eval : ∀ t : ℝ,
      (∑ j : Fin 3, θ₀ j.succ * Real.tanh (L₁.eval (stateTimeToEuclid t 0 0).ofLp j)) + θ₀ 0 =
        Real.tanh t + 1 := by
    intro t
    simp_rw [hL_eval t]
    rw [Fin.sum_univ_three]
    have h0 : θ₀ 0 = 1 := by simp [θ₀]
    have h1 : θ₀ 1 = 1 := by simp [θ₀]
    have h2 : θ₀ 2 = 0 := by simp [θ₀]
    have h3 : θ₀ 3 = 0 := by simp [θ₀]
    change (θ₀ 1 * Real.tanh t + θ₀ 2 * Real.tanh t + θ₀ 3 * Real.tanh t) + θ₀ 0 = Real.tanh t + 1
    rw [h0, h1, h2, h3]
    ring
  have heval : ∀ t : ℝ,
      annScalarEval (twoLayerAnn (d := 2) L₁ θ₀) Real.tanh rfl rfl t 0 0 =
        Real.tanh t + 1 :=
    fun t ↦ (annScalarEval_twoLayerAnn (d := 2) L₁ θ₀ Real.tanh t 0 0).trans (hθ0_eval t)
  refine ⟨L₁, L₁, (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)), θ₀, θ₀, hθ0_ne, hθ0_ne,
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ,
    fun θc ↦ twoLayerAnn_hasPosDims (by omega) _ θc,
    fun θa ↦ twoLayerAnn_hasPosDims (by omega) _ θa, ?_, ?_,
    paramPolicy_isProbabilityMeasure _ _ _ _ _ _ _ _ _ _⟩
  · rw [paramValue_apply, heval 0, Real.tanh_zero]
    ring
  · have htanh : 0 < Real.tanh (1 : ℝ) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) two_pos)
        (Real.cosh_pos 1)
    rw [paramValue_apply, heval 1]
    linarith

end ConcreteANNWitness

end Papers.arxiv_2607_02137

end
