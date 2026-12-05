module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ProductMeasure

/-!
# Hybrid Discrete-Continuous Action MDPs, Piecewise-Smooth MDPs, and Realized Trajectories

Core structures for disturbance-form exogenous Markov decision processes, hybrid
discrete-continuous action MDPs, piecewise-smooth MDPs (PS-MDPs), towered hybrid policy
components, and deterministic realized state-action-cost trajectories conditioned on a scenario and
discrete action sequence.

## Main declarations

- `Papers.«arxiv-2605.14297».ExogenousMDP`, `ExogenousMDP.rolloutState`,
  `ExogenousMDP.rolloutCost`, `ExogenousMDP.finiteHorizonObjective`: disturbance-form exogenous MDPs
  and counterfactual finite-horizon evaluation.
- `Papers.«arxiv-2605.14297».HybridMDP`, `HybridMDP.toExogenousMDP`,
  `HybridMDP.HasSmoothContinuousDynamics`: hybrid discrete-continuous action MDPs and continuous
  state-action smoothness.
- `Papers.«arxiv-2605.14297».IsPSMDP`, `Papers.«arxiv-2605.14297».HasJointRegionRegularity`,
  `Papers.«arxiv-2605.14297».HybridMDP.ofPSMDP`: piecewise-smooth MDPs with $J$ connected action
  regions and their canonical hybrid MDP augmentation.
- `Papers.«arxiv-2605.14297».DiscretePolicy`, `Papers.«arxiv-2605.14297».ContPolicy`,
  `Papers.«arxiv-2605.14297».ParamHybridPolicy`: stochastic discrete policy components,
  deterministic candidate continuous controllers, and independently parameterized hybrid policies
  $\pi_\theta = (\pi^{\mathcal{X}}_\phi, \pi^{\mathcal{B}}_\kappa)$.
- `Papers.«arxiv-2605.14297».trajState`, `trajContAction`, `trajAction`, `trajStepCost`,
  `prefixState`: deterministic realized trajectories conditioned on $(s_0, x_{0:\infty},
  \xi_{0:\infty})$.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{sec:mdp}` (lines 277--288), `\label{sec:hybrid-mdps}` (lines 289--301),
`\label{sec:policy-and-gradient}` (lines 341--384), `\label{appendix:hybrid-mdps}` and
`\label{assumption:smoothness-for-continuous}` (lines 651--672), `\label{appendix:ps-mdps}` and
`\label{def:ps-mdp}` (lines 673--689), and `\label{appendix:notation-and-assumptions}`
(lines 953--966).

## Formalization notes

See `Papers/arxiv-2605.14297/README.md` (`## Formalization Notes`) for statement
clarifications in `\label{prop:ps-mdp-factorization}` (addressed in `PiecewiseSmooth.lean`)
and `\label{thm:mixed-gradient}` (addressed in `MixedGradient.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

/-! ### 1. Exogenous Disturbance-Form MDPs (`sec:mdp`) -/

/-- An exogenous disturbance-form Markov decision process
$\mathcal{M} = (\mathcal{S}, \mathcal{A}, c, f, \mathbb{P}_\xi)$ in which state transitions
$s_{t+1} = f(s_t, a_t, \xi_t)$ and per-period costs $c(s_t, a_t, \xi_t)$ are driven by an exogenous
disturbance realization $\xi_t \in \Xi$. -/
structure ExogenousMDP (S A Ξ : Type*) [MeasurableSpace Ξ] where
  /-- Ambient subset of valid states $\mathcal{S} \subseteq S$. -/
  stateSet : Set S
  /-- State-dependent feasible action set $\mathcal{A}(s) \subseteq A$. -/
  actionSet : S → Set A
  /-- Per-period cost function $c(s, a, \xi)$. -/
  cost : S → A → Ξ → ℝ
  /-- Deterministic disturbance-driven transition map $f(s, a, \xi)$. -/
  step : S → A → Ξ → S
  /-- Joint law $\mathbb{P}_\xi$ over exogenous disturbance sequences $\mathbb{N} \to \Xi$. -/
  scenarioLaw : Measure (ℕ → Ξ)
  /-- The exogenous scenario distribution $\mathbb{P}_\xi$ is a probability measure. -/
  isProb_scenarioLaw : IsProbabilityMeasure scenarioLaw

attribute [scoped instance] ExogenousMDP.isProb_scenarioLaw

/-- Realized state $s_t$ at period $t$ under a non-stationary deterministic Markov policy
$\pi : \mathbb{N} \to S \to A$, initial state $s_0$, and fixed exogenous scenario $\xi$. -/
def ExogenousMDP.rolloutState {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) (s₀ : S) (ξ : ℕ → Ξ) : ℕ → S
  | 0 => s₀
  | t + 1 =>
    let st := M.rolloutState π s₀ ξ t
    M.step st (π t st) (ξ t)

@[simp]
lemma ExogenousMDP.rolloutState_zero {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) (s₀ : S) (ξ : ℕ → Ξ) :
    M.rolloutState π s₀ ξ 0 = s₀ := by rfl

@[simp]
lemma ExogenousMDP.rolloutState_succ {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) (s₀ : S) (ξ : ℕ → Ξ) (t : ℕ) :
    M.rolloutState π s₀ ξ (t + 1) =
      M.step (M.rolloutState π s₀ ξ t) (π t (M.rolloutState π s₀ ξ t)) (ξ t) := by rfl

/-- Realized per-period cost $c(s_t, \pi_t(s_t), \xi_t)$ at period $t$ on scenario $\xi$. -/
def ExogenousMDP.rolloutCost {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) (s₀ : S) (ξ : ℕ → Ξ) (t : ℕ) : ℝ :=
  let st := M.rolloutState π s₀ ξ t
  M.cost st (π t st) (ξ t)

lemma ExogenousMDP.rolloutCost_def {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) (s₀ : S) (ξ : ℕ → Ξ) (t : ℕ) :
    M.rolloutCost π s₀ ξ t =
      M.cost (M.rolloutState π s₀ ξ t) (π t (M.rolloutState π s₀ ξ t)) (ξ t) := by rfl

@[simp]
lemma ExogenousMDP.rolloutCost_apply {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) (s₀ : S) (ξ : ℕ → Ξ) (t : ℕ) :
    M.rolloutCost π s₀ ξ t =
      M.cost (M.rolloutState π s₀ ξ t) (π t (M.rolloutState π s₀ ξ t)) (ξ t) := by rfl

/-- Finite-horizon $T$-period discounted expected cost
$J_T(\pi) := \mathbb{E}_{\xi \sim \mathbb{P}_\xi}[\sum_{t=0}^{T-1} \gamma^t
c(s_t, \pi_t(s_t), \xi_t) \mid s_0]$. -/
def ExogenousMDP.finiteHorizonObjective {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (T : ℕ) (γ : ℝ) (s₀ : S) (π : ℕ → S → A) : ℝ :=
  ∫ ξ, (∑ t ∈ Finset.range T, γ ^ t * M.rolloutCost π s₀ ξ t) ∂M.scenarioLaw

lemma ExogenousMDP.finiteHorizonObjective_def {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (T : ℕ) (γ : ℝ) (s₀ : S) (π : ℕ → S → A) :
    M.finiteHorizonObjective T γ s₀ π =
      ∫ ξ, (∑ t ∈ Finset.range T, γ ^ t * M.rolloutCost π s₀ ξ t) ∂M.scenarioLaw := by rfl

/-! ### 2. Hybrid Discrete-Continuous Action MDPs & Piecewise-Smooth MDPs -/

/-- A stationary exogenous hybrid discrete-continuous action MDP with state space
$\mathcal{S} \subseteq \mathbb{R}^{d_{\mathcal{S}}}$, discrete action space $\mathcal{X}$,
mode-dependent feasible continuous action sets $\mathcal{B}^x \subseteq \mathbb{R}^p$, hybrid
action space $\mathcal{A} = \bigcup_{x \in \mathcal{X}} \{x\} \times \mathcal{B}^x$, and i.i.d.
single-period exogenous disturbance law $\mu_\xi$. -/
structure HybridMDP (dS p : ℕ) (X Ξ : Type*) [MeasurableSpace Ξ] where
  /-- Feasible state subset $\mathcal{S} \subseteq \mathbb{R}^{d_{\mathcal{S}}}$. -/
  stateSet : Set (EuclideanSpace ℝ (Fin dS))
  /-- Mode-dependent feasible continuous action set $\mathcal{B}^x \subseteq \mathbb{R}^p$. -/
  contActionSet : X → Set (EuclideanSpace ℝ (Fin p))
  /-- Per-period cost function $c(s, (x, b), \xi)$. -/
  cost : EuclideanSpace ℝ (Fin dS) → X × EuclideanSpace ℝ (Fin p) → Ξ → ℝ
  /-- Deterministic transition map $f(s, (x, b), \xi)$. -/
  step : EuclideanSpace ℝ (Fin dS) → X × EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin dS)
  /-- Single-period exogenous disturbance law $\mu_\xi$. -/
  noiseLaw : Measure Ξ
  /-- The single-period disturbance law $\mu_\xi$ is a probability measure. -/
  isProb_noiseLaw : IsProbabilityMeasure noiseLaw
  /-- Joint Borel measurability of $(s, b, \xi) \mapsto c(s, (x, b), \xi)$ per discrete mode $x$. -/
  measurable_cost : ∀ x, Measurable
    (fun sbξ : (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      cost sbξ.1.1 (x, sbξ.1.2) sbξ.2)
  /-- Joint Borel measurability of $(s, b, \xi) \mapsto f(s, (x, b), \xi)$ per discrete mode $x$. -/
  measurable_step : ∀ x, Measurable
    (fun sbξ : (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      step sbξ.1.1 (x, sbξ.1.2) sbξ.2)
  /-- Forward invariance of $\mathcal{S}$ under feasible hybrid actions. -/
  step_mem_stateSet : ∀ ⦃s⦄, s ∈ stateSet → ∀ x, ∀ ⦃b⦄, b ∈ contActionSet x → ∀ ξ,
    step s (x, b) ξ ∈ stateSet

attribute [scoped instance] HybridMDP.isProb_noiseLaw

/-- Embed a stationary `HybridMDP` into `ExogenousMDP` via the product scenario law
$\mathbb{P}_\xi = \mu_\xi^{\otimes \mathbb{N}}$. -/
def HybridMDP.toExogenousMDP {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) :
    ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (X × EuclideanSpace ℝ (Fin p)) Ξ where
  stateSet := M.stateSet
  actionSet _ := {a | a.2 ∈ M.contActionSet a.1}
  cost s a ξ := M.cost s a ξ
  step s a ξ := M.step s a ξ
  scenarioLaw := Measure.infinitePi (fun _ : ℕ ↦ M.noiseLaw)
  isProb_scenarioLaw := inferInstance

@[simp]
lemma HybridMDP.toExogenousMDP_stateSet {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) :
    M.toExogenousMDP.stateSet = M.stateSet := by rfl

@[simp]
lemma HybridMDP.toExogenousMDP_actionSet {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (s : EuclideanSpace ℝ (Fin dS)) :
    M.toExogenousMDP.actionSet s = {a | a.2 ∈ M.contActionSet a.1} := by rfl

@[simp]
lemma HybridMDP.toExogenousMDP_cost {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (s : EuclideanSpace ℝ (Fin dS))
    (a : X × EuclideanSpace ℝ (Fin p)) (ξ : Ξ) :
    M.toExogenousMDP.cost s a ξ = M.cost s a ξ := by rfl

@[simp]
lemma HybridMDP.toExogenousMDP_step {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (s : EuclideanSpace ℝ (Fin dS))
    (a : X × EuclideanSpace ℝ (Fin p)) (ξ : Ξ) :
    M.toExogenousMDP.step s a ξ = M.step s a ξ := by rfl

@[simp]
lemma HybridMDP.toExogenousMDP_scenarioLaw {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) :
    M.toExogenousMDP.scenarioLaw = Measure.infinitePi (fun _ : ℕ ↦ M.noiseLaw) := by rfl

/-- Smoothness of dynamics and costs with respect to $(s, b)$ for every fixed discrete action $x$
and exogenous realization $\xi$: $(s, b) \mapsto f(s, (x, b), \xi)$ and
$(s, b) \mapsto c(s, (x, b), \xi)$ are continuous on $\mathcal{S} \times \mathcal{B}^x$ and
almost everywhere differentiable within $\mathcal{S} \times \mathcal{B}^x$ with respect to
Lebesgue measure restricted to $\mathcal{S} \times \mathcal{B}^x$. -/
structure HybridMDP.HasSmoothContinuousDynamics {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) : Prop where
  /-- Continuity of $(s, b) \mapsto f(s, (x, b), \xi)$ on $\mathcal{S} \times \mathcal{B}^x$. -/
  continuousOn_step : ∀ (x : X) (ξ : Ξ),
    ContinuousOn (fun sb : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
      M.step sb.1 (x, sb.2) ξ) (M.stateSet ×ˢ M.contActionSet x)
  /-- Continuity of $(s, b) \mapsto c(s, (x, b), \xi)$ on $\mathcal{S} \times \mathcal{B}^x$. -/
  continuousOn_cost : ∀ (x : X) (ξ : Ξ),
    ContinuousOn (fun sb : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
      M.cost sb.1 (x, sb.2) ξ) (M.stateSet ×ˢ M.contActionSet x)
  /-- Almost-everywhere differentiability of $(s, b) \mapsto f(s, (x, b), \xi)$ on
  $\mathcal{S} \times \mathcal{B}^x$. -/
  ae_differentiableWithinAt_step : ∀ (x : X) (ξ : Ξ),
    ∀ᵐ sb ∂(volume.restrict (M.stateSet ×ˢ M.contActionSet x)),
      DifferentiableWithinAt ℝ
        (fun sb' : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
          M.step sb'.1 (x, sb'.2) ξ) (M.stateSet ×ˢ M.contActionSet x) sb
  /-- Almost-everywhere differentiability of $(s, b) \mapsto c(s, (x, b), \xi)$ on
  $\mathcal{S} \times \mathcal{B}^x$. -/
  ae_differentiableWithinAt_cost : ∀ (x : X) (ξ : Ξ),
    ∀ᵐ sb ∂(volume.restrict (M.stateSet ×ˢ M.contActionSet x)),
      DifferentiableWithinAt ℝ
        (fun sb' : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
          M.cost sb'.1 (x, sb'.2) ξ) (M.stateSet ×ˢ M.contActionSet x) sb

/-- Piecewise-smooth MDP (PS-MDP) predicate with $J$ regions $\mathcal{B}^0, \ldots,
\mathcal{B}^{J-1} \subseteq \mathbb{R}^p$ partitioning a state-independent continuous action space
$\mathcal{A} \subseteq \mathbb{R}^p$: each $\mathcal{B}^j$ is nonempty and connected, the regions
are pairwise disjoint with union $\mathcal{A}$, and for every $(s, \xi)$ with $s \in \mathcal{S}$,
the restricted maps $a \mapsto c(s, a, \xi)$ and $a \mapsto f(s, a, \xi)$ are continuous and
almost everywhere differentiable on $\mathcal{B}^j$. -/
structure IsPSMDP {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ)
    (A : Set (EuclideanSpace ℝ (Fin p)))
    (B : Fin J → Set (EuclideanSpace ℝ (Fin p))) : Prop where
  /-- State-independent action space $\mathcal{A}(s) = \mathcal{A}$ for $s \in \mathcal{S}$. -/
  actionSet_eq : ∀ s ∈ M.stateSet, M.actionSet s = A
  /-- Forward invariance of $\mathcal{S}$ under feasible actions $a \in \mathcal{A}$. -/
  step_mem_stateSet : ∀ ⦃s⦄, s ∈ M.stateSet → ∀ ⦃a⦄, a ∈ A → ∀ ξ, M.step s a ξ ∈ M.stateSet
  /-- Joint measurability of $(s, a, \xi) \mapsto c(s, a, \xi)$. -/
  measurable_cost : Measurable
    (fun saξ : (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      M.cost saξ.1.1 saξ.1.2 saξ.2)
  /-- Joint measurability of $(s, a, \xi) \mapsto f(s, a, \xi)$. -/
  measurable_step : Measurable
    (fun saξ : (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p)) × Ξ ↦
      M.step saξ.1.1 saξ.1.2 saξ.2)
  /-- Union of regions equals $\mathcal{A} = \bigcup_{j=1}^J \mathcal{B}^j$. -/
  iUnion_eq : (⋃ j : Fin J, B j) = A
  /-- Pairwise disjointness of the partition regions $\mathcal{B}^j$. -/
  pairwiseDisjoint : Pairwise (fun i j ↦ Disjoint (B i) (B j))
  /-- Each region $\mathcal{B}^j$ is nonempty and connected. -/
  isConnected_region : ∀ j : Fin J, IsConnected (B j)
  /-- Action-wise continuity on each region $\mathcal{B}^j$ for all $(s, \xi)$. -/
  continuousOn_cost_action : ∀ (j : Fin J) ⦃s⦄, s ∈ M.stateSet → ∀ (ξ : Ξ),
    ContinuousOn (fun a ↦ M.cost s a ξ) (B j)
  /-- Action-wise continuity of $f$ on each region $\mathcal{B}^j$ for all $(s, \xi)$. -/
  continuousOn_step_action : ∀ (j : Fin J) ⦃s⦄, s ∈ M.stateSet → ∀ (ξ : Ξ),
    ContinuousOn (fun a ↦ M.step s a ξ) (B j)
  /-- Action-wise almost-everywhere differentiability of $c$ on $\mathcal{B}^j$. -/
  ae_differentiableWithinAt_cost_action : ∀ (j : Fin J) ⦃s⦄, s ∈ M.stateSet → ∀ (ξ : Ξ),
    ∀ᵐ a ∂(volume.restrict (B j)),
      DifferentiableWithinAt ℝ (fun a' ↦ M.cost s a' ξ) (B j) a
  /-- Action-wise almost-everywhere differentiability of $f$ on $\mathcal{B}^j$. -/
  ae_differentiableWithinAt_step_action : ∀ (j : Fin J) ⦃s⦄, s ∈ M.stateSet → ∀ (ξ : Ξ),
    ∀ᵐ a ∂(volume.restrict (B j)),
      DifferentiableWithinAt ℝ (fun a' ↦ M.step s a' ξ) (B j) a

/-- Joint state-action region regularity on $\mathcal{S} \times \mathcal{B}^j$: the exact condition
needed on a PS-MDP so that its canonical hybrid MDP representation satisfies
`HybridMDP.HasSmoothContinuousDynamics`. -/
structure HasJointRegionRegularity {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ)
    (B : Fin J → Set (EuclideanSpace ℝ (Fin p))) : Prop where
  /-- Joint continuity of $(s, b) \mapsto f(s, b, \xi)$ on $\mathcal{S} \times \mathcal{B}^j$. -/
  continuousOn_step : ∀ (j : Fin J) (ξ : Ξ),
    ContinuousOn (fun sb : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
      M.step sb.1 sb.2 ξ) (M.stateSet ×ˢ B j)
  /-- Joint continuity of $(s, b) \mapsto c(s, b, \xi)$ on $\mathcal{S} \times \mathcal{B}^j$. -/
  continuousOn_cost : ∀ (j : Fin J) (ξ : Ξ),
    ContinuousOn (fun sb : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
      M.cost sb.1 sb.2 ξ) (M.stateSet ×ˢ B j)
  /-- Joint a.e. differentiability of $(s, b) \mapsto f(s, b, \xi)$ on
  $\mathcal{S} \times \mathcal{B}^j$. -/
  ae_differentiableWithinAt_step : ∀ (j : Fin J) (ξ : Ξ),
    ∀ᵐ sb ∂(volume.restrict (M.stateSet ×ˢ B j)),
      DifferentiableWithinAt ℝ
        (fun sb' : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
          M.step sb'.1 sb'.2 ξ) (M.stateSet ×ˢ B j) sb
  /-- Joint a.e. differentiability of $(s, b) \mapsto c(s, b, \xi)$ on
  $\mathcal{S} \times \mathcal{B}^j$. -/
  ae_differentiableWithinAt_cost : ∀ (j : Fin J) (ξ : Ξ),
    ∀ᵐ sb ∂(volume.restrict (M.stateSet ×ˢ B j)),
      DifferentiableWithinAt ℝ
        (fun sb' : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) ↦
          M.cost sb'.1 sb'.2 ξ) (M.stateSet ×ˢ B j) sb

/-- Canonical hybrid MDP $\tilde{\mathcal{M}}$ augmenting a PS-MDP with discrete region index
$x \in \mathrm{Fin}\,J$ and continuous control $b \in \mathcal{B}^x$, setting
$\tilde{f}(s, (x, b), \xi) = f(s, b, \xi)$ and $\tilde{c}(s, (x, b), \xi) = c(s, b, \xi)$. -/
def HybridMDP.ofPSMDP {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
    {A : Set (EuclideanSpace ℝ (Fin p))}
    {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}
    (hPS : IsPSMDP M A B) (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw] :
    HybridMDP dS p (Fin J) Ξ where
  stateSet := M.stateSet
  contActionSet := B
  cost s xb ξ := M.cost s xb.2 ξ
  step s xb ξ := M.step s xb.2 ξ
  noiseLaw := noiseLaw
  isProb_noiseLaw := inferInstance
  measurable_cost _ := hPS.measurable_cost
  measurable_step _ := hPS.measurable_step
  step_mem_stateSet := fun {_} hs j {_} hb ξ ↦
    hPS.step_mem_stateSet hs (by rw [← hPS.iUnion_eq]; exact mem_iUnion.mpr ⟨j, hb⟩) ξ

@[simp]
lemma HybridMDP.ofPSMDP_stateSet {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
    {A : Set (EuclideanSpace ℝ (Fin p))} {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}
    (hPS : IsPSMDP M A B) (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw] :
    (HybridMDP.ofPSMDP hPS noiseLaw).stateSet = M.stateSet := by rfl

@[simp]
lemma HybridMDP.ofPSMDP_contActionSet {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
    {A : Set (EuclideanSpace ℝ (Fin p))} {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}
    (hPS : IsPSMDP M A B) (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw] (j : Fin J) :
    (HybridMDP.ofPSMDP hPS noiseLaw).contActionSet j = B j := by rfl

@[simp]
lemma HybridMDP.ofPSMDP_cost {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
    {A : Set (EuclideanSpace ℝ (Fin p))} {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}
    (hPS : IsPSMDP M A B) (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (s : EuclideanSpace ℝ (Fin dS)) (xb : Fin J × EuclideanSpace ℝ (Fin p)) (ξ : Ξ) :
    (HybridMDP.ofPSMDP hPS noiseLaw).cost s xb ξ = M.cost s xb.2 ξ := by rfl

@[simp]
lemma HybridMDP.ofPSMDP_step {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
    {A : Set (EuclideanSpace ℝ (Fin p))} {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}
    (hPS : IsPSMDP M A B) (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (s : EuclideanSpace ℝ (Fin dS)) (xb : Fin J × EuclideanSpace ℝ (Fin p)) (ξ : Ξ) :
    (HybridMDP.ofPSMDP hPS noiseLaw).step s xb ξ = M.step s xb.2 ξ := by rfl

/-! ### 3. Towered Hybrid Policy Representation & Realized Trajectories -/

/-- Stationary stochastic discrete policy component $\pi^{\mathcal{X}}(x \mid s)$ assigning a
Borel-measurable probability distribution over the finite discrete action space $X$ at each state
$s \in \mathbb{R}^{d_{\mathcal{S}}}$. -/
@[ext]
structure DiscretePolicy (dS : ℕ) (X : Type*) [Fintype X] where
  /-- Action selection probability $\pi^{\mathcal{X}}(x \mid s)$. -/
  prob : EuclideanSpace ℝ (Fin dS) → X → ℝ
  /-- Nonnegativity $\pi^{\mathcal{X}}(x \mid s) \ge 0$. -/
  prob_nonneg : ∀ s x, 0 ≤ prob s x
  /-- Normalization $\sum_{x \in X} \pi^{\mathcal{X}}(x \mid s) = 1$. -/
  prob_sum_one : ∀ s, ∑ x : X, prob s x = 1
  /-- Borel measurability of $s \mapsto \pi^{\mathcal{X}}(x \mid s)$ for each $x \in X$. -/
  measurable_prob : ∀ x, Measurable (fun s ↦ prob s x)

/-- Every discrete action probability is at most $1$. -/
lemma DiscretePolicy.prob_le_one {dS : ℕ} {X : Type*} [Fintype X]
    (πX : DiscretePolicy dS X) (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    πX.prob s x ≤ 1 := by
  rw [← πX.prob_sum_one s]
  exact Finset.single_le_sum (fun y _ ↦ πX.prob_nonneg s y) (Finset.mem_univ x)

/-- Stationary deterministic candidate continuous policy component $\pi^{\mathcal{B}}(s, x)$
outputting one candidate continuous control $b \in \mathbb{R}^p$ per discrete action $x \in X$. -/
@[ext]
structure ContPolicy (dS p : ℕ) (X : Type*) where
  /-- Candidate continuous control $\pi^{\mathcal{B}}(s, x) \in \mathbb{R}^p$. -/
  act : EuclideanSpace ℝ (Fin dS) → X → EuclideanSpace ℝ (Fin p)
  /-- Borel measurability of $s \mapsto \pi^{\mathcal{B}}(s, x)$ for each $x \in X$. -/
  measurable_act : ∀ x, Measurable (fun s ↦ act s x)

/-- Feasibility of a continuous policy component $\pi^{\mathcal{B}}$ on a `HybridMDP`
($\pi^{\mathcal{B}}(s, x) \in \mathcal{B}^x$ for all $s \in \mathcal{S}$ and $x \in X$). -/
def ContPolicy.IsFeasibleFor {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (πB : ContPolicy dS p X) (M : HybridMDP dS p X Ξ) : Prop :=
  ∀ ⦃s⦄, s ∈ M.stateSet → ∀ x, πB.act s x ∈ M.contActionSet x

lemma ContPolicy.isFeasibleFor_def {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (πB : ContPolicy dS p X) (M : HybridMDP dS p X Ξ) :
    πB.IsFeasibleFor M = ∀ ⦃s⦄, s ∈ M.stateSet → ∀ x, πB.act s x ∈ M.contActionSet x := by rfl

@[simp]
lemma ContPolicy.isFeasibleFor_iff {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {πB : ContPolicy dS p X} {M : HybridMDP dS p X Ξ} :
    πB.IsFeasibleFor M ↔ ∀ ⦃s⦄, s ∈ M.stateSet → ∀ x, πB.act s x ∈ M.contActionSet x := by rfl

/-- Independently parameterized towered hybrid policy
$\pi_\theta = (\pi^{\mathcal{X}}_\phi, \pi^{\mathcal{B}}_\kappa)$ with
$\theta = (\phi, \kappa) \in \Phi \times K$. -/
structure ParamHybridPolicy (Φ K : Type*) (dS p : ℕ) (X : Type*) [Fintype X] where
  /-- Parameterized discrete policy family $\phi \mapsto \pi^{\mathcal{X}}_\phi$. -/
  disc : Φ → DiscretePolicy dS X
  /-- Parameterized continuous controller family $\kappa \mapsto \pi^{\mathcal{B}}_\kappa$. -/
  cont : K → ContPolicy dS p X

/-- Deterministic realized state $s_t(\pi^{\mathcal{B}})$ at epoch $t$ conditioned on initial state
$s_0$ and realized discrete-action / exogenous-noise trajectory
$\omega : \mathbb{N} \to X \times \Xi$. -/
def trajState {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) : ℕ → EuclideanSpace ℝ (Fin dS)
  | 0 => s₀
  | t + 1 =>
    let st := trajState M πB s₀ ω t
    let xt := (ω t).1
    M.step st (xt, πB.act st xt) (ω t).2

@[simp]
lemma trajState_zero {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) :
    trajState M πB s₀ ω 0 = s₀ := by rfl

@[simp]
lemma trajState_succ {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajState M πB s₀ ω (t + 1) =
      M.step (trajState M πB s₀ ω t)
        ((ω t).1, πB.act (trajState M πB s₀ ω t) (ω t).1) (ω t).2 := by rfl

/-- Realized state $s_t$ depends only on the strict prefix $(\omega_0, \ldots, \omega_{t-1})$. -/
lemma trajState_congr_prefix {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {ω₁ ω₂ : ℕ → X × Ξ} :
    ∀ {t : ℕ}, (∀ k < t, ω₁ k = ω₂ k) → trajState M πB s₀ ω₁ t = trajState M πB s₀ ω₂ t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := trajState_congr_prefix M πB s₀ (t := t) (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
    have ht := h t (Nat.lt_succ_self t)
    simp [ih, ht]

/-- Time-shift cocycle property of realized state trajectories. -/
lemma trajState_shift {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) :
    ∀ (v k : ℕ),
      trajState M πB s₀ ω (v + k) =
        trajState M πB (trajState M πB s₀ ω v) (fun i ↦ ω (v + i)) k
  | _, 0 => rfl
  | v, k + 1 => by
    rw [show v + (k + 1) = (v + k) + 1 by omega, trajState_succ, trajState_shift M πB s₀ ω v k]
    rfl

/-- Forward invariance of $\mathcal{S}$ along all realized trajectories under a feasible
continuous controller. -/
lemma trajState_mem_stateSet {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {πB : ContPolicy dS p X} (hFeas : πB.IsFeasibleFor M)
    {s₀ : EuclideanSpace ℝ (Fin dS)} (hs₀ : s₀ ∈ M.stateSet) (ω : ℕ → X × Ξ) :
    ∀ t : ℕ, trajState M πB s₀ ω t ∈ M.stateSet
  | 0 => hs₀
  | t + 1 => by
    have ih := trajState_mem_stateSet hFeas hs₀ ω t
    exact M.step_mem_stateSet ih (ω t).1 (hFeas ih (ω t).1) (ω t).2

/-- Realized continuous action $b_t(\pi^{\mathcal{B}}) = \pi^{\mathcal{B}}(s_t, x_t)$ at epoch
$t$. -/
def trajContAction {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  πB.act (trajState M πB s₀ ω t) (ω t).1

lemma trajContAction_def {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajContAction M πB s₀ ω t = πB.act (trajState M πB s₀ ω t) (ω t).1 := by rfl

@[simp]
lemma trajContAction_apply {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajContAction M πB s₀ ω t = πB.act (trajState M πB s₀ ω t) (ω t).1 := by rfl

/-- Realized hybrid action $a_t = (x_t, b_t(\pi^{\mathcal{B}}))$ at epoch $t$. -/
def trajAction {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    X × EuclideanSpace ℝ (Fin p) :=
  ((ω t).1, trajContAction M πB s₀ ω t)

lemma trajAction_def {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajAction M πB s₀ ω t = ((ω t).1, trajContAction M πB s₀ ω t) := by rfl

@[simp]
lemma trajAction_apply {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajAction M πB s₀ ω t = ((ω t).1, πB.act (trajState M πB s₀ ω t) (ω t).1) := by rfl

/-- Realized per-period cost $c_t = c(s_t, (x_t, b_t), \xi_t)$ at epoch $t$. -/
def trajStepCost {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) : ℝ :=
  M.cost (trajState M πB s₀ ω t) (trajAction M πB s₀ ω t) (ω t).2

lemma trajStepCost_def {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajStepCost M πB s₀ ω t =
      M.cost (trajState M πB s₀ ω t) (trajAction M πB s₀ ω t) (ω t).2 := by rfl

@[simp]
lemma trajStepCost_apply {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajStepCost M πB s₀ ω t =
      M.cost (trajState M πB s₀ ω t)
        ((ω t).1, πB.act (trajState M πB s₀ ω t) (ω t).1) (ω t).2 := by rfl

/-- Time-shift identity for realized step costs. -/
lemma trajStepCost_shift {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (v k : ℕ) :
    trajStepCost M πB s₀ ω (v + k) =
      trajStepCost M πB (trajState M πB s₀ ω v) (fun i ↦ ω (v + i)) k := by
  simp [trajStepCost_apply, trajState_shift]

/-- Finite-prefix state evaluation $s_u$ ($0 \le u \le t$) determined by $s_0$ and finite prefixes
$x : \mathrm{Fin}\,t \to X$, $\xi : \mathrm{Fin}\,t \to \Xi$. -/
def prefixState {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin t → X) (ξ : Fin t → Ξ) :
    ∀ u : ℕ, u ≤ t → EuclideanSpace ℝ (Fin dS)
  | 0, _ => s₀
  | u + 1, hu =>
    let su := prefixState M πB s₀ x ξ u (Nat.le_of_succ_le hu)
    let xu := x ⟨u, hu⟩
    M.step su (xu, πB.act su xu) (ξ ⟨u, hu⟩)

@[simp]
lemma prefixState_zero {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin t → X) (ξ : Fin t → Ξ) (h0 : 0 ≤ t) :
    prefixState M πB s₀ x ξ 0 h0 = s₀ := by rfl

@[simp]
lemma prefixState_succ {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin t → X) (ξ : Fin t → Ξ)
    (u : ℕ) (hu : u + 1 ≤ t) :
    prefixState M πB s₀ x ξ (u + 1) hu =
      M.step (prefixState M πB s₀ x ξ u (Nat.le_of_succ_le hu))
        (x ⟨u, hu⟩, πB.act (prefixState M πB s₀ x ξ u (Nat.le_of_succ_le hu)) (x ⟨u, hu⟩))
        (ξ ⟨u, hu⟩) := by rfl

/-- Appending a final action-disturbance pair via `Fin.snoc` leaves earlier `prefixState` values
unchanged. -/
lemma prefixState_snoc_le {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {n : ℕ}
    (x : Fin n → X) (xLast : X) (ξ : Fin n → Ξ) (ξLast : Ξ) :
    ∀ (u : ℕ) (hu : u ≤ n),
      prefixState M πB s₀ (Fin.snoc x xLast) (Fin.snoc ξ ξLast) u (Nat.le_succ_of_le hu) =
        prefixState M πB s₀ x ξ u hu
  | 0, _ => rfl
  | u + 1, hu => by
    have ih := prefixState_snoc_le M πB s₀ x xLast ξ ξLast u (Nat.le_of_succ_le hu)
    have hlt : u < n := hu
    have hx : (Fin.snoc x xLast : Fin (n + 1) → X) ⟨u, Nat.lt_succ_of_lt hlt⟩ = x ⟨u, hlt⟩ := by
      simp [Fin.snoc, hlt]
    have hξ : (Fin.snoc ξ ξLast : Fin (n + 1) → Ξ) ⟨u, Nat.lt_succ_of_lt hlt⟩ = ξ ⟨u, hlt⟩ := by
      simp [Fin.snoc, hlt]
    simp [prefixState_succ, ih, hx, hξ]

/-- Agreement of `prefixState` with `trajState` on the length-$t$ restriction of an infinite
trajectory $\omega$. -/
lemma prefixState_eq_trajState {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) {t : ℕ} :
    ∀ (u : ℕ) (hu : u ≤ t),
      prefixState M πB s₀ (fun i : Fin t ↦ (ω i.1).1) (fun i : Fin t ↦ (ω i.1).2) u hu =
        trajState M πB s₀ ω u
  | 0, _ => rfl
  | u + 1, hu => by
    rw [prefixState_succ, prefixState_eq_trajState M πB s₀ ω u (Nat.le_of_succ_le hu)]
    rfl

/-- Joint Borel measurability of $(s_0, \xi_{0:t-1}) \mapsto s_u$ for fixed $x_{0:t-1}$. -/
lemma measurable_prefixState {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) {t : ℕ} (x : Fin t → X) :
    ∀ (u : ℕ) (hu : u ≤ t),
      Measurable (fun sξ : EuclideanSpace ℝ (Fin dS) × (Fin t → Ξ) ↦
        prefixState M πB sξ.1 x sξ.2 u hu)
  | 0, _ => measurable_fst
  | u + 1, hu => by
    let idx : Fin t := ⟨u, hu⟩
    have ih := measurable_prefixState M πB x u (Nat.le_of_succ_le hu)
    have hξ : Measurable (fun sξ : EuclideanSpace ℝ (Fin dS) × (Fin t → Ξ) ↦ sξ.2 idx) :=
      (measurable_pi_apply idx).comp measurable_snd
    exact (M.measurable_step (x idx)).comp
      ((ih.prodMk ((πB.measurable_act (x idx)).comp ih)).prodMk hξ)

/-- Joint measurability of $(s_0, \omega) \mapsto s_t(\omega)$ on the product trajectory space. -/
lemma measurable_trajState {dS p : ℕ} {X Ξ : Type*}
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) :
    ∀ t : ℕ, Measurable
      (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ trajState M πB z.1 z.2 t)
  | 0 => measurable_fst
  | t + 1 => by
    classical
    cases nonempty_fintype X
    have ih := measurable_trajState M πB t
    have hwt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ z.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have hxt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ (z.2 t).1) :=
      measurable_fst.comp hwt
    have hξt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ (z.2 t).2) :=
      measurable_snd.comp hwt
    have h_eq : (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
        trajState M πB z.1 z.2 (t + 1)) =
      fun z ↦ ∑ x : X, (if (z.2 t).1 = x then (1 : ℝ) else 0) •
        M.step (trajState M πB z.1 z.2 t) (x, πB.act (trajState M πB z.1 z.2 t) x) (z.2 t).2 := by
      ext1 z
      simp [Finset.mem_univ]
    rw [h_eq]
    refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
    have hind : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
        if (z.2 t).1 = x then (1 : ℝ) else 0) :=
      Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const
    have hstep : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
        M.step (trajState M πB z.1 z.2 t)
          (x, πB.act (trajState M πB z.1 z.2 t) x) (z.2 t).2) :=
      (M.measurable_step x).comp ((ih.prodMk ((πB.measurable_act x).comp ih)).prodMk hξt)
    exact hind.smul hstep

/-- Joint measurability of $(s_0, \omega) \mapsto c_t(\omega)$ on the product trajectory space. -/
lemma measurable_trajStepCost {dS p : ℕ} {X Ξ : Type*}
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) (t : ℕ) :
    Measurable
      (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ trajStepCost M πB z.1 z.2 t) := by
  classical
  cases nonempty_fintype X
  have hst := measurable_trajState M πB t
  have hwt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ z.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have hxt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ (z.2 t).1) :=
    measurable_fst.comp hwt
  have hξt : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ (z.2 t).2) :=
    measurable_snd.comp hwt
  have h_eq : (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦ trajStepCost M πB z.1 z.2 t) =
      fun z ↦ ∑ x : X, (if (z.2 t).1 = x then (1 : ℝ) else 0) *
        M.cost (trajState M πB z.1 z.2 t)
          (x, πB.act (trajState M πB z.1 z.2 t) x) (z.2 t).2 := by
    ext1 z
    simp [trajStepCost, Finset.mem_univ]
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have hind : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      if (z.2 t).1 = x then (1 : ℝ) else 0) :=
    Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const
  have hcost : Measurable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      M.cost (trajState M πB z.1 z.2 t)
        (x, πB.act (trajState M πB z.1 z.2 t) x) (z.2 t).2) :=
    (M.measurable_cost x).comp ((hst.prodMk ((πB.measurable_act x).comp hst)).prodMk hξt)
  exact hind.mul hcost

end Papers.arxiv_2605_14297
