module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Papers.arxiv_2609_06875.Invariance.Basic

/-!
# Coordinate Invariance Under Pullback Lifting and Raw-State Non-Invariance (Section III-B)

This module formalizes Section III-B of `arXiv:2609.06875v1`,
*"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"* by Sarang Sutavani
and Umesh Vaidya:

* Coordinate pushforward dynamics `NonlinearStochasticSystem.pushforward`, trajectory equivariance
  `trajectory_pushforward`, pullback observable dictionaries `pullbackObservable`, stochastic
  Koopman intertwining `stochasticKoopman_pushforward`, and dataset pushforward `RolloutDataset.map`
  (Eqs. `\label{eq:stoch_sys_y}`–`\label{eq:pullback_lift}`).
* **Theorem 1**: exact pathwise invariance of lifted states,
  stacked segments, lifted Hankel operators (Eq. `\label{eq:hankel_invariance}`), empirical
  behaviors (Eq. `\label{eq:empirical_subspace_invariance}`), singular values, any deterministic
  singular-value-based rank-selection rule (`deterministicRankSelection_pullback`,
  `deterministicRuleBehavior_pullback`, `deterministicRuleKoopmanBehavioralDistance_pullback`),
  fixed-rank and energy-threshold dominant behaviors, and Koopman-behavioral distances.
* **Corollary 1**: exact invariance of population segment
  second-moment operators (`populationSecondMoment_pullback`, Eq.
  `\label{eq:covariance_invariance}`) and their dominant subspaces, connected to leading eigenspaces
  `Module.End.pointSpectralSubspace` under finite second-moment integrability
  (`leadingEigenspace_populationSecondMoment_pullback`).
* **Proposition 2**: concrete witness constructing a
  `NonlinearStochasticSystem 2 PUnit` and a nonlinear smooth diffeomorphism (quadratic shear) whose
  raw-state rank-1 dominant behaviors are genuinely 1-dimensional, disagree, and yield strictly
  positive truncated Koopman-behavioral distance (`rawState_dominantBehavior_ne_and_distance_pos`).

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Coordinate Pushforward Dynamics and Pullback Observables -/

section PushforwardAndPullback

variable {n N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The transformed discrete-time stochastic system $y_{t+1} = h(f(h^{-1}(y_t), \xi_t))$ induced
by a coordinate bijection `h : ℝ^n ≃ ℝ^n` (Eq. `\label{eq:stoch_sys_y}`). -/
def NonlinearStochasticSystem.pushforward (sys : NonlinearStochasticSystem n Ξ)
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) :
    NonlinearStochasticSystem n Ξ :=
  ⟨fun y ξ ↦ h (sys.step (h.symm y) ξ), sys.noiseLaw⟩

/-- Unfolding lemma for `NonlinearStochasticSystem.pushforward`. -/
theorem NonlinearStochasticSystem.pushforward_def (sys : NonlinearStochasticSystem n Ξ)
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) :
    sys.pushforward h = ⟨fun y ξ ↦ h (sys.step (h.symm y) ξ), sys.noiseLaw⟩ :=
  (rfl)

@[simp, grind =]
theorem NonlinearStochasticSystem.pushforward_step (sys : NonlinearStochasticSystem n Ξ)
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (ξ : Ξ) :
    (sys.pushforward h).step y ξ = h (sys.step (h.symm y) ξ) :=
  (rfl)

@[simp, grind =]
theorem NonlinearStochasticSystem.pushforward_noiseLaw (sys : NonlinearStochasticSystem n Ξ)
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) :
    (sys.pushforward h).noiseLaw = sys.noiseLaw :=
  (rfl)

/-- Trajectories of the pushforward system starting at `h x₀` satisfy `y_t = h (x_t)` for all `t`
(Eq. `\label{eq:stoch_sys_y}`). -/
@[simp, grind =]
theorem NonlinearStochasticSystem.trajectory_pushforward (sys : NonlinearStochasticSystem n Ξ)
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (t : ℕ) :
    (sys.pushforward h).trajectory (h x₀) ξ t = h (sys.trajectory x₀ ξ t) := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

export NonlinearStochasticSystem (trajectory_pushforward)

/-- The pullback observable dictionary $\widetilde{\psi} := \psi \circ h^{-1}$ associated with an
observable map $\psi$ and coordinate transformation `h` (Eq. `\label{eq:pullback_lift}`). -/
def pullbackObservable (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  ψ ∘ h.symm

/-- Unfolding lemma for `pullbackObservable`. -/
theorem pullbackObservable_def (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) :
    pullbackObservable ψ h = ψ ∘ h.symm :=
  (rfl)

@[simp, grind =]
theorem pullbackObservable_apply (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    pullbackObservable ψ h y = ψ (h.symm y) :=
  (rfl)

@[grind =]
theorem pullbackObservable_map (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    pullbackObservable ψ h (h x) = ψ x := by
  simp

/-- The stochastic Koopman operator of the pushforward system intertwines pullback observables:
$(\mathcal{K}_y (\varphi \circ h^{-1}))(h(x)) = (\mathcal{K}_x \varphi)(x)$. -/
theorem stochasticKoopman_pushforward (sys : NonlinearStochasticSystem n Ξ)
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stochasticKoopman (sys.pushforward h) (φ ∘ h.symm) (h x) =
      stochasticKoopman sys φ x := by
  rw [stochasticKoopman_apply, stochasticKoopman_apply]; simp

/-- Componentwise stochastic Koopman action on pullback observable dictionaries satisfies
$(\mathcal{K}_y \widetilde{\psi})(h(x)) = (\mathcal{K}_x \psi)(x)$. -/
theorem liftedKoopman_pushforward (sys : NonlinearStochasticSystem n Ξ)
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftedKoopman (sys.pushforward h) (pullbackObservable ψ h) (h x) =
      liftedKoopman sys ψ x := by
  ext i; rw [liftedKoopman_apply, liftedKoopman_apply]
  exact stochasticKoopman_pushforward sys h (fun y ↦ ψ y i) x

/-- Transform every trajectory segment in a rollout dataset pointwise under `h : ℝ^n → ℝ^n`. -/
def RolloutDataset.map {ι : Type*} [Fintype ι]
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : RolloutDataset n ι) : RolloutDataset n ι :=
  ⟨fun s k ↦ h (D.segment s k)⟩

/-- Unfolding lemma for `RolloutDataset.map`. -/
theorem RolloutDataset.map_def {ι : Type*} [Fintype ι]
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : RolloutDataset n ι) :
    D.map h = ⟨fun s k ↦ h (D.segment s k)⟩ :=
  (rfl)

@[simp, grind =]
theorem RolloutDataset.map_segment {ι : Type*} [Fintype ι]
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : RolloutDataset n ι) (s : ι) (k : ℕ) :
    (D.map h).segment s k = h (D.segment s k) :=
  (rfl)

@[simp, grind =]
theorem RolloutDataset.map_ofMultiRollout {M : ℕ} (T : Fin M → ℕ) (L : ℕ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Fin M → ℕ → EuclideanSpace ℝ (Fin n)) :
    (RolloutDataset.ofMultiRollout T L x).map h =
      RolloutDataset.ofMultiRollout T L (fun j t ↦ h (x j t)) := by
  ext p k; simp

end PushforwardAndPullback

/-! ### 2. Pullback Invariance (Theorem 1 and Corollary 1) -/

section Theorem1AndCorollary1

variable {n n₁ n₂ N : ℕ} {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]

/-- **Theorem 1 (lifted state invariance)**: $\widetilde{\psi}(h(x_t)) = \psi(x_t)$ pathwise. -/
@[simp]
theorem liftedState_pullback (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    liftedState (pullbackObservable ψ h) (fun t ↦ h (x t)) = liftedState ψ x := by
  ext t i; simp

/-- **Theorem 1 (stacked segment invariance)**: $\widetilde{\mathbf{Z}}_t = \mathbf{Z}_t$ for
every horizon `L` and time `t`. -/
@[simp]
theorem stackedSegment_pullback (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (L : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    stackedSegment (pullbackObservable ψ h) L (fun k ↦ h (x k)) t =
      stackedSegment ψ L x t := by
  ext p; simp

/-- **Theorem 1 (`\label{thm:stoch_invariance_lifted}`, Eq. `\label{eq:hankel_invariance}`)**:
$H_L(\mathcal{D}_y; \widetilde{\psi}) = H_L(\mathcal{D}_x; \psi)$. -/
@[simp, grind =]
theorem liftedHankelMap_pullback (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) :
    liftedHankelMap (D.map h) (pullbackObservable ψ h) L = liftedHankelMap D ψ L := by
  ext w p; rw [liftedHankelMap_apply, liftedHankelMap_apply]; simp

/-- **Theorem 1 (`\label{thm:stoch_invariance_lifted}`, Eq.
`\label{eq:empirical_subspace_invariance}`)**:
$\mathcal{B}_L(\mathcal{D}_y; \widetilde{\psi}) = \mathcal{B}_L(\mathcal{D}_x; \psi)$. -/
@[simp, grind =]
theorem empiricalBehavior_pullback (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) :
    empiricalBehavior (D.map h) (pullbackObservable ψ h) L = empiricalBehavior D ψ L := by
  rw [empiricalBehavior_def, liftedHankelMap_pullback, empiricalBehavior_def]

/-- **Theorem 1 (dominant subspace invariance)**:
$\mathcal{B}_{L,r}(\mathcal{D}_y; \widetilde{\psi}) = \mathcal{B}_{L,r}(\mathcal{D}_x; \psi)$. -/
@[simp, grind =]
theorem dominantBehavior_pullback (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L r : ℕ) :
    dominantBehavior (D.map h) (pullbackObservable ψ h) L r = dominantBehavior D ψ L r := by
  rw [dominantBehavior_def, liftedHankelMap_pullback, dominantBehavior_def]

/-- **Theorem 1 (singular-value invariance)**: the singular values of the lifted Hankel operator
are unchanged under coordinate transformation paired with pullback lifting. -/
theorem singularValues_liftedHankelMap_pullback (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) :
    (liftedHankelMap (D.map h) (pullbackObservable ψ h) L).singularValues =
      (liftedHankelMap D ψ L).singularValues := by
  rw [liftedHankelMap_pullback]

/-- **Theorem 1 (general deterministic singular-value rank-selection invariance)**: any
deterministic truncation rule `rule : (ℕ → ℝ) → ℕ` depending solely on the singular values selects
the same rank before and after coordinate transformation with pullback lifting. -/
theorem deterministicRankSelection_pullback (rule : (ℕ → ℝ) → ℕ) (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) :
    rule (liftedHankelMap (D.map h) (pullbackObservable ψ h) L).singularValues =
      rule (liftedHankelMap D ψ L).singularValues := by
  rw [singularValues_liftedHankelMap_pullback]

/-- **Theorem 1 (general deterministic rule dominant behavior invariance)**: the dominant behavior
selected by any deterministic singular-value rule `rule` is invariant under pullback lifting. -/
theorem deterministicRuleBehavior_pullback (rule : (ℕ → ℝ) → ℕ) (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) :
    dominantBehavior (D.map h) (pullbackObservable ψ h) L
        (rule (liftedHankelMap (D.map h) (pullbackObservable ψ h) L).singularValues) =
      dominantBehavior D ψ L (rule (liftedHankelMap D ψ L).singularValues) := by
  rw [deterministicRankSelection_pullback rule, dominantBehavior_pullback]

/-- Pairwise Grassmannian distance between dominant behaviors chosen by any deterministic
singular-value rule `rule` is invariant under independent coordinate changes with pullback lifting.
-/
theorem deterministicRuleKoopmanBehavioralDistance_pullback (kind : GrassmannDistanceKind)
    (rule : (ℕ → ℝ) → ℕ)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (h₁ : EuclideanSpace ℝ (Fin n₁) ≃ EuclideanSpace ℝ (Fin n₁))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (h₂ : EuclideanSpace ℝ (Fin n₂) ≃ EuclideanSpace ℝ (Fin n₂)) (L : ℕ) :
    grassmannDistance kind
        (dominantBehavior (D₁.map h₁) (pullbackObservable ψ₁ h₁) L
          (rule (liftedHankelMap (D₁.map h₁) (pullbackObservable ψ₁ h₁) L).singularValues))
        (dominantBehavior (D₂.map h₂) (pullbackObservable ψ₂ h₂) L
          (rule (liftedHankelMap (D₂.map h₂) (pullbackObservable ψ₂ h₂) L).singularValues)) =
      grassmannDistance kind
        (dominantBehavior D₁ ψ₁ L (rule (liftedHankelMap D₁ ψ₁ L).singularValues))
        (dominantBehavior D₂ ψ₂ L (rule (liftedHankelMap D₂ ψ₂ L).singularValues)) := by
  rw [deterministicRuleBehavior_pullback, deterministicRuleBehavior_pullback]

/-- For any deterministic singular-value rule `rule`, the distance between a dataset and its
coordinate image under pullback lifting vanishes. -/
theorem deterministicRuleKoopmanBehavioralDistance_pullback_self_eq_zero
    (kind : GrassmannDistanceKind) (rule : (ℕ → ℝ) → ℕ) (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) :
    grassmannDistance kind
        (dominantBehavior D ψ L (rule (liftedHankelMap D ψ L).singularValues))
        (dominantBehavior (D.map h) (pullbackObservable ψ h) L
          (rule (liftedHankelMap (D.map h) (pullbackObservable ψ h) L).singularValues)) = 0 := by
  rw [deterministicRuleBehavior_pullback, grassmannDistance_self]

/-- **Theorem 1 (energy-threshold rank invariance)**: the deterministic energy-threshold rank
rule selects the same rank before and after coordinate transformation with pullback lifting. -/
@[grind =]
theorem energyThresholdRank_pullback (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) (ρ : ℝ) :
    energyThresholdRank (liftedHankelMap (D.map h) (pullbackObservable ψ h) L) ρ =
      energyThresholdRank (liftedHankelMap D ψ L) ρ := by
  rw [liftedHankelMap_pullback]

/-- **Theorem 1 (energy-threshold subspace invariance)**: the energy-threshold dominant behavior is
invariant under coordinate transformation with pullback lifting. -/
@[simp, grind =]
theorem energyThresholdBehavior_pullback (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) (ρ : ℝ) :
    energyThresholdBehavior (D.map h) (pullbackObservable ψ h) L ρ =
      energyThresholdBehavior D ψ L ρ := by
  rw [energyThresholdBehavior_def, energyThresholdRank_pullback, dominantBehavior_pullback,
    energyThresholdBehavior_def]

/-- The full-space Koopman-behavioral distance between a dataset and its coordinate image with
pullback lifting vanishes. -/
@[simp, grind =]
theorem koopmanBehavioralDistance_pullback_self_eq_zero (kind : GrassmannDistanceKind)
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) :
    koopmanBehavioralDistance kind D ψ (D.map h) (pullbackObservable ψ h) L = 0 := by
  rw [koopmanBehavioralDistance_def, empiricalBehavior_pullback, grassmannDistance_self]

/-- The rank-`r` truncated Koopman-behavioral distance between a dataset and its coordinate image
with pullback lifting vanishes. -/
@[simp, grind =]
theorem truncatedKoopmanBehavioralDistance_pullback_self_eq_zero (kind : GrassmannDistanceKind)
    (D : RolloutDataset n ι) (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind D ψ (D.map h) (pullbackObservable ψ h) L r = 0 := by
  rw [truncatedKoopmanBehavioralDistance_def, dominantBehavior_pullback, grassmannDistance_self]

/-- The energy-threshold Koopman-behavioral distance between a dataset and its coordinate image
with pullback lifting vanishes. -/
@[simp, grind =]
theorem energyThresholdKoopmanBehavioralDistance_pullback_self_eq_zero
    (kind : GrassmannDistanceKind) (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind D ψ (D.map h) (pullbackObservable ψ h) L ρ =
      0 := by
  rw [energyThresholdKoopmanBehavioralDistance_def, energyThresholdBehavior_pullback,
    grassmannDistance_self]

/-- Pairwise invariance of the full-space Koopman-behavioral distance under independent coordinate
transformations paired with pullback lifting. -/
theorem koopmanBehavioralDistance_pullback (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (h₁ : EuclideanSpace ℝ (Fin n₁) ≃ EuclideanSpace ℝ (Fin n₁))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (h₂ : EuclideanSpace ℝ (Fin n₂) ≃ EuclideanSpace ℝ (Fin n₂)) (L : ℕ) :
    koopmanBehavioralDistance kind (D₁.map h₁) (pullbackObservable ψ₁ h₁)
        (D₂.map h₂) (pullbackObservable ψ₂ h₂) L =
      koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L := by
  rw [koopmanBehavioralDistance_def, empiricalBehavior_pullback, empiricalBehavior_pullback,
    ← koopmanBehavioralDistance_def]

/-- Pairwise invariance of the rank-`r` truncated Koopman-behavioral distance under independent
coordinate transformations paired with pullback lifting. -/
theorem truncatedKoopmanBehavioralDistance_pullback (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (h₁ : EuclideanSpace ℝ (Fin n₁) ≃ EuclideanSpace ℝ (Fin n₁))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (h₂ : EuclideanSpace ℝ (Fin n₂) ≃ EuclideanSpace ℝ (Fin n₂)) (L r : ℕ) :
    truncatedKoopmanBehavioralDistance kind (D₁.map h₁) (pullbackObservable ψ₁ h₁)
        (D₂.map h₂) (pullbackObservable ψ₂ h₂) L r =
      truncatedKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L r := by
  rw [truncatedKoopmanBehavioralDistance_def, dominantBehavior_pullback, dominantBehavior_pullback,
    ← truncatedKoopmanBehavioralDistance_def]

/-- Pairwise invariance of the energy-threshold Koopman-behavioral distance under independent
coordinate transformations paired with pullback lifting. -/
theorem energyThresholdKoopmanBehavioralDistance_pullback (kind : GrassmannDistanceKind)
    (D₁ : RolloutDataset n₁ ι₁) (ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N))
    (h₁ : EuclideanSpace ℝ (Fin n₁) ≃ EuclideanSpace ℝ (Fin n₁))
    (D₂ : RolloutDataset n₂ ι₂) (ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N))
    (h₂ : EuclideanSpace ℝ (Fin n₂) ≃ EuclideanSpace ℝ (Fin n₂)) (L : ℕ) (ρ : ℝ) :
    energyThresholdKoopmanBehavioralDistance kind (D₁.map h₁) (pullbackObservable ψ₁ h₁)
        (D₂.map h₂) (pullbackObservable ψ₂ h₂) L ρ =
      energyThresholdKoopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L ρ := by
  rw [energyThresholdKoopmanBehavioralDistance_def, energyThresholdBehavior_pullback,
    energyThresholdBehavior_pullback, ← energyThresholdKoopmanBehavioralDistance_def]

/-- **Corollary 1 (`\label{cor:population_invariance}`, Eq. `\label{eq:covariance_invariance}`)**:
The population segment second-moment operator coincides under coordinate transformation paired with
pullback lifting. -/
theorem populationSecondMoment_pullback {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (L t : ℕ) (X : Ω → ℕ → EuclideanSpace ℝ (Fin n)) :
    populationSecondMoment μ
        (fun ω ↦ stackedSegment (pullbackObservable ψ h) L (fun k ↦ h (X ω k)) t) =
      populationSecondMoment μ (fun ω ↦ stackedSegment ψ L (X ω) t) := by
  have hZ :
      (fun ω ↦ stackedSegment (pullbackObservable ψ h) L (fun k ↦ h (X ω k)) t) =
        (fun ω ↦ stackedSegment ψ L (X ω) t) :=
    funext fun ω ↦ stackedSegment_pullback ψ h L (X ω) t
  rw [hZ]

/-- **Corollary 1**:
The dominant `r`-dimensional population subspaces of the second-moment operators coincide under
coordinate transformation paired with pullback lifting. -/
theorem dominantLeftSingularSubspace_populationSecondMoment_pullback
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (L t r : ℕ) (X : Ω → ℕ → EuclideanSpace ℝ (Fin n)) :
    dominantLeftSingularSubspace
        (populationSecondMoment μ
          (fun ω ↦ stackedSegment (pullbackObservable ψ h) L (fun k ↦ h (X ω k)) t)) r =
      dominantLeftSingularSubspace
        (populationSecondMoment μ (fun ω ↦ stackedSegment ψ L (X ω) t)) r := by
  rw [populationSecondMoment_pullback]

/-- Under the finite second-moment hypothesis $\mathbb{E}\|\psi(x_{t+k})\|^2 < \infty$ of
Corollary 1, the dominant `r`-dimensional left singular subspace of the population second-moment
operator coincides with its leading eigenspace `Module.End.pointSpectralSubspace`. -/
theorem dominantLeftSingularSubspace_populationSecondMoment_eq_leadingEigenspace
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L t : ℕ) (X : Ω → ℕ → EuclideanSpace ℝ (Fin n))
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω ↦ stackedSegment ψ L (X ω) t) μ)
    (hsq : ∀ k : Fin L, MeasureTheory.Integrable (fun ω ↦ ‖ψ (X ω (t + k.1))‖ ^ 2) μ)
    {r : ℕ} (hr0 : 0 < r) (hr : r < L * N) :
    let Z := fun ω ↦ stackedSegment ψ L (X ω) t
    let M := populationSecondMoment μ Z
    let hM := isSymmetric_populationSecondMoment μ Z
    dominantLeftSingularSubspace M r =
      Module.End.pointSpectralSubspace M
        (Set.Ici (hM.eigenvalues rfl
          ⟨r - 1, Nat.sub_lt_of_lt (by rwa [finrank_liftedSegmentSpace])⟩)) := by
  have hr' : r < Module.finrank ℝ (LiftedSegmentSpace L N) := by
    rwa [finrank_liftedSegmentSpace]
  have hZ : ∀ p q : Fin L × Fin N,
      MeasureTheory.Integrable
        (fun ω ↦ stackedSegment ψ L (X ω) t p * stackedSegment ψ L (X ω) t q) μ :=
    integrable_mul_of_integrable_norm_sq hmeas (integrable_norm_sq_stackedSegment ψ X t hsq)
  exact dominantLeftSingularSubspace_eq_leadingEigenspace_of_psd
    (isSymmetric_populationSecondMoment μ _)
    (inner_populationSecondMoment_self_nonneg μ _ hZ) hr0 hr'

/-- **Corollary 1 (leading eigenspace invariance)**: under finite second moments, both the dominant
left singular subspace and the leading eigenspace `Module.End.pointSpectralSubspace` of the
transformed population second-moment operator $\widetilde{\Sigma}_L$ coincide with those of
$\Sigma_L$. -/
theorem leadingEigenspace_populationSecondMoment_pullback
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (h : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n))
    (L t : ℕ) (X : Ω → ℕ → EuclideanSpace ℝ (Fin n))
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun ω ↦ stackedSegment ψ L (X ω) t) μ)
    (hsq : ∀ k : Fin L, MeasureTheory.Integrable (fun ω ↦ ‖ψ (X ω (t + k.1))‖ ^ 2) μ)
    {r : ℕ} (hr0 : 0 < r) (hr : r < L * N) :
    let Z := fun ω ↦ stackedSegment ψ L (X ω) t
    let Z' := fun ω ↦ stackedSegment (pullbackObservable ψ h) L (fun k ↦ h (X ω k)) t
    let M := populationSecondMoment μ Z
    let M' := populationSecondMoment μ Z'
    let hM := isSymmetric_populationSecondMoment μ Z
    let hM' := isSymmetric_populationSecondMoment μ Z'
    let idx : Fin (Module.finrank ℝ (LiftedSegmentSpace L N)) :=
      ⟨r - 1, Nat.sub_lt_of_lt (by rwa [finrank_liftedSegmentSpace])⟩
    Module.End.pointSpectralSubspace M' (Set.Ici (hM'.eigenvalues rfl idx)) =
        Module.End.pointSpectralSubspace M (Set.Ici (hM.eigenvalues rfl idx)) ∧
      dominantLeftSingularSubspace M' r =
        Module.End.pointSpectralSubspace M (Set.Ici (hM.eigenvalues rfl idx)) := by
  have hZeq :
      (fun ω ↦ stackedSegment (pullbackObservable ψ h) L (fun k ↦ h (X ω k)) t) =
        fun ω ↦ stackedSegment ψ L (X ω) t :=
    funext fun ω ↦ stackedSegment_pullback ψ h L (X ω) t
  have heig := dominantLeftSingularSubspace_populationSecondMoment_eq_leadingEigenspace
    ψ L t X hmeas hsq hr0 hr
  refine ⟨?_, ?_⟩
  · simp only [hZeq]
  · rw [dominantLeftSingularSubspace_populationSecondMoment_pullback]
    exact heig

end Theorem1AndCorollary1

/-! ### 3. Raw-State Non-Invariance Under Nonlinear Diffeomorphisms (Proposition 2) -/

section RawStateNonInvariance

/-- Raw-state observable dictionary $\psi_{\mathrm{raw}}(x) = x$ on $\mathbb{R}^n$. -/
def rawObservable (n : ℕ) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  id

/-- Unfolding lemma for `rawObservable`. -/
theorem rawObservable_def (n : ℕ) :
    rawObservable n = (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  (rfl)

@[simp, grind =]
theorem rawObservable_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    rawObservable n x = x :=
  (rfl)

/-- Quadratic shear diffeomorphism `h(x₀, x₁) = (x₀, x₁ + x₀²)` on `ℝ²`. -/
private def quadraticShear : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 else x 1 + x 0 ^ 2
  invFun y := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then y 0 else y 1 - y 0 ^ 2
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

private lemma contDiff_quadraticShear :
    ContDiff ℝ ⊤ (quadraticShear : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  refine (contDiff_piLp 2).mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_piLp_apply (p := 2) (i := 0)
  · exact (contDiff_piLp_apply (p := 2) (i := 1)).add
      ((contDiff_piLp_apply (p := 2) (i := 0)).pow 2)

private lemma contDiff_quadraticShear_symm :
    ContDiff ℝ ⊤
      (quadraticShear.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  refine (contDiff_piLp 2).mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_piLp_apply (p := 2) (i := 0)
  · exact (contDiff_piLp_apply (p := 2) (i := 1)).sub
      ((contDiff_piLp_apply (p := 2) (i := 0)).pow 2)

private lemma quadraticShear_not_linear :
    ¬ ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (quadraticShear : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = T := by
  rintro ⟨T, hT⟩
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have h1 := congrFun hT ((2 : ℝ) • e0)
  have h2 := congrFun hT e0
  have hlin : T ((2 : ℝ) • e0) = (2 : ℝ) • T e0 := map_smul T (2 : ℝ) e0
  have hcoord : (quadraticShear ((2 : ℝ) • e0)) 1 = 2 * (quadraticShear e0) 1 := by
    rw [h1, h2, hlin]; simp
  have hv1 : (quadraticShear ((2 : ℝ) • e0)) 1 = 4 := by
    simp [quadraticShear, e0]; norm_num
  have hv2 : (quadraticShear e0) 1 = 1 := by simp [quadraticShear, e0]
  linarith

/-- Stationary identity stochastic system on `ℝ²` used to generate trajectories for Proposition 2.
-/
private noncomputable def stationaryWitnessSystem : NonlinearStochasticSystem 2 PUnit :=
  ⟨fun x _ ↦ x, MeasureTheory.Measure.dirac PUnit.unit⟩

/-- **Proposition 2**: There exist a discrete-time
stochastic system `sys` (with probability disturbance law), rollout trajectories `D` generated by
`sys.trajectory`, and a nonlinear smooth diffeomorphism `h : ℝ² ≃ ℝ²` (quadratic shear) such that:
1. Both raw-state rank-1 dominant behaviors are genuinely 1-dimensional (`finrank = 1`);
2. The raw-state empirical behaviors disagree and the raw-state dominant rank-1 behaviors disagree;
3. The rank-1 truncated Koopman-behavioral distance is strictly positive for every Grassmannian
   distance kind. -/
theorem rawState_dominantBehavior_ne_and_distance_pos :
    ∃ (sys : NonlinearStochasticSystem 2 PUnit)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 2 → ℕ → PUnit)
      (h : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2)),
      let D : RolloutDataset 2 (Fin 2) := ⟨fun s ↦ sys.trajectory (x₀ s) (ξ s)⟩
      MeasureTheory.IsProbabilityMeasure sys.noiseLaw ∧
      ContDiff ℝ ⊤ (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      ContDiff ℝ ⊤ (h.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      (¬ ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = T) ∧
      Module.finrank ℝ (dominantBehavior D (rawObservable 2) 1 1) = 1 ∧
      Module.finrank ℝ (dominantBehavior (D.map h) (rawObservable 2) 1 1) = 1 ∧
      empiricalBehavior D (rawObservable 2) 1 ≠
        empiricalBehavior (D.map h) (rawObservable 2) 1 ∧
      dominantBehavior D (rawObservable 2) 1 1 ≠
        dominantBehavior (D.map h) (rawObservable 2) 1 1 ∧
      ∀ kind : GrassmannDistanceKind,
        0 < truncatedKoopmanBehavioralDistance kind D (rawObservable 2)
          (D.map h) (rawObservable 2) 1 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s = 0 then b 0 else (2 : ℝ) • b 0
  let ξ : Fin 2 → ℕ → PUnit := fun _ _ ↦ PUnit.unit
  let D : RolloutDataset 2 (Fin 2) := ⟨fun s ↦ stationaryWitnessSystem.trajectory (x₀ s) (ξ s)⟩
  let eIdx : Fin 2 ≃ Fin 1 × Fin 2 :=
    { toFun := fun i ↦ (0, i)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨a, _⟩ ↦ by fin_cases a; rfl }
  let eSeg : OrthonormalBasis (Fin 2) ℝ (LiftedSegmentSpace 1 2) :=
    (EuclideanSpace.basisFun (Fin 1 × Fin 2) ℝ).reindex eIdx.symm
  let u0 : LiftedSegmentSpace 1 2 := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 2)) (1 : ℝ)
  let u1 : LiftedSegmentSpace 1 2 := EuclideanSpace.single ((0 : Fin 1), (1 : Fin 2)) (1 : ℝ)
  have he0 : eSeg 0 = u0 := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, EuclideanSpace.basisFun_apply]; rfl
  have he1 : eSeg 1 = u1 := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, EuclideanSpace.basisFun_apply]; rfl
  have hu0_norm : ‖u0‖ = 1 := he0 ▸ eSeg.norm_eq_one 0
  have hu1_norm : ‖u1‖ = 1 := he1 ▸ eSeg.norm_eq_one 1
  have hu01 : ⟪u0, u1⟫_ℝ = 0 := he0 ▸ he1 ▸ eSeg.inner_eq_zero (by decide)
  have hu10 : ⟪u1, u0⟫_ℝ = 0 := he0 ▸ he1 ▸ eSeg.inner_eq_zero (by decide)
  have hu0_apply (i : Fin 2) : u0 (0, i) = if i = 0 then 1 else 0 := by
    simp [u0, PiLp.single_apply]
  have hu1_apply (i : Fin 2) : u1 (0, i) = if i = 1 then 1 else 0 := by
    simp [u1, PiLp.single_apply]
  have hf0 : stackedSegment (rawObservable 2) 1 (D.segment 0) 0 = u0 := by
    ext ⟨k, i⟩; fin_cases k; fin_cases i <;> simp [D, x₀, b, hu0_apply]
  have hf1 : stackedSegment (rawObservable 2) 1 (D.segment 1) 0 = (2 : ℝ) • u0 := by
    ext ⟨k, i⟩; fin_cases k; fin_cases i <;> simp [D, x₀, b, hu0_apply]
  have hg0 :
      stackedSegment (rawObservable 2) 1 ((D.map quadraticShear).segment 0) 0 = u0 + u1 := by
    ext ⟨k, i⟩; fin_cases k; fin_cases i <;> simp [D, x₀, b, quadraticShear, hu0_apply, hu1_apply]
  have hg1 :
      stackedSegment (rawObservable 2) 1 ((D.map quadraticShear).segment 1) 0 =
        (2 : ℝ) • u0 + (4 : ℝ) • u1 := by
    ext ⟨k, i⟩; fin_cases k; fin_cases i <;> simp [D, x₀, b, quadraticShear, hu0_apply, hu1_apply]
    norm_num
  let H := liftedHankelMap D (rawObservable 2) 1
  let H' := liftedHankelMap (D.map quadraticShear) (rawObservable 2) 1
  let G := H ∘ₗ H.adjoint
  let G' := H' ∘ₗ H'.adjoint
  have hG0 : G u0 = (5 : ℝ) • u0 := by
    change (H ∘ₗ H.adjoint) u0 = (5 : ℝ) • u0
    rw [liftedHankelMap_comp_adjoint, Fin.sum_univ_two, hf0, hf1]
    simp only [segmentOuterProduct_apply, inner_smul_left, real_inner_self_eq_norm_sq, hu0_norm,
      one_pow, one_smul, smul_smul, conj_trivial]
    nth_rw 1 [← one_smul ℝ u0]
    rw [← add_smul]; norm_num
  have hG1 : G u1 = 0 := by
    change (H ∘ₗ H.adjoint) u1 = 0
    rw [liftedHankelMap_comp_adjoint, Fin.sum_univ_two, hf0, hf1]
    simp [hu01, inner_smul_left]
  have hμ : Antitone (fun i : Fin 2 ↦ if i = 0 then (5 : ℝ) else 0) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have heigG : ∀ i : Fin 2, G (eSeg i) = (if i = 0 then (5 : ℝ) else 0) • eSeg i := by
    intro i; fin_cases i
    · simpa [he0] using hG0
    · simpa [he1] using hG1
  have hσH_ev := H.isSymmetric_self_comp_adjoint.eigenvalues_eq_of_eigenbasis
    (finrank_liftedSegmentSpace 1 2) eSeg hμ heigG
  have hσH0 : H.singularValues 0 ^ 2 = 5 := by
    rw [H.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      (finrank_liftedSegmentSpace 1 2) (by decide : 0 < 1 * 2)]
    exact congrFun hσH_ev 0
  have hσH1 : H.singularValues 1 ^ 2 = 0 := by
    rw [H.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      (finrank_liftedSegmentSpace 1 2) (by decide : 1 < 1 * 2)]
    exact congrFun hσH_ev 1
  have hgapH : HasDominantSingularGap H 1 := by
    rw [hasDominantSingularGap_iff]
    refine ⟨by rw [finrank_liftedSegmentSpace]; decide, fun _ _ ↦ ?_⟩
    have h1z : H.singularValues 1 = 0 := sq_eq_zero_iff.mp hσH1
    have h0pos : 0 < H.singularValues 0 := by
      have h0ne : H.singularValues 0 ≠ 0 := fun hz ↦ by simp [hz] at hσH0
      exact lt_of_le_of_ne (H.singularValues_nonneg 0) h0ne.symm
    simpa [h1z] using h0pos
  have hfinrank_dom : Module.finrank ℝ (dominantBehavior D (rawObservable 2) 1 1) = 1 :=
    finrank_dominantBehavior D (rawObservable 2) 1 hgapH
  have hG'0 : G' u0 = (5 : ℝ) • u0 + (9 : ℝ) • u1 := by
    change (H' ∘ₗ H'.adjoint) u0 = (5 : ℝ) • u0 + (9 : ℝ) • u1
    rw [liftedHankelMap_comp_adjoint, Fin.sum_univ_two, hg0, hg1]
    simp only [segmentOuterProduct_apply, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hu0_norm, one_pow, hu10, smul_add, smul_smul, mul_one, mul_zero,
      add_zero]
    rw [add_add_add_comm, ← add_smul, ← add_smul]; norm_num
  have hgapH' : HasDominantSingularGap H' 1 := by
    rw [hasDominantSingularGap_iff]
    refine ⟨by rw [finrank_liftedSegmentSpace]; decide, fun _ _ ↦ ?_⟩
    refine lt_of_le_of_ne (H'.singularValues_antitone (by decide : 0 ≤ 1)) fun heq ↦ ?_
    have hdim : Module.finrank ℝ (LiftedSegmentSpace 1 2) = 2 := finrank_liftedSegmentSpace 1 2
    have hsym := H'.isSymmetric_self_comp_adjoint
    let b' := hsym.eigenvectorBasis hdim
    let ev := hsym.eigenvalues hdim
    have hev_eq : ev 1 = ev 0 := by
      have h0 := H'.sq_singularValues_eq_eigenvalues_self_comp_adjoint hdim (by decide : 0 < 2)
      have h1 := H'.sq_singularValues_eq_eigenvalues_self_comp_adjoint hdim (by decide : 1 < 2)
      calc ev 1 = H'.singularValues 1 ^ 2 := h1.symm
        _ = H'.singularValues 0 ^ 2 := by rw [heq]
        _ = ev 0 := h0
    have hG'scalar : G' u0 = ev 0 • u0 := by
      have hdecomp := b'.sum_repr u0
      conv_lhs => rw [← hdecomp]
      rw [map_sum]
      have hterm : ∀ i : Fin 2, G' ((b'.repr u0 i) • b' i) = ev 0 • ((b'.repr u0 i) • b' i) := by
        intro i
        rw [map_smul, hsym.apply_eigenvectorBasis hdim i]
        have hi : hsym.eigenvalues hdim i = ev 0 := by fin_cases i <;> [rfl; exact hev_eq]
        simp only [hi, RCLike.ofReal_real_eq_id, id_eq, b']
        rw [smul_comm]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.smul_sum, hdecomp]
    have h9 : ⟪G' u0, u1⟫_ℝ = 9 := by
      rw [hG'0, inner_add_left, inner_smul_left, inner_smul_left, hu01,
        real_inner_self_eq_norm_sq, hu1_norm]
      norm_num
    have h0 : ⟪G' u0, u1⟫_ℝ = 0 := by
      rw [hG'scalar, real_inner_smul_left, hu01, mul_zero]
    linarith
  have hfinrank_dom' :
      Module.finrank ℝ (dominantBehavior (D.map quadraticShear) (rawObservable 2) 1 1) = 1 :=
    finrank_dominantBehavior (D.map quadraticShear) (rawObservable 2) 1 hgapH'
  have hmem_dom : u0 ∈ dominantBehavior D (rawObservable 2) 1 1 := by
    rw [dominantBehavior_pos_of_lt D (rawObservable 2) 1 Nat.zero_lt_one (by decide),
      LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
    have h5 : (5 : ℝ) ∈ Set.Ici (H.singularValues (1 - 1) ^ 2) := by simp [hσH0]
    exact Module.End.eigenspace_le_pointSpectralSubspace h5
      (Module.End.mem_eigenspace_iff.mpr hG0)
  have hortho_emp : ∀ v ∈ empiricalBehavior D (rawObservable 2) 1, ⟪v, u1⟫_ℝ = 0 := by
    intro v hv
    rw [empiricalBehavior_eq_span_segments] at hv
    refine Submodule.span_induction ?_ (by simp) (fun a c _ _ ha hc ↦ by
      rw [inner_add_left, ha, hc, add_zero]) (fun c a _ ha ↦ by
      rw [inner_smul_left, ha, mul_zero]) hv
    rintro _ ⟨s, rfl⟩
    fin_cases s
    · change ⟪stackedSegment (rawObservable 2) 1 (D.segment 0) 0, u1⟫_ℝ = 0; rw [hf0, hu01]
    · change ⟪stackedSegment (rawObservable 2) 1 (D.segment 1) 0, u1⟫_ℝ = 0
      rw [hf1, inner_smul_left, hu01, mul_zero]
  have hortho_dom : ∀ v ∈ dominantBehavior D (rawObservable 2) 1 1, ⟪v, u1⟫_ℝ = 0 := by
    intro v hv
    rw [dominantBehavior_pos_of_lt D (rawObservable 2) 1 Nat.zero_lt_one (by decide),
      LinearMap.leftSingularSubspace_eq_pointSpectralSubspace] at hv
    have hu1_spec :
        u1 ∈ Module.End.pointSpectralSubspace G (Set.Iio (H.singularValues (1 - 1) ^ 2)) := by
      have h0lt5 : (0 : ℝ) ∈ Set.Iio (H.singularValues (1 - 1) ^ 2) := by simp [hσH0]
      exact Module.End.eigenspace_le_pointSpectralSubspace h0lt5
        (Module.End.mem_eigenspace_iff.mpr (by rw [hG1]; simp))
    have hdisj : Disjoint (Set.Ici (H.singularValues (1 - 1) ^ 2))
        (Set.Iio (H.singularValues (1 - 1) ^ 2)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2
    rw [real_inner_comm]
    exact (H.isSymmetric_self_comp_adjoint.isOrtho_pointSpectralSubspace hdisj) hv u1 hu1_spec
  have hemp_ne : empiricalBehavior D (rawObservable 2) 1 ≠
      empiricalBehavior (D.map quadraticShear) (rawObservable 2) 1 := by
    intro heq
    have hmem : u0 + u1 ∈ empiricalBehavior D (rawObservable 2) 1 := by
      rw [heq, ← hg0]
      exact stackedSegment_mem_empiricalBehavior (D.map quadraticShear) (rawObservable 2) 1 0
    have hzero := hortho_emp _ hmem
    rw [inner_add_left, hu01, real_inner_self_eq_norm_sq, hu1_norm, one_pow, zero_add] at hzero
    exact one_ne_zero hzero
  have hdom_ne : dominantBehavior D (rawObservable 2) 1 1 ≠
      dominantBehavior (D.map quadraticShear) (rawObservable 2) 1 1 := by
    intro heq
    have hu0' : u0 ∈ dominantBehavior (D.map quadraticShear) (rawObservable 2) 1 1 := by
      rwa [← heq]
    have hinv : G' u0 ∈ dominantBehavior (D.map quadraticShear) (rawObservable 2) 1 1 := by
      rw [dominantBehavior_pos_of_lt (D.map quadraticShear) (rawObservable 2) 1
          Nat.zero_lt_one (by decide)] at hu0' ⊢
      exact H'.map_leftSingularSubspace_le _ (Submodule.mem_map_of_mem hu0')
    rw [← heq] at hinv
    have hzero := hortho_dom _ hinv
    rw [hG'0, inner_add_left, inner_smul_left, inner_smul_left, hu01,
      real_inner_self_eq_norm_sq, hu1_norm] at hzero
    norm_num at hzero
  have hprob : MeasureTheory.IsProbabilityMeasure stationaryWitnessSystem.noiseLaw := by
    change MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac PUnit.unit)
    infer_instance
  refine ⟨stationaryWitnessSystem, x₀, ξ, quadraticShear, hprob, contDiff_quadraticShear,
    contDiff_quadraticShear_symm, quadraticShear_not_linear, hfinrank_dom, hfinrank_dom', hemp_ne,
    hdom_ne, fun kind ↦ ?_⟩
  refine lt_of_le_of_ne (truncatedKoopmanBehavioralDistance_nonneg kind _ _ _ _ 1 1) ?_
  intro hzero
  exact hdom_ne ((truncatedKoopmanBehavioralDistance_eq_zero_iff kind _ _ _ _ 1 1).mp hzero.symm)

end RawStateNonInvariance

end Papers.arxiv_2609_06875
