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

public import Papers.arxiv_2609_06875.Setting

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reduction Under Exact Sample-Wise Lifted Closure

This module formalizes Section III-C of Sutavani and Vaidya,
*"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"* (`arXiv:2609.06875v1`,
`arxiv_final.tex`):

* Exact sample-wise lifted closure (`HasTrajectoryClosure`, `HasExactLiftedClosure`,
  `HasExactLiftedClosure.of_forall_step`, `HasExactLiftedClosure.of_multiRollout`,
  `HasExactLiftedClosure.of_almostSurely`; Assumption 2,
  Eq. `\label{eq:stochastic_koopman_closure}`).
* Finite-horizon propagation operator $\mathcal{O}_L(A) : \mathbb{R}^N \to \mathbb{R}^{NL}$ and
  ideal linear behavior $\mathcal{B}_L^{\mathrm{lin}}(A; \mathcal{S}) :=
  \mathcal{O}_L(A)\mathcal{S}$ (`finiteHorizonPropagation`, `finiteHorizonPropagation_zero_block`,
  `finiteHorizonPropagation_injective`, `idealLinearBehavior`, `idealLinearBehavior_top`,
  `finrank_idealLinearBehavior`; Eqs. `\label{eq:finite_horizon_lifting_matrix}`).
* Starting lifted-state operator $Z_{\mathcal{D}}$ and horizon-$L$ richness
  $\mathrm{Im}(Z_{\mathcal{D}}) = \mathcal{S}$ (`initialLiftedStateMap`, `HasHorizonRichness`;
  Assumption 3).
* Reduction to linear behavior (`stackedSegment_eq_finiteHorizonPropagation`,
  `liftedHankelMap_eq_finiteHorizonPropagation_comp`, `empiricalBehavior_eq_idealLinearBehavior`,
  `finrank_empiricalBehavior_eq_of_closure`, `koopmanBehavioralDistance_eq_idealLinearBehavior`,
  `ae_koopmanBehavioralDistance_eq_idealLinearBehavior`; Theorem 2,
  Eqs. `\label{eq:behavior_equals_ideal}`) and non-vacuity on a
  nonlinear polynomial system (`exists_nonlinear_exactLiftedClosure_rich`).
* Conditional-mean closure remark (`HasConditionalMeanClosure`,
  `integral_liftedStep_eq_liftedKoopman`, `integral_residual_eq_zero_of_conditionalMeanClosure`,
  `integral_residual_component_eq_zero_of_conditionalMeanClosure`) and a concrete stochastic
  counterexample showing conditional-mean closure alone does not yield exact behavior equality
  (`exists_conditionalMeanClosure_segment_not_mem_idealLinearBehavior`).

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

/-! ### 1. Exact Sample-Wise Lifted Closure -/

section ExactLiftedClosure

/-- Trajectory-level exact sample-wise lifted closure: along a state trajectory
$x : \mathbb{N} \to \mathbb{R}^n$, the lifted state satisfies $\psi(x_{t+1}) = A \psi(x_t)$ for
every $t \in \mathbb{N}$. -/
def HasTrajectoryClosure {n N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℕ, ψ (x (t + 1)) = A (ψ (x t))

/-- Unfolding lemma for `HasTrajectoryClosure`. -/
theorem hasTrajectoryClosure_def {n N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    HasTrajectoryClosure ψ A x ↔ ∀ t : ℕ, ψ (x (t + 1)) = A (ψ (x t)) :=
  Iff.rfl

@[simp, grind =]
theorem hasTrajectoryClosure_iff {n N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    HasTrajectoryClosure ψ A x ↔ ∀ t : ℕ, ψ (x (t + 1)) = A (ψ (x t)) :=
  Iff.rfl

/-- Iterated power identity for exact trajectory-level lifted closure:
$\psi(x_{t+k}) = A^k \psi(x_t)$ for all $t, k \in \mathbb{N}$. -/
theorem HasTrajectoryClosure.liftedState_add {n N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : HasTrajectoryClosure ψ A x) (t k : ℕ) :
    ψ (x (t + k)) = (A ^ k) (ψ (x t)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, h (t + k), ih, pow_succ', mul_apply_eq_comp]

/-- Iterated power identity from time $0$: $\psi(x_k) = A^k \psi(x_0)$ for all
$k \in \mathbb{N}$. -/
theorem HasTrajectoryClosure.liftedState_eq_pow {n N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : HasTrajectoryClosure ψ A x) (k : ℕ) :
    ψ (x k) = (A ^ k) (ψ (x 0)) := by
  simpa using h.liftedState_add 0 k

/-- Exact sample-wise lifted closure along a trajectory of a `NonlinearStochasticSystem` when the
disturbance realization satisfies the one-step linear recursion at every visited state. -/
theorem HasTrajectoryClosure.of_trajectory {n N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ)
    (hstep : ∀ t : ℕ, ψ (sys.step (sys.trajectory x₀ ξ t) (ξ t)) =
      A (ψ (sys.trajectory x₀ ξ t))) :
    HasTrajectoryClosure ψ A (sys.trajectory x₀ ξ) := by
  intro t
  rw [trajectory_succ]
  exact hstep t

/-- Dataset-level horizon-$L$ exact sample-wise lifted closure: for every segment index $s \in
\iota$ and offset
$k < L$, $\psi(x_{s,k}) = A^k \psi(x_{s,0})$. -/
def HasExactLiftedClosure {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ s : ι, ∀ k : Fin L, ψ (D.segment s k.1) = (A ^ k.1) (ψ (D.segment s 0))

/-- Unfolding lemma for `HasExactLiftedClosure`. -/
theorem hasExactLiftedClosure_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :
    HasExactLiftedClosure D ψ L A ↔
      ∀ s : ι, ∀ k : Fin L, ψ (D.segment s k.1) = (A ^ k.1) (ψ (D.segment s 0)) :=
  Iff.rfl

@[simp, grind =]
theorem hasExactLiftedClosure_iff {n N : ℕ} {ι : Type*} [Fintype ι]
    (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :
    HasExactLiftedClosure D ψ L A ↔
      ∀ s : ι, ∀ k : Fin L, ψ (D.segment s k.1) = (A ^ k.1) (ψ (D.segment s 0)) :=
  Iff.rfl

/-- If every segment in `D` satisfies the one-step linear recursion
$\psi(x_{s,t+1}) = A \psi(x_{s,t})$ for all $t \in \mathbb{N}$, then
`HasExactLiftedClosure D ψ L A` holds for every horizon $L$. -/
theorem HasExactLiftedClosure.of_forall_step {n N : ℕ} {ι : Type*} [Fintype ι]
    {D : RolloutDataset n ι}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ s : ι, ∀ t : ℕ, ψ (D.segment s (t + 1)) = A (ψ (D.segment s t)))
    (L : ℕ) :
    HasExactLiftedClosure D ψ L A :=
  fun s k ↦ HasTrajectoryClosure.liftedState_eq_pow (hstep s) k.1

/-- If each rollout of a multi-rollout family satisfies trajectory-level lifted closure, then the
induced `RolloutDataset.ofMultiRollout` satisfies `HasExactLiftedClosure` for every horizon $L$. -/
theorem HasExactLiftedClosure.of_multiRollout {n N M : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    {x : Fin M → ℕ → EuclideanSpace ℝ (Fin n)}
    (hclos : ∀ j : Fin M, HasTrajectoryClosure ψ A (x j))
    (T : Fin M → ℕ) (L : ℕ) :
    HasExactLiftedClosure (RolloutDataset.ofMultiRollout T L x) ψ L A := by
  intro p k
  simp only [RolloutDataset.ofMultiRollout_segment, Nat.add_zero]
  exact (hclos p.1).liftedState_add p.2.1 k.1

/-- Almost-sure sample-wise one-step lifted closure on a random rollout dataset
`D : Ω → RolloutDataset n ι` implies almost-sure horizon-$L$ exact lifted closure for every
$L \in \mathbb{N}$. -/
theorem HasExactLiftedClosure.of_almostSurely {n N : ℕ} {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {D : Ω → RolloutDataset n ι}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hstep : ∀ s : ι, ∀ t : ℕ,
      ∀ᵐ ω ∂μ, ψ ((D ω).segment s (t + 1)) = A (ψ ((D ω).segment s t)))
    (L : ℕ) :
    ∀ᵐ ω ∂μ, HasExactLiftedClosure (D ω) ψ L A := by
  have hstep_ae : ∀ s : ι, ∀ᵐ ω ∂μ, ∀ t : ℕ,
      ψ ((D ω).segment s (t + 1)) = A (ψ ((D ω).segment s t)) :=
    fun s ↦ MeasureTheory.ae_all_iff.mpr (hstep s)
  have hall_ae : ∀ᵐ ω ∂μ, ∀ s : ι, ∀ t : ℕ,
      ψ ((D ω).segment s (t + 1)) = A (ψ ((D ω).segment s t)) := by
    have hball : ∀ᵐ ω ∂μ, ∀ s ∈ (Finset.univ : Finset ι), ∀ t : ℕ,
        ψ ((D ω).segment s (t + 1)) = A (ψ ((D ω).segment s t)) :=
      (MeasureTheory.ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr
        fun s _ ↦ hstep_ae s
    exact hball.mono fun ω hω s t ↦ hω s (Finset.mem_univ s) t
  exact hall_ae.mono fun ω hω ↦ HasExactLiftedClosure.of_forall_step hω L

end ExactLiftedClosure

/-! ### 2. Finite-Horizon Propagation Operator and Ideal Linear Behavior -/

section IdealLinearBehavior

variable {N : ℕ}

/-- The finite-horizon propagation operator
$\mathcal{O}_L(A) = [I_N, A^\top, \dots, (A^{L-1})^\top]^\top : \mathbb{R}^N \to \mathbb{R}^{NL}$
(Eq. `\label{eq:finite_horizon_lifting_matrix}`), mapping a starting lifted state $z$ to the
stacked sequence $(z, Az, \dots, A^{L-1} z)$. -/
noncomputable def finiteHorizonPropagation
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] LiftedSegmentSpace L N where
  toFun z := WithLp.toLp 2 (fun p : Fin L × Fin N ↦ ((A ^ p.1.1) z) p.2)
  map_add' z₁ z₂ := by ext p; simp
  map_smul' c z := by ext p; simp

/-- Unfolding lemma for `finiteHorizonPropagation`. -/
theorem finiteHorizonPropagation_def
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (z : EuclideanSpace ℝ (Fin N)) :
    finiteHorizonPropagation A L z =
      WithLp.toLp 2 (fun p : Fin L × Fin N ↦ ((A ^ p.1.1) z) p.2) :=
  (rfl)

@[simp, grind =]
theorem finiteHorizonPropagation_apply
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (z : EuclideanSpace ℝ (Fin N)) (p : Fin L × Fin N) :
    finiteHorizonPropagation A L z p = ((A ^ p.1.1) z) p.2 :=
  (rfl)

/-- For $L > 0$, the initial ($k = 0$) block of $\mathcal{O}_L(A)$ is the identity $I_N$. -/
theorem finiteHorizonPropagation_zero_block
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {L : ℕ}
    (hL : 0 < L) (z : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    finiteHorizonPropagation A L z (⟨0, hL⟩, i) = z i := by
  simp

/-- For any positive horizon $L > 0$, the finite-horizon propagation operator $\mathcal{O}_L(A)$ is
injective because its $k = 0$ block is $I_N$. -/
theorem finiteHorizonPropagation_injective
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {L : ℕ} (hL : 0 < L) :
    Function.Injective (finiteHorizonPropagation A L) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  ext i
  have h0 := congrArg (fun v : LiftedSegmentSpace L N ↦ v (⟨0, hL⟩, i)) hz
  simpa [finiteHorizonPropagation_zero_block A hL z i] using h0

/-- The ideal linear finite-horizon behavior
$\mathcal{B}_L^{\mathrm{lin}}(A; \mathcal{S}) := \mathcal{O}_L(A)\mathcal{S} \subseteq
\mathbb{R}^{NL}$ (Eq. `\label{eq:ideal_lti_behavior}`) associated with lifted transition operator
$A$ and admissible starting-state subspace $\mathcal{S} \subseteq \mathbb{R}^N$. -/
noncomputable def idealLinearBehavior
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Submodule ℝ (LiftedSegmentSpace L N) :=
  S.map (finiteHorizonPropagation A L)

/-- Unfolding lemma for `idealLinearBehavior`. -/
theorem idealLinearBehavior_def
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    idealLinearBehavior A L S = S.map (finiteHorizonPropagation A L) :=
  (rfl)

@[simp, grind =]
theorem mem_idealLinearBehavior_iff
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (v : LiftedSegmentSpace L N) :
    v ∈ idealLinearBehavior A L S ↔ ∃ z ∈ S, finiteHorizonPropagation A L z = v :=
  Submodule.mem_map

/-- When $\mathcal{S} = \mathbb{R}^N$ is the full space, the ideal linear behavior equals the range
of $\mathcal{O}_L(A)$. -/
theorem idealLinearBehavior_top
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    idealLinearBehavior A L ⊤ = LinearMap.range (finiteHorizonPropagation A L) :=
  Submodule.map_top _

@[simp, grind =]
theorem idealLinearBehavior_bot
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    idealLinearBehavior A L ⊥ = ⊥ :=
  Submodule.map_bot _

/-- For $L > 0$, the ideal linear behavior $\mathcal{B}_L^{\mathrm{lin}}(A; \mathcal{S})$ has
the same dimension as the admissible starting-state subspace $\mathcal{S}$. -/
theorem finrank_idealLinearBehavior
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {L : ℕ} (hL : 0 < L)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Module.finrank ℝ (idealLinearBehavior A L S) = Module.finrank ℝ S :=
  (S.equivMapOfInjective (finiteHorizonPropagation A L)
    (finiteHorizonPropagation_injective A hL)).finrank_eq.symm

end IdealLinearBehavior

/-! ### 3. Horizon-$L$ Richness of Multi-Rollout Data -/

section HorizonRichness

variable {n N : ℕ} {ι : Type*} [Fintype ι]

/-- The starting lifted-state operator $Z_{\mathcal{D}} : \mathbb{R}^\iota \to \mathbb{R}^N$
collecting as its $s$-th column the initial lifted state $\psi(x_{s,0})$ of segment $s \in
\iota$. -/
noncomputable def initialLiftedStateMap (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun w := ∑ s : ι, w s • ψ (D.segment s 0)
  map_add' w₁ w₂ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- Unfolding lemma for `initialLiftedStateMap`. -/
theorem initialLiftedStateMap_def (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ ι) :
    initialLiftedStateMap D ψ w = ∑ s : ι, w s • ψ (D.segment s 0) :=
  (rfl)

@[grind =]
theorem initialLiftedStateMap_apply (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ ι) :
    initialLiftedStateMap D ψ w = ∑ s : ι, w s • ψ (D.segment s 0) :=
  (rfl)

@[simp, grind =]
theorem initialLiftedStateMap_single [DecidableEq ι] (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (s : ι) (c : ℝ) :
    initialLiftedStateMap D ψ (EuclideanSpace.single s c) = c • ψ (D.segment s 0) := by
  simp [initialLiftedStateMap_apply, PiLp.single_apply]

/-- The range of $Z_{\mathcal{D}}$ is the linear span of the starting lifted states
$\{\psi(x_{s,0}) : s \in \iota\}$. -/
theorem range_initialLiftedStateMap (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    LinearMap.range (initialLiftedStateMap D ψ) =
      Submodule.span ℝ (Set.range fun s : ι ↦ ψ (D.segment s 0)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, rfl⟩
    rw [initialLiftedStateMap_apply]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ (w s) (Submodule.subset_span ⟨s, rfl⟩)
  · rintro _ ⟨s, rfl⟩
    exact ⟨EuclideanSpace.single s 1, by simp⟩

/-- Horizon-$L$ richness of multi-rollout data: the starting
lifted states of the Hankel columns span the admissible starting-state subspace $\mathcal{S}$, i.e.
$\mathrm{Im}(Z_{\mathcal{D}}) = \mathcal{S}$. -/
def HasHorizonRichness (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Prop :=
  LinearMap.range (initialLiftedStateMap D ψ) = S

/-- Unfolding lemma for `HasHorizonRichness`. -/
theorem hasHorizonRichness_def (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    HasHorizonRichness D ψ S ↔ LinearMap.range (initialLiftedStateMap D ψ) = S :=
  Iff.rfl

@[simp, grind =]
theorem hasHorizonRichness_iff_span_eq (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    HasHorizonRichness D ψ S ↔
      Submodule.span ℝ (Set.range fun s : ι ↦ ψ (D.segment s 0)) = S := by
  rw [hasHorizonRichness_def, range_initialLiftedStateMap]

end HorizonRichness

/-! ### 4. Reduction to Linear Behavior -/

section ReductionToLinear

/-- Under exact sample-wise lifted closure, every sampled length-$L$ lifted segment satisfies
$\mathbf{z}_{0:L-1}^{(s)} = \mathcal{O}_L(A) \psi(x_{s,0})$. -/
theorem stackedSegment_eq_finiteHorizonPropagation {n N : ℕ} {ι : Type*} [Fintype ι]
    {D : RolloutDataset n ι}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {L : ℕ} {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hclos : HasExactLiftedClosure D ψ L A) (s : ι) :
    stackedSegment ψ L (D.segment s) 0 =
      finiteHorizonPropagation A L (ψ (D.segment s 0)) := by
  ext p
  simp only [stackedSegment_apply, zero_add, finiteHorizonPropagation_apply]
  rw [hclos s p.1]

/-- **Hankel factorization** (Eq. `\label{eq:behavior_equals_ideal}`, part 1): under exact
sample-wise lifted closure, $H_L(\mathcal{D}) = \mathcal{O}_L(A) Z_{\mathcal{D}}$. -/
theorem liftedHankelMap_eq_finiteHorizonPropagation_comp {n N : ℕ} {ι : Type*} [Fintype ι]
    {D : RolloutDataset n ι}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {L : ℕ} {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hclos : HasExactLiftedClosure D ψ L A) :
    liftedHankelMap D ψ L =
      (finiteHorizonPropagation A L).comp (initialLiftedStateMap D ψ) := by
  apply LinearMap.ext
  intro w
  rw [liftedHankelMap_apply, LinearMap.comp_apply, initialLiftedStateMap_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, stackedSegment_eq_finiteHorizonPropagation hclos s]

/-- **Behavior subspace equality** (Eq. `\label{eq:behavior_equals_ideal}`, part 2): under exact
sample-wise lifted closure and horizon-$L$ richness, the empirical lifted behavior coincides with
the ideal linear behavior:
$\mathcal{B}_L(\mathcal{D}) = \mathcal{B}_L^{\mathrm{lin}}(A; \mathcal{S})$. -/
theorem empiricalBehavior_eq_idealLinearBehavior {n N : ℕ} {ι : Type*} [Fintype ι]
    {D : RolloutDataset n ι}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {L : ℕ} {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hclos : HasExactLiftedClosure D ψ L A) (hrich : HasHorizonRichness D ψ S) :
    empiricalBehavior D ψ L = idealLinearBehavior A L S := by
  rw [empiricalBehavior_def, liftedHankelMap_eq_finiteHorizonPropagation_comp hclos,
    LinearMap.range_comp, (hasHorizonRichness_def D ψ S).mp hrich, idealLinearBehavior_def]

/-- Under exact sample-wise lifted closure and horizon-$L$ richness for $L > 0$, the empirical
behavior has dimension equal to that of the admissible starting-state subspace $\mathcal{S}$. -/
theorem finrank_empiricalBehavior_eq_of_closure {n N : ℕ} {ι : Type*} [Fintype ι]
    {D : RolloutDataset n ι}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {L : ℕ} (hL : 0 < L) {A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hclos : HasExactLiftedClosure D ψ L A) (hrich : HasHorizonRichness D ψ S) :
    Module.finrank ℝ (empiricalBehavior D ψ L) = Module.finrank ℝ S := by
  rw [empiricalBehavior_eq_idealLinearBehavior hclos hrich, finrank_idealLinearBehavior A hL S]

/-- **Distance reduction identity** (Eq. `\label{eq:reduction_identity}`): for two datasets
satisfying exact sample-wise lifted closure and horizon-$L$ richness, the full-space
Koopman-behavioral distance equals the Grassmannian distance between their ideal linear
behaviors:
$d_\star^{\mathrm{NL}}(\mathcal{D}_1, \mathcal{D}_2; L) =
  d_\star(\mathcal{B}_L^{\mathrm{lin}}(A_1; \mathcal{S}_1),
    \mathcal{B}_L^{\mathrm{lin}}(A_2; \mathcal{S}_2))$. -/
theorem koopmanBehavioralDistance_eq_idealLinearBehavior
    {n₁ n₂ N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {D₁ : RolloutDataset n₁ ι₁} {ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N)}
    {D₂ : RolloutDataset n₂ ι₂} {ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N)}
    {L : ℕ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (kind : GrassmannDistanceKind)
    (hclos₁ : HasExactLiftedClosure D₁ ψ₁ L A₁) (hrich₁ : HasHorizonRichness D₁ ψ₁ S₁)
    (hclos₂ : HasExactLiftedClosure D₂ ψ₂ L A₂) (hrich₂ : HasHorizonRichness D₂ ψ₂ S₂) :
    koopmanBehavioralDistance kind D₁ ψ₁ D₂ ψ₂ L =
      grassmannDistance kind (idealLinearBehavior A₁ L S₁) (idealLinearBehavior A₂ L S₂) := by
  rw [koopmanBehavioralDistance_def,
    empiricalBehavior_eq_idealLinearBehavior hclos₁ hrich₁,
    empiricalBehavior_eq_idealLinearBehavior hclos₂ hrich₂]

/-- Almost-sure distance reduction identity for random datasets satisfying almost-sure sample-wise
one-step lifted closure and almost-sure horizon-$L$ richness. -/
theorem ae_koopmanBehavioralDistance_eq_idealLinearBehavior
    {n₁ n₂ N : ℕ} {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {D₁ : Ω → RolloutDataset n₁ ι₁} {ψ₁ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin N)}
    {D₂ : Ω → RolloutDataset n₂ ι₂} {ψ₂ : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin N)}
    {A₁ A₂ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (kind : GrassmannDistanceKind) (L : ℕ)
    (hstep₁ : ∀ s : ι₁, ∀ t : ℕ,
      ∀ᵐ ω ∂μ, ψ₁ ((D₁ ω).segment s (t + 1)) = A₁ (ψ₁ ((D₁ ω).segment s t)))
    (hrich₁ : ∀ᵐ ω ∂μ, HasHorizonRichness (D₁ ω) ψ₁ S₁)
    (hstep₂ : ∀ s : ι₂, ∀ t : ℕ,
      ∀ᵐ ω ∂μ, ψ₂ ((D₂ ω).segment s (t + 1)) = A₂ (ψ₂ ((D₂ ω).segment s t)))
    (hrich₂ : ∀ᵐ ω ∂μ, HasHorizonRichness (D₂ ω) ψ₂ S₂) :
    ∀ᵐ ω ∂μ, koopmanBehavioralDistance kind (D₁ ω) ψ₁ (D₂ ω) ψ₂ L =
      grassmannDistance kind (idealLinearBehavior A₁ L S₁) (idealLinearBehavior A₂ L S₂) := by
  have hclos₁ := HasExactLiftedClosure.of_almostSurely hstep₁ L
  have hclos₂ := HasExactLiftedClosure.of_almostSurely hstep₂ L
  filter_upwards [hclos₁, hrich₁, hclos₂, hrich₂] with ω hc₁ hr₁ hc₂ hr₂
  exact koopmanBehavioralDistance_eq_idealLinearBehavior kind hc₁ hr₁ hc₂ hr₂

/-- **Non-vacuity on a nonlinear lifted system**: a nonlinear polynomial dynamical system on
$\mathbb{R}^2$ lifted via $\psi(x_0, x_1) = (x_0, x_1, x_0^2)$ into $\mathbb{R}^3$ satisfies
`HasExactLiftedClosure` and `HasHorizonRichness` across three short rollouts
(`RolloutDataset.ofMultiRollout`), yielding
`empiricalBehavior D ψ 2 = idealLinearBehavior A 2 ⊤` of dimension $3$. -/
theorem exists_nonlinear_exactLiftedClosure_rich :
    ∃ (sys : NonlinearStochasticSystem 2 ℝ)
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (x : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 2)),
      let D := RolloutDataset.ofMultiRollout (fun _ : Fin 3 ↦ 1) 2 x
      MeasureTheory.IsProbabilityMeasure sys.noiseLaw ∧
      HasExactLiftedClosure D ψ 2 A ∧
      HasHorizonRichness D ψ ⊤ ∧
      empiricalBehavior D ψ 2 = idealLinearBehavior A 2 ⊤ ∧
      Module.finrank ℝ (empiricalBehavior D ψ 2) = 3 := by
  let sys : NonlinearStochasticSystem 2 ℝ :=
    { step := fun y _ ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        match i with | 0 => 2 * y 0 | 1 => y 1 + y 0 ^ 2
      noiseLaw := MeasureTheory.Measure.dirac 0 }
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ WithLp.toLp 2 fun i : Fin 3 ↦ match i with | 0 => y 0 | 1 => y 1 | 2 => y 0 ^ 2
  let A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        match i with | 0 => 2 * z 0 | 1 => z 1 + z 2 | 2 => 4 * z 2
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    match j with
    | 0 => WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => 1 | 1 => 0
    | 1 => WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => 0 | 1 => 1
    | 2 => WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => -1 | 1 => 0
  let x : Fin 3 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ sys.trajectory (x₀ j) (fun _ ↦ 0)
  let D := RolloutDataset.ofMultiRollout (fun _ : Fin 3 ↦ 1) 2 x
  have hclos : HasExactLiftedClosure D ψ 2 A := by
    refine HasExactLiftedClosure.of_multiRollout (fun j ↦ ?_) _ 2
    intro t
    dsimp only [x]
    rw [trajectory_succ]
    ext i
    fin_cases i <;> simp [sys, ψ, A]
    ring
  have hrich : HasHorizonRichness D ψ ⊤ := by
    rw [hasHorizonRichness_def, eq_top_iff]
    intro v _
    let w : EuclideanSpace ℝ (MultiRolloutIndex (fun _ : Fin 3 ↦ 1) 2) :=
      WithLp.toLp 2 fun p ↦
        match p.1 with | 0 => (v 0 + v 2) / 2 | 1 => v 1 | 2 => (v 2 - v 0) / 2
    refine ⟨w, ?_⟩
    rw [initialLiftedStateMap_apply, Fintype.sum_sigma]
    simp only [D, Fin.sum_univ_three, RolloutDataset.ofMultiRollout_segment, add_zero, x]
    ext i
    fin_cases i <;> simp [w, ψ, x₀] <;> ring
  have hbeh : empiricalBehavior D ψ 2 = idealLinearBehavior A 2 ⊤ :=
    empiricalBehavior_eq_idealLinearBehavior hclos hrich
  have hdim : Module.finrank ℝ (empiricalBehavior D ψ 2) = 3 := by
    rw [finrank_empiricalBehavior_eq_of_closure (by norm_num) hclos hrich, finrank_top,
      finrank_euclideanSpace_fin]
  exact ⟨sys, ψ, A, x, inferInstance, hclos, hrich, hbeh, hdim⟩

end ReductionToLinear

/-! ### 5. Conditional-Mean Closure vs Sample-Wise Closure -/

section ConditionalMeanClosure

/-- Conditional-mean lifted closure: for a stochastic system $x_{t+1} = f(x_t, \xi_t)$ and
observable dictionary $\psi$, the stochastic Koopman expectation satisfies
$\mathbb{E}[\psi(f(x, \xi))] = A \psi(x)$ at every state $x \in \mathbb{R}^n$. -/
def HasConditionalMeanClosure {n N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), liftedKoopman sys ψ x = A (ψ x)

/-- Unfolding lemma for `HasConditionalMeanClosure`. -/
theorem hasConditionalMeanClosure_def {n N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :
    HasConditionalMeanClosure sys ψ A ↔
      ∀ x : EuclideanSpace ℝ (Fin n), liftedKoopman sys ψ x = A (ψ x) :=
  Iff.rfl

@[simp, grind =]
theorem hasConditionalMeanClosure_iff {n N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :
    HasConditionalMeanClosure sys ψ A ↔
      ∀ x : EuclideanSpace ℝ (Fin n), liftedKoopman sys ψ x = A (ψ x) :=
  Iff.rfl

/-- For an integrable one-step lifted state $\xi \mapsto \psi(f(x, \xi))$, its Bochner integral
against `sys.noiseLaw` agrees with `liftedKoopman sys ψ x`. -/
theorem integral_liftedStep_eq_liftedKoopman {n N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin n)}
    (hint : MeasureTheory.Integrable (fun ξ ↦ ψ (sys.step x ξ)) sys.noiseLaw) :
    ∫ ξ, ψ (sys.step x ξ) ∂sys.noiseLaw = liftedKoopman sys ψ x := by
  ext i
  rw [liftedKoopman_apply, stochasticKoopman_apply]
  change (EuclideanSpace.proj i) (∫ ξ, ψ (sys.step x ξ) ∂sys.noiseLaw) =
    ∫ ξ, (EuclideanSpace.proj i) (ψ (sys.step x ξ)) ∂sys.noiseLaw
  exact ((EuclideanSpace.proj i).integral_comp_comm hint).symm

/-- Under conditional-mean closure and integrability of $\xi \mapsto \psi(f(x, \xi))$ against a
probability disturbance law, the one-step residual $\eta(x, \xi) := \psi(f(x, \xi)) - A \psi(x)$
has zero mean for every state $x$. -/
theorem integral_residual_eq_zero_of_conditionalMeanClosure {n N : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (sys : NonlinearStochasticSystem n Ξ)
    [MeasureTheory.IsProbabilityMeasure sys.noiseLaw]
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hcm : HasConditionalMeanClosure sys ψ A)
    {x : EuclideanSpace ℝ (Fin n)}
    (hint : MeasureTheory.Integrable (fun ξ ↦ ψ (sys.step x ξ)) sys.noiseLaw) :
    ∫ ξ, (ψ (sys.step x ξ) - A (ψ x)) ∂sys.noiseLaw = 0 := by
  rw [MeasureTheory.integral_sub hint (MeasureTheory.integrable_const _),
    integral_liftedStep_eq_liftedKoopman sys ψ hint, hcm x, MeasureTheory.integral_const]
  simp [MeasureTheory.measureReal_def]

/-- Componentwise zero-mean residual under conditional-mean closure: for each observable coordinate
$i \in \mathrm{Fin}\,N$, if $\xi \mapsto \psi(f(x, \xi))_i$ is integrable against a probability
disturbance law, then $\int (\psi(f(x, \xi))_i - (A \psi(x))_i) \, d\nu(\xi) = 0$. -/
theorem integral_residual_component_eq_zero_of_conditionalMeanClosure {n N : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (sys : NonlinearStochasticSystem n Ξ)
    [MeasureTheory.IsProbabilityMeasure sys.noiseLaw]
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hcm : HasConditionalMeanClosure sys ψ A)
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin N)
    (hint : MeasureTheory.Integrable (fun ξ ↦ ψ (sys.step x ξ) i) sys.noiseLaw) :
    ∫ ξ, (ψ (sys.step x ξ) i - A (ψ x) i) ∂sys.noiseLaw = 0 := by
  rw [MeasureTheory.integral_sub hint (MeasureTheory.integrable_const _)]
  have hcoord : ∫ ξ, ψ (sys.step x ξ) i ∂sys.noiseLaw = A (ψ x) i := by
    have hl : stochasticKoopman sys (fun y ↦ ψ y i) x = A (ψ x) i := by
      rw [← liftedKoopman_apply, hcm x]
    rwa [stochasticKoopman_apply] at hl
  rw [hcoord, MeasureTheory.integral_const]
  simp [MeasureTheory.measureReal_def]

private noncomputable def rademacherMeasure : MeasureTheory.Measure ℝ :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (1 : ℝ) +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-1 : ℝ)

private theorem isProbabilityMeasure_rademacherMeasure :
    MeasureTheory.IsProbabilityMeasure rademacherMeasure :=
  ⟨by simp [rademacherMeasure, ENNReal.inv_two_add_inv_two]⟩

private theorem integral_rademacherMeasure (g : ℝ → ℝ) :
    ∫ ξ, g ξ ∂rademacherMeasure = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g (-1) := by
  rw [rademacherMeasure, MeasureTheory.integral_add_measure,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  · simp
  · exact (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)
  · exact (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)

/-- **Sharpness of sample-wise vs. conditional-mean closure**: there exist a stochastic system on
$\mathbb{R}^1$ with symmetric Rademacher disturbance law on $\{-1, 1\}$, an observable dictionary
$\psi = \mathrm{id}$, a nonzero linear operator $A = I_1$, an admissible starting subspace
$\mathcal{S} = \mathbb{R}^1$, an initial state $x_0$, a positive-probability disturbance sequence
$\xi$, and a horizon-$2$ rich dataset $\mathcal{D}$ generated from that trajectory such that
`HasConditionalMeanClosure sys ψ A` holds everywhere, yet the realized length-$2$ segment does not
belong to $\mathcal{B}_2^{\mathrm{lin}}(A; \mathcal{S})$ and
$\mathcal{B}_2(\mathcal{D}; \psi) \neq \mathcal{B}_2^{\mathrm{lin}}(A; \mathcal{S})$. -/
theorem exists_conditionalMeanClosure_segment_not_mem_idealLinearBehavior :
    ∃ (sys : NonlinearStochasticSystem 1 ℝ)
      (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (ξ : ℕ → ℝ)
      (D : RolloutDataset 1 (Fin 1)),
      MeasureTheory.IsProbabilityMeasure sys.noiseLaw ∧
      HasConditionalMeanClosure sys ψ A ∧
      HasHorizonRichness D ψ S ∧
      (∀ t : ℕ, sys.noiseLaw {ξ t} ≠ 0) ∧
      D.segment 0 = sys.trajectory x₀ ξ ∧
      stackedSegment ψ 2 (sys.trajectory x₀ ξ) 0 ∉ idealLinearBehavior A 2 S ∧
      empiricalBehavior D ψ 2 ≠ idealLinearBehavior A 2 S := by
  let sys : NonlinearStochasticSystem 1 ℝ :=
    { step := fun x ω ↦ x + WithLp.toLp 2 (fun _ : Fin 1 ↦ ω)
      noiseLaw := rademacherMeasure }
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.id
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 1)) := ⊤
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let ξ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
  let D : RolloutDataset 1 (Fin 1) := { segment := fun _ ↦ sys.trajectory x₀ ξ }
  have hnotmem : stackedSegment ψ 2 (sys.trajectory x₀ ξ) 0 ∉ idealLinearBehavior A 2 S := by
    intro hmem
    rw [mem_idealLinearBehavior_iff] at hmem
    rcases hmem with ⟨z, _, hz⟩
    have h0 := congrArg (fun v : LiftedSegmentSpace 2 1 ↦ v (0, 0)) hz
    have h1 := congrArg (fun v : LiftedSegmentSpace 2 1 ↦ v (1, 0)) hz
    simp only [finiteHorizonPropagation_apply, pow_zero, pow_one, one_apply_eq_self,
      stackedSegment_apply, zero_add, Fin.val_zero, Fin.val_one, trajectory_zero,
      trajectory_succ, ψ, A, id_eq, LinearMap.id_apply] at h0 h1
    have hx0 : x₀ 0 = 1 := rfl
    have hx1 : (sys.step x₀ (ξ 0)) 0 = 2 := by dsimp [sys, x₀, ξ]; norm_num
    rw [hx0] at h0; rw [hx1] at h1
    linarith
  refine ⟨sys, ψ, A, S, x₀, ξ, D, isProbabilityMeasure_rademacherMeasure, ?_, ?_, ?_, rfl,
    hnotmem, ?_⟩
  · intro x
    ext i
    rw [liftedKoopman_apply, stochasticKoopman_apply]
    simp only [sys, ψ, A, id_eq, LinearMap.id_apply, PiLp.add_apply]
    rw [integral_rademacherMeasure]
    ring
  · rw [hasHorizonRichness_iff_span_eq, eq_top_iff]
    intro v _
    have hx0 : D.segment 0 0 = x₀ := trajectory_zero sys x₀ ξ
    have hmem_x0 : x₀ ∈ Submodule.span ℝ (Set.range fun s : Fin 1 ↦ ψ (D.segment s 0)) := by
      rw [← hx0]; exact Submodule.subset_span ⟨0, rfl⟩
    have hv_eq : v = (v 0) • x₀ := by ext i; fin_cases i; simp [x₀]
    rw [hv_eq]
    exact Submodule.smul_mem _ (v 0) hmem_x0
  · intro t; simp [sys, ξ, rademacherMeasure]
  · intro heq
    apply hnotmem
    rw [← heq]
    change stackedSegment ψ 2 (D.segment 0) 0 ∈ empiricalBehavior D ψ 2
    exact stackedSegment_mem_empiricalBehavior D ψ 2 0

end ConditionalMeanClosure

end Papers.arxiv_2609_06875
