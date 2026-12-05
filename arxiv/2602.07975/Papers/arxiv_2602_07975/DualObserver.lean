module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Papers.arxiv_2602_07975.ForcedSwitchedDecay

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Output-Based Distributed Observer over Jointly Connected Switching Networks

This module formalizes the dual output-based distributed observer problem, weighted observability
Gramian observer gain design, exponential stability results, and detectability relaxation under
standard Lean axioms:

1. **Output-based distributed observer problem (`IsSolvableObserverProblem`)**:
   leader output `leaderOutput`, output-coupled observer law `distributedObserverInput`,
   closed-loop solution predicate `IsDistributedObserverSolution`, equivalence
   `observerClosedLoop_iff_switchedError` with the compact Kronecker switched error ODE, global
   solution existence `exists_unique_observer_solution`, and
   `isSolvableObserverProblem_iff_uniform_switchedError`.
2. **Dual modal decomposition and propagators**: `dualModalPencilMatrix`, `phiDualMatrix`,
   `xiDualMatrix`, and `IsSwitchedErrorSolution.eq_xiDualMatrix_leftProd`.
3. **Weighted observability Gramian and duality**: `weightedObservabilityGramian`, positive
   definiteness and invertibility under observability, `observerGain`, transpose identity
   `observerGain_transpose_eq_feedbackGain`, and `exp_closedLoop_observer_norm_eq`.
4. **Main observer stabilization theorems**: `lemma_7_phi_dual_norm_le`,
   `phiDualMatrix_norm_poly_le`, `lemma_8_xi_dual_prod_contraction`,
   `theorem_2_distributed_observer`, and `theorem_2_distributed_observer_sharp`.
5. **Detectability relaxation and 2D witness**: `Matrix.IsContinuousDetectable`,
   `exists_kalman_observable_hurwitz_decomposition`, `remark_11_observer_under_detectability`, and
   `exists_detectable_unobservable_observer_witness`.

## Main declarations (`Papers.arxiv_2602_07975`)

- `leaderOutput`, `distributedObserverInput`, `distributedObserverInput_eq_L_mul_C_sum`,
  `IsDistributedObserverSolution`, `IsSolvableObserverProblem`,
  `observerClosedLoop_iff_switchedError`, `exists_unique_observer_solution`,
  `isSolvableObserverProblem_iff_uniform_switchedError`.
- `dualModalPencilMatrix`, `phiDualMatrix`, `xiDualMatrix`,
  `IsSwitchedErrorSolution.eq_xiDualMatrix_leftProd`.
- `weightedObservabilityGramian`, `weightedObservabilityGramian_eq_integral`,
  `isSymm_weightedObservabilityGramian`, `posDef_weightedObservabilityGramian`,
  `isUnit_weightedObservabilityGramian`, `observerGain`, `observerGain_transpose_eq_feedbackGain`,
  `exp_closedLoop_observer_norm_eq`.
- `lemma_7_phi_dual_norm_le`, `phiDualMatrix_norm_poly_le`, `lemma_8_xi_dual_prod_contraction`,
  `theorem_2_distributed_observer`, `theorem_2_distributed_observer_sharp`.
- `exists_kalman_observable_hurwitz_decomposition`, `remark_11_observer_under_detectability`,
  `exists_detectable_unobservable_observer_witness`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`), Section V:
  , , ,
  , , , ,
  , , , ,
  , , and the final detectability remark.

## Formalization notes

See `Papers/arxiv_2602_07975/SwitchingNetwork.lean` and
`Papers/arxiv_2602_07975/PolynomialGramianBound.lean` (and `README.md` for Lemma 8's index typo
$j_{k+\ell}-1 \to j_{k+\ell'}-1$ on line 1303).
-/

public section

open Filter Finset Function MeasureTheory Matrix Polynomial Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Output-Based Distributed Observer Problem and Switched Error Equivalence -/

section ObserverProblem

/-- Leader output trajectory $y_0(t) = C x_0(t)$. -/
def leaderOutput {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ)
    (t : ℝ) : Fin m → ℝ :=
  C *ᵥ x₀ t

/-- Definitional unfolding of `leaderOutput`. -/
theorem leaderOutput_def {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (x₀ : ℝ → Fin n → ℝ) :
    leaderOutput C x₀ = fun t ↦ C *ᵥ x₀ t := by rfl

/-- Evaluation of `leaderOutput` at time `t`. -/
@[simp] theorem leaderOutput_apply {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : ℝ → Fin n → ℝ) (t : ℝ) : leaderOutput C x₀ t = C *ᵥ x₀ t := by rfl

/-- Distributed observer innovation input
$L \sum_{j=0}^N a_{ij}(t)(C \eta_j(t) - C \eta_i(t))$ accessing only `leaderOutput C x₀ t` at
node `0`. -/
noncomputable def distributedObserverInput {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ) (i : Fin N) (t : ℝ) : Fin n → ℝ :=
  L *ᵥ ∑ v : Fin (N + 1), adjEntry (net.graph (S.mode t)) i.succ v •
    (Fin.cases (leaderOutput C x₀) (fun k s ↦ C *ᵥ η k s) v t - C *ᵥ η i t)

/-- Definitional unfolding of `distributedObserverInput`. -/
theorem distributedObserverInput_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ) (i : Fin N) (t : ℝ) :
    distributedObserverInput net S C L x₀ η i t =
      L *ᵥ ∑ v : Fin (N + 1), adjEntry (net.graph (S.mode t)) i.succ v •
        (Fin.cases (leaderOutput C x₀) (fun k s ↦ C *ᵥ η k s) v t - C *ᵥ η i t) := by rfl

/-- Equivalent factored form $L \big(C \sum_{j=0}^N a_{ij}(t)(\eta_j(t) - \eta_i(t))\big)$ of
`distributedObserverInput`. -/
theorem distributedObserverInput_eq_L_mul_C_sum {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ) (i : Fin N) (t : ℝ) :
    distributedObserverInput net S C L x₀ η i t =
      L *ᵥ (C *ᵥ ∑ v : Fin (N + 1),
        adjEntry (net.graph (S.mode t)) i.succ v • (fullAgentState x₀ η v t - η i t)) := by
  rw [distributedObserverInput_def]
  congr 1
  rw [Matrix.mulVec_sum C]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub]
  congr 2
  induction v using Fin.cases with
  | zero => simp [leaderOutput_apply, fullAgentState_zero]
  | succ k => simp [fullAgentState_succ]

private lemma distributedObserverInput_eq_one_mul_controlLaw {N n₀ n m : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (C : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ) (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ)
    (i : Fin N) (t : ℝ) :
    distributedObserverInput net S C L x₀ η i t =
      (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        distributedControlLaw net S (L * C) x₀ η i t := by
  rw [distributedObserverInput_eq_L_mul_C_sum, Matrix.one_mulVec, distributedControlLaw_def,
    Matrix.mulVec_mulVec]

/-- Continuous piecewise-differentiable global solution of the local observer ODEs
$\dot{\eta}_i(t) = A \eta_i(t) + L C \sum_{j=0}^N a_{ij}(t)(\eta_j(t) - \eta_i(t))$ over
$[0, \infty)$. -/
def IsDistributedObserverSolution {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ) (x₀ : ℝ → Fin n → ℝ)
    (η : Fin N → ℝ → Fin n → ℝ) : Prop :=
  (∀ i : Fin N, ContinuousOn (η i) (Set.Ici 0)) ∧
    ∀ (i : Fin N) (j : ℕ), ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
      HasDerivAt (η i) (A *ᵥ η i t + distributedObserverInput net S C L x₀ η i t) t

/-- Definitional unfolding of `IsDistributedObserverSolution`. -/
theorem isDistributedObserverSolution_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ) (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ) :
    IsDistributedObserverSolution net S A C L x₀ η =
      ((∀ i : Fin N, ContinuousOn (η i) (Set.Ici 0)) ∧
        ∀ (i : Fin N) (j : ℕ), ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt (η i) (A *ᵥ η i t + distributedObserverInput net S C L x₀ η i t) t) := by
  rfl

/-- Characterization of `IsDistributedObserverSolution`. -/
@[simp, grind =] theorem isDistributedObserverSolution_iff {N n₀ n m : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin n) (Fin m) ℝ}
    {x₀ : ℝ → Fin n → ℝ} {η : Fin N → ℝ → Fin n → ℝ} :
    IsDistributedObserverSolution net S A C L x₀ η ↔
      (∀ i : Fin N, ContinuousOn (η i) (Set.Ici 0)) ∧
        ∀ (i : Fin N) (j : ℕ), ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt (η i) (A *ᵥ η i t + distributedObserverInput net S C L x₀ η i t) t := by
  rfl

private lemma isDistributedObserverSolution_iff_followerClosedLoop {N n₀ n m : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ) :
    IsDistributedObserverSolution net S A C L x₀ η ↔
      IsFollowerClosedLoopSolution net S A (1 : Matrix (Fin n) (Fin n) ℝ) (L * C) x₀ η := by
  simp only [isDistributedObserverSolution_iff, isFollowerClosedLoopSolution_iff,
    distributedObserverInput_eq_one_mul_controlLaw]

/-- Solvability of the output-based distributed observer problem: there exists an observer gain
$L \in \mathbb{R}^{n \times m}$ such that for all initial conditions
$x_0(0), \eta_1(0), \dots, \eta_N(0) \in \mathbb{R}^n$, global trajectories exist on
$[0, \infty)$ and every solution satisfies $\lim_{t \to \infty}(\eta_i(t) - x_0(t)) = 0$
exponentially in Euclidean norm. -/
def IsSolvableObserverProblem {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ L : Matrix (Fin n) (Fin m) ℝ,
    ∀ (x₀_init : Fin n → ℝ) (η_init : Fin N → Fin n → ℝ),
      (∃ (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ),
        x₀ 0 = x₀_init ∧ (∀ i : Fin N, η i 0 = η_init i) ∧
        IsLeaderTrajectory A x₀ ∧ IsDistributedObserverSolution net S A C L x₀ η) ∧
      ∀ (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ),
        x₀ 0 = x₀_init → (∀ i : Fin N, η i 0 = η_init i) →
        IsLeaderTrajectory A x₀ → IsDistributedObserverSolution net S A C L x₀ η →
        ∃ K ≥ (0 : ℝ), ∃ ϱ > (0 : ℝ), ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
          ‖WithLp.toLp 2 (η i t - x₀ t)‖ ≤ K * Real.exp (-ϱ * t)

/-- Definitional unfolding of `IsSolvableObserverProblem`. -/
theorem isSolvableObserverProblem_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    IsSolvableObserverProblem net S A C =
      (∃ L : Matrix (Fin n) (Fin m) ℝ,
        ∀ (x₀_init : Fin n → ℝ) (η_init : Fin N → Fin n → ℝ),
          (∃ (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ),
            x₀ 0 = x₀_init ∧ (∀ i : Fin N, η i 0 = η_init i) ∧
            IsLeaderTrajectory A x₀ ∧ IsDistributedObserverSolution net S A C L x₀ η) ∧
          ∀ (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ),
            x₀ 0 = x₀_init → (∀ i : Fin N, η i 0 = η_init i) →
            IsLeaderTrajectory A x₀ → IsDistributedObserverSolution net S A C L x₀ η →
            ∃ K ≥ (0 : ℝ), ∃ ϱ > (0 : ℝ), ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
              ‖WithLp.toLp 2 (η i t - x₀ t)‖ ≤ K * Real.exp (-ϱ * t)) := by rfl

/-- Characterization of `IsSolvableObserverProblem`. -/
@[simp, grind =] theorem isSolvableObserverProblem_iff {N n₀ n m : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} :
    IsSolvableObserverProblem net S A C ↔
      ∃ L : Matrix (Fin n) (Fin m) ℝ,
        ∀ (x₀_init : Fin n → ℝ) (η_init : Fin N → Fin n → ℝ),
          (∃ (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ),
            x₀ 0 = x₀_init ∧ (∀ i : Fin N, η i 0 = η_init i) ∧
            IsLeaderTrajectory A x₀ ∧ IsDistributedObserverSolution net S A C L x₀ η) ∧
          ∀ (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ),
            x₀ 0 = x₀_init → (∀ i : Fin N, η i 0 = η_init i) →
            IsLeaderTrajectory A x₀ → IsDistributedObserverSolution net S A C L x₀ η →
            ∃ K ≥ (0 : ℝ), ∃ ϱ > (0 : ℝ), ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
              ‖WithLp.toLp 2 (η i t - x₀ t)‖ ≤ K * Real.exp (-ϱ * t) := by rfl

/-- Equivalence between `IsDistributedObserverSolution` and the dual switched error ODE
$\dot{\bar{\eta}}(t) = (I_N \otimes A - \mathcal{H}_{\sigma(t)} \otimes LC)\bar{\eta}(t)$. -/
theorem observerClosedLoop_iff_switchedError {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ)
    {x₀ : ℝ → Fin n → ℝ} (hx₀ : IsLeaderTrajectory A x₀)
    (η : Fin N → ℝ → Fin n → ℝ) :
    IsDistributedObserverSolution net S A C L x₀ η ↔
      IsSwitchedErrorSolution net S A (L * C) (consensusError x₀ η) := by
  rw [isDistributedObserverSolution_iff_followerClosedLoop,
    closedLoop_iff_switchedError net hS A 1 (L * C) hx₀ η, Matrix.one_mul]

/-- Global existence of a closed-loop leader-observer trajectory on $[0, \infty)$ for every
observer gain matrix $L$ and all initial conditions $(x_0(0), \eta(0))$. -/
theorem exists_unique_observer_solution {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ)
    (x₀_init : Fin n → ℝ) (η_init : Fin N → Fin n → ℝ) :
    ∃ (x₀ : ℝ → Fin n → ℝ) (η : Fin N → ℝ → Fin n → ℝ),
      x₀ 0 = x₀_init ∧ (∀ i : Fin N, η i 0 = η_init i) ∧
      IsLeaderTrajectory A x₀ ∧ IsDistributedObserverSolution net S A C L x₀ η := by
  obtain ⟨x₀, η, hx₀0, hη0, hx₀, hsol⟩ :=
    exists_unique_closedLoop_solution net hS A 1 (L * C) x₀_init η_init
  exact ⟨x₀, η, hx₀0, hη0, hx₀,
    (isDistributedObserverSolution_iff_followerClosedLoop net S A C L x₀ η).mpr hsol⟩

/-- Equivalence between `IsSolvableObserverProblem` and uniform exponential stabilization of
the dual switched error system $\dot{z} = (I_N \otimes A - \mathcal{H}_{\sigma(t)} \otimes LC)z$
by an observer gain matrix $L$. -/
theorem isSolvableObserverProblem_iff_uniform_switchedError {N n₀ n m : ℕ}
    (net : SwitchingNetwork N n₀) {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    IsSolvableObserverProblem net S A C ↔
      ∃ L : Matrix (Fin n) (Fin m) ℝ, ∃ M > (0 : ℝ), ∃ ϱ > (0 : ℝ),
        ∀ (z : ℝ → Fin N × Fin n → ℝ), IsSwitchedErrorSolution net S A (L * C) z →
          ∀ t : ℝ, 0 ≤ t →
            ‖WithLp.toLp 2 (z t)‖ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by
  classical
  rw [isSolvableObserverProblem_iff]
  constructor
  · rintro ⟨L, hL⟩
    by_cases hNn : N * n = 0
    · refine ⟨L, 1, zero_lt_one, 1, zero_lt_one, fun z _ t _ ↦ ?_⟩
      have hempty : IsEmpty (Fin N × Fin n) := by
        rcases Nat.mul_eq_zero.mp hNn with rfl | rfl <;> infer_instance
      have hz0 : WithLp.toLp 2 (z t) = 0 := Subsingleton.elim _ _
      rw [hz0, norm_zero]; positivity
    · have hcard_pos : 0 < Fintype.card (Fin N × Fin n) := by
        simpa [Fintype.card_prod] using Nat.pos_of_ne_zero hNn
      have huniv_ne : (Finset.univ : Finset (Fin N × Fin n)).Nonempty :=
        Finset.card_pos.mp (by simpa using hcard_pos)
      let eInit : (Fin N × Fin n) → Fin N → Fin n → ℝ :=
        fun p i c ↦ (Pi.single p (1 : ℝ) : Fin N × Fin n → ℝ) (i, c)
      let trajP : (Fin N × Fin n) → ℝ → Fin N × Fin n → ℝ :=
        fun p ↦ switchedErrorTrajectory net hS A (L * C) (Pi.single p 1)
      have hdecayP : ∀ p : Fin N × Fin n, ∃ Cp ≥ (0 : ℝ), ∃ ϱp > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
          ‖WithLp.toLp 2 (trajP p t)‖ ≤ Cp * Real.exp (-ϱp * t) := by
        intro p
        let x₀ : ℝ → Fin n → ℝ := fun _ ↦ 0
        let η : Fin N → ℝ → Fin n → ℝ := fun i t c ↦ trajP p t (i, c)
        have hx₀ : IsLeaderTrajectory A x₀ := by
          simpa [x₀] using isLeaderTrajectory_exp A (0 : Fin n → ℝ)
        have hcerr : consensusError x₀ η = trajP p := by
          ext t ⟨i, c⟩; simp [consensusError_apply, η, x₀]
        have hsol : IsDistributedObserverSolution net S A C L x₀ η := by
          rw [observerClosedLoop_iff_switchedError net hS A C L hx₀ η, hcerr]
          exact switchedErrorTrajectory_isSwitchedErrorSolution net hS A (L * C) _
        obtain ⟨Cp, hCp, ϱp, hϱp, hbd⟩ := (hL 0 (eInit p)).2 x₀ η rfl
          (fun i ↦ by ext c; simp [η, trajP, eInit]) hx₀ hsol
        refine ⟨(N : ℝ) * Cp, by positivity, ϱp, hϱp, fun t ht ↦ ?_⟩
        calc ‖WithLp.toLp 2 (trajP p t)‖
            ≤ ∑ i : Fin N, ‖WithLp.toLp 2 (fun c ↦ trajP p t (i, c))‖ :=
              norm_toLp_prod_le_sum _
          _ ≤ ∑ _i : Fin N, Cp * Real.exp (-ϱp * t) :=
              Finset.sum_le_sum fun i _ ↦ by simpa [η, x₀] using hbd i t ht
          _ = (N : ℝ) * Cp * Real.exp (-ϱp * t) := by simp [nsmul_eq_mul, mul_assoc]
      choose Cfn hCfn ϱfn hϱfn hbdP using hdecayP
      let ϱ : ℝ := Finset.univ.inf' huniv_ne ϱfn
      have hϱ_pos : 0 < ϱ := (Finset.lt_inf'_iff huniv_ne).mpr fun p _ ↦ hϱfn p
      let M : ℝ := 1 + ∑ p : Fin N × Fin n, Cfn p
      have hM_pos : 0 < M :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ ↦ hCfn p)
      refine ⟨L, M, hM_pos, ϱ, hϱ_pos, fun z hz t ht ↦ ?_⟩
      have hz_decomp : z t = ∑ p : Fin N × Fin n, z 0 p • trajP p t := by
        rw [hz.eq_switchedErrorTrajectory hS ht,
          switchedErrorTrajectory_eq_piece net hS A (L * C) (z 0)
            (Classical.choose (hS.exists_interval ht))
            ⟨(Classical.choose_spec (hS.exists_interval ht)).1,
              (Classical.choose_spec (hS.exists_interval ht)).2.le⟩]
        have hz0_sum : z 0 = ∑ p : Fin N × Fin n, z 0 p • Pi.single p 1 := by
          ext q; simp [Pi.single_apply]
        conv_lhs => rw [hz0_sum]
        rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
        congr 1
        exact (switchedErrorTrajectory_eq_piece net hS A (L * C) (Pi.single p 1)
          (Classical.choose (hS.exists_interval ht))
          ⟨(Classical.choose_spec (hS.exists_interval ht)).1,
            (Classical.choose_spec (hS.exists_interval ht)).2.le⟩).symm
      have htoLp_sum : WithLp.toLp 2 (z t) =
          ∑ p : Fin N × Fin n, z 0 p • WithLp.toLp 2 (trajP p t) := by
        ext p; simp [hz_decomp]
      rw [htoLp_sum]
      calc ‖∑ p : Fin N × Fin n, z 0 p • WithLp.toLp 2 (trajP p t)‖
          ≤ ∑ p : Fin N × Fin n, ‖z 0 p • WithLp.toLp 2 (trajP p t)‖ := norm_sum_le _ _
        _ ≤ ∑ p : Fin N × Fin n, ‖WithLp.toLp 2 (z 0)‖ * (Cfn p * Real.exp (-ϱ * t)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hcoord : |z 0 p| ≤ ‖WithLp.toLp 2 (z 0)‖ := abs_apply_le_norm_toLp (z 0) p
            have hϱ_le : ϱ ≤ ϱfn p := Finset.inf'_le ϱfn (mem_univ p)
            have hexp : Real.exp (-ϱfn p * t) ≤ Real.exp (-ϱ * t) :=
              Real.exp_le_exp.mpr (by nlinarith)
            exact mul_le_mul hcoord ((hbdP p t ht).trans
              (mul_le_mul_of_nonneg_left hexp (hCfn p))) (norm_nonneg _) (norm_nonneg _)
        _ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            have hsum_le : ∑ p : Fin N × Fin n, Cfn p ≤ M := by dsimp only [M]; linarith
            calc ‖WithLp.toLp 2 (z 0)‖ * ((∑ p, Cfn p) * Real.exp (-ϱ * t))
                = (∑ p, Cfn p) * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by ring
              _ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le) (norm_nonneg _)
  · rintro ⟨L, M, hM, ϱ, hϱ, hdecay⟩
    refine ⟨L, fun x₀_init η_init ↦
      ⟨exists_unique_observer_solution net hS A C L x₀_init η_init,
        fun x₀ η _ _ hx₀ hη ↦ ?_⟩⟩
    have hz : IsSwitchedErrorSolution net S A (L * C) (consensusError x₀ η) :=
      (observerClosedLoop_iff_switchedError net hS A C L hx₀ η).mp hη
    refine ⟨M * ‖WithLp.toLp 2 (consensusError x₀ η 0)‖, by positivity, ϱ, hϱ,
      fun i t ht ↦ ?_⟩
    calc ‖WithLp.toLp 2 (η i t - x₀ t)‖
        = ‖WithLp.toLp 2 (fun c ↦ consensusError x₀ η t (i, c))‖ := by
          congr 1; ext c; simp [consensusError_apply]
      _ ≤ ‖WithLp.toLp 2 (consensusError x₀ η t)‖ := norm_toLp_slice_le _ i
      _ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (consensusError x₀ η 0)‖ := hdecay _ hz t ht
      _ = M * ‖WithLp.toLp 2 (consensusError x₀ η 0)‖ * Real.exp (-ϱ * t) := by ring

end ObserverProblem

/-! ### 2. Dual Modal Transition Matrices and Closed-Form Trajectory Expression -/

section DualPropagators

/-- Dual modal block-diagonal pencil
$M_j' = \mathrm{diag}\{A - \lambda_{n_j+1}^{(j)} L C, \dots, A - \lambda_N^{(j)} L C\}$. -/
noncomputable def dualModalPencilMatrix {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    Matrix
      (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n)
      (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n) ℝ :=
  generalModalPencil net S hS hund A (L * C) j

/-- Definitional unfolding of `dualModalPencilMatrix`. -/
theorem dualModalPencilMatrix_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    dualModalPencilMatrix net S hS hund A C L j =
      generalModalPencil net S hS hund A (L * C) j := by rfl

/-- Dual controlled nonzero-mode propagator
$\Phi_j'(\tau) = \bar{\Gamma}_{\sigma(t_j)} \mathrm{e}^{\tau M_j'}
\bar{\Gamma}_{\sigma(t_j)}^\top$. -/
noncomputable def phiDualMatrix {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  generalPhiMatrix net S hS hund A (L * C) j τ

/-- Definitional unfolding of `phiDualMatrix`. -/
theorem phiDualMatrix_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) (τ : ℝ) :
    phiDualMatrix net S hS hund A C L j τ = generalPhiMatrix net S hS hund A (L * C) j τ := by rfl

/-- Total single-interval dual propagator $\Xi_j'(\tau) = \Psi_j(\tau) + \Phi_j'(\tau)$. -/
noncomputable def xiDualMatrix {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  generalXiMatrix net S hS hund A (L * C) j τ

/-- Definitional unfolding of `xiDualMatrix`. -/
theorem xiDualMatrix_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) (τ : ℝ) :
    xiDualMatrix net S hS hund A C L j τ = generalXiMatrix net S hS hund A (L * C) j τ := by rfl

/-- Closed-form product expression `\eqref{eq-bar-eta-expression}`: on $[t_j, t_{j+1}]$, every
solution `z` of the dual switched error system satisfies
$z(t) = \Xi_j'(t - t_j)\big(\prod_{r=0}^{j-1} \Xi_r'(\tau_r)\big) z(0)$. -/
theorem IsSwitchedErrorSolution.eq_xiDualMatrix_leftProd {N n₀ n m : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin n) (Fin m) ℝ}
    {z : ℝ → Fin N × Fin n → ℝ} (hz : IsSwitchedErrorSolution net S A (L * C) z)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (S.instants j) (S.instants (j + 1))) :
    z t = xiDualMatrix net S hS hund A C L j (t - S.instants j) *ᵥ
      (leftProd (fun r ↦ xiDualMatrix net S hS hund A C L r
        (S.instants (r + 1) - S.instants r)) 0 j *ᵥ z 0) := by
  simp_rw [xiDualMatrix_def]
  exact hz.eq_generalXiMatrix_leftProd hS hund j ht

end DualPropagators

/-! ### 3. Weighted Observability Gramian, Observer Gain, and Duality -/

section ObservabilityGramian

/-- Weighted continuous-time observability Gramian $W_{\mathrm{o}}(\alpha, t^*)$ defined via
controllability-observability transpose duality. -/
noncomputable def weightedObservabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α tStar : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  weightedGramian Aᵀ Cᵀ α tStar

/-- Definitional unfolding of `weightedObservabilityGramian`. -/
theorem weightedObservabilityGramian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α tStar : ℝ) :
    weightedObservabilityGramian A C α tStar = weightedGramian Aᵀ Cᵀ α tStar := by rfl

/-- Explicit integral formula for `weightedObservabilityGramian`. -/
theorem weightedObservabilityGramian_eq_integral {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α tStar : ℝ) :
    weightedObservabilityGramian A C α tStar =
      ∫ s in (0 : ℝ)..tStar, Real.exp (-α * s) •
        (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • Aᵀ)) * Cᵀ * C *
          NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A))) := by
  rw [weightedObservabilityGramian_def, weightedGramian_eq_integral]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]

/-- Symmetry of `weightedObservabilityGramian`. -/
theorem isSymm_weightedObservabilityGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α tStar : ℝ) :
    (weightedObservabilityGramian A C α tStar).IsSymm := by
  rw [weightedObservabilityGramian_def]; exact isSymm_weightedGramian Aᵀ Cᵀ α tStar

/-- Positive definiteness of `weightedObservabilityGramian` under observability (`0 ≤ α`,
`0 < tStar`). -/
theorem posDef_weightedObservabilityGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {α tStar : ℝ} (hobs : Matrix.IsObservable A C)
    (hα : 0 ≤ α) (htStar : 0 < tStar) :
    (weightedObservabilityGramian A C α tStar).PosDef := by
  rw [weightedObservabilityGramian_def]
  exact posDef_weightedGramian (Matrix.isObservable_iff_isControllable_transpose.mp hobs)
    hα htStar

/-- Invertibility (`IsUnit`) of `weightedObservabilityGramian` under observability. -/
theorem isUnit_weightedObservabilityGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {α tStar : ℝ} (hobs : Matrix.IsObservable A C)
    (hα : 0 ≤ α) (htStar : 0 < tStar) :
    IsUnit (weightedObservabilityGramian A C α tStar) :=
  (posDef_weightedObservabilityGramian hobs hα htStar).isUnit

/-- Weighted Gramian observer gain $L = \mu W_{\mathrm{o}}(\alpha, t^*)^{-1} C^\top$. -/
noncomputable def observerGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α tStar μ : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  μ • ((weightedObservabilityGramian A C α tStar)⁻¹ * Cᵀ)

/-- Definitional unfolding of `observerGain`. -/
theorem observerGain_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α tStar μ : ℝ) :
    observerGain A C α tStar μ = μ • ((weightedObservabilityGramian A C α tStar)⁻¹ * Cᵀ) := by rfl

/-- Exact duality identity `(observerGain A C α tStar μ)ᵀ = feedbackGain Aᵀ Cᵀ α tStar μ`. -/
theorem observerGain_transpose_eq_feedbackGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α tStar μ : ℝ) :
    (observerGain A C α tStar μ)ᵀ = feedbackGain Aᵀ Cᵀ α tStar μ := by
  rw [observerGain_def, feedbackGain_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    (isSymm_weightedObservabilityGramian A C α tStar).eq, weightedObservabilityGramian_def]

/-- Transpose-invariance of the Euclidean operator norm for the closed-loop observer propagator
`NormedSpace.exp (t • (A - lam • (L * C)))`. -/
theorem exp_closedLoop_observer_norm_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (lam t : ℝ) :
    ‖NormedSpace.exp (t • (A - lam • (L * C)))‖ =
      ‖NormedSpace.exp (t • (Aᵀ - lam • (Cᵀ * Lᵀ)))‖ := by
  calc ‖NormedSpace.exp (t • (A - lam • (L * C)))‖
      = ‖(NormedSpace.exp (t • (A - lam • (L * C))))ᴴ‖ :=
        (Matrix.l2_opNorm_conjTranspose _).symm
    _ = ‖(NormedSpace.exp (t • (A - lam • (L * C))))ᵀ‖ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = ‖NormedSpace.exp ((t • (A - lam • (L * C)))ᵀ)‖ := by rw [Matrix.exp_transpose]
    _ = ‖NormedSpace.exp (t • (Aᵀ - lam • (Cᵀ * Lᵀ)))‖ := by
        simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul]

end ObservabilityGramian

/-! ### 4. Dual Propagator Bounds, Epoch Contraction, and Distributed Observer Theorems -/

section DualMainTheorems

/-- Exponential decay bound for the nonzero-mode dual propagator `phiDualMatrix` under
observability and weighted observability Gramian gain design. -/
theorem lemma_7_phi_dual_norm_le {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hobs : Matrix.IsObservable A C)
    {α tStar μ : ℝ} (hα : 0 ≤ α) (htStar : 0 < tStar) (hμ : 1 / lambdaH N ≤ μ) :
    let L := observerGain A C α tStar μ
    let lamMax' := (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_weightedObservabilityGramian A C 0 tStar)).eigenvalues₀
      (Fin.mk 0 (by simpa using hn))
    let lamMin' := (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_weightedObservabilityGramian A C 0 tStar)).eigenvalues₀
      (Fin.mk (n - 1) (by simpa using Nat.sub_lt hn Nat.one_pos))
    let C₀' := Real.sqrt (lamMax' / lamMin') * Real.exp (α * tStar / 2)
    0 < lamMin' ∧ lamMin' ≤ lamMax' ∧ 1 ≤ C₀' ∧
      ∀ (j : ℕ) (t : ℝ), 0 ≤ t →
        ‖phiDualMatrix net S hS hund A C L j t‖ ≤ C₀' * Real.exp (-α * t) := by
  intro L lamMax' lamMin' C₀'
  have hctrl : Matrix.IsControllable Aᵀ Cᵀ :=
    Matrix.isObservable_iff_isControllable_transpose.mp hobs
  obtain ⟨hmin_pos, hmin_max, hC₀_ge, hexp⟩ :=
    exp_closedLoop_norm_le hn hctrl hα htStar (lambdaH_pos hN) hμ
  refine ⟨hmin_pos, hmin_max, hC₀_ge, fun j t ht ↦ ?_⟩
  rw [phiDualMatrix_def]
  refine generalPhiMatrix_norm_le net S hS hund A (L * C) j t
    (mul_nonneg (zero_le_one.trans hC₀_ge) (Real.exp_pos _).le) fun b ↦ ?_
  have hlam_ge : lambdaH N ≤ posEigenDiag
      (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
      (isSymm_leaderFollowerMatrix net S hS hund j) b b :=
    posEigenDiag_apply_ge_lambdaH _
      ((isUndirectedFollowerGraph_iff.mp hund) (S.instants j) (hS.instants_nonneg j))
      (isSymm_leaderFollowerMatrix net S hS hund j) b
  rw [exp_closedLoop_observer_norm_eq, observerGain_transpose_eq_feedbackGain]
  exact hexp _ hlam_ge t ht

/-- Polynomial-in-$\alpha$ transient bound for `phiDualMatrix` under `observerGain`, obtained by
duality from `exp_closedLoop_norm_poly_le`. -/
theorem phiDualMatrix_norm_poly_le {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hobs : Matrix.IsObservable A C)
    {tStar μ : ℝ} (htStar : 0 < tStar) (hμ : 1 / lambdaH N ≤ μ) :
    ∃ Cpoly' > (0 : ℝ), ∃ α₀' ≥ (1 : ℝ), ∀ α ≥ α₀', ∀ (j : ℕ) (t : ℝ), 0 ≤ t →
      ‖phiDualMatrix net S hS hund A C (observerGain A C α tStar μ) j t‖ ≤
        Cpoly' * α ^ n * Real.exp (-α * t) := by
  have hctrl : Matrix.IsControllable Aᵀ Cᵀ :=
    Matrix.isObservable_iff_isControllable_transpose.mp hobs
  obtain ⟨Cpoly', hCpoly', α₀', hα₀', hexp⟩ :=
    exp_closedLoop_norm_poly_le hn hctrl htStar (lambdaH_pos hN) hμ
  refine ⟨Cpoly', hCpoly', α₀', hα₀', fun α hα j t ht ↦ ?_⟩
  have hα_pos : 0 < α := zero_lt_one.trans_le (hα₀'.trans hα)
  rw [phiDualMatrix_def]
  refine generalPhiMatrix_norm_le net S hS hund A (observerGain A C α tStar μ * C) j t
    (by positivity) fun b ↦ ?_
  have hlam_ge : lambdaH N ≤ posEigenDiag
      (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
      (isSymm_leaderFollowerMatrix net S hS hund j) b b :=
    posEigenDiag_apply_ge_lambdaH _
      ((isUndirectedFollowerGraph_iff.mp hund) (S.instants j) (hS.instants_nonneg j))
      (isSymm_leaderFollowerMatrix net S hS hund j) b
  rw [exp_closedLoop_observer_norm_eq, observerGain_transpose_eq_feedbackGain]
  exact hexp α hα _ hlam_ge t ht

/-- Multi-epoch contraction of the dual propagator product `xiDualMatrix` for sufficiently large
weighting exponent $\alpha$. -/
theorem lemma_8_xi_dual_prod_contraction {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hobs : Matrix.IsObservable A C) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hA : A.spectralAbscissa < -Real.log δ / Tc)
    {tStar μ : ℝ} (htStar : 0 < tStar) (hμ : 1 / lambdaH N ≤ μ) :
    ∃ ℓ' : ℕ, 1 ≤ ℓ' ∧ ∃ αThresh' > (0 : ℝ), ∃ ρ' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ α > αThresh', ∀ k : ℕ,
        ‖leftProd (fun r ↦ xiDualMatrix net S hS hund A C (observerGain A C α tStar μ) r
          (S.instants (r + 1) - S.instants r))
          (subseq (k * ℓ')) (subseq ((k + 1) * ℓ'))‖ ≤ ρ' := by
  have hTc_pos : 0 < Tc := (isJointlyConnectedSwitching_iff.mp hjconn).1
  have hlog_pos : 0 < -Real.log δ / Tc :=
    div_pos (neg_pos.mpr (Real.log_neg hδ.1 hδ.2)) hTc_pos
  let lamStar : ℝ := (max 0 A.spectralAbscissa + (-Real.log δ / Tc)) / 2
  have hmax_lt : max 0 A.spectralAbscissa < -Real.log δ / Tc := max_lt hlog_pos hA
  have hlam_pos : 0 < lamStar := by
    have h0 : 0 ≤ max 0 A.spectralAbscissa := le_max_left _ _
    dsimp only [lamStar]; linarith
  have hA_lt_lam : A.spectralAbscissa < lamStar := by
    have h1 : A.spectralAbscissa ≤ max 0 A.spectralAbscissa := le_max_right _ _
    dsimp only [lamStar]; linarith
  have hlam_lt : lamStar < -Real.log δ / Tc := by dsimp only [lamStar]; linarith
  obtain ⟨C₁, hC₁, hexpA⟩ := exists_exp_norm_le_of_spectralAbscissa_lt hn A hA_lt_lam
  obtain ⟨Cpoly', hCpoly', α₀', hα₀', hΦ_poly⟩ :=
    phiDualMatrix_norm_poly_le hN hn net S hS hund hobs htStar hμ
  obtain ⟨ℓ', hℓ', αThresh', hαThresh', ρ', hρ', _, hcontr⟩ :=
    generalXiMatrix_epoch_contraction net S hS hund hjconn A hδ hP_contr hlam_pos hlam_lt hC₁
      hexpA hα₀' hCpoly'.le (fun α ↦ observerGain A C α tStar μ * C)
      (fun α hα j s hs ↦ by simpa only [phiDualMatrix_def] using hΦ_poly α hα.le j s hs)
  refine ⟨ℓ', hℓ', αThresh', hαThresh', ρ', hρ', fun α hα k ↦ ?_⟩
  simp_rw [xiDualMatrix_def]
  exact hcontr α hα k

/-- Main distributed observer solvability theorem under undirectedness, joint connectivity,
observability of $(A, C)$, and the spectral-abscissa bound
$\lambda_{\max}(A) < -\ln\delta / T_c$. -/
theorem theorem_2_distributed_observer {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hobs : Matrix.IsObservable A C) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hA : A.spectralAbscissa < -Real.log δ / Tc) :
    IsSolvableObserverProblem net S A C := by
  have hTc_pos : 0 < Tc := (isJointlyConnectedSwitching_iff.mp hjconn).1
  have hlog_pos : 0 < -Real.log δ / Tc :=
    div_pos (neg_pos.mpr (Real.log_neg hδ.1 hδ.2)) hTc_pos
  let lamStar : ℝ := (max 0 A.spectralAbscissa + (-Real.log δ / Tc)) / 2
  have hmax_lt : max 0 A.spectralAbscissa < -Real.log δ / Tc := max_lt hlog_pos hA
  have hlam_nn : 0 ≤ lamStar := by
    have h0 : 0 ≤ max 0 A.spectralAbscissa := le_max_left _ _
    dsimp only [lamStar]; linarith
  have hA_lt_lam : A.spectralAbscissa < lamStar := by
    have h1 : A.spectralAbscissa ≤ max 0 A.spectralAbscissa := le_max_right _ _
    dsimp only [lamStar]; linarith
  obtain ⟨C₁, hC₁, hexpA⟩ := exists_exp_norm_le_of_spectralAbscissa_lt hn A hA_lt_lam
  let tStar : ℝ := 1
  let μ : ℝ := 1 / lambdaH N
  obtain ⟨ℓ', hℓ', αThresh', hαThresh', ρ', hρ', hcontr⟩ :=
    lemma_8_xi_dual_prod_contraction hN hn net S hS hund hjconn hobs hδ hP_contr hA
      zero_lt_one (le_refl μ)
  let α : ℝ := αThresh' + 1
  have hα_gt : α > αThresh' := by dsimp only [α]; linarith
  have hα_nn : 0 ≤ α := (lt_trans hαThresh' hα_gt).le
  let L := observerGain A C α tStar μ
  obtain ⟨_, _, hC₀_ge, hΦ⟩ :=
    lemma_7_phi_dual_norm_le hN hn net S hS hund hobs hα_nn zero_lt_one (le_refl μ)
  let lamMax' := (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_weightedObservabilityGramian A C 0 tStar)).eigenvalues₀
    (Fin.mk 0 (by simpa using hn))
  let lamMin' := (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_weightedObservabilityGramian A C 0 tStar)).eigenvalues₀
    (Fin.mk (n - 1) (by simpa using Nat.sub_lt hn Nat.one_pos))
  let C₀' : ℝ := Real.sqrt (lamMax' / lamMin') * Real.exp (α * tStar / 2)
  have hepoch : ∀ k : ℕ, ‖leftProd (fun r ↦ generalXiMatrix net S hS hund A (L * C) r
      (S.instants (r + 1) - S.instants r)) (subseq (k * ℓ')) (subseq ((k + 1) * ℓ'))‖ ≤ ρ' :=
    fun k ↦ by simpa only [xiDualMatrix_def] using hcontr α hα_gt k
  obtain ⟨hM, hϱ, hdecay⟩ := generalXiMatrix_trajectory_exp_decay net S hS hund hjconn A (L * C)
    hℓ' hρ' hepoch (zero_le_one.trans hC₀_ge) hα_nn hC₁ hlam_nn hexpA
    (fun j s hs ↦ by simpa only [phiDualMatrix_def] using hΦ j s hs)
  exact (isSolvableObserverProblem_iff_uniform_switchedError net hS A C).mpr
    ⟨L, _, hM, _, hϱ, hdecay⟩

/-- Sharp distributed observer solvability theorem using the exact least upper bound
$\delta_{\max} \in [0, 1)$, covering static-connected networks where $\delta_{\max} = 0$. -/
theorem theorem_2_distributed_observer_sharp {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hobs : Matrix.IsObservable A C) {δmax : ℝ}
    (hδmax : IsLUB (Set.range fun k : ℕ ↦ ‖kernelProjProd net S hS hund subseq k‖) δmax)
    (hA : δmax = 0 ∨ A.spectralAbscissa < -Real.log δmax / Tc) :
    IsSolvableObserverProblem net S A C := by
  have hTc_pos : 0 < Tc := (isJointlyConnectedSwitching_iff.mp hjconn).1
  obtain ⟨δ₀, hδ₀_nn, hδ₀_lt, hδ₀_lub, _, _⟩ :=
    lemma_1_connect_graph_sharp hN net S hS hund hjconn
  have hδ_eq : δmax = δ₀ := hδmax.unique hδ₀_lub
  have hle_δmax : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δmax := fun k ↦
    hδmax.1 ⟨k, rfl⟩
  have hzero_case : δmax = 0 → IsSolvableObserverProblem net S A C := by
    intro h0
    let M : ℝ := max A.spectralAbscissa 0 + 1
    let δ : ℝ := min (1 / 2 : ℝ) (Real.exp (-M * Tc))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hlog_le : Real.log δ ≤ -M * Tc :=
      (Real.log_le_log hδ_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
    have hA_bound : A.spectralAbscissa < -Real.log δ / Tc := by
      have hM_le : M ≤ -Real.log δ / Tc := (le_div_iff₀ hTc_pos).mpr (by linarith)
      have hr_lt : A.spectralAbscissa < M := by
        have h1 : A.spectralAbscissa ≤ max A.spectralAbscissa 0 := le_max_left _ _
        dsimp only [M]; linarith
      exact hr_lt.trans_le hM_le
    exact theorem_2_distributed_observer hN hn net S hS hund hjconn hobs ⟨hδ_pos, hδ_lt1⟩
      (fun k ↦ by simpa [h0] using (hle_δmax k).trans (by rw [h0]; exact hδ_pos.le)) hA_bound
  rcases hA with rfl | hA_lt
  · exact hzero_case rfl
  · rcases lt_or_eq_of_le (hδ_eq ▸ hδ₀_nn) with hδmax_pos | h0
    · have hδmax_lt1 : δmax < 1 := hδ_eq ▸ hδ₀_lt
      let u : ℝ := Real.exp (-A.spectralAbscissa * Tc)
      have hδmax_lt_u : δmax < u := by
        have h1 : A.spectralAbscissa * Tc < -Real.log δmax := (lt_div_iff₀ hTc_pos).mp hA_lt
        calc δmax = Real.exp (Real.log δmax) := (Real.exp_log hδmax_pos).symm
          _ < Real.exp (-A.spectralAbscissa * Tc) := Real.exp_lt_exp.mpr (by linarith)
      let δ : ℝ := min ((δmax + 1) / 2) ((δmax + u) / 2)
      have hδmax_lt_δ : δmax < δ := lt_min (by linarith) (by linarith)
      have hδ_pos : 0 < δ := hδmax_pos.trans hδmax_lt_δ
      have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by linarith)
      have hδ_lt_u : δ < u := (min_le_right _ _).trans_lt (by linarith)
      have hA_bound : A.spectralAbscissa < -Real.log δ / Tc := by
        have hlog : Real.log δ < -A.spectralAbscissa * Tc :=
          (Real.log_lt_log hδ_pos hδ_lt_u).trans_eq (Real.log_exp _)
        exact (lt_div_iff₀ hTc_pos).mpr (by linarith)
      exact theorem_2_distributed_observer hN hn net S hS hund hjconn hobs ⟨hδ_pos, hδ_lt1⟩
        (fun k ↦ (hle_δmax k).trans hδmax_lt_δ.le) hA_bound
    · exact hzero_case h0.symm

end DualMainTheorems

/-! ### 5. Detectability Relaxation and Unobservable Non-Vacuity Witness -/

section DetectabilityRelaxation

private lemma mul_pow_inv_conj {n : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    (k : ℕ) : (P * A * P⁻¹) ^ k = P * A ^ k * P⁻¹ := by
  have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv P hP]
  | succ k ih =>
    calc (P * A * P⁻¹) ^ (k + 1)
        = (P * A * P⁻¹) ^ k * (P * A * P⁻¹) := pow_succ _ _
      _ = (P * A ^ k * P⁻¹) * (P * A * P⁻¹) := by rw [ih]
      _ = P * A ^ k * (P⁻¹ * P) * A * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * A ^ (k + 1) * P⁻¹ := by
          rw [hinv, Matrix.mul_one, pow_succ, Matrix.mul_assoc P (A ^ k) A]

private lemma submatrix_mul_vec_comp {m n p : Type*} [Fintype n] [Fintype p]
    (M : Matrix m n ℝ) (e : p ≃ n) (v : n → ℝ) :
    M.submatrix id e *ᵥ (v ∘ e) = M *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact e.sum_comp fun j ↦ M i j * v j

private lemma charpoly_conj_submatrix {n : ℕ} {P M : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n) :
    ((P * M * P⁻¹).submatrix e e).charpoly = M.charpoly := by
  have hsub : (P * M * P⁻¹).submatrix e e = (P * M * P⁻¹).reindex e.symm e.symm := rfl
  rw [hsub, Matrix.charpoly_reindex]
  refine Matrix.charpoly_eq_of_mul_eq_mul hP.ne_zero ?_
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]

/-- Kalman observable canonical decomposition under continuous detectability: the unobservable
block $A_u$ is Hurwitz stable and the observable quotient pair $(A_o, C_o)$ is observable. -/
theorem exists_kalman_observable_hurwitz_decomposition {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hdet : Matrix.IsContinuousDetectable A C) :
    let r := Matrix.observabilityRank A C
    let e := Matrix.kalmanBlockEquiv (by simpa using Matrix.observabilityRank_le A C)
    ∃ (P : Matrix (Fin n) (Fin n) ℝ)
      (A_u : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
      (A₁₂ : Matrix (Fin (n - r)) (Fin r) ℝ)
      (A_o : Matrix (Fin r) (Fin r) ℝ)
      (C_o : Matrix (Fin m) (Fin r) ℝ),
      IsUnit P.det ∧
      (P * A * P⁻¹).submatrix e e = Matrix.fromBlocks A_u A₁₂ 0 A_o ∧
      (C * P⁻¹).submatrix id e = Matrix.fromCols 0 C_o ∧
      A_u.IsHurwitzStable ∧
      Matrix.IsObservable A_o C_o := by
  classical
  intro r e
  obtain ⟨P, A_u, A₁₂, A_o, C_o, hPdet, hPA, hCP⟩ :=
    Matrix.exists_kalman_observable_decomposition A C
  obtain ⟨H, hH_hurw⟩ := Matrix.isContinuousDetectable_iff.mp hdet
  have hAu_hurw : A_u.IsHurwitzStable := by
    let H' : Matrix (Fin (n - r) ⊕ Fin r) (Fin m) ℝ := (P * H).submatrix e id
    let H₁ : Matrix (Fin (n - r)) (Fin m) ℝ := H'.toRows₁
    let H₂ : Matrix (Fin r) (Fin m) ℝ := H'.toRows₂
    have hPHCP : (P * (H * C) * P⁻¹).submatrix e e =
        Matrix.fromBlocks 0 (H₁ * C_o) 0 (H₂ * C_o) := by
      have heq : (P * (H * C) * P⁻¹).submatrix e e =
          H' * (C * P⁻¹).submatrix id e := by
        rw [show P * (H * C) * P⁻¹ = (P * H) * (C * P⁻¹) by simp only [Matrix.mul_assoc]]
        ext p q; simp [H', Matrix.submatrix_apply, Matrix.mul_apply]
      rw [heq, ← Matrix.fromRows_toRows H', hCP, Matrix.fromRows_mul_fromCols,
        Matrix.mul_zero, Matrix.mul_zero]
    have hconj : (P * (A + H * C) * P⁻¹).submatrix e e =
        Matrix.fromBlocks A_u (A₁₂ + H₁ * C_o) 0 (A_o + H₂ * C_o) := by
      have hadd : (P * A * P⁻¹ + P * (H * C) * P⁻¹).submatrix e e =
          (P * A * P⁻¹).submatrix e e + (P * (H * C) * P⁻¹).submatrix e e := rfl
      rw [Matrix.mul_add, Matrix.add_mul, hadd, hPA, hPHCP, Matrix.fromBlocks_add,
        add_zero, zero_add]
    have hpoly : (A + H * C).charpoly = A_u.charpoly * (A_o + H₂ * C_o).charpoly := by
      rw [← charpoly_conj_submatrix hPdet e, hconj, Matrix.charpoly_fromBlocks_zero₂₁]
    rw [Matrix.isHurwitzStable_iff] at hH_hurw ⊢
    exact fun z hz ↦ hH_hurw z (by rw [hpoly, map_mul, hz, zero_mul])
  have hAo_obs : Matrix.IsObservable A_o C_o := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have hinr_pow : ∀ (u : Fin (n - r) → ℝ) (w : Fin r → ℝ) (k : ℕ),
        ((P * A * P⁻¹) ^ k *ᵥ ((Sum.elim u w) ∘ e.symm)) ∘ e ∘ Sum.inr = A_o ^ k *ᵥ w := by
      intro u w k
      induction k with
      | zero => ext j; simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        let prev := (P * A * P⁻¹) ^ k *ᵥ ((Sum.elim u w) ∘ e.symm)
        have hstep : ((P * A * P⁻¹) *ᵥ prev) ∘ e =
            Matrix.fromBlocks A_u A₁₂ 0 A_o *ᵥ (prev ∘ e) := by
          rw [← hPA]
          ext q
          simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
          exact (e.sum_comp fun b ↦ (P * A * P⁻¹) (e q) b * prev b).symm
        ext j
        have hrow := congrFun hstep (Sum.inr j)
        simp only [Function.comp_apply, Matrix.fromBlocks_mulVec, Sum.elim_inr,
          Matrix.zero_mulVec, zero_add] at hrow
        change ((P * A * P⁻¹) *ᵥ prev) (e (Sum.inr j)) = (A_o ^ (k + 1) *ᵥ w) j
        rw [hrow, show (prev ∘ e) ∘ Sum.inr = A_o ^ k *ᵥ w from ih,
          pow_succ', ← Matrix.mulVec_mulVec]
    have hmem_unobs : ∀ (u : Fin (n - r) → ℝ) (w : Fin r → ℝ),
        (∀ k : ℕ, (C_o * A_o ^ k) *ᵥ w = 0) →
        P⁻¹ *ᵥ ((Sum.elim u w) ∘ e.symm) ∈ Matrix.unobservableSubmodule A C := by
      intro u w hw
      rw [Matrix.mem_unobservableSubmodule_iff]
      intro k
      have hCA : (C * A ^ k) *ᵥ (P⁻¹ *ᵥ ((Sum.elim u w) ∘ e.symm)) =
          (C * P⁻¹) *ᵥ ((P * A * P⁻¹) ^ k *ᵥ ((Sum.elim u w) ∘ e.symm)) := by
        rw [Matrix.mulVec_mulVec, mul_pow_inv_conj hPdet k, Matrix.mulVec_mulVec]
        congr 1
        calc C * A ^ k * P⁻¹
            = C * (A ^ k * P⁻¹) := Matrix.mul_assoc _ _ _
          _ = C * (1 * A ^ k * P⁻¹) := by rw [Matrix.one_mul]
          _ = C * ((P⁻¹ * P) * A ^ k * P⁻¹) := by rw [Matrix.nonsing_inv_mul P hPdet]
          _ = C * P⁻¹ * (P * A ^ k * P⁻¹) := by simp only [Matrix.mul_assoc]
      rw [hCA, ← submatrix_mul_vec_comp (C * P⁻¹) e _, hCP, Matrix.fromCols_mulVec,
        Matrix.zero_mulVec, zero_add]
      change C_o *ᵥ (((P * A * P⁻¹) ^ k *ᵥ ((Sum.elim u w) ∘ e.symm)) ∘ e ∘ Sum.inr) = 0
      rw [hinr_pow u w k, Matrix.mulVec_mulVec]
      exact hw k
    let φ : (Fin (n - r) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun u ↦ P⁻¹ *ᵥ ((Sum.elim u 0) ∘ e.symm)
        map_add' := fun u₁ u₂ ↦ by
          have hadd : (Sum.elim (u₁ + u₂) (0 : Fin r → ℝ)) ∘ e.symm =
              (Sum.elim u₁ (0 : Fin r → ℝ)) ∘ e.symm +
                (Sum.elim u₂ (0 : Fin r → ℝ)) ∘ e.symm := by
            ext q; simp [Function.comp_apply]; cases e.symm q <;> simp
          rw [hadd, Matrix.mulVec_add]
        map_smul' := fun c u ↦ by
          have hsmul : (Sum.elim (c • u) (0 : Fin r → ℝ)) ∘ e.symm =
              c • ((Sum.elim u (0 : Fin r → ℝ)) ∘ e.symm) := by
            ext q; simp [Function.comp_apply]; cases e.symm q <;> simp
          rw [hsmul, Matrix.mulVec_smul]; rfl }
    have hφ_inj : Function.Injective φ := fun u₁ u₂ hu ↦ by
      have hmul := congrArg (P *ᵥ ·) hu
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec] at hmul
      ext i; simpa using congrFun hmul (e (Sum.inl i))
    have hrange_eq : LinearMap.range φ = Matrix.unobservableSubmodule A C :=
      Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨u, rfl⟩; exact hmem_unobs u 0 fun k ↦ by rw [Matrix.mulVec_zero])
        (by rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin, Matrix.finrank_unobservableSubmodule_eq_sub A C, Fintype.card_fin])
    obtain ⟨u, hu⟩ := hrange_eq ▸ hmem_unobs 0 v hv
    have hmul := congrArg (P *ᵥ ·) hu
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec] at hmul
    ext j; simpa using (congrFun hmul (e (Sum.inr j))).symm
  exact ⟨P, A_u, A₁₂, A_o, C_o, hPdet, hPA, hCP, hAu_hurw, hAo_obs⟩

private lemma continuousOn_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} {S : Set α} (hf : ∀ i : ι, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) S := by
  classical
  have h : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]; exact (hf a).add ih
  exact h Finset.univ

private lemma submatrix_id_mul_submatrix_id {l m n p : Type*} [Fintype m] [Fintype p]
    (e : p ≃ m) (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    M.submatrix id e * N.submatrix e id = M * N := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp fun k ↦ M i k * N k j

private lemma piecewise_linear_duhamel {ι : Type*} [Fintype ι] [DecidableEq ι] {n₀ : ℕ}
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S) (F : Matrix ι ι ℝ)
    {f u : ℝ → ι → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (hu : ContinuousOn u (Set.Ici 0))
    (hderiv : ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
      HasDerivAt u (F *ᵥ u t + f t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = NormedSpace.exp (t • F) *ᵥ u 0 +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • F) *ᵥ f s := by
  have hexp_add : ∀ a b : ℝ,
      NormedSpace.exp ((a + b) • F) = NormedSpace.exp (a • F) * NormedSpace.exp (b • F) :=
    fun a b ↦ by
      rw [add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl F).smul_left a).smul_right b)
  have hint_fn : ∀ (τ a b : ℝ), 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ NormedSpace.exp ((τ - s) • F) *ᵥ f s) volume a b := by
    intro τ a b ha hab
    let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((τ - s) • F) :=
      NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
    have hcont : ContinuousOn (fun s ↦ NormedSpace.exp ((τ - s) • F) *ᵥ f s) (Set.Icc a b) :=
      continuousOn_pi.mpr fun i ↦ by
        change ContinuousOn (fun s ↦ ∑ k : ι, NormedSpace.exp ((τ - s) • F) i k * f s k)
          (Set.Icc a b)
        exact continuousOn_sum_univ fun k ↦
          ((continuous_apply k).comp ((continuous_apply i).comp hexp_cont)).continuousOn.mul
            ((continuous_apply k).comp_continuousOn (hf.mono fun s hs ↦ ha.trans hs.1))
    exact (hcont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hstep : ∀ (j : ℕ) {s : ℝ}, s ∈ Set.Icc (S.instants j) (S.instants (j + 1)) →
      u (S.instants j) = NormedSpace.exp (S.instants j • F) *ᵥ u 0 +
        ∫ r in (0 : ℝ)..S.instants j, NormedSpace.exp ((S.instants j - r) • F) *ᵥ f r →
      u s = NormedSpace.exp (s • F) *ᵥ u 0 +
        ∫ r in (0 : ℝ)..s, NormedSpace.exp ((s - r) • F) *ᵥ f r := by
    intro j s hs hj_eq
    have hj_le : S.instants j ≤ S.instants (j + 1) :=
      (hS.instants_strictMono (Nat.lt_succ_self j)).le
    have hj_nn : 0 ≤ S.instants j := hS.instants_nonneg j
    have hf_int : IntervalIntegrable f volume (S.instants j) (S.instants (j + 1)) :=
      (hf.mono fun r hr ↦ by
        rw [Set.uIcc_of_le hj_le] at hr; exact hj_nn.trans hr.1).intervalIntegrable
    have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt hj_le
      (hu.mono fun r hr ↦ hj_nn.trans hr.1) hf_int (fun r hr ↦ hderiv j r hr) s hs
    rw [Matrix.linearVariationOfConstants_def, hj_eq, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← hexp_add, sub_add_cancel] at hvoc
    let M := (NormedSpace.exp ((s - S.instants j) • F)).mulVecLin.toContinuousLinearMap
    have hint0 : IntervalIntegrable (fun r ↦ NormedSpace.exp ((S.instants j - r) • F) *ᵥ f r)
        volume 0 (S.instants j) := hint_fn (S.instants j) 0 (S.instants j) le_rfl hj_nn
    have hcomm : M (∫ r in (0 : ℝ)..S.instants j,
        NormedSpace.exp ((S.instants j - r) • F) *ᵥ f r) =
        ∫ r in (0 : ℝ)..S.instants j, NormedSpace.exp ((s - r) • F) *ᵥ f r := by
      rw [(M.intervalIntegral_comp_comm hint0).symm]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      change NormedSpace.exp ((s - S.instants j) • F) *ᵥ
          (NormedSpace.exp ((S.instants j - r) • F) *ᵥ f r) =
        NormedSpace.exp ((s - r) • F) *ᵥ f r
      rw [Matrix.mulVec_mulVec, ← hexp_add, sub_add_sub_cancel]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn s 0 (S.instants j) le_rfl hj_nn) (hint_fn s (S.instants j) s hj_nn hs.1)
    rw [hvoc, add_assoc]
    congr 1
    calc M (∫ r in (0 : ℝ)..S.instants j,
            NormedSpace.exp ((S.instants j - r) • F) *ᵥ f r) +
          ∫ r in S.instants j..s, NormedSpace.exp ((s - r) • F) *ᵥ f r
        = (∫ r in (0 : ℝ)..S.instants j, NormedSpace.exp ((s - r) • F) *ᵥ f r) +
          ∫ r in S.instants j..s, NormedSpace.exp ((s - r) • F) *ᵥ f r := by rw [hcomm]
      _ = ∫ r in (0 : ℝ)..s, NormedSpace.exp ((s - r) • F) *ᵥ f r := hadd
  have hinst : ∀ j : ℕ, u (S.instants j) = NormedSpace.exp (S.instants j • F) *ᵥ u 0 +
      ∫ r in (0 : ℝ)..S.instants j, NormedSpace.exp ((S.instants j - r) • F) *ᵥ f r := fun j ↦ by
    induction j with
    | zero => simp [hS.instants_zero]
    | succ j ih =>
      exact hstep j ⟨(hS.instants_strictMono (Nat.lt_succ_self j)).le, le_rfl⟩ ih
  obtain ⟨j, hj⟩ := hS.exists_interval ht
  exact hstep j ⟨hj.1, hj.2.le⟩ (hinst j)

/-- Detectability relaxation: under undirectedness, joint connectivity, continuous detectability
of `(A, C)`, and $\lambda_{\max}(A) < -\ln\delta / T_c$, `IsSolvableObserverProblem net S A C`
holds. -/
theorem remark_11_observer_under_detectability {N n₀ n m : ℕ} (hN : 0 < N) (_hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hdet : Matrix.IsContinuousDetectable A C) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hA : A.spectralAbscissa < -Real.log δ / Tc) :
    IsSolvableObserverProblem net S A C := by
  let r := Matrix.observabilityRank A C
  let e := Matrix.kalmanBlockEquiv (by simpa using Matrix.observabilityRank_le A C)
  obtain ⟨P, A_u, A₁₂, A_o, C_o, hPdet, hPA, hCP, hAu_hurw, hAo_obs⟩ :=
    exists_kalman_observable_hurwitz_decomposition hdet
  by_cases hr : r = 0
  · have hA_hurw : A.IsHurwitzStable := by
      have hempty : IsEmpty (Fin r) := by rw [hr]; exact Fin.isEmpty
      have hpoly : A.charpoly = A_u.charpoly * A_o.charpoly := by
        rw [← charpoly_conj_submatrix hPdet e, hPA, Matrix.charpoly_fromBlocks_zero₂₁]
      rw [Matrix.isHurwitzStable_iff] at hAu_hurw ⊢
      intro z hz
      have hAo_one : A_o.charpoly = 1 := by rw [Matrix.charpoly, Matrix.det_isEmpty]
      exact hAu_hurw z (by simpa [hpoly, hAo_one] using hz)
    obtain ⟨K, γ, hK_pos, hγ_pos, hK_bd⟩ := hA_hurw.exists_l2_opNorm_exp_smul_le
    refine (isSolvableObserverProblem_iff_uniform_switchedError net hS A C).mpr
      ⟨(0 : Matrix (Fin n) (Fin m) ℝ), K, hK_pos, γ, hγ_pos, fun z hz t ht ↦ ?_⟩
    have hz_eq : z t = ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ NormedSpace.exp (t • A)) *ᵥ z 0 := by
      rw [hz.eq_switchedErrorTrajectory hS ht]
      obtain ⟨j, hj⟩ := hS.exists_interval ht
      rw [switchedErrorTrajectory_eq_piece net hS A
        ((0 : Matrix (Fin n) (Fin m) ℝ) * C) (z 0) j ⟨hj.1, hj.2.le⟩]
      have hbd : ∀ M : Matrix (Fin n) (Fin n) ℝ,
          (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M = blockDiagMatrix fun _ ↦ M := fun M ↦ by
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩; by_cases hi : i₁ = i₂ <;> simp [hi]
      have hexp_kron : ∀ (s : ℝ) (l : ℕ),
          NormedSpace.exp (s • switchedModeMatrix net S A
            ((0 : Matrix (Fin n) (Fin m) ℝ) * C) l) =
            (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ NormedSpace.exp (s • A) := fun s l ↦ by
        have hmode : s • switchedModeMatrix net S A
            ((0 : Matrix (Fin n) (Fin m) ℝ) * C) l = blockDiagMatrix fun _ ↦ s • A := by
          rw [← hbd (s • A), switchedModeMatrix_def, Matrix.zero_mul,
            Matrix.kronecker_zero, sub_zero]
          ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩; by_cases hi : i₁ = i₂ <;> simp [hi, mul_left_comm]
        rw [hmode, exp_blockDiagMatrix, ← hbd]
      have hlp_one : ∀ k : ℕ, leftProd (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 k = 1 :=
        fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [leftProd_succ_right _ (Nat.zero_le k), ih, Matrix.one_mul]
      simp_rw [hexp_kron]
      rw [kronecker_exp_leftProd, hlp_one, sum_instants_sub_Ico S (Nat.zero_le j),
        hS.instants_zero, sub_zero, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, ← Matrix.exp_add_of_commute _ _
          (((Commute.refl A).smul_left _).smul_right _), ← add_smul, sub_add_cancel]
    rw [hz_eq]
    refine (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Matrix.l2_opNorm_kronecker]
    calc ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ * ‖NormedSpace.exp (t • A)‖
        ≤ 1 * (K * Real.exp (-γ * t)) :=
          mul_le_mul Matrix.l2_opNorm_one_le (hK_bd t ht) (norm_nonneg _) zero_le_one
      _ = K * Real.exp (-γ * t) := one_mul _
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    have hAo_lt : A_o.spectralAbscissa < -Real.log δ / Tc := by
      have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
      have hpoly : A.charpoly = A_u.charpoly * A_o.charpoly := by
        rw [← charpoly_conj_submatrix hPdet e, hPA, Matrix.charpoly_fromBlocks_zero₂₁]
      obtain ⟨z, hz_spec, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A_o
      have hz := (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A_o z).mp hz_spec
      have hz_full : z ∈ spectrum ℂ A.toComplex :=
        (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A z).mpr
          (by rw [hpoly, map_mul, hz, mul_zero])
      exact (hre ▸ Matrix.re_le_spectralAbscissa hz_full).trans_lt hA
    have hsol_o := theorem_2_distributed_observer hN hr_pos net S hS hund hjconn hAo_obs hδ
      hP_contr hAo_lt
    obtain ⟨L_o, M_o, hM_o, ϱ_o, hϱ_o, hdecay_o⟩ :=
      (isSolvableObserverProblem_iff_uniform_switchedError net hS A_o C_o).mp hsol_o
    let P₁ : Matrix (Fin (n - r)) (Fin n) ℝ := (P.submatrix e id).toRows₁
    let P₂ : Matrix (Fin r) (Fin n) ℝ := (P.submatrix e id).toRows₂
    let Q₁ : Matrix (Fin n) (Fin (n - r)) ℝ := (P⁻¹.submatrix id e).toCols₁
    let Q₂ : Matrix (Fin n) (Fin r) ℝ := (P⁻¹.submatrix id e).toCols₂
    have hP_rows : P.submatrix e id = Matrix.fromRows P₁ P₂ := (Matrix.fromRows_toRows _).symm
    have hQ_cols : P⁻¹.submatrix id e = Matrix.fromCols Q₁ Q₂ := (Matrix.fromCols_toCols _).symm
    have hPQ_id : Matrix.fromRows P₁ P₂ * Matrix.fromCols Q₁ Q₂ = 1 := by
      rw [← hP_rows, ← hQ_cols]
      ext q₁ q₂
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      change (P * P⁻¹) (e q₁) (e q₂) = (1 : Matrix _ _ ℝ) q₁ q₂
      rw [Matrix.mul_nonsing_inv P hPdet]
      simp [Matrix.one_apply, e.injective.eq_iff]
    have hQP_id : Matrix.fromCols Q₁ Q₂ * Matrix.fromRows P₁ P₂ = 1 := by
      rw [← hQ_cols, ← hP_rows, submatrix_id_mul_submatrix_id e P⁻¹ P,
        Matrix.nonsing_inv_mul P hPdet]
    have hP₁Q₂ : P₁ * Q₂ = 0 := by
      rw [Matrix.fromRows_mul_fromCols] at hPQ_id
      ext i j; simpa [Matrix.one_apply] using congrFun (congrFun hPQ_id (Sum.inl i)) (Sum.inr j)
    have hP₂Q₂ : P₂ * Q₂ = 1 := by
      rw [Matrix.fromRows_mul_fromCols] at hPQ_id
      ext i j; simpa [Matrix.one_apply] using congrFun (congrFun hPQ_id (Sum.inr i)) (Sum.inr j)
    have hQP_sum : Q₁ * P₁ + Q₂ * P₂ = 1 := by rwa [Matrix.fromCols_mul_fromRows] at hQP_id
    have hPA_rows : Matrix.fromRows P₁ P₂ * A =
        Matrix.fromRows (A_u * P₁ + A₁₂ * P₂) (A_o * P₂) := by
      have hmul : Matrix.fromRows P₁ P₂ * A =
          (P * A * P⁻¹).submatrix e e * Matrix.fromRows P₁ P₂ := by
        rw [← hP_rows]
        have hsub : (P * A * P⁻¹).submatrix e e * P.submatrix e id =
            ((P * A * P⁻¹).submatrix e id) * P := by
          ext q j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
          exact e.sum_comp fun k ↦ (P * A * P⁻¹) (e q) k * P k j
        rw [hsub]
        ext q j
        change (P * A) (e q) j = ((P * A * P⁻¹) * P) (e q) j
        rw [Matrix.mul_assoc (P * A) P⁻¹ P, Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one]
      rw [hmul, hPA, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add]
    have hP₁A : P₁ * A = A_u * P₁ + A₁₂ * P₂ := congrArg Matrix.toRows₁ hPA_rows
    have hP₂A : P₂ * A = A_o * P₂ := congrArg Matrix.toRows₂ hPA_rows
    have hC_eq : C = C_o * P₂ := by
      have hmul : C = (C * P⁻¹).submatrix id e * Matrix.fromRows P₁ P₂ := by
        rw [← hP_rows, submatrix_id_mul_submatrix_id e (C * P⁻¹) P,
          Matrix.mul_assoc C P⁻¹ P, Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one]
      rwa [hCP, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add] at hmul
    let L : Matrix (Fin n) (Fin m) ℝ := Q₂ * L_o
    have hP₁LC : P₁ * (L * C) = 0 := by
      calc P₁ * (Q₂ * L_o * C) = (P₁ * Q₂) * (L_o * C) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP₁Q₂, Matrix.zero_mul]
    have hP₂LC : P₂ * (L * C) = (L_o * C_o) * P₂ := by
      calc P₂ * (Q₂ * L_o * C) = (P₂ * Q₂) * (L_o * C) := by simp only [Matrix.mul_assoc]
        _ = L_o * C := by rw [hP₂Q₂, Matrix.one_mul]
        _ = (L_o * C_o) * P₂ := by
            have hc := congrArg (L_o * ·) hC_eq
            simpa only [Matrix.mul_assoc] using hc
    obtain ⟨K_u, γ_u, hKu_pos, hγu_pos, hKu_bd⟩ := hAu_hurw.exists_l2_opNorm_exp_smul_le
    let μr : ℝ := min γ_u ϱ_o / 2
    have hμr_pos : 0 < μr := by dsimp only [μr]; positivity
    have hμr_le_γ : μr ≤ γ_u := by dsimp only [μr]; linarith [min_le_left γ_u ϱ_o]
    have hμr_le_ϱ : 2 * μr ≤ ϱ_o := by dsimp only [μr]; linarith [min_le_right γ_u ϱ_o]
    let IN : Matrix (Fin N) (Fin N) ℝ := 1
    let KP₁ := IN ⊗ₖ P₁
    let KP₂ := IN ⊗ₖ P₂
    let KQ₁ := IN ⊗ₖ Q₁
    let KQ₂ := IN ⊗ₖ Q₂
    let KA₁₂ := IN ⊗ₖ A₁₂
    let Cf : ℝ := ‖KA₁₂‖ * M_o * ‖KP₂‖
    have hCf_nn : 0 ≤ Cf := by positivity
    let Cu : ℝ := K_u * ‖KP₁‖ + K_u * Cf / μr
    let Mtot : ℝ := ‖KQ₁‖ * Cu + ‖KQ₂‖ * M_o * ‖KP₂‖ + 1
    have hMtot_pos : 0 < Mtot := by
      have h1 : 0 ≤ ‖KQ₁‖ * Cu := by positivity
      have h2 : 0 ≤ ‖KQ₂‖ * M_o * ‖KP₂‖ := by positivity
      dsimp only [Mtot]; linarith
    refine (isSolvableObserverProblem_iff_uniform_switchedError net hS A C).mpr
      ⟨L, Mtot, hMtot_pos, μr, hμr_pos, fun z hz t ht ↦ ?_⟩
    let eu : ℝ → Fin N × Fin (n - r) → ℝ := fun s ↦ KP₁ *ᵥ z s
    let eo : ℝ → Fin N × Fin r → ℝ := fun s ↦ KP₂ *ᵥ z s
    have hzeq : ∀ s : ℝ, z s = KQ₁ *ᵥ eu s + KQ₂ *ᵥ eo s := fun s ↦ by
      dsimp only [eu, eo, KQ₁, KQ₂, KP₁, KP₂]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Matrix.kronecker_add, hQP_sum, Matrix.one_kronecker_one, Matrix.one_mulVec]
    have hzd := (isSwitchedErrorSolution_iff.mp hz).2
    have hzc := (isSwitchedErrorSolution_iff.mp hz).1
    have heo_sol : IsSwitchedErrorSolution net S A_o (L_o * C_o) eo := by
      rw [isSwitchedErrorSolution_iff]
      refine ⟨KP₂.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hzc,
        fun j s hs ↦ ?_⟩
      refine (KP₂.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hzd j s hs)).congr_deriv ?_
      change KP₂ *ᵥ (switchedModeMatrix net S A (L * C) j *ᵥ z s) =
        switchedModeMatrix net S A_o (L_o * C_o) j *ᵥ (KP₂ *ᵥ z s)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      simp only [switchedModeMatrix_def, KP₂, IN, Matrix.mul_sub, Matrix.sub_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hP₂A, hP₂LC]
    have heo_bd : ∀ s : ℝ, 0 ≤ s →
        ‖WithLp.toLp 2 (eo s)‖ ≤ M_o * Real.exp (-ϱ_o * s) * (‖KP₂‖ * ‖WithLp.toLp 2 (z 0)‖) :=
      fun s hs ↦ (hdecay_o eo heo_sol s hs).trans (mul_le_mul_of_nonneg_left
        (norm_toLp_mulVec_le KP₂ (z 0)) (mul_nonneg hM_o.le (Real.exp_pos _).le))
    let Fu : Matrix (Fin N × Fin (n - r)) (Fin N × Fin (n - r)) ℝ := IN ⊗ₖ A_u
    let f : ℝ → Fin N × Fin (n - r) → ℝ := fun s ↦ KA₁₂ *ᵥ eo s
    have heu_cont : ContinuousOn eu (Set.Ici 0) :=
      KP₁.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hzc
    have hf_cont : ContinuousOn f (Set.Ici 0) :=
      KA₁₂.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (isSwitchedErrorSolution_iff.mp heo_sol).1
    have heu_deriv : ∀ j : ℕ, ∀ s ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
        HasDerivAt eu (Fu *ᵥ eu s + f s) s := fun j s hs ↦ by
      refine (KP₁.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hzd j s hs)).congr_deriv ?_
      change KP₁ *ᵥ (switchedModeMatrix net S A (L * C) j *ᵥ z s) =
        Fu *ᵥ (KP₁ *ᵥ z s) + KA₁₂ *ᵥ (KP₂ *ᵥ z s)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
      congr 1
      simp only [switchedModeMatrix_def, KP₁, KP₂, KA₁₂, Fu, IN, Matrix.mul_sub,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hP₁A, hP₁LC, Matrix.kronecker_zero,
        sub_zero, Matrix.kronecker_add]
    have heu_duh := piecewise_linear_duhamel S hS Fu hf_cont heu_cont heu_deriv ht
    have hFu_bd : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Fu)‖ ≤ K_u * Real.exp (-γ_u * s) := by
      intro s hs
      have hbd : ∀ M : Matrix (Fin (n - r)) (Fin (n - r)) ℝ,
          IN ⊗ₖ M = blockDiagMatrix fun _ ↦ M := fun M ↦ by
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩; by_cases hi : i₁ = i₂ <;> simp [IN, hi]
      have hsm : s • Fu = blockDiagMatrix fun _ ↦ s • A_u := by
        rw [← hbd]
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
        by_cases hi : i₁ = i₂ <;> simp [Fu, IN, hi, mul_left_comm]
      rw [hsm, exp_blockDiagMatrix, ← hbd, Matrix.l2_opNorm_kronecker]
      calc ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ * ‖NormedSpace.exp (s • A_u)‖
          ≤ 1 * (K_u * Real.exp (-γ_u * s)) :=
            mul_le_mul Matrix.l2_opNorm_one_le (hKu_bd s hs) (norm_nonneg _) zero_le_one
        _ = K_u * Real.exp (-γ_u * s) := one_mul _
    have hterm1 : ‖WithLp.toLp 2 (NormedSpace.exp (t • Fu) *ᵥ eu 0)‖ ≤
        K_u * ‖KP₁‖ * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by
      calc ‖WithLp.toLp 2 (NormedSpace.exp (t • Fu) *ᵥ eu 0)‖
          ≤ ‖NormedSpace.exp (t • Fu)‖ * ‖WithLp.toLp 2 (eu 0)‖ := norm_toLp_mulVec_le _ _
        _ ≤ (K_u * Real.exp (-γ_u * t)) * (‖KP₁‖ * ‖WithLp.toLp 2 (z 0)‖) :=
            mul_le_mul (hFu_bd t ht) (norm_toLp_mulVec_le KP₁ (z 0)) (norm_nonneg _)
              (by positivity)
        _ ≤ (K_u * Real.exp (-μr * t)) * (‖KP₁‖ * ‖WithLp.toLp 2 (z 0)‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) hKu_pos.le) (by positivity)
        _ = K_u * ‖KP₁‖ * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by ring
    have hterm2 : ‖WithLp.toLp 2 (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Fu) *ᵥ f s)‖ ≤
        (K_u * Cf / μr) * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by
      let Llp : (Fin N × Fin (n - r) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin (n - r)) :=
        (EuclideanSpace.equiv (Fin N × Fin (n - r)) ℝ).symm.toContinuousLinearMap
      let : NormedAlgebra ℚ (Matrix (Fin N × Fin (n - r)) (Fin N × Fin (n - r)) ℝ) :=
        .restrictScalars ℚ ℝ _
      have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • Fu) :=
        NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const)
      have hint_cont : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • Fu) *ᵥ f s)
          (Set.Icc 0 t) :=
        continuousOn_pi.mpr fun i ↦ by
          change ContinuousOn (fun s ↦ ∑ k, NormedSpace.exp ((t - s) • Fu) i k * f s k)
            (Set.Icc 0 t)
          exact continuousOn_sum_univ fun k ↦
            ((continuous_apply k).comp ((continuous_apply i).comp hexp_cont)).continuousOn.mul
              ((continuous_apply k).comp_continuousOn
                (hf_cont.mono (Set.Icc_subset_Ici_self)))
      have hint : IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • Fu) *ᵥ f s)
          volume 0 t := (hint_cont.mono (by rw [Set.uIcc_of_le ht])).intervalIntegrable
      have hcomm : WithLp.toLp 2 (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Fu) *ᵥ f s) =
          ∫ s in (0 : ℝ)..t, WithLp.toLp 2 (NormedSpace.exp ((t - s) • Fu) *ᵥ f s) :=
        (Llp.intervalIntegral_comp_comm hint).symm
      rw [hcomm]
      let Cmaj : ℝ := K_u * Cf * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖
      have hCmaj_nn : 0 ≤ Cmaj := by positivity
      have hmaj : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          ‖WithLp.toLp 2 (NormedSpace.exp ((t - s) • Fu) *ᵥ f s)‖ ≤
            Cmaj * Real.exp (-μr * s) := fun s hs ↦ by
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hfs : ‖WithLp.toLp 2 (f s)‖ ≤ Cf * Real.exp (-ϱ_o * s) * ‖WithLp.toLp 2 (z 0)‖ :=
          (norm_toLp_mulVec_le KA₁₂ (eo s)).trans ((mul_le_mul_of_nonneg_left (heo_bd s hs.1.le)
            (norm_nonneg _)).trans_eq (by dsimp only [Cf]; ring))
        have hexp_s : Real.exp (-γ_u * (t - s)) * Real.exp (-ϱ_o * s) ≤
            Real.exp (-μr * t) * Real.exp (-μr * s) := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h1 : μr * (t - s) ≤ γ_u * (t - s) := mul_le_mul_of_nonneg_right hμr_le_γ hts
          have h2 : 2 * μr * s ≤ ϱ_o * s := mul_le_mul_of_nonneg_right hμr_le_ϱ hs.1.le
          exact Real.exp_le_exp.mpr (by linarith)
        have hKu_Cf_nn : 0 ≤ K_u * Cf := mul_nonneg hKu_pos.le hCf_nn
        calc ‖WithLp.toLp 2 (NormedSpace.exp ((t - s) • Fu) *ᵥ f s)‖
            ≤ ‖NormedSpace.exp ((t - s) • Fu)‖ * ‖WithLp.toLp 2 (f s)‖ :=
              norm_toLp_mulVec_le _ _
          _ ≤ (K_u * Real.exp (-γ_u * (t - s))) *
                (Cf * Real.exp (-ϱ_o * s) * ‖WithLp.toLp 2 (z 0)‖) :=
              mul_le_mul (hFu_bd (t - s) hts) hfs (norm_nonneg _) (by positivity)
          _ = K_u * Cf * (Real.exp (-γ_u * (t - s)) * Real.exp (-ϱ_o * s)) *
                ‖WithLp.toLp 2 (z 0)‖ := by ring
          _ ≤ K_u * Cf * (Real.exp (-μr * t) * Real.exp (-μr * s)) * ‖WithLp.toLp 2 (z 0)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_s hKu_Cf_nn) (norm_nonneg _)
          _ = Cmaj * Real.exp (-μr * s) := by dsimp only [Cmaj]; ring
      have hg_int : IntervalIntegrable (fun s : ℝ ↦ Cmaj * Real.exp (-μr * s)) volume 0 t :=
        (by fun_prop : Continuous fun s : ℝ ↦ Cmaj * Real.exp (-μr * s)).intervalIntegrable 0 t
      have hint_exp : (∫ s in (0 : ℝ)..t, Real.exp (-μr * s)) ≤ 1 / μr := by
        have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-μr * s) := by fun_prop
        have hftc : ∫ s in (0 : ℝ)..t, Real.exp (-μr * s) =
            (-(1 / μr) * Real.exp (-μr * t)) - (-(1 / μr) * Real.exp (-μr * 0)) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := (0 : ℝ)) (b := t) (f := fun s : ℝ ↦ -(1 / μr) * Real.exp (-μr * s))
            (fun s _ ↦ ?_) (hcont_exp.intervalIntegrable 0 t)
          have hd := ((hasDerivAt_id s).const_mul (-μr)).exp.const_mul (-(1 / μr))
          refine hd.congr_deriv ?_
          change -(1 / μr) * (Real.exp (-μr * id s) * (-μr * 1)) = Real.exp (-μr * s)
          simp only [id_eq]
          field_simp [hμr_pos.ne']
        rw [hftc, mul_zero, Real.exp_zero, mul_one]
        have he_nn : 0 ≤ (1 / μr) * Real.exp (-μr * t) := by positivity
        linarith
      calc ‖∫ s in (0 : ℝ)..t, WithLp.toLp 2 (NormedSpace.exp ((t - s) • Fu) *ᵥ f s)‖
          ≤ ∫ s in (0 : ℝ)..t, Cmaj * Real.exp (-μr * s) :=
            intervalIntegral.norm_integral_le_of_norm_le ht
              (Filter.Eventually.of_forall hmaj) hg_int
        _ = Cmaj * ∫ s in (0 : ℝ)..t, Real.exp (-μr * s) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Cmaj * (1 / μr) := mul_le_mul_of_nonneg_left hint_exp hCmaj_nn
        _ = (K_u * Cf / μr) * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by
            dsimp only [Cmaj]; ring
    have heu_bd : ‖WithLp.toLp 2 (eu t)‖ ≤ Cu * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by
      have hto : WithLp.toLp 2 (eu t) =
          WithLp.toLp 2 (NormedSpace.exp (t • Fu) *ᵥ eu 0) +
            WithLp.toLp 2 (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Fu) *ᵥ f s) := by
        rw [heu_duh]; rfl
      rw [hto]
      calc ‖WithLp.toLp 2 (NormedSpace.exp (t • Fu) *ᵥ eu 0) +
              WithLp.toLp 2 (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Fu) *ᵥ f s)‖
          ≤ ‖WithLp.toLp 2 (NormedSpace.exp (t • Fu) *ᵥ eu 0)‖ +
              ‖WithLp.toLp 2 (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Fu) *ᵥ f s)‖ :=
            norm_add_le _ _
        _ ≤ K_u * ‖KP₁‖ * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ +
              (K_u * Cf / μr) * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ :=
            add_le_add hterm1 hterm2
        _ = Cu * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by dsimp only [Cu]; ring
    have heo_bd_μ : ‖WithLp.toLp 2 (eo t)‖ ≤
        M_o * ‖KP₂‖ * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by
      have hexp_le : Real.exp (-ϱ_o * t) ≤ Real.exp (-μr * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc ‖WithLp.toLp 2 (eo t)‖
          ≤ M_o * Real.exp (-ϱ_o * t) * (‖KP₂‖ * ‖WithLp.toLp 2 (z 0)‖) := heo_bd t ht
        _ ≤ M_o * Real.exp (-μr * t) * (‖KP₂‖ * ‖WithLp.toLp 2 (z 0)‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hM_o.le) (by positivity)
        _ = M_o * ‖KP₂‖ * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by ring
    have hzt_to : WithLp.toLp 2 (z t) =
        WithLp.toLp 2 (KQ₁ *ᵥ eu t) + WithLp.toLp 2 (KQ₂ *ᵥ eo t) := by rw [hzeq t]; rfl
    rw [hzt_to]
    calc ‖WithLp.toLp 2 (KQ₁ *ᵥ eu t) + WithLp.toLp 2 (KQ₂ *ᵥ eo t)‖
        ≤ ‖WithLp.toLp 2 (KQ₁ *ᵥ eu t)‖ + ‖WithLp.toLp 2 (KQ₂ *ᵥ eo t)‖ := norm_add_le _ _
      _ ≤ ‖KQ₁‖ * ‖WithLp.toLp 2 (eu t)‖ + ‖KQ₂‖ * ‖WithLp.toLp 2 (eo t)‖ :=
          add_le_add (norm_toLp_mulVec_le _ _) (norm_toLp_mulVec_le _ _)
      _ ≤ ‖KQ₁‖ * (Cu * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖) +
            ‖KQ₂‖ * (M_o * ‖KP₂‖ * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖) :=
          add_le_add (mul_le_mul_of_nonneg_left heu_bd (norm_nonneg _))
            (mul_le_mul_of_nonneg_left heo_bd_μ (norm_nonneg _))
      _ ≤ Mtot * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by
          have hle : ‖KQ₁‖ * Cu + ‖KQ₂‖ * M_o * ‖KP₂‖ ≤ Mtot := by dsimp only [Mtot]; linarith
          calc ‖KQ₁‖ * (Cu * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖) +
                ‖KQ₂‖ * (M_o * ‖KP₂‖ * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖)
              = (‖KQ₁‖ * Cu + ‖KQ₂‖ * M_o * ‖KP₂‖) *
                  Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ := by ring
            _ ≤ Mtot * Real.exp (-μr * t) * ‖WithLp.toLp 2 (z 0)‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) (norm_nonneg _)

/-- Concrete 2D non-vacuity witness for detectability relaxation: `A = diag(1/2, -1)` and
`C = [1, 0]` form an exponentially unstable, unobservable, yet Hurwitz-detectable pair solving
`IsSolvableObserverProblem` over the jointly connected two-follower switching network
`(twoFollowerNetwork, twoFollowerScaledSignal (1 / 8))`. -/
theorem exists_detectable_unobservable_observer_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      ¬ Matrix.IsObservable A C ∧
      Matrix.IsContinuousDetectable A C ∧
      0 < A.spectralAbscissa ∧
      IsSolvableObserverProblem twoFollowerNetwork (twoFollowerScaledSignal (1 / 8)) A C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, -1]
  let C : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else 0
  have hnot_obs : ¬ Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro h
    let x : Fin 2 → ℝ := Pi.single 1 1
    have hx0 : x = 0 := h x fun k ↦ by
      have hpow : A ^ k = Matrix.diagonal ![(1 / 2 : ℝ) ^ k, (-1 : ℝ) ^ k] := by
        dsimp only [A]; rw [Matrix.diagonal_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp
      ext r
      fin_cases r
      simp [Matrix.mulVec, dotProduct, hpow, C, x]
    have h1 := congrFun hx0 1
    simp [x] at h1
  have hdet : Matrix.IsContinuousDetectable A C := by
    let H : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then -1 else 0
    refine Matrix.isContinuousDetectable_iff.mpr ⟨H, ?_⟩
    have hdiag : A + H * C = Matrix.diagonal ![(-1 / 2 : ℝ), -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, H, C, Matrix.mul_apply]; norm_num
    rw [hdiag, Matrix.isHurwitzStable_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hchar : ∀ z : ℂ, aeval z A.charpoly = (z - 1 / 2) * (z + 1) := fun z ↦ by
    have hcp : A.charpoly = (X - Polynomial.C (1 / 2 : ℝ)) * (X - Polynomial.C (-1 : ℝ)) := by
      dsimp only [A]; rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]; simp
    rw [hcp, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C]
    norm_num
  have hmax_pos : 0 < A.spectralAbscissa := by
    have hz : (1 / 2 : ℂ) ∈ spectrum ℂ A.toComplex :=
      (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A (1 / 2 : ℂ)).mpr (by rw [hchar]; ring)
    have hle := Matrix.re_le_spectralAbscissa hz
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    linarith
  have hmax_lt_half : A.spectralAbscissa ≤ 1 / 2 := by
    obtain ⟨z, hz_spec, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
    have hz := (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A z).mp hz_spec
    rw [hchar, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · have hz1 : z = 1 / 2 := sub_eq_zero.mp h1
      rw [← hre, hz1]; norm_num
    · have hz2 : z = -1 := eq_neg_of_add_eq_zero_left h2
      rw [← hre, hz2]; norm_num
  have hτ : (0 : ℝ) < 1 / 8 := by norm_num
  have hlog_bd : -Real.log (3 / 4 : ℝ) / (2 * (1 / 8 : ℝ)) > 1 / 2 := by
    have hexp_ge : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
    have hlt_exp : (3 / 4 : ℝ) < Real.exp (-1 / 8 : ℝ) := by linarith
    have hlog_lt : Real.log (3 / 4 : ℝ) < -1 / 8 :=
      (Real.log_lt_log (by norm_num) hlt_exp).trans_eq (Real.log_exp _)
    rw [show -Real.log (3 / 4 : ℝ) / (2 * (1 / 8 : ℝ)) = 4 * (-Real.log (3 / 4 : ℝ)) by ring]
    linarith
  exact ⟨A, C, hnot_obs, hdet, hmax_pos,
    remark_11_observer_under_detectability (by decide) (by decide) twoFollowerNetwork
      (twoFollowerScaledSignal (1 / 8)) (twoFollowerScaledSignal_isPiecewiseConstant hτ)
      (twoFollowerNetwork_isUndirected_scaled (1 / 8))
      (twoFollowerNetwork_isJointlyConnected_scaled hτ) hdet
      ⟨by norm_num, by norm_num⟩
      (twoFollowerScaledSignal_contraction_le_three_fourths hτ)
      (hmax_lt_half.trans_lt hlog_bd)⟩

end DetectabilityRelaxation

end Papers.arxiv_2602_07975
