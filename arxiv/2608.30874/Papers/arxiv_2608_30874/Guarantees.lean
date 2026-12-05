module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Provably Safe
   Decentralized Contingency MPC under State-Only Information and Limited Sensing for Nonlinear
   Multi-agent Systems", arXiv:2608.30874, https://arxiv.org/abs/2608.30874. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30874.SafeSetUpdate
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Recursive Feasibility, Collision Avoidance, Plug-and-Play, and Lyapunov Convergence

This module formalizes the closed-loop theoretical guarantees of decentralized contingency model
predictive control (MPC) under state-only neighbor information and limited sensing in Lean with
standard axioms: shifted contingency candidate construction, recursive feasibility, all-time
collision avoidance, plug-and-play join and leave preservation, and shifted-tail Lyapunov
convergence.

## Main declarations

- **Shifted contingency candidate**: `shiftedContingencyPlan`,
  `contingencyCost_shiftedContingencyPlan`, `isFeasibleContingencyPlan_shiftedContingencyPlan`,
  `shiftedMPCPlan`, `isFeasibleLocalMPC_shiftedMPCPlan`.
- **Closed-loop execution, recursive feasibility, and collision avoidance**:
  `ClosedLoopTrajectory`, `ClosedLoopTrajectory.safeSet`, `IsClosedLoopMPCExecution`,
  `IsOptimalClosedLoopMPCExecution`, `recursive_feasibility_step`, `recursive_feasibility`,
  `exists_closedLoopMPCExecution`, `exists_closedLoopMPCExecution_rangeSensing`,
  `literal_recursive_feasibility_step`, `collision_avoidance`, `collision_avoidance_dist_gt`,
  `collision_avoidance_of_recursive_feasibility`.
- **Plug-and-play join and leave operation**: `HasActiveSensingCompleteness`, `pnpStepPairMemory`,
  `pnpPairMemory`, `pnpActiveSafeSet`, `pnpActiveSafeSet_univ`,
  `pnp_safe_set_containment_and_separation`,
  `plug_and_play_recursive_feasibility_and_collision_avoidance`.
- **Lyapunov-type convergence**: `contingencyCost_succ_le`, `antitone_lyapBound`,
  `sum_contingencyStageCost_le`, `summable_contingencyStageCost`,
  `tendsto_contingencyStageCost_zero`, `tendsto_state_and_input_offset_zero`.

## Source correspondence

In `root.tex`:
- Section V.B, Theorem 1:
  `shiftedContingencyPlan`, `contingencyCost_shiftedContingencyPlan`,
  `isFeasibleContingencyPlan_shiftedContingencyPlan`, `shiftedMPCPlan`,
  `isFeasibleLocalMPC_shiftedMPCPlan`, `recursive_feasibility_step`, `recursive_feasibility`,
  `exists_closedLoopMPCExecution`, `exists_closedLoopMPCExecution_rangeSensing`,
  `literal_recursive_feasibility_step`.
- Section V.B, Theorem 2: `collision_avoidance`,
  `collision_avoidance_dist_gt`, `collision_avoidance_of_recursive_feasibility`.
- Section V.B, Corollary 1: `HasActiveSensingCompleteness`, `pnpStepPairMemory`,
  `pnpPairMemory`, `pnpActiveSafeSet`, `pnp_safe_set_containment_and_separation`,
  `plug_and_play_recursive_feasibility_and_collision_avoidance`.
- Section V.C (`\label{eq:contingency_cost_decrease}`, lines 1001–1019): `contingencyCost_succ_le`,
  `antitone_lyapBound`, `sum_contingencyStageCost_le`, `summable_contingencyStageCost`,
  `tendsto_contingencyStageCost_zero`, `tendsto_state_and_input_offset_zero`.

## Formalization Notes

Under `activeSafeSet` (which initializes each agent's own `𝒮_i(0)` as a local bootstrap restriction
at `t = 0` when a sensed neighbor already has overlapping generated safe sets `𝒢_i(0) ∩ 𝒢_j(0) ≠ ∅`,
see `SafeSetUpdate.lean`), all closed-loop guarantees hold unconditionally under Assumptions 1, 5,
and 6 and zero origin contingency stage cost `ℓ_i^{\mathrm{c}}(0, 0) = 0`. Under the uninitialized
`t = 0` update `literalActiveSafeSet`, the same guarantees hold whenever initial generated safe sets
`𝒢_i(0)` and `𝒢_j(0)` are pairwise disjoint for `i ≠ j` (`literal_recursive_feasibility_step`).
-/

public section

namespace Papers.arxiv_2608_30874

/-! ### Shifted Contingency Candidate and Cost Identity -/

section ShiftedCandidate

variable {n_p n_i m_i Nn Nc : ℕ}

/-- Standard shifted contingency candidate at the successor step: shifts predicted contingency
states and inputs forward by one stage and appends the terminal contingency equilibrium
`(cplan.termState, cplan.termInput)` at the end of the horizon. -/
def shiftedContingencyPlan {n_i m_i Nc : ℕ}
    (cplan : ContingencyPlan n_i m_i Nc) : ContingencyPlan n_i m_i Nc where
  contState k :=
    if hk : k.1 < Nc then cplan.contState ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ else cplan.termState
  contInput k :=
    if hk : k.1 + 1 < Nc then cplan.contInput ⟨k.1 + 1, hk⟩ else cplan.termInput
  termState := cplan.termState
  termInput := cplan.termInput

/-- Definitional identity for `shiftedContingencyPlan`. -/
theorem shiftedContingencyPlan_def (cplan : ContingencyPlan n_i m_i Nc) :
    shiftedContingencyPlan cplan =
      { contState := fun k ↦
          if hk : k.1 < Nc then cplan.contState ⟨k.1 + 1, Nat.succ_lt_succ hk⟩
          else cplan.termState
        contInput := fun k ↦
          if hk : k.1 + 1 < Nc then cplan.contInput ⟨k.1 + 1, hk⟩ else cplan.termInput
        termState := cplan.termState, termInput := cplan.termInput } := by rfl

@[simp, grind =]
lemma shiftedContingencyPlan_contState (cplan : ContingencyPlan n_i m_i Nc) (k : Fin (Nc + 1)) :
    (shiftedContingencyPlan cplan).contState k =
      if hk : k.1 < Nc then cplan.contState ⟨k.1 + 1, Nat.succ_lt_succ hk⟩
      else cplan.termState := by rfl

@[simp, grind =]
lemma shiftedContingencyPlan_contInput (cplan : ContingencyPlan n_i m_i Nc) (k : Fin Nc) :
    (shiftedContingencyPlan cplan).contInput k =
      if hk : k.1 + 1 < Nc then cplan.contInput ⟨k.1 + 1, hk⟩ else cplan.termInput := by rfl

@[simp, grind =]
lemma shiftedContingencyPlan_termState (cplan : ContingencyPlan n_i m_i Nc) :
    (shiftedContingencyPlan cplan).termState = cplan.termState := by rfl

@[simp, grind =]
lemma shiftedContingencyPlan_termInput (cplan : ContingencyPlan n_i m_i Nc) :
    (shiftedContingencyPlan cplan).termInput = cplan.termInput := by rfl

/-- Evaluation of `shiftedContingencyPlan` state at `k.castSucc` for `k : Fin Nc`. -/
theorem shiftedContingencyPlan_contState_castSucc (cplan : ContingencyPlan n_i m_i Nc)
    (k : Fin Nc) :
    (shiftedContingencyPlan cplan).contState k.castSucc = cplan.contState k.succ := by
  simp only [shiftedContingencyPlan_contState, Fin.val_castSucc, k.2, ↓reduceDIte]; rfl

/-- Evaluation of `shiftedContingencyPlan` state at the terminal index `Fin.last Nc`. -/
theorem shiftedContingencyPlan_contState_last (cplan : ContingencyPlan n_i m_i Nc) :
    (shiftedContingencyPlan cplan).contState (Fin.last Nc) = cplan.termState := by
  simp only [shiftedContingencyPlan_contState, Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- Shifted-tail contingency cost identity: when `0 < Nc`, the contingency plan starts at `xCur`,
terminates at `cplan.termState`, and `C` has zero stage cost at `(0, 0)`, the contingency cost of
`shiftedContingencyPlan cplan` equals `nextLyapunovBound`. -/
theorem contingencyCost_shiftedContingencyPlan (A : DiscreteAgent n_p n_i m_i)
    {C : AgentCosts n_i m_i} {xCur : EuclideanSpace ℝ (Fin n_i)}
    {cplan : ContingencyPlan n_i m_i Nc} (hNc : 0 < Nc) (hInit : cplan.contState 0 = xCur)
    (hTerm : cplan.contState (Fin.last Nc) = cplan.termState)
    (hZero : C.HasZeroOriginStageCost) :
    contingencyCost A C (shiftedContingencyPlan cplan) =
      nextLyapunovBound A C xCur (cplan.contInput ⟨0, hNc⟩) cplan := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNc.ne'
  have hZeroEq : C.contStageCost 0 0 = 0 := (AgentCosts.hasZeroOriginStageCost_iff C).mp hZero
  rw [nextLyapunovBound_def, contingencyCost_apply, contingencyCost_apply,
    shiftedContingencyPlan_termState, shiftedContingencyPlan_termInput,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hMid :
      (∑ i : Fin m, C.contStageCost
        ((shiftedContingencyPlan cplan).contState i.castSucc.castSucc - cplan.termState)
        ((shiftedContingencyPlan cplan).contInput i.castSucc - cplan.termInput)) =
      ∑ i : Fin m, C.contStageCost
        (cplan.contState i.succ.castSucc - cplan.termState)
        (cplan.contInput i.succ - cplan.termInput) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_lt : (i.castSucc : Fin (m + 1)).1 + 1 < m + 1 := by
      simp only [Fin.val_castSucc]; exact Nat.succ_lt_succ i.2
    have hst : (shiftedContingencyPlan cplan).contState i.castSucc.castSucc =
        cplan.contState i.succ.castSucc := by
      rw [shiftedContingencyPlan_contState_castSucc]; rfl
    have hin : (shiftedContingencyPlan cplan).contInput i.castSucc = cplan.contInput i.succ := by
      simp only [shiftedContingencyPlan_contInput, hi_lt, ↓reduceDIte]; rfl
    rw [hst, hin]
  have hLast : C.contStageCost
      ((shiftedContingencyPlan cplan).contState (Fin.last m).castSucc - cplan.termState)
      ((shiftedContingencyPlan cplan).contInput (Fin.last m) - cplan.termInput) = 0 := by
    have hst : (shiftedContingencyPlan cplan).contState (Fin.last m).castSucc =
        cplan.termState := by rw [shiftedContingencyPlan_contState_castSucc, Fin.succ_last, hTerm]
    have hnot : ¬ ((Fin.last m).1 + 1 < m + 1) := by
      simp only [Fin.val_last, lt_irrefl, not_false_eq_true]
    have hin : (shiftedContingencyPlan cplan).contInput (Fin.last m) = cplan.termInput := by
      simp only [shiftedContingencyPlan_contInput, hnot, ↓reduceDIte]
    rw [hst, hin, sub_self, sub_self, hZeroEq]
  have hFirst : C.contStageCost
      (cplan.contState (0 : Fin (m + 1)).castSucc - cplan.termState)
      (cplan.contInput 0 - cplan.termInput) =
      C.contStageCost (xCur - cplan.termState) (cplan.contInput ⟨0, hNc⟩ - cplan.termInput) := by
    have h0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
    have h0_in : (0 : Fin (m + 1)) = ⟨0, hNc⟩ := rfl
    rw [h0, hInit, h0_in]
  rw [hMid, hLast, hFirst, add_zero]; ring

private def shiftStageIdx {Nc : ℕ} (k : Fin (Nc + 1)) : Fin (Nc + 1) :=
  if hk : k.1 < Nc then ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ else Fin.last Nc

private lemma shiftedContingencyPlan_contState_eq_shiftStageIdx
    {cplan : ContingencyPlan n_i m_i Nc}
    (hTerm : cplan.contState (Fin.last Nc) = cplan.termState) (k : Fin (Nc + 1)) :
    (shiftedContingencyPlan cplan).contState k = cplan.contState (shiftStageIdx k) := by
  simp only [shiftedContingencyPlan_contState, shiftStageIdx]
  split_ifs with hk
  · rfl
  · exact hTerm.symm

private lemma one_le_shiftStageIdx (hNc : 0 < Nc) (k : Fin (Nc + 1)) :
    (⟨1, Nat.succ_lt_succ hNc⟩ : Fin (Nc + 1)) ≤ shiftStageIdx k := by
  change 1 ≤ (shiftStageIdx k).1; simp only [shiftStageIdx]
  split_ifs with hk
  · exact Nat.le_add_left 1 k.1
  · simp only [Fin.val_last]; exact hNc

private lemma shiftStageIdx_mono {k ℓ : Fin (Nc + 1)} (hkℓ : k ≤ ℓ) :
    shiftStageIdx k ≤ shiftStageIdx ℓ := by
  change (shiftStageIdx k).1 ≤ (shiftStageIdx ℓ).1
  have hval : k.1 ≤ ℓ.1 := hkℓ
  simp only [shiftStageIdx]; split_ifs with hk hℓ hℓ
  · exact Nat.succ_le_succ hval
  · simp only [Fin.val_last]; exact hk
  · omega
  · exact le_rfl

/-- One-step contingency feasibility preservation: under `0 < Nc`, zero origin stage cost,
exact one-step state transition `xNext = A.dynamics xCur (cplan.contInput 0)`, and the safe-set
step-containment bridge `∀ B, B ⊆ Γ.gen xNext → B ⊆ safeSetCur → B ⊆ safeSetNext`, shifting a
feasible contingency plan produces a feasible contingency plan at `xNext` with updated Lyapunov
bound `nextLyapunovBound`. -/
theorem isFeasibleContingencyPlan_shiftedContingencyPlan
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur xNext : EuclideanSpace ℝ (Fin n_i)}
    {safeSetCur safeSetNext : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHatCur : ℝ} {cplan : ContingencyPlan n_i m_i Nc}
    (hNc : 0 < Nc) (hZero : C.HasZeroOriginStageCost)
    (hFeas : IsFeasibleContingencyPlan A Γ C xCur safeSetCur jHatCur cplan)
    (hxNext : xNext = A.dynamics xCur (cplan.contInput ⟨0, hNc⟩))
    (hSafeBridge : ∀ B, B ⊆ Γ.gen xNext → B ⊆ safeSetCur → B ⊆ safeSetNext) :
    IsFeasibleContingencyPlan A Γ C xNext safeSetNext
      (nextLyapunovBound A C xCur (cplan.contInput ⟨0, hNc⟩) cplan)
      (shiftedContingencyPlan cplan) := by
  rw [isFeasibleContingencyPlan_def] at hFeas ⊢
  rcases hFeas with ⟨hInit, hDyn, hAdm, hSafe, hTermEq, hTermAdm, hTail, _⟩
  rw [DiscreteAgent.isAdmissibleSafeEquilibrium_iff] at hTermAdm ⊢
  let oneIdx : Fin (Nc + 1) := ⟨1, Nat.succ_lt_succ hNc⟩
  have hxNext_eq : xNext = cplan.contState oneIdx := by
    have h0 := hDyn ⟨0, hNc⟩
    have hcast : (⟨0, hNc⟩ : Fin Nc).castSucc = 0 := rfl
    have hsucc : (⟨0, hNc⟩ : Fin Nc).succ = oneIdx := rfl
    rw [hcast, hInit, hsucc] at h0; exact hxNext.trans h0.symm
  have hBodyNext : ∀ k : Fin (Nc + 1),
      Metric.closedBall (A.posMap ((shiftedContingencyPlan cplan).contState k)) A.bodyRadius ⊆
        safeSetNext := fun k ↦ by
    rw [shiftedContingencyPlan_contState_eq_shiftStageIdx hTermEq k]
    exact hSafeBridge _
      (hxNext_eq ▸ hTail oneIdx (shiftStageIdx k) (one_le_shiftStageIdx hNc k))
      (hSafe (shiftStageIdx k))
  refine ⟨?_, ?_, ?_, hBodyNext, shiftedContingencyPlan_contState_last cplan, ?_, ?_, ?_⟩
  · simp only [shiftedContingencyPlan_contState, Fin.val_zero, hNc, ↓reduceDIte]
    exact hxNext_eq.symm
  · intro k; rw [shiftedContingencyPlan_contState_castSucc]
    by_cases hk : k.1 + 1 < Nc
    · simp only [shiftedContingencyPlan_contState, shiftedContingencyPlan_contInput,
        Fin.val_succ, hk, ↓reduceDIte]
      exact hDyn ⟨k.1 + 1, hk⟩
    · have hk_last : k.succ = Fin.last Nc := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_last]; exact Nat.le_antisymm k.2 (Nat.le_of_not_lt hk))
      simp only [shiftedContingencyPlan_contState, shiftedContingencyPlan_contInput,
        Fin.val_succ, hk, ↓reduceDIte]
      rw [hk_last, hTermEq, hTermAdm.2.2.1]
  · intro k
    by_cases hk : k.1 + 1 < Nc
    · simp only [shiftedContingencyPlan_contState, shiftedContingencyPlan_contInput,
        Fin.val_succ, hk, ↓reduceDIte]
      exact hAdm ⟨k.1 + 1, hk⟩
    · simp only [shiftedContingencyPlan_contState, shiftedContingencyPlan_contInput,
        Fin.val_succ, hk, ↓reduceDIte]
      exact ⟨hTermAdm.1, hTermAdm.2.1⟩
  · simp only [shiftedContingencyPlan_termState, shiftedContingencyPlan_termInput]
    refine ⟨hTermAdm.1, hTermAdm.2.1, hTermAdm.2.2.1, ?_⟩
    have hLastBody := hBodyNext (Fin.last Nc)
    rwa [shiftedContingencyPlan_contState_last] at hLastBody
  · intro k ℓ hkℓ
    rw [shiftedContingencyPlan_contState_eq_shiftStageIdx hTermEq k,
      shiftedContingencyPlan_contState_eq_shiftStageIdx hTermEq ℓ]
    exact hTail (shiftStageIdx k) (shiftStageIdx ℓ) (shiftStageIdx_mono hkℓ)
  · exact (contingencyCost_shiftedContingencyPlan A hNc hInit hTermEq hZero).le

/-- Joint nominal-and-contingency candidate at the successor step, obtained by applying
`nominalCompletion Nn` to `shiftedContingencyPlan cplan`. -/
def shiftedMPCPlan {n_i m_i : ℕ} (Nn : ℕ) {Nc : ℕ}
    (cplan : ContingencyPlan n_i m_i Nc) : ContingencyMPCPlan n_i m_i Nn Nc :=
  nominalCompletion Nn (shiftedContingencyPlan cplan)

/-- Definitional identity for `shiftedMPCPlan`. -/
theorem shiftedMPCPlan_def (Nn : ℕ) (cplan : ContingencyPlan n_i m_i Nc) :
    shiftedMPCPlan Nn cplan = nominalCompletion Nn (shiftedContingencyPlan cplan) := by rfl

@[simp, grind =]
lemma shiftedMPCPlan_toContingencyPlan (Nn : ℕ) (cplan : ContingencyPlan n_i m_i Nc) :
    (shiftedMPCPlan Nn cplan).toContingencyPlan = shiftedContingencyPlan cplan :=
  nominalCompletion_toContingencyPlan Nn (shiftedContingencyPlan cplan)

/-- One-step local MPC feasibility preservation: extending `shiftedContingencyPlan` via
`nominalCompletion` yields a feasible joint nominal-and-contingency plan at `xNext`. -/
theorem isFeasibleLocalMPC_shiftedMPCPlan
    {A : DiscreteAgent n_p n_i m_i} {Γ : SafeSetGenerator n_p n_i} {C : AgentCosts n_i m_i}
    {xCur xNext : EuclideanSpace ℝ (Fin n_i)}
    {safeSetCur safeSetNext : Set (EuclideanSpace ℝ (Fin n_p))}
    {jHatCur : ℝ} {plan : ContingencyMPCPlan n_i m_i Nn Nc}
    (hNn : 0 < Nn) (hNc : 0 < Nc) (hZero : C.HasZeroOriginStageCost)
    (hFeas : IsFeasibleLocalMPC A Γ C xCur safeSetCur jHatCur plan)
    (hxNext : xNext = A.dynamics xCur (plan.nomInput ⟨0, hNn⟩))
    (hSafeBridge : ∀ B, B ⊆ Γ.gen xNext → B ⊆ safeSetCur → B ⊆ safeSetNext) :
    IsFeasibleLocalMPC A Γ C xNext safeSetNext
      (nextLyapunovBound A C xCur (plan.nomInput ⟨0, hNn⟩) plan.toContingencyPlan)
      (shiftedMPCPlan Nn plan.toContingencyPlan) := by
  rw [isFeasibleLocalMPC_def] at hFeas
  have hShared : plan.nomInput ⟨0, hNn⟩ = plan.toContingencyPlan.contInput ⟨0, hNc⟩ := by
    rw [ContingencyMPCPlan.toContingencyPlan_contInput]; exact hFeas.2.1 hNn hNc
  rw [hShared] at hxNext ⊢
  exact isFeasibleLocalMPC_nominalCompletion Nn
    (isFeasibleContingencyPlan_shiftedContingencyPlan hNc hZero hFeas.2.2.2.2 hxNext hSafeBridge)

end ShiftedCandidate

/-! ### Closed-Loop MPC Execution, Recursive Feasibility, and Collision Avoidance -/

/-- Closed-loop multi-agent execution bundle recording state trajectories `state`, applied control
inputs `input`, recursive Lyapunov cost bounds `lyapBound`, local MPC decision plans `plan`,
sensing graph `sense`, and initial active safe sets `initSafeSet`. -/
@[ext]
structure ClosedLoopTrajectory {I : Type*} {n_p : ℕ} (E : MultiAgentEnsemble I n_p) where
  /-- Closed-loop state `x_i(t)` of each agent `i` at discrete time `t`. -/
  state : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))
  /-- Closed-loop control input `u_i(t)` applied by each agent `i` at discrete time `t`. -/
  input : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.inputDim i))
  /-- Recursive contingency Lyapunov cost bound `Ĵ_i^{\mathrm{c}}(t)` at time `t`. -/
  lyapBound : ℕ → I → ℝ
  /-- Local finite-horizon contingency MPC plan selected by agent `i` at time `t`. -/
  plan : ℕ → ∀ i, ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon
  /-- Time-varying sensing graph `𝒩_i(t)`. -/
  sense : SensingGraph I
  /-- Initial active safe sets `𝒮_i(0)` at `t = 0`. -/
  initSafeSet : I → Set (EuclideanSpace ℝ (Fin n_p))

section ClosedLoopGuarantees

variable {I : Type*} {n_p : ℕ}

/-- Active safe-set trajectory `𝒮_i(t)` induced along `exec` by `activeSafeSet`. -/
noncomputable def ClosedLoopTrajectory.safeSet {E : MultiAgentEnsemble I n_p}
    (exec : ClosedLoopTrajectory E) : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)) :=
  activeSafeSet E exec.sense exec.initSafeSet exec.state

/-- Definitional identity for `ClosedLoopTrajectory.safeSet`. -/
theorem ClosedLoopTrajectory.safeSet_def {E : MultiAgentEnsemble I n_p}
    (exec : ClosedLoopTrajectory E) :
    exec.safeSet = activeSafeSet E exec.sense exec.initSafeSet exec.state := by rfl

@[simp, grind =]
lemma ClosedLoopTrajectory.safeSet_eq {E : MultiAgentEnsemble I n_p}
    (exec : ClosedLoopTrajectory E) :
    exec.safeSet = activeSafeSet E exec.sense exec.initSafeSet exec.state := by rfl

/-- Closed-loop receding-horizon contingency MPC execution condition: every agent evolves under
exact dynamics, applies the shared first nominal/contingency input at each step, updates its
Lyapunov cost bound via `nextLyapunovBound`, and maintains local MPC feasibility at every step `t`.
-/
def IsClosedLoopMPCExecution (E : MultiAgentEnsemble I n_p)
    (exec : ClosedLoopTrajectory E) : Prop :=
  (∀ i, (E.agent i).IsExactTrajectory (fun t ↦ exec.state t i) (fun t ↦ exec.input t i)) ∧
    (∀ t i, exec.input t i = (exec.plan t i).nomInput ⟨0, E.nomHorizon_pos⟩) ∧
    (∀ t i, exec.lyapBound (t + 1) i =
      nextLyapunovBound (E.agent i) (E.costs i) (exec.state t i) (exec.input t i)
        (exec.plan t i).toContingencyPlan) ∧
    (∀ t i, IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
      (exec.state t i) (exec.safeSet t i) (exec.lyapBound t i) (exec.plan t i))

/-- Definitional identity for `IsClosedLoopMPCExecution`. -/
theorem isClosedLoopMPCExecution_def (E : MultiAgentEnsemble I n_p)
    (exec : ClosedLoopTrajectory E) :
    IsClosedLoopMPCExecution E exec =
      ((∀ i, (E.agent i).IsExactTrajectory (fun t ↦ exec.state t i) (fun t ↦ exec.input t i)) ∧
        (∀ t i, exec.input t i = (exec.plan t i).nomInput ⟨0, E.nomHorizon_pos⟩) ∧
        (∀ t i, exec.lyapBound (t + 1) i =
          nextLyapunovBound (E.agent i) (E.costs i) (exec.state t i) (exec.input t i)
            (exec.plan t i).toContingencyPlan) ∧
        (∀ t i, IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (exec.state t i) (exec.safeSet t i) (exec.lyapBound t i) (exec.plan t i))) := by rfl

@[simp, grind =]
lemma isClosedLoopMPCExecution_iff (E : MultiAgentEnsemble I n_p)
    (exec : ClosedLoopTrajectory E) :
    IsClosedLoopMPCExecution E exec ↔
      (∀ i, (E.agent i).IsExactTrajectory (fun t ↦ exec.state t i) (fun t ↦ exec.input t i)) ∧
        (∀ t i, exec.input t i = (exec.plan t i).nomInput ⟨0, E.nomHorizon_pos⟩) ∧
        (∀ t i, exec.lyapBound (t + 1) i =
          nextLyapunovBound (E.agent i) (E.costs i) (exec.state t i) (exec.input t i)
            (exec.plan t i).toContingencyPlan) ∧
        (∀ t i, IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (exec.state t i) (exec.safeSet t i) (exec.lyapBound t i) (exec.plan t i)) := by rfl

/-- Optimal closed-loop receding-horizon contingency MPC execution: `exec` satisfies
`IsClosedLoopMPCExecution` and each selected plan `exec.plan t i` globally minimizes
`localObjective` over all feasible local MPC plans at `(t, i)`. -/
def IsOptimalClosedLoopMPCExecution (E : MultiAgentEnsemble I n_p)
    (exec : ClosedLoopTrajectory E) : Prop :=
  IsClosedLoopMPCExecution E exec ∧
    ∀ t i, IsOptimalLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
      (exec.state t i) (exec.safeSet t i) (exec.lyapBound t i) (exec.plan t i)

/-- Definitional identity for `IsOptimalClosedLoopMPCExecution`. -/
theorem isOptimalClosedLoopMPCExecution_def (E : MultiAgentEnsemble I n_p)
    (exec : ClosedLoopTrajectory E) :
    IsOptimalClosedLoopMPCExecution E exec =
      (IsClosedLoopMPCExecution E exec ∧
        ∀ t i, IsOptimalLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (exec.state t i) (exec.safeSet t i) (exec.lyapBound t i) (exec.plan t i)) := by rfl

@[simp, grind =]
lemma isOptimalClosedLoopMPCExecution_iff (E : MultiAgentEnsemble I n_p)
    (exec : ClosedLoopTrajectory E) :
    IsOptimalClosedLoopMPCExecution E exec ↔
      IsClosedLoopMPCExecution E exec ∧
        ∀ t i, IsOptimalLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (exec.state t i) (exec.safeSet t i) (exec.lyapBound t i) (exec.plan t i) := by rfl

/-- Every optimal closed-loop MPC execution is a valid closed-loop MPC execution. -/
theorem IsOptimalClosedLoopMPCExecution.isClosedLoopMPCExecution
    {E : MultiAgentEnsemble I n_p} {exec : ClosedLoopTrajectory E}
    (h : IsOptimalClosedLoopMPCExecution E exec) : IsClosedLoopMPCExecution E exec := h.1

/-- One-step recursive feasibility: under exact dynamics, initial feasibility and safe-set
separation, sensing completeness, and zero origin contingency stage cost, feasibility of agent `i`'s
local MPC problem at time `t` implies feasibility at time `t + 1` under the applied shared first
input and recursive Lyapunov bound update. -/
theorem recursive_feasibility_step (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.inputDim i))) (jHat : ℕ → I → ℝ) {jHat₀ : I → ℝ}
    (hExact : ∀ i, (E.agent i).IsExactTrajectory (fun s ↦ x s i) (fun s ↦ u s i))
    (hInit : HasInitialFeasibilityAndSeparation E S₀ (x 0) jHat₀)
    (hSense : HasSensingCompleteness E G x) (hZero : ∀ i, (E.costs i).HasZeroOriginStageCost)
    {t : ℕ} {i : I}
    {plan_t : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon}
    (hFeas : IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
      (x t i) (activeSafeSet E G S₀ x t i) (jHat t i) plan_t)
    (hu : u t i = plan_t.nomInput ⟨0, E.nomHorizon_pos⟩)
    (hjHat : jHat (t + 1) i =
      nextLyapunovBound (E.agent i) (E.costs i) (x t i) (u t i) plan_t.toContingencyPlan) :
    ∃ plan_next : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
      IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
        (x (t + 1) i) (activeSafeSet E G S₀ x (t + 1) i) (jHat (t + 1) i) plan_next := by
  refine ⟨shiftedMPCPlan E.nomHorizon plan_t.toContingencyPlan, ?_⟩
  have hxNext :
      x (t + 1) i = (E.agent i).dynamics (x t i) (plan_t.nomInput ⟨0, E.nomHorizon_pos⟩) := by
    rw [← hu]; exact (DiscreteAgent.isExactTrajectory_iff (E.agent i) _ _).mp (hExact i) t
  rw [hjHat, hu]
  refine isFeasibleLocalMPC_shiftedMPCPlan E.nomHorizon_pos E.contHorizon_pos (hZero i) hFeas
    hxNext fun B hBGen hBS ↦ ?_
  have hBGen' : B ⊆ generatedSafeSet E (x (t + 1)) i := by rwa [generatedSafeSet_apply]
  exact subset_activeSafeSet_succ E G S₀ x
    ((hasInitialFeasibilityAndSeparation_iff E S₀ (x 0) jHat₀).mp hInit).2 hSense hBGen' hBS

/-- All-time recursive feasibility along any receding-horizon trajectory that applies the shared
first input and updates `nextLyapunovBound` from a feasible (for instance optimal) local MPC plan
whenever the local MPC problem is feasible. -/
theorem recursive_feasibility (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.inputDim i))) (jHat : ℕ → I → ℝ)
    (hExact : ∀ i, (E.agent i).IsExactTrajectory (fun s ↦ x s i) (fun s ↦ u s i))
    (hInit : HasInitialFeasibilityAndSeparation E S₀ (x 0) (jHat 0))
    (hSense : HasSensingCompleteness E G x) (hZero : ∀ i, (E.costs i).HasZeroOriginStageCost)
    (hStep : ∀ t i,
      (∃ p : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
        IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (x t i) (activeSafeSet E G S₀ x t i) (jHat t i) p) →
      ∃ p : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
        IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (x t i) (activeSafeSet E G S₀ x t i) (jHat t i) p ∧
        u t i = p.nomInput ⟨0, E.nomHorizon_pos⟩ ∧
        jHat (t + 1) i =
          nextLyapunovBound (E.agent i) (E.costs i) (x t i) (u t i) p.toContingencyPlan) :
    ∀ t i,
      ∃ plan_t : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
        IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (x t i) (activeSafeSet E G S₀ x t i) (jHat t i) plan_t := by
  intro t; induction t with
  | zero =>
    intro i; rw [activeSafeSet_zero]
    exact ((hasInitialFeasibilityAndSeparation_iff E S₀ (x 0) (jHat 0)).mp hInit).1 i
  | succ t ih =>
    intro i; obtain ⟨plan_t, hFeas_t, hu_t, hjHat_t⟩ := hStep t i (ih i)
    exact recursive_feasibility_step E G S₀ x u jHat hExact hInit hSense hZero
      hFeas_t hu_t hjHat_t

/-- All-time closed-loop execution existence and recursive feasibility: from any feasible and
pairwise separated initial configuration `(S₀, x₀, jHat₀)` under zero origin contingency stage cost
and any irreflexive state-dependent sensing rule satisfying step sensing completeness, there exists
a complete `ClosedLoopTrajectory E` satisfying `IsClosedLoopMPCExecution` and
`HasSensingCompleteness` over all discrete times `t : ℕ`. -/
theorem exists_closedLoopMPCExecution (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (jHat₀ : I → ℝ)
    (neighFn : (∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) → I → Set I)
    (hInit : HasInitialFeasibilityAndSeparation E S₀ x₀ jHat₀)
    (hZero : ∀ i, (E.costs i).HasZeroOriginStageCost)
    (hNoSelf : ∀ xSnap i, i ∉ neighFn xSnap i)
    (hStepSense : ∀ xSnap, HasStepSensingCompleteness E (neighFn xSnap) xSnap) :
    ∃ exec : ClosedLoopTrajectory E,
      exec.state 0 = x₀ ∧ exec.initSafeSet = S₀ ∧ exec.lyapBound 0 = jHat₀ ∧
      (∀ t, exec.sense.neighbors t = neighFn (exec.state t)) ∧
      IsClosedLoopMPCExecution E exec ∧
      HasSensingCompleteness E exec.sense exec.state := by
  classical
  have hInitUnpack := (hasInitialFeasibilityAndSeparation_iff E S₀ x₀ jHat₀).mp hInit
  let planSeq :
      ℕ → ∀ i, ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon :=
    Nat.rec (fun i ↦ Classical.choose (hInitUnpack.1 i))
      (fun _ prev i ↦ shiftedMPCPlan E.nomHorizon (prev i).toContingencyPlan)
  let inputSeq : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.inputDim i)) :=
    fun t i ↦ (planSeq t i).nomInput ⟨0, E.nomHorizon_pos⟩
  let stateSeq : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)) :=
    Nat.rec x₀ (fun t xCur i ↦ (E.agent i).dynamics (xCur i) (inputSeq t i))
  let lyapSeq : ℕ → I → ℝ :=
    Nat.rec jHat₀ (fun t _ i ↦
      nextLyapunovBound (E.agent i) (E.costs i) (stateSeq t i) (inputSeq t i)
        (planSeq t i).toContingencyPlan)
  let G : SensingGraph I :=
    { neighbors := fun t ↦ neighFn (stateSeq t), not_mem_self := fun t i ↦ hNoSelf (stateSeq t) i }
  let exec : ClosedLoopTrajectory E :=
    { state := stateSeq, input := inputSeq, lyapBound := lyapSeq,
      plan := planSeq, sense := G, initSafeSet := S₀ }
  have hSense : HasSensingCompleteness E G stateSeq :=
    (hasSensingCompleteness_iff_forall_step E G stateSeq).mpr fun t ↦ hStepSense (stateSeq t)
  have hExact :
      ∀ i, (E.agent i).IsExactTrajectory (fun t ↦ stateSeq t i) (fun t ↦ inputSeq t i) :=
    fun i ↦ (DiscreteAgent.isExactTrajectory_iff (E.agent i) _ _).mpr fun _ ↦ rfl
  have hFeasAll :
      ∀ t i, IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
        (stateSeq t i) (activeSafeSet E G S₀ stateSeq t i) (lyapSeq t i) (planSeq t i) := by
    intro t; induction t with
    | zero => intro i; rw [activeSafeSet_zero]; exact Classical.choose_spec (hInitUnpack.1 i)
    | succ t ih =>
      intro i
      refine isFeasibleLocalMPC_shiftedMPCPlan E.nomHorizon_pos E.contHorizon_pos (hZero i) (ih i)
        rfl fun B hBGen hBS ↦ ?_
      have hBGen' : B ⊆ generatedSafeSet E (stateSeq (t + 1)) i := by rwa [generatedSafeSet_apply]
      exact subset_activeSafeSet_succ E G S₀ stateSeq hInitUnpack.2 hSense hBGen' hBS
  refine ⟨exec, rfl, rfl, rfl, fun _ ↦ rfl, ?_, hSense⟩
  rw [isClosedLoopMPCExecution_iff]
  exact ⟨hExact, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hFeasAll⟩

/-- Finite-range sensing specialization of `exists_closedLoopMPCExecution`: when `Rmax` uniformly
bounds the spatial radius of every agent's safe-set generator and `2 * Rmax ≤ Rsense`, there exists
a complete closed-loop MPC execution under `rangeSensingGraph E exec.state Rsense`. -/
theorem exists_closedLoopMPCExecution_rangeSensing (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (jHat₀ : I → ℝ) {Rmax Rsense : ℝ}
    (hInit : HasInitialFeasibilityAndSeparation E S₀ x₀ jHat₀)
    (hZero : ∀ i, (E.costs i).HasZeroOriginStageCost)
    (hRad : ∀ i, (E.safeGen i).HasRadiusBound (E.agent i).posMap Rmax)
    (hRsense : 2 * Rmax ≤ Rsense) :
    ∃ exec : ClosedLoopTrajectory E,
      exec.state 0 = x₀ ∧ exec.initSafeSet = S₀ ∧ exec.lyapBound 0 = jHat₀ ∧
      exec.sense = rangeSensingGraph E exec.state Rsense ∧
      IsClosedLoopMPCExecution E exec ∧
      HasSensingCompleteness E exec.sense exec.state := by
  let neighFn : (∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) → I → Set I := fun xSnap i ↦
    {j | j ≠ i ∧ dist ((E.agent i).posMap (xSnap i)) ((E.agent j).posMap (xSnap j)) ≤ Rsense}
  have hStepSense : ∀ xSnap, HasStepSensingCompleteness E (neighFn xSnap) xSnap := by
    intro xSnap; rw [hasStepSensingCompleteness_iff]; intro i j hij hOv
    rw [generatedSafeSet_apply, generatedSafeSet_apply] at hOv
    have hdist : dist ((E.agent i).posMap (xSnap i)) ((E.agent j).posMap (xSnap j)) ≤ Rsense :=
      (SafeSetGenerator.dist_le_two_mul_of_inter_nonempty (hRad i) (hRad j) hOv).trans hRsense
    exact ⟨⟨hij.symm, hdist⟩, ⟨hij, by rwa [dist_comm]⟩⟩
  obtain ⟨exec, hx0, hS0, hj0, hNeigh, hExec, hSense⟩ :=
    exists_closedLoopMPCExecution E S₀ x₀ jHat₀ neighFn hInit hZero (fun _ _ h ↦ h.1 rfl) hStepSense
  refine ⟨exec, hx0, hS0, hj0, ?_, hExec, hSense⟩
  ext t i j; rw [hNeigh t, mem_rangeSensingGraph_neighbors_iff]; rfl

/-- One-step recursive feasibility for the uninitialized `t = 0` update `literalActiveSafeSet` when
initial generated safe sets `𝒢_i(0)` and `𝒢_j(0)` are pairwise disjoint for `i ≠ j`. -/
theorem literal_recursive_feasibility_step (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.inputDim i))) (jHat : ℕ → I → ℝ) {jHat₀ : I → ℝ}
    (hExact : ∀ i, (E.agent i).IsExactTrajectory (fun s ↦ x s i) (fun s ↦ u s i))
    (hInit : HasInitialFeasibilityAndSeparation E S₀ (x 0) jHat₀)
    (hDisj₀ : ∀ a b, a ≠ b → Disjoint (generatedSafeSet E (x 0) a) (generatedSafeSet E (x 0) b))
    (hSense : HasSensingCompleteness E G x) (hZero : ∀ i, (E.costs i).HasZeroOriginStageCost)
    {t : ℕ} {i : I}
    {plan_t : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon}
    (hFeas : IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
      (x t i) (literalActiveSafeSet E G S₀ x t i) (jHat t i) plan_t)
    (hu : u t i = plan_t.nomInput ⟨0, E.nomHorizon_pos⟩)
    (hjHat : jHat (t + 1) i =
      nextLyapunovBound (E.agent i) (E.costs i) (x t i) (u t i) plan_t.toContingencyPlan) :
    ∃ plan_next : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
      IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
        (x (t + 1) i) (literalActiveSafeSet E G S₀ x (t + 1) i) (jHat (t + 1) i) plan_next := by
  have heq_t := activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint E G S₀ x hDisj₀ t i
  have heq_succ :=
    activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint E G S₀ x hDisj₀ (t + 1) i
  rw [← heq_t] at hFeas; rw [← heq_succ]
  exact recursive_feasibility_step E G S₀ x u jHat hExact hInit hSense hZero hFeas hu hjHat

/-- All-time closed-loop collision avoidance: along any valid closed-loop MPC execution satisfying
initial feasibility and separation and sensing completeness, distinct agents have pairwise disjoint
physical body balls at every discrete time `t : ℕ`. -/
theorem collision_avoidance (E : MultiAgentEnsemble I n_p) (exec : ClosedLoopTrajectory E)
    (hExec : IsClosedLoopMPCExecution E exec)
    (hInit : HasInitialFeasibilityAndSeparation E exec.initSafeSet (exec.state 0)
      (exec.lyapBound 0))
    (hSense : HasSensingCompleteness E exec.sense exec.state) (t : ℕ) {i j : I} (hij : i ≠ j) :
    Disjoint ((E.agent i).bodyBall (exec.state t i)) ((E.agent j).bodyBall (exec.state t j)) := by
  have hFeas := ((isClosedLoopMPCExecution_iff E exec).mp hExec).2.2.2
  have hSub_i : (E.agent i).bodyBall (exec.state t i) ⊆ exec.safeSet t i := by
    rw [DiscreteAgent.bodyBall_apply]; exact bodyBall_subset_of_isFeasibleLocalMPC (hFeas t i)
  have hSub_j : (E.agent j).bodyBall (exec.state t j) ⊆ exec.safeSet t j := by
    rw [DiscreteAgent.bodyBall_apply]; exact bodyBall_subset_of_isFeasibleLocalMPC (hFeas t j)
  exact DiscreteAgent.disjoint_bodyBall_of_disjoint hSub_i hSub_j
    ((safe_set_containment_and_separation E exec.sense exec.initSafeSet exec.state
      (exec.lyapBound 0) hInit hSense t).2 i j hij)

/-- Strict center-to-center clearance along any closed-loop MPC execution: for all `t : ℕ` and
`i ≠ j`, the Euclidean distance between agent positions strictly exceeds the sum of their body
radii. -/
theorem collision_avoidance_dist_gt (E : MultiAgentEnsemble I n_p) (exec : ClosedLoopTrajectory E)
    (hExec : IsClosedLoopMPCExecution E exec)
    (hInit : HasInitialFeasibilityAndSeparation E exec.initSafeSet (exec.state 0)
      (exec.lyapBound 0))
    (hSense : HasSensingCompleteness E exec.sense exec.state) (t : ℕ) {i j : I} (hij : i ≠ j) :
    (E.agent i).bodyRadius + (E.agent j).bodyRadius <
      dist ((E.agent i).pos (exec.state t i)) ((E.agent j).pos (exec.state t j)) := by
  rw [DiscreteAgent.pos_apply, DiscreteAgent.pos_apply]
  exact DiscreteAgent.add_bodyRadius_lt_dist_of_disjoint_bodyBall
    (collision_avoidance E exec hExec hInit hSense t hij)

/-- Standalone trajectory collision avoidance deduced directly from recursive feasibility without
assuming pre-certified all-time MPC feasibility: under exact dynamics, initial feasibility and
separation, sensing completeness, zero origin contingency stage cost, and closed-loop application of
shared first inputs and Lyapunov bound updates whenever the local MPC problem is feasible, all
distinct agents remain collision-free for all `t : ℕ`. -/
theorem collision_avoidance_of_recursive_feasibility (E : MultiAgentEnsemble I n_p)
    (G : SensingGraph I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.inputDim i))) (jHat : ℕ → I → ℝ)
    (hExact : ∀ i, (E.agent i).IsExactTrajectory (fun s ↦ x s i) (fun s ↦ u s i))
    (hInit : HasInitialFeasibilityAndSeparation E S₀ (x 0) (jHat 0))
    (hSense : HasSensingCompleteness E G x) (hZero : ∀ i, (E.costs i).HasZeroOriginStageCost)
    (hStep : ∀ t i,
      (∃ p : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
        IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (x t i) (activeSafeSet E G S₀ x t i) (jHat t i) p) →
      ∃ p : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
        IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (x t i) (activeSafeSet E G S₀ x t i) (jHat t i) p ∧
        u t i = p.nomInput ⟨0, E.nomHorizon_pos⟩ ∧
        jHat (t + 1) i =
          nextLyapunovBound (E.agent i) (E.costs i) (x t i) (u t i) p.toContingencyPlan) :
    ∀ t i j, i ≠ j →
      Disjoint ((E.agent i).bodyBall (x t i)) ((E.agent j).bodyBall (x t j)) := by
  have hRec := recursive_feasibility E G S₀ x u jHat hExact hInit hSense hZero hStep
  intro t i j hij
  obtain ⟨_, hFeas_i⟩ := hRec t i
  obtain ⟨_, hFeas_j⟩ := hRec t j
  have hSub_i : (E.agent i).bodyBall (x t i) ⊆ activeSafeSet E G S₀ x t i := by
    rw [DiscreteAgent.bodyBall_apply]; exact bodyBall_subset_of_isFeasibleLocalMPC hFeas_i
  have hSub_j : (E.agent j).bodyBall (x t j) ⊆ activeSafeSet E G S₀ x t j := by
    rw [DiscreteAgent.bodyBall_apply]; exact bodyBall_subset_of_isFeasibleLocalMPC hFeas_j
  exact DiscreteAgent.disjoint_bodyBall_of_disjoint hSub_i hSub_j
    ((safe_set_containment_and_separation E G S₀ x (jHat 0) hInit hSense t).2 i j hij)

end ClosedLoopGuarantees

/-! ### Plug-and-Play Join and Leave Operation -/

section PlugAndPlay

variable {I : Type*} {n_p : ℕ}

/-- Active-set sensing completeness for plug-and-play operation over a time-varying set of active
agents `active : ℕ → Set I`: sensing neighborhoods contain only distinct currently active agents,
and any distinct active pair with overlapping generated safe sets mutually detects each other. -/
def HasActiveSensingCompleteness (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) : Prop :=
  (∀ t i, G.neighbors t i ⊆ active t \ {i}) ∧
    ∀ t, ∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
      (generatedSafeSet E (x t) i ∩ generatedSafeSet E (x t) j).Nonempty →
        j ∈ G.neighbors t i ∧ i ∈ G.neighbors t j

/-- Definitional identity for `HasActiveSensingCompleteness`. -/
theorem hasActiveSensingCompleteness_def (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasActiveSensingCompleteness E G active x =
      ((∀ t i, G.neighbors t i ⊆ active t \ {i}) ∧
        ∀ t, ∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
          (generatedSafeSet E (x t) i ∩ generatedSafeSet E (x t) j).Nonempty →
            j ∈ G.neighbors t i ∧ i ∈ G.neighbors t j) := by rfl

@[simp, grind =]
lemma hasActiveSensingCompleteness_iff (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasActiveSensingCompleteness E G active x ↔
      (∀ t i, G.neighbors t i ⊆ active t \ {i}) ∧
        ∀ t, ∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
          (generatedSafeSet E (x t) i ∩ generatedSafeSet E (x t) j).Nonempty →
            j ∈ G.neighbors t i ∧ i ∈ G.neighbors t j := by rfl

/-- One-step plug-and-play pairwise memory transition from `activePrev` to `activeNext`:
continuing agents update against continuing sensed neighbors via `stepPairMemory` and initialize
new separators or local bootstrap restrictions (using their locally updated continuing active safe
set) against newly joining sensed neighbors, while newly joining agents initialize pairwise memory
from their joining safe set `SJoinNext` via `initPairMemory`. -/
noncomputable def pnpStepPairMemory (E : MultiAgentEnsemble I n_p)
    (activePrev activeNext : Set I) (memCur : I → I → PairMemory n_p)
    (SJoinNext : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) (i j : I) : PairMemory n_p := by
  classical
  let contMem := stepPairMemory E memCur xPrev xNext (fun a ↦ activePrev ∩ neighNext a)
  exact if i ∈ activeNext then
    if i ∈ activePrev then
      if j ∈ neighNext i then
        if j ∈ activePrev then contMem i j
        else if Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) then
          .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j))
        else .boot (stepActiveSafeSet E contMem xNext (fun a ↦ activePrev ∩ neighNext a) i)
      else .none
    else initPairMemory E SJoinNext xNext neighNext i j
  else .none

/-- Definitional unfolding of `pnpStepPairMemory`. -/
theorem pnpStepPairMemory_def (E : MultiAgentEnsemble I n_p)
    (activePrev activeNext : Set I) (memCur : I → I → PairMemory n_p)
    (SJoinNext : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) (i j : I) :
    pnpStepPairMemory E activePrev activeNext memCur SJoinNext xPrev xNext neighNext i j = by
      classical
      let contMem := stepPairMemory E memCur xPrev xNext (fun a ↦ activePrev ∩ neighNext a)
      exact if i ∈ activeNext then
        if i ∈ activePrev then
          if j ∈ neighNext i then
            if j ∈ activePrev then contMem i j
            else if Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) then
              .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j))
            else .boot (stepActiveSafeSet E contMem xNext (fun a ↦ activePrev ∩ neighNext a) i)
          else .none
        else initPairMemory E SJoinNext xNext neighNext i j
      else .none := by rfl

private lemma pnpStepPairMemory_cont_cont (E : MultiAgentEnsemble I n_p)
    {activePrev activeNext : Set I} (memCur : I → I → PairMemory n_p)
    (SJoinNext : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neighNext : I → Set I)
    {i j : I} (hiNext : i ∈ activeNext) (hiPrev : i ∈ activePrev)
    (hjIn : j ∈ neighNext i) (hjPrev : j ∈ activePrev) :
    pnpStepPairMemory E activePrev activeNext memCur SJoinNext xPrev xNext neighNext i j =
      stepPairMemory E memCur xPrev xNext (fun a ↦ activePrev ∩ neighNext a) i j := by
  rw [pnpStepPairMemory_def]; simp only [hiNext, hiPrev, hjIn, hjPrev, ↓reduceIte]

private lemma pnpStepPairMemory_cont_join_not_disj (E : MultiAgentEnsemble I n_p)
    {activePrev activeNext : Set I} (memCur : I → I → PairMemory n_p)
    (SJoinNext : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neighNext : I → Set I)
    {i j : I} (hiNext : i ∈ activeNext) (hiPrev : i ∈ activePrev)
    (hjIn : j ∈ neighNext i) (hjPrev : j ∉ activePrev)
    (hNotDisj : ¬ Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j)) :
    pnpStepPairMemory E activePrev activeNext memCur SJoinNext xPrev xNext neighNext i j =
      .boot (stepActiveSafeSet E
        (stepPairMemory E memCur xPrev xNext (fun a ↦ activePrev ∩ neighNext a))
        xNext (fun a ↦ activePrev ∩ neighNext a) i) := by
  rw [pnpStepPairMemory_def]; simp only [hiNext, hiPrev, hjIn, hjPrev, hNotDisj, ↓reduceIte]

/-- Trajectory plug-and-play pairwise memory folded causally via `pnpStepPairMemory`. -/
noncomputable def pnpPairMemory (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) : ℕ → I → I → PairMemory n_p
  | 0 => initPairMemory E S₀ (x 0) (G.neighbors 0)
  | t + 1 => pnpStepPairMemory E (active t) (active (t + 1))
      (pnpPairMemory E G active S₀ SJoin x t) (SJoin (t + 1))
      (x t) (x (t + 1)) (G.neighbors (t + 1))

@[simp, grind =]
lemma pnpPairMemory_zero (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    pnpPairMemory E G active S₀ SJoin x 0 = initPairMemory E S₀ (x 0) (G.neighbors 0) := by rfl

@[simp, grind =]
lemma pnpPairMemory_succ (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) :
    pnpPairMemory E G active S₀ SJoin x (t + 1) = pnpStepPairMemory E (active t) (active (t + 1))
      (pnpPairMemory E G active S₀ SJoin x t) (SJoin (t + 1))
      (x t) (x (t + 1)) (G.neighbors (t + 1)) := by rfl

/-- Trajectory plug-and-play active safe sets: `S₀` at `t = 0`, updated via `stepActiveSafeSet` for
continuing agents `i ∈ active t ∩ active (t + 1)` and initialized to `SJoin (t + 1) i` for newly
joining agents `i ∈ active (t + 1) \ active t` (and `∅` outside `active (t + 1)`). -/
noncomputable def pnpActiveSafeSet (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    ℕ → I → Set (EuclideanSpace ℝ (Fin n_p))
  | 0 => S₀
  | t + 1 => fun i ↦ by
    classical
    exact if i ∈ active (t + 1) then
      if i ∈ active t then
        stepActiveSafeSet E (pnpPairMemory E G active S₀ SJoin x (t + 1))
          (x (t + 1)) (G.neighbors (t + 1)) i
      else SJoin (t + 1) i
    else ∅

@[simp, grind =]
lemma pnpActiveSafeSet_zero (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    pnpActiveSafeSet E G active S₀ SJoin x 0 = S₀ := by rfl

/-- Step evaluation of `pnpActiveSafeSet` at `t + 1`. -/
theorem pnpActiveSafeSet_succ_apply (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) (i : I) :
    pnpActiveSafeSet E G active S₀ SJoin x (t + 1) i = by
      classical
      exact if i ∈ active (t + 1) then
        if i ∈ active t then
          stepActiveSafeSet E (pnpPairMemory E G active S₀ SJoin x (t + 1))
            (x (t + 1)) (G.neighbors (t + 1)) i
        else SJoin (t + 1) i
      else ∅ := by rfl

/-- When all agents remain permanently active (`active = fun _ ↦ Set.univ`), `pnpActiveSafeSet`
coincides identically with `activeSafeSet` at every step `t : ℕ`. -/
theorem pnpActiveSafeSet_univ (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p))) (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) (i : I) :
    pnpActiveSafeSet E G (fun _ ↦ Set.univ) S₀ SJoin x t i = activeSafeSet E G S₀ x t i := by
  have hmem : ∀ s a b,
      pnpPairMemory E G (fun _ ↦ Set.univ) S₀ SJoin x s a b = pairMemory E G S₀ x s a b := by
    intro s; induction s with
    | zero => intro a b; rw [pnpPairMemory_zero, pairMemory_zero]
    | succ s ih =>
      intro a b
      have hprev : pnpPairMemory E G (fun _ ↦ Set.univ) S₀ SJoin x s = pairMemory E G S₀ x s :=
        funext fun u ↦ funext fun v ↦ ih u v
      rw [pnpPairMemory_succ, pairMemory_succ, pnpStepPairMemory_def, hprev]
      have hcont : (fun u ↦ (Set.univ : Set I) ∩ G.neighbors (s + 1) u) = G.neighbors (s + 1) := by
        ext u v; simp
      by_cases hb : b ∈ G.neighbors (s + 1) a
      · simp only [Set.mem_univ, hb, ↓reduceIte, hcont]
      · simp only [Set.mem_univ, hb, stepPairMemory_def, ↓reduceIte]
  cases t with
  | zero => rw [pnpActiveSafeSet_zero, activeSafeSet_zero]
  | succ t =>
    have hmem_succ : pnpPairMemory E G (fun _ ↦ Set.univ) S₀ SJoin x (t + 1) =
        pairMemory E G S₀ x (t + 1) := funext fun a ↦ funext fun b ↦ hmem (t + 1) a b
    rw [pnpActiveSafeSet_succ_apply, activeSafeSet_succ, hmem_succ]
    simp only [Set.mem_univ, ↓reduceIte]

private lemma pnp_subset_newSeparator_left (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) {i j : I}
    (hDisj : Disjoint (generatedSafeSet E xSnap i) (generatedSafeSet E xSnap j)) :
    generatedSafeSet E xSnap i ⊆
      newSeparator (generatedSafeSet E xSnap i) (generatedSafeSet E xSnap j) := by
  rw [generatedSafeSet_apply, generatedSafeSet_apply] at hDisj ⊢
  exact subset_newSeparator_left
    ((E.safeGen i).nonempty_gen (xSnap i)) ((E.safeGen i).isCompact_gen (xSnap i))
    ((E.safeGen i).convex_gen (xSnap i)) ((E.safeGen j).nonempty_gen (xSnap j))
    ((E.safeGen j).isCompact_gen (xSnap j)) ((E.safeGen j).convex_gen (xSnap j)) hDisj

private lemma pnp_disjoint_newSeparator (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i j : I) :
    Disjoint (newSeparator (generatedSafeSet E xSnap i) (generatedSafeSet E xSnap j))
      (newSeparator (generatedSafeSet E xSnap j) (generatedSafeSet E xSnap i)) := by
  rw [generatedSafeSet_apply, generatedSafeSet_apply]
  exact disjoint_newSeparator
    ((E.safeGen i).nonempty_gen (xSnap i)) ((E.safeGen i).isCompact_gen (xSnap i))
    ((E.safeGen i).convex_gen (xSnap i)) ((E.safeGen j).nonempty_gen (xSnap j))
    ((E.safeGen j).isCompact_gen (xSnap j)) ((E.safeGen j).convex_gen (xSnap j))

private lemma stepActiveSafeSet_pnpStepPairMemory_eq_cont (E : MultiAgentEnsemble I n_p)
    {activePrev activeNext : Set I} (memCur : I → I → PairMemory n_p)
    (SJoinNext : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) {i : I} (hiNext : i ∈ activeNext) (hiPrev : i ∈ activePrev) :
    stepActiveSafeSet E
      (pnpStepPairMemory E activePrev activeNext memCur SJoinNext xPrev xNext neighNext)
      xNext neighNext i = stepActiveSafeSet E
        (stepPairMemory E memCur xPrev xNext (fun a ↦ activePrev ∩ neighNext a))
        xNext (fun a ↦ activePrev ∩ neighNext a) i := by
  ext p; constructor
  · intro hp; rw [mem_stepActiveSafeSet_iff] at hp ⊢
    refine ⟨hp.1, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨⟨⟨hjPrev, hjIn⟩, hOv⟩, H, hH⟩ :=
        ((mem_sepNeighbors_iff E).mp hj).imp_left (mem_overlappingNeighbors_iff E).mp
      have hmem_eq := pnpStepPairMemory_cont_cont E memCur SJoinNext xPrev xNext neighNext
        hiNext hiPrev hjIn hjPrev
      have hp' := hp.2.1 j ((mem_sepNeighbors_iff E).mpr
        ⟨(mem_overlappingNeighbors_iff E).mpr ⟨hjIn, hOv⟩, H, hmem_eq.trans hH⟩)
      rwa [hmem_eq] at hp'
    · obtain ⟨⟨⟨hjPrev, hjIn⟩, hOv⟩, B, hB⟩ :=
        ((mem_bootNeighbors_iff E).mp hj).imp_left (mem_overlappingNeighbors_iff E).mp
      have hmem_eq := pnpStepPairMemory_cont_cont E memCur SJoinNext xPrev xNext neighNext
        hiNext hiPrev hjIn hjPrev
      have hp' := hp.2.2 j ((mem_bootNeighbors_iff E).mpr
        ⟨(mem_overlappingNeighbors_iff E).mpr ⟨hjIn, hOv⟩, B, hmem_eq.trans hB⟩)
      rwa [hmem_eq] at hp'
  · intro hp; have hpSCont := hp; rw [mem_stepActiveSafeSet_iff] at hp ⊢
    refine ⟨hp.1, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨⟨hjIn, hOv⟩, H, hH⟩ :=
        ((mem_sepNeighbors_iff E).mp hj).imp_left (mem_overlappingNeighbors_iff E).mp
      by_cases hjPrev : j ∈ activePrev
      · have hmem_eq := pnpStepPairMemory_cont_cont E memCur SJoinNext xPrev xNext neighNext
          hiNext hiPrev hjIn hjPrev
        rw [hmem_eq]; exact hp.2.1 j ((mem_sepNeighbors_iff E).mpr
          ⟨(mem_overlappingNeighbors_iff E).mpr ⟨⟨hjPrev, hjIn⟩, hOv⟩, H, hmem_eq.symm.trans hH⟩)
      · rw [pnpStepPairMemory_cont_join_not_disj E memCur SJoinNext xPrev xNext neighNext
          hiNext hiPrev hjIn hjPrev (Set.not_disjoint_iff_nonempty_inter.mpr hOv)] at hH; cases hH
    · obtain ⟨⟨hjIn, hOv⟩, B, hB⟩ :=
        ((mem_bootNeighbors_iff E).mp hj).imp_left (mem_overlappingNeighbors_iff E).mp
      by_cases hjPrev : j ∈ activePrev
      · have hmem_eq := pnpStepPairMemory_cont_cont E memCur SJoinNext xPrev xNext neighNext
          hiNext hiPrev hjIn hjPrev
        rw [hmem_eq]; exact hp.2.2 j ((mem_bootNeighbors_iff E).mpr
          ⟨(mem_overlappingNeighbors_iff E).mpr ⟨⟨hjPrev, hjIn⟩, hOv⟩, B, hmem_eq.symm.trans hB⟩)
      · rw [pnpStepPairMemory_cont_join_not_disj E memCur SJoinNext xPrev xNext neighNext
          hiNext hiPrev hjIn hjPrev (Set.not_disjoint_iff_nonempty_inter.mpr hOv),
          PairMemory.storedSet_boot]; exact hpSCont

private lemma pnp_region_invariant (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (active : ℕ → Set I) (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hInit₀ : (∀ i ∈ active 0, S₀ i ⊆ generatedSafeSet E (x 0) i) ∧
      ∀ i ∈ active 0, ∀ j ∈ active 0, i ≠ j → Disjoint (S₀ i) (S₀ j))
    (hJoin : ∀ t, ∀ k ∈ active (t + 1) \ active t,
      SJoin (t + 1) k ⊆ generatedSafeSet E (x (t + 1)) k ∧
        ∀ j ∈ active (t + 1), j ≠ k →
          Disjoint (SJoin (t + 1) k) (pnpActiveSafeSet E G active S₀ SJoin x (t + 1) j))
    (hSense : HasActiveSensingCompleteness E G active x) (t : ℕ) :
    (∀ i ∈ active t, pnpActiveSafeSet E G active S₀ SJoin x t i ⊆ generatedSafeSet E (x t) i) ∧
      (∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
        pnpActiveSafeSet E G active S₀ SJoin x t i ⊆
          PairMemory.region E (x t) i (pnpPairMemory E G active S₀ SJoin x t i j)) ∧
      (∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
        Disjoint (PairMemory.region E (x t) i (pnpPairMemory E G active S₀ SJoin x t i j))
          (PairMemory.region E (x t) j (pnpPairMemory E G active S₀ SJoin x t j i))) ∧
      (∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
        Disjoint (pnpActiveSafeSet E G active S₀ SJoin x t i)
          (pnpActiveSafeSet E G active S₀ SJoin x t j)) := by
  classical
  have hSenseUnpack := (hasActiveSensingCompleteness_iff E G active x).mp hSense
  induction t with
  | zero =>
    refine ⟨fun i hi ↦ by rw [pnpActiveSafeSet_zero]; exact hInit₀.1 i hi, ?_, ?_,
      fun i hi j hj hij ↦ by rw [pnpActiveSafeSet_zero]; exact hInit₀.2 i hi j hj hij⟩
    · intro i hi j _ _; rw [pnpActiveSafeSet_zero, pnpPairMemory_zero, initPairMemory_def]
      by_cases hjIn : j ∈ G.neighbors 0 i
      · by_cases hDisj : Disjoint (generatedSafeSet E (x 0) i) (generatedSafeSet E (x 0) j)
        · simp only [hjIn, hDisj, ↓reduceIte, PairMemory.region_sep]
          exact (hInit₀.1 i hi).trans (pnp_subset_newSeparator_left E (x 0) hDisj)
        · simp only [hjIn, hDisj, ↓reduceIte, PairMemory.region_boot]; exact Set.Subset.rfl
      · simp only [hjIn, ↓reduceIte, PairMemory.region_none]; exact hInit₀.1 i hi
    · intro i hi j hj hij; rw [pnpPairMemory_zero]
      by_cases hDisj : Disjoint (generatedSafeSet E (x 0) i) (generatedSafeSet E (x 0) j)
      · have hsub : ∀ {a b : I},
            Disjoint (generatedSafeSet E (x 0) a) (generatedSafeSet E (x 0) b) →
              PairMemory.region E (x 0) a (initPairMemory E S₀ (x 0) (G.neighbors 0) a b) ⊆
                newSeparator (generatedSafeSet E (x 0) a) (generatedSafeSet E (x 0) b) := by
          intro a b hd; rw [initPairMemory_def]
          by_cases hb : b ∈ G.neighbors 0 a
          · simp only [hb, hd, ↓reduceIte, PairMemory.region_sep]; exact Set.Subset.rfl
          · simp only [hb, ↓reduceIte, PairMemory.region_none]
            exact pnp_subset_newSeparator_left E (x 0) hd
        exact Disjoint.mono (hsub hDisj) (hsub hDisj.symm) (pnp_disjoint_newSeparator E (x 0) i j)
      · obtain ⟨hjIn, hiIn⟩ := hSenseUnpack.2 0 i hi j hj hij
          (Set.not_disjoint_iff_nonempty_inter.mp hDisj)
        have hDisj_symm : ¬ Disjoint (generatedSafeSet E (x 0) j) (generatedSafeSet E (x 0) i) :=
          fun h ↦ hDisj h.symm
        rw [initPairMemory_def, initPairMemory_def]
        simp only [hjIn, hiIn, hDisj, hDisj_symm, ↓reduceIte, PairMemory.region_boot]
        exact hInit₀.2 i hi j hj hij
  | succ t ih =>
    have hGenNext : ∀ i ∈ active (t + 1),
        pnpActiveSafeSet E G active S₀ SJoin x (t + 1) i ⊆ generatedSafeSet E (x (t + 1)) i := by
      intro i hi; rw [pnpActiveSafeSet_succ_apply]
      by_cases hiPrev : i ∈ active t
      · simp only [hi, hiPrev, ↓reduceIte]
        exact stepActiveSafeSet_subset_generatedSafeSet E _ (x (t + 1)) (G.neighbors (t + 1)) i
      · simp only [hi, hiPrev, ↓reduceIte]; exact (hJoin t i ⟨hi, hiPrev⟩).1
    have hDisjBounds :
        ∀ {a b : I}, a ∈ active (t + 1) →
          Disjoint (generatedSafeSet E (x (t + 1)) a) (generatedSafeSet E (x (t + 1)) b) →
          generatedSafeSet E (x (t + 1)) a ⊆
              PairMemory.region E (x (t + 1)) a
                (pnpPairMemory E G active S₀ SJoin x (t + 1) a b) ∧
            PairMemory.region E (x (t + 1)) a
              (pnpPairMemory E G active S₀ SJoin x (t + 1) a b) ⊆
              newSeparator (generatedSafeSet E (x (t + 1)) a)
                (generatedSafeSet E (x (t + 1)) b) := by
      intro a b ha hDisj
      have hSepSub := pnp_subset_newSeparator_left E (x (t + 1)) hDisj
      rw [pnpPairMemory_succ, pnpStepPairMemory_def]
      by_cases haPrev : a ∈ active t
      · by_cases hbIn : b ∈ G.neighbors (t + 1) a
        · by_cases hbPrev : b ∈ active t
          · simp only [ha, haPrev, hbIn, hbPrev, ↓reduceIte]
            rw [stepPairMemory_def]
            simp only [Set.mem_inter_iff, hbPrev, hbIn, and_self, hDisj, ↓reduceIte,
              PairMemory.region_sep]
            exact ⟨hSepSub, Set.Subset.rfl⟩
          · simp only [ha, haPrev, hbIn, hbPrev, hDisj, ↓reduceIte, PairMemory.region_sep]
            exact ⟨hSepSub, Set.Subset.rfl⟩
        · simp only [ha, haPrev, hbIn, ↓reduceIte, PairMemory.region_none]
          exact ⟨Set.Subset.rfl, hSepSub⟩
      · simp only [ha, haPrev, ↓reduceIte]; rw [initPairMemory_def]
        by_cases hbIn : b ∈ G.neighbors (t + 1) a
        · simp only [hbIn, hDisj, ↓reduceIte, PairMemory.region_sep]
          exact ⟨hSepSub, Set.Subset.rfl⟩
        · simp only [hbIn, ↓reduceIte, PairMemory.region_none]; exact ⟨Set.Subset.rfl, hSepSub⟩
    have hRegWhenNotDisj :
        ∀ {a b : I}, a ∈ active (t + 1) → b ∈ G.neighbors (t + 1) a →
          ¬ Disjoint (generatedSafeSet E (x (t + 1)) a) (generatedSafeSet E (x (t + 1)) b) →
          PairMemory.region E (x (t + 1)) a
            (pnpPairMemory E G active S₀ SJoin x (t + 1) a b) =
            if a ∈ active t ∧ b ∈ active t then
              PairMemory.region E (x t) a (pnpPairMemory E G active S₀ SJoin x t a b)
            else pnpActiveSafeSet E G active S₀ SJoin x (t + 1) a := by
      intro a b ha hbIn hNotDisj
      by_cases haPrev : a ∈ active t
      · by_cases hbPrev : b ∈ active t
        · simp only [haPrev, hbPrev, and_self, ↓reduceIte]
          rw [pnpPairMemory_succ, pnpStepPairMemory_cont_cont E _ _ _ _ _ ha haPrev hbIn hbPrev,
            stepPairMemory_def]
          simp only [Set.mem_inter_iff, hbPrev, hbIn, and_self, hNotDisj, ↓reduceIte]
          cases pnpPairMemory E G active S₀ SJoin x t a b <;>
            simp only [PairMemory.region_none, PairMemory.region_sep, PairMemory.region_boot]
        · simp only [haPrev, hbPrev, and_false, ↓reduceIte]
          rw [pnpActiveSafeSet_succ_apply]; simp only [ha, haPrev, ↓reduceIte]
          rw [pnpPairMemory_succ, pnpStepPairMemory_cont_join_not_disj E _ _ _ _ _
            ha haPrev hbIn hbPrev hNotDisj, PairMemory.region_boot,
            stepActiveSafeSet_pnpStepPairMemory_eq_cont E _ _ _ _ _ ha haPrev]
      · simp only [haPrev, false_and, ↓reduceIte]
        rw [pnpActiveSafeSet_succ_apply, pnpPairMemory_succ, pnpStepPairMemory_def]
        simp only [ha, haPrev, ↓reduceIte]; rw [initPairMemory_def]
        simp only [hbIn, hNotDisj, ↓reduceIte, PairMemory.region_boot]
    have hSubRegNext :
        ∀ i ∈ active (t + 1), ∀ j ∈ active (t + 1), i ≠ j →
          pnpActiveSafeSet E G active S₀ SJoin x (t + 1) i ⊆
            PairMemory.region E (x (t + 1)) i
              (pnpPairMemory E G active S₀ SJoin x (t + 1) i j) := by
      intro i hi j hj hij
      by_cases hDisj :
          Disjoint (generatedSafeSet E (x (t + 1)) i) (generatedSafeSet E (x (t + 1)) j)
      · exact (hGenNext i hi).trans (hDisjBounds hi hDisj).1
      · have hOv := Set.not_disjoint_iff_nonempty_inter.mp hDisj
        obtain ⟨hjIn, _⟩ := hSenseUnpack.2 (t + 1) i hi j hj hij hOv
        by_cases hBoth : i ∈ active t ∧ j ∈ active t
        · obtain ⟨hiPrev, hjPrev⟩ := hBoth
          have hjOv := (mem_overlappingNeighbors_iff E).mpr ⟨hjIn, hOv⟩
          have hcases :
              (∃ H, pnpPairMemory E G active S₀ SJoin x (t + 1) i j = .sep H) ∨
                (∃ B, pnpPairMemory E G active S₀ SJoin x (t + 1) i j = .boot B) := by
            rw [pnpPairMemory_succ, pnpStepPairMemory_cont_cont E _ _ _ _ _
              hi hiPrev hjIn hjPrev, stepPairMemory_def]
            simp only [Set.mem_inter_iff, hjPrev, hjIn, and_self, hDisj, ↓reduceIte]
            cases pnpPairMemory E G active S₀ SJoin x t i j with
            | none => exact Or.inr ⟨_, rfl⟩
            | sep H => exact Or.inl ⟨H, rfl⟩
            | boot B => exact Or.inr ⟨B, rfl⟩
          rw [pnpActiveSafeSet_succ_apply]; simp only [hi, hiPrev, ↓reduceIte]
          intro p hp; rw [mem_stepActiveSafeSet_iff] at hp
          rcases hcases with ⟨H, hH⟩ | ⟨B, hB⟩
          · have hpH := hp.2.1 j ((mem_sepNeighbors_iff E).mpr ⟨hjOv, ⟨H, hH⟩⟩)
            simpa only [hH, PairMemory.storedSet_sep, PairMemory.region_sep] using hpH
          · have hpB := hp.2.2 j ((mem_bootNeighbors_iff E).mpr ⟨hjOv, ⟨B, hB⟩⟩)
            simpa only [hB, PairMemory.storedSet_boot, PairMemory.region_boot] using hpB
        · rw [hRegWhenNotDisj hi hjIn hDisj]; simp only [hBoth, ↓reduceIte]; exact Set.Subset.rfl
    have hDisjRegNext :
        ∀ i ∈ active (t + 1), ∀ j ∈ active (t + 1), i ≠ j →
          Disjoint
            (PairMemory.region E (x (t + 1)) i
              (pnpPairMemory E G active S₀ SJoin x (t + 1) i j))
            (PairMemory.region E (x (t + 1)) j
              (pnpPairMemory E G active S₀ SJoin x (t + 1) j i)) := by
      intro i hi j hj hij
      by_cases hDisj :
          Disjoint (generatedSafeSet E (x (t + 1)) i) (generatedSafeSet E (x (t + 1)) j)
      · exact Disjoint.mono (hDisjBounds hi hDisj).2 (hDisjBounds hj hDisj.symm).2
          (pnp_disjoint_newSeparator E (x (t + 1)) i j)
      · obtain ⟨hjIn, hiIn⟩ := hSenseUnpack.2 (t + 1) i hi j hj hij
          (Set.not_disjoint_iff_nonempty_inter.mp hDisj)
        have hDisj_symm :
            ¬ Disjoint (generatedSafeSet E (x (t + 1)) j) (generatedSafeSet E (x (t + 1)) i) :=
          fun h ↦ hDisj h.symm
        rw [hRegWhenNotDisj hi hjIn hDisj, hRegWhenNotDisj hj hiIn hDisj_symm]
        by_cases hiPrev : i ∈ active t
        · by_cases hjPrev : j ∈ active t
          · simp only [hiPrev, hjPrev, and_self, ↓reduceIte]
            exact ih.2.2.1 i hiPrev j hjPrev hij
          · simp only [hiPrev, hjPrev, and_false, false_and, ↓reduceIte]
            have hSNext_j : pnpActiveSafeSet E G active S₀ SJoin x (t + 1) j = SJoin (t + 1) j := by
              rw [pnpActiveSafeSet_succ_apply]; simp only [hj, hjPrev, ↓reduceIte]
            rw [hSNext_j]; exact ((hJoin t j ⟨hj, hjPrev⟩).2 i hi hij).symm
        · simp only [hiPrev, false_and, and_false, ↓reduceIte]
          have hSNext_i : pnpActiveSafeSet E G active S₀ SJoin x (t + 1) i = SJoin (t + 1) i := by
            rw [pnpActiveSafeSet_succ_apply]; simp only [hi, hiPrev, ↓reduceIte]
          rw [hSNext_i]; exact (hJoin t i ⟨hi, hiPrev⟩).2 j hj hij.symm
    exact ⟨hGenNext, hSubRegNext, hDisjRegNext, fun i hi j hj hij ↦
      Disjoint.mono (hSubRegNext i hi j hj hij) (hSubRegNext j hj i hi hij.symm)
        (hDisjRegNext i hi j hj hij)⟩

/-- Plug-and-play safe-set containment and pairwise separation across join and leave events: if
active agents at `t = 0` satisfy containment and pairwise separation, every newly joining agent
`k ∈ active (t + 1) \ active t` enters with `SJoin (t + 1) k ⊆ 𝒢_k(t + 1)` disjoint from the
step-`(t + 1)` active safe sets of all other active agents, and `HasActiveSensingCompleteness`
holds, then `pnpActiveSafeSet` remains contained in `𝒢_i(t)` and pairwise disjoint across all
active agents at every step `t : ℕ`. -/
theorem pnp_safe_set_containment_and_separation
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I) (active : ℕ → Set I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p))) (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hInit₀ : (∀ i ∈ active 0, S₀ i ⊆ generatedSafeSet E (x 0) i) ∧
      ∀ i ∈ active 0, ∀ j ∈ active 0, i ≠ j → Disjoint (S₀ i) (S₀ j))
    (hJoin : ∀ t, ∀ k ∈ active (t + 1) \ active t,
      SJoin (t + 1) k ⊆ generatedSafeSet E (x (t + 1)) k ∧ ∀ j ∈ active (t + 1), j ≠ k →
        Disjoint (SJoin (t + 1) k) (pnpActiveSafeSet E G active S₀ SJoin x (t + 1) j))
    (hSense : HasActiveSensingCompleteness E G active x) (t : ℕ) :
    (∀ i ∈ active t, pnpActiveSafeSet E G active S₀ SJoin x t i ⊆ generatedSafeSet E (x t) i) ∧
      ∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
        Disjoint (pnpActiveSafeSet E G active S₀ SJoin x t i)
          (pnpActiveSafeSet E G active S₀ SJoin x t j) := by
  have hInv := pnp_region_invariant E G active S₀ SJoin x hInit₀ hJoin hSense t
  exact ⟨hInv.1, hInv.2.2.2⟩

private lemma subset_pnpActiveSafeSet_succ_of_continuing
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I) (active : ℕ → Set I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p))) (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hInit₀ : (∀ i ∈ active 0, S₀ i ⊆ generatedSafeSet E (x 0) i) ∧
      ∀ i ∈ active 0, ∀ j ∈ active 0, i ≠ j → Disjoint (S₀ i) (S₀ j))
    (hJoin : ∀ t, ∀ k ∈ active (t + 1) \ active t,
      SJoin (t + 1) k ⊆ generatedSafeSet E (x (t + 1)) k ∧ ∀ j ∈ active (t + 1), j ≠ k →
        Disjoint (SJoin (t + 1) k) (pnpActiveSafeSet E G active S₀ SJoin x (t + 1) j))
    (hSense : HasActiveSensingCompleteness E G active x)
    {t : ℕ} {i : I} (hiPrev : i ∈ active t) (hiNext : i ∈ active (t + 1))
    {B : Set (EuclideanSpace ℝ (Fin n_p))} (hBGen : B ⊆ generatedSafeSet E (x (t + 1)) i)
    (hBS : B ⊆ pnpActiveSafeSet E G active S₀ SJoin x t i) :
    B ⊆ pnpActiveSafeSet E G active S₀ SJoin x (t + 1) i := by
  have hInv := pnp_region_invariant E G active S₀ SJoin x hInit₀ hJoin hSense t
  rw [pnpActiveSafeSet_succ_apply]; simp only [hiNext, hiPrev, ↓reduceIte]
  rw [pnpPairMemory_succ,
    stepActiveSafeSet_pnpStepPairMemory_eq_cont E (pnpPairMemory E G active S₀ SJoin x t)
      (SJoin (t + 1)) (x t) (x (t + 1)) (G.neighbors (t + 1)) hiNext hiPrev]
  have hStored : ∀ {j : I},
      j ∈ overlappingNeighbors E (active t ∩ G.neighbors (t + 1) i) (x (t + 1)) i →
      B ⊆ (stepPairMemory E (pnpPairMemory E G active S₀ SJoin x t) (x t) (x (t + 1))
        (fun a ↦ active t ∩ G.neighbors (t + 1) a) i j).storedSet := by
    intro j hj; obtain ⟨⟨hjPrev, hjIn⟩, hOv⟩ := (mem_overlappingNeighbors_iff E).mp hj
    have hstored_eq :
        (stepPairMemory E (pnpPairMemory E G active S₀ SJoin x t) (x t) (x (t + 1))
          (fun a ↦ active t ∩ G.neighbors (t + 1) a) i j).storedSet =
          PairMemory.region E (x t) i (pnpPairMemory E G active S₀ SJoin x t i j) := by
      rw [stepPairMemory_def]
      simp only [Set.mem_inter_iff, hjPrev, hjIn, and_self,
        Set.not_disjoint_iff_nonempty_inter.mpr hOv, ↓reduceIte]
      cases pnpPairMemory E G active S₀ SJoin x t i j <;>
        simp only [PairMemory.storedSet_boot, PairMemory.storedSet_sep, PairMemory.region_none,
          PairMemory.region_sep, PairMemory.region_boot]
    rw [hstored_eq]; exact hBS.trans (hInv.2.1 i hiPrev j hjPrev (G.ne_of_mem hjIn).symm)
  intro p hp; rw [mem_stepActiveSafeSet_iff]
  exact ⟨hBGen hp, fun j hj ↦ hStored ((mem_sepNeighbors_iff E).mp hj).1 hp,
    fun j hj ↦ hStored ((mem_bootNeighbors_iff E).mp hj).1 hp⟩

/-- Plug-and-play recursive feasibility and collision avoidance under join and leave events: when
initial active agents are feasible and separated, joining agents enter with feasible local MPC
problems and initial active safe sets contained in `𝒢_k(t + 1)` and disjoint from all active
agents, continuing agents evolve under exact dynamics applying shared first inputs and
`nextLyapunovBound`, zero origin contingency stage cost holds, and `HasActiveSensingCompleteness`
remains satisfied, then at every `t : ℕ` all active agents remain MPC-feasible and pairwise
collision-free. -/
theorem plug_and_play_recursive_feasibility_and_collision_avoidance
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I) (active : ℕ → Set I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p))) (SJoin : ℕ → I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (u : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.inputDim i))) (jHat : ℕ → I → ℝ)
    (hZero : ∀ i, (E.costs i).HasZeroOriginStageCost)
    (hSense : HasActiveSensingCompleteness E G active x)
    (hInit₀ : (∀ i ∈ active 0,
        ∃ p : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
          IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i) (x 0 i) (S₀ i) (jHat 0 i) p) ∧
      (∀ i ∈ active 0, S₀ i ⊆ generatedSafeSet E (x 0) i) ∧
      ∀ i ∈ active 0, ∀ j ∈ active 0, i ≠ j → Disjoint (S₀ i) (S₀ j))
    (hJoin : ∀ t, ∀ k ∈ active (t + 1) \ active t,
      SJoin (t + 1) k ⊆ generatedSafeSet E (x (t + 1)) k ∧
      (∀ j ∈ active (t + 1), j ≠ k →
        Disjoint (SJoin (t + 1) k) (pnpActiveSafeSet E G active S₀ SJoin x (t + 1) j)) ∧
      ∃ p : ContingencyMPCPlan (E.stateDim k) (E.inputDim k) E.nomHorizon E.contHorizon,
        IsFeasibleLocalMPC (E.agent k) (E.safeGen k) (E.costs k)
          (x (t + 1) k) (SJoin (t + 1) k) (jHat (t + 1) k) p)
    (hCont : ∀ t, ∀ i ∈ active t ∩ active (t + 1),
      x (t + 1) i = (E.agent i).dynamics (x t i) (u t i) ∧
      ((∃ p : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
          IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
            (x t i) (pnpActiveSafeSet E G active S₀ SJoin x t i) (jHat t i) p) →
        ∃ p : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
          IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
            (x t i) (pnpActiveSafeSet E G active S₀ SJoin x t i) (jHat t i) p ∧
          u t i = p.nomInput ⟨0, E.nomHorizon_pos⟩ ∧ jHat (t + 1) i =
            nextLyapunovBound (E.agent i) (E.costs i) (x t i) (u t i) p.toContingencyPlan)) :
    ∀ t, (∀ i ∈ active t,
        ∃ plan_t : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
          IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
            (x t i) (pnpActiveSafeSet E G active S₀ SJoin x t i) (jHat t i) plan_t) ∧
      ∀ i ∈ active t, ∀ j ∈ active t, i ≠ j →
        Disjoint ((E.agent i).bodyBall (x t i)) ((E.agent j).bodyBall (x t j)) := by
  have hJoinSafe := fun t k hk ↦ And.intro (hJoin t k hk).1 (hJoin t k hk).2.1
  have hInitSafe := And.intro hInit₀.2.1 hInit₀.2.2
  have hRec : ∀ t, ∀ i ∈ active t,
      ∃ plan_t : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
        IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i)
          (x t i) (pnpActiveSafeSet E G active S₀ SJoin x t i) (jHat t i) plan_t := by
    intro t; induction t with
    | zero => intro i hi; rw [pnpActiveSafeSet_zero]; exact hInit₀.1 i hi
    | succ t ih =>
      intro i hiNext; by_cases hiPrev : i ∈ active t
      · obtain ⟨hx_step, hStepLaw⟩ := hCont t i ⟨hiPrev, hiNext⟩
        obtain ⟨plan_t, hFeas_t, hu_t, hjHat_t⟩ := hStepLaw (ih i hiPrev)
        refine ⟨shiftedMPCPlan E.nomHorizon plan_t.toContingencyPlan, ?_⟩
        rw [hu_t] at hx_step hjHat_t; rw [hjHat_t]
        refine isFeasibleLocalMPC_shiftedMPCPlan E.nomHorizon_pos E.contHorizon_pos (hZero i)
          hFeas_t hx_step fun B hBGen hBS ↦ ?_
        have hBGen' : B ⊆ generatedSafeSet E (x (t + 1)) i := by rwa [generatedSafeSet_apply]
        exact subset_pnpActiveSafeSet_succ_of_continuing E G active S₀ SJoin x
          hInitSafe hJoinSafe hSense hiPrev hiNext hBGen' hBS
      · rw [pnpActiveSafeSet_succ_apply]; simp only [hiNext, hiPrev, ↓reduceIte]
        exact (hJoin t i ⟨hiNext, hiPrev⟩).2.2
  intro t; refine ⟨hRec t, fun i hi j hj hij ↦ ?_⟩
  obtain ⟨_, hFeas_i⟩ := hRec t i hi
  obtain ⟨_, hFeas_j⟩ := hRec t j hj
  have hSub_i : (E.agent i).bodyBall (x t i) ⊆ pnpActiveSafeSet E G active S₀ SJoin x t i := by
    rw [DiscreteAgent.bodyBall_apply]; exact bodyBall_subset_of_isFeasibleLocalMPC hFeas_i
  have hSub_j : (E.agent j).bodyBall (x t j) ⊆ pnpActiveSafeSet E G active S₀ SJoin x t j := by
    rw [DiscreteAgent.bodyBall_apply]; exact bodyBall_subset_of_isFeasibleLocalMPC hFeas_j
  exact DiscreteAgent.disjoint_bodyBall_of_disjoint hSub_i hSub_j
    ((pnp_safe_set_containment_and_separation E G active S₀ SJoin x
      hInitSafe hJoinSafe hSense t).2 i hi j hj hij)

end PlugAndPlay

/-! ### Lyapunov-Type Convergence -/

section LyapunovConvergence

variable {I : Type*} {n_p : ℕ}

/-- One-step contingency Lyapunov cost decrease along any closed-loop MPC execution: at every time
`t` and for every agent `i`, the realized contingency cost at `t + 1` drops by at least the stage
cost evaluated at `(x_i(t) - x̄_i^{\mathrm{c}}(t), u_i(t) - ū_i^{\mathrm{c}}(t))`. -/
theorem contingencyCost_succ_le {E : MultiAgentEnsemble I n_p} {exec : ClosedLoopTrajectory E}
    (hExec : IsClosedLoopMPCExecution E exec) (t : ℕ) (i : I) :
    contingencyCost (E.agent i) (E.costs i) (exec.plan (t + 1) i).toContingencyPlan ≤
      contingencyCost (E.agent i) (E.costs i) (exec.plan t i).toContingencyPlan -
        (E.costs i).contStageCost
          (exec.state t i - (exec.plan t i).termState)
          (exec.input t i - (exec.plan t i).termInput) := by
  obtain ⟨_, _, hLyap, hFeas⟩ := (isClosedLoopMPCExecution_iff E exec).mp hExec
  have hFeasSucc := (isFeasibleLocalMPC_def _ _ _ _ _ _ _).mp (hFeas (t + 1) i)
  have hCostLe :=
    ((isFeasibleContingencyPlan_def _ _ _ _ _ _ _).mp hFeasSucc.2.2.2.2).2.2.2.2.2.2.2
  rw [hLyap t i, nextLyapunovBound_def, ContingencyMPCPlan.toContingencyPlan_termState,
    ContingencyMPCPlan.toContingencyPlan_termInput] at hCostLe
  exact hCostLe

/-- Under nonnegative contingency costs, the recursive Lyapunov bound `t ↦ exec.lyapBound t i` is
monotone non-increasing (`Antitone`). -/
theorem antitone_lyapBound {E : MultiAgentEnsemble I n_p} {exec : ClosedLoopTrajectory E}
    (hExec : IsClosedLoopMPCExecution E exec) {i : I}
    (hNonneg : (E.costs i).HasNonnegContingencyCosts) :
    Antitone (fun t ↦ exec.lyapBound t i) := by
  obtain ⟨_, _, hLyap, hFeas⟩ := (isClosedLoopMPCExecution_iff E exec).mp hExec
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hFeasCur := (isFeasibleLocalMPC_def _ _ _ _ _ _ _).mp (hFeas t i)
  have hCostLe := ((isFeasibleContingencyPlan_def _ _ _ _ _ _ _).mp hFeasCur.2.2.2.2).2.2.2.2.2.2.2
  rw [hLyap t i]
  exact (nextLyapunovBound_le_contingencyCost (E.agent i) hNonneg
    (exec.state t i) (exec.input t i) (exec.plan t i).toContingencyPlan).trans hCostLe

/-- Finite-horizon telescoping bound on cumulative closed-loop contingency stage costs: for every
`T : ℕ`, the partial sum over `Finset.range T` is bounded above by the initial contingency cost at
`t = 0`. -/
theorem sum_contingencyStageCost_le {E : MultiAgentEnsemble I n_p} {exec : ClosedLoopTrajectory E}
    (hExec : IsClosedLoopMPCExecution E exec) {i : I}
    (hNonneg : (E.costs i).HasNonnegContingencyCosts) (T : ℕ) :
    (∑ t ∈ Finset.range T,
        (E.costs i).contStageCost
          (exec.state t i - (exec.plan t i).termState)
          (exec.input t i - (exec.plan t i).termInput)) ≤
      contingencyCost (E.agent i) (E.costs i) (exec.plan 0 i).toContingencyPlan := by
  have hTele :
      (∑ t ∈ Finset.range T,
          (E.costs i).contStageCost
            (exec.state t i - (exec.plan t i).termState)
            (exec.input t i - (exec.plan t i).termInput)) +
        contingencyCost (E.agent i) (E.costs i) (exec.plan T i).toContingencyPlan ≤
      contingencyCost (E.agent i) (E.costs i) (exec.plan 0 i).toContingencyPlan := by
    induction T with
    | zero => simp
    | succ T ih =>
      have hStep := contingencyCost_succ_le hExec T i; rw [Finset.sum_range_succ]; linarith
  linarith [contingencyCost_nonneg (E.agent i) hNonneg (exec.plan T i).toContingencyPlan]

/-- Summability of the closed-loop contingency stage costs over `t : ℕ` under nonnegative
contingency costs. -/
theorem summable_contingencyStageCost {E : MultiAgentEnsemble I n_p}
    {exec : ClosedLoopTrajectory E} (hExec : IsClosedLoopMPCExecution E exec) {i : I}
    (hNonneg : (E.costs i).HasNonnegContingencyCosts) :
    Summable (fun t ↦
      (E.costs i).contStageCost
        (exec.state t i - (exec.plan t i).termState)
        (exec.input t i - (exec.plan t i).termInput)) :=
  summable_of_sum_range_le
    (fun _ ↦ ((AgentCosts.hasNonnegContingencyCosts_iff (E.costs i)).mp hNonneg).1 _ _)
    (sum_contingencyStageCost_le hExec hNonneg)

/-- Asymptotic convergence of the closed-loop contingency stage cost to `0` as `t → ∞`. -/
theorem tendsto_contingencyStageCost_zero {E : MultiAgentEnsemble I n_p}
    {exec : ClosedLoopTrajectory E} (hExec : IsClosedLoopMPCExecution E exec) {i : I}
    (hNonneg : (E.costs i).HasNonnegContingencyCosts) :
    Filter.Tendsto
      (fun t ↦
        (E.costs i).contStageCost
          (exec.state t i - (exec.plan t i).termState)
          (exec.input t i - (exec.plan t i).termInput))
      Filter.atTop (nhds 0) :=
  (summable_contingencyStageCost hExec hNonneg).tendsto_atTop_zero

/-- Asymptotic convergence of state and input deviations from the planned terminal contingency
equilibrium to `0` under a quadratic lower bound `c * (‖dx‖ ^ 2 + ‖du‖ ^ 2) ≤ contStageCost dx du`
with `0 < c`. -/
theorem tendsto_state_and_input_offset_zero {E : MultiAgentEnsemble I n_p}
    {exec : ClosedLoopTrajectory E} (hExec : IsClosedLoopMPCExecution E exec) {i : I}
    (hNonneg : (E.costs i).HasNonnegContingencyCosts) {c : ℝ} (hc : 0 < c)
    (hQuad : ∀ dx du, c * (‖dx‖ ^ 2 + ‖du‖ ^ 2) ≤ (E.costs i).contStageCost dx du) :
    Filter.Tendsto (fun t ↦ ‖exec.state t i - (exec.plan t i).termState‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t ↦ ‖exec.input t i - (exec.plan t i).termInput‖)
        Filter.atTop (nhds 0) := by
  let stageFn : ℕ → ℝ := fun t ↦
    (E.costs i).contStageCost
      (exec.state t i - (exec.plan t i).termState) (exec.input t i - (exec.plan t i).termInput)
  have hScaledZero : Filter.Tendsto (fun t ↦ c⁻¹ * stageFn t) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_contingencyStageCost_zero hExec hNonneg).const_mul c⁻¹
  have hNormTendsto : ∀ (a : ℕ → ℝ), (∀ t, 0 ≤ a t) → (∀ t, c * (a t ^ 2) ≤ stageFn t) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a ha_nonneg ha_bound
    have hSqZero : Filter.Tendsto (fun t ↦ a t ^ 2) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScaledZero
        (fun t ↦ sq_nonneg (a t)) fun t ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (ha_bound t) (inv_pos.mpr hc).le
      rwa [inv_mul_cancel_left₀ hc.ne'] at hmul
    rw [Metric.tendsto_atTop] at hSqZero ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hSqZero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsq_lt : a n ^ 2 < ε ^ 2 := by
      have hd := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (a n))] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg n)]; nlinarith [ha_nonneg n]
  refine ⟨hNormTendsto _ (fun _ ↦ norm_nonneg _) fun t ↦ ?_,
    hNormTendsto _ (fun _ ↦ norm_nonneg _) fun t ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans (hQuad _ _)
    linarith [sq_nonneg ‖exec.input t i - (exec.plan t i).termInput‖]
  · refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans (hQuad _ _)
    linarith [sq_nonneg ‖exec.state t i - (exec.plan t i).termState‖]

end LyapunovConvergence

/-! ### Non-Degenerate Planar Multi-Agent Closed-Loop Execution Witness -/

section ClosedLoopBenchmark

private noncomputable def benchAxis (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, 0]

private lemma dist_benchAxis (a b : ℝ) : dist (benchAxis a) (benchAxis b) = |a - b| := by
  rw [dist_eq_norm]
  have hsq : ‖benchAxis a - benchAxis b‖ ^ 2 = |a - b| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, sq_abs]
    simp [benchAxis, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private def benchSign (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- Non-degenerate intended-domain witness for `ClosedLoopTrajectory`, `IsClosedLoopMPCExecution`,
`collision_avoidance`, and `tendsto_state_and_input_offset_zero` on two planar (`n_p = 2`) agents
over arbitrary positive horizons `Nn, Nc > 0` with overlapping radius-`2` generated safe sets,
active range sensing `1 ∈ exec.sense.neighbors 0 0`, collision clearance, and offset convergence. -/
theorem exists_planar_closedLoop_witness {Nn Nc : ℕ} (hNn : 0 < Nn) (hNc : 0 < Nc) :
    ∃ (E : MultiAgentEnsemble (Fin 2) 2) (exec : ClosedLoopTrajectory E),
      E.nomHorizon = Nn ∧ E.contHorizon = Nc ∧
      1 ∈ exec.sense.neighbors 0 0 ∧
      exec.sense = rangeSensingGraph E exec.state 4 ∧
      IsClosedLoopMPCExecution E exec ∧
      HasInitialFeasibilityAndSeparation E exec.initSafeSet (exec.state 0) (exec.lyapBound 0) ∧
      HasSensingCompleteness E exec.sense exec.state ∧
      (∀ t, Disjoint ((E.agent 0).bodyBall (exec.state t 0))
        ((E.agent 1).bodyBall (exec.state t 1))) ∧
      (∀ i, Filter.Tendsto (fun t ↦ ‖exec.state t i - (exec.plan t i).termState‖)
        Filter.atTop (nhds 0)) := by
  let agentFn : Fin 2 → DiscreteAgent 2 2 2 := fun i ↦
    { dynamics := fun z v ↦ z + v, posMap := LinearMap.id, stateSet := Set.univ,
      inputSet := Metric.closedBall 0 1, bodyRadius := 2 / 5, bodyRadius_pos := by norm_num,
      refState := benchAxis ((3 / 2) * benchSign i) }
  let genFn : Fin 2 → SafeSetGenerator 2 2 := fun _ ↦
    closedBallSafeSetGenerator LinearMap.id (fun _ ↦ 2) (fun _ ↦ by norm_num)
  let costFn : Fin 2 → AgentCosts 2 2 := fun _ ↦
    { nomStageCost := fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2, nomTermCost := fun x xRef ↦ ‖x - xRef‖ ^ 2,
      contStageCost := fun dx du ↦ ‖dx‖ ^ 2 + ‖du‖ ^ 2,
      contOffsetCost := fun xBar xRef ↦ ‖xBar - xRef‖ ^ 2, offsetWeight := 1 }
  let E : MultiAgentEnsemble (Fin 2) 2 :=
    { stateDim := fun _ ↦ 2, inputDim := fun _ ↦ 2, agent := agentFn, safeGen := genFn,
      costs := costFn, nomHorizon := Nn, contHorizon := Nc,
      nomHorizon_pos := hNn, contHorizon_pos := hNc }
  let x₀ : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (E.stateDim i)) := fun i ↦
    benchAxis ((3 / 2) * benchSign i)
  let S₀ : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.closedBall (x₀ i) 1
  let cplan₀ : Fin 2 → ContingencyPlan 2 2 Nc := fun i ↦
    { contState := fun _ ↦ x₀ i, contInput := fun _ ↦ 0, termState := x₀ i, termInput := 0 }
  let jHat₀ : Fin 2 → ℝ := fun i ↦ contingencyCost (E.agent i) (E.costs i) (cplan₀ i)
  have hInit : HasInitialFeasibilityAndSeparation E S₀ x₀ jHat₀ := by
    rw [hasInitialFeasibilityAndSeparation_iff, hasInitialSeparation_iff]
    refine ⟨fun i ↦ ⟨nominalCompletion Nn (cplan₀ i),
      isFeasibleLocalMPC_nominalCompletion Nn ?_⟩, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [isFeasibleContingencyPlan_def, DiscreteAgent.isAdmissibleSafeEquilibrium_iff]
      have hSubS₀ : Metric.closedBall (x₀ i) (2 / 5) ⊆ S₀ i :=
        Metric.closedBall_subset_closedBall (by norm_num)
      refine ⟨rfl, fun _ ↦ (add_zero _).symm,
        fun _ ↦ ⟨trivial, Metric.mem_closedBall_self zero_le_one⟩, fun _ ↦ hSubS₀, rfl,
        ⟨trivial, Metric.mem_closedBall_self zero_le_one, add_zero _, hSubS₀⟩,
        fun _ _ _ ↦ ?_, le_rfl⟩
      change Metric.closedBall (x₀ i) (2 / 5) ⊆ (genFn i).gen (x₀ i)
      rw [closedBallSafeSetGenerator_gen]; exact Metric.closedBall_subset_closedBall (by norm_num)
    · rw [generatedSafeSet_apply]; change S₀ i ⊆ (genFn i).gen (x₀ i)
      rw [closedBallSafeSetGenerator_gen]; exact Metric.closedBall_subset_closedBall (by norm_num)
    · rw [disjoint_closedBall_iff zero_le_one zero_le_one]
      change (1 : ℝ) + 1 < dist (benchAxis ((3 / 2) * benchSign i))
        (benchAxis ((3 / 2) * benchSign j))
      rw [dist_benchAxis]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact absurd rfl hij
      · simp [benchSign]; norm_num
      · simp [benchSign]; norm_num
      · exact absurd rfl hij
  have hZero : ∀ i, (E.costs i).HasZeroOriginStageCost := fun i ↦ by
    rw [AgentCosts.hasZeroOriginStageCost_iff]; simp [E, costFn]
  have hNonneg : ∀ i, (E.costs i).HasNonnegContingencyCosts := fun _ ↦ by
    rw [AgentCosts.hasNonnegContingencyCosts_iff]
    exact ⟨fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _), fun _ _ ↦ sq_nonneg _⟩
  have hRad : ∀ i, (E.safeGen i).HasRadiusBound (E.agent i).posMap 2 :=
    fun _ ↦ hasRadiusBound_closedBallSafeSetGenerator LinearMap.id (fun _ ↦ 2)
      (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
  obtain ⟨exec, hx0, hS0, hj0, hSenseEq, hExec, hSense⟩ :=
    exists_closedLoopMPCExecution_rangeSensing E S₀ x₀ jHat₀ (Rmax := 2) (Rsense := 4)
      hInit hZero hRad (by norm_num)
  have hInitExec : HasInitialFeasibilityAndSeparation E exec.initSafeSet (exec.state 0)
      (exec.lyapBound 0) := by rwa [hS0, hx0, hj0]
  refine ⟨E, exec, rfl, rfl, ?_, hSenseEq, hExec, hInitExec, hSense,
    fun t ↦ collision_avoidance E exec hExec hInitExec hSense t (by decide),
    fun i ↦ (tendsto_state_and_input_offset_zero hExec (hNonneg i) zero_lt_one
      (fun dx du ↦ by simp [E, costFn])).1⟩
  rw [hSenseEq, mem_rangeSensingGraph_neighbors_iff, hx0]
  refine ⟨by decide, ?_⟩
  change dist (benchAxis ((3 / 2) * benchSign 0)) (benchAxis ((3 / 2) * benchSign 1)) ≤ 4
  rw [dist_benchAxis]; simp [benchSign]; norm_num

end ClosedLoopBenchmark

end Papers.arxiv_2608_30874
