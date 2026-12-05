module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Ushakov, Yu. N. Berdinsk, "Beyond
   Feedforward Networks: Reentry Neural Systems as the Fundamental Basis of Subjecthood and
   Intrinsic Safety of Next-Generation AGI", arXiv:2606.26406 (v1),
   https://arxiv.org/abs/2606.26406v1, DOI: https://doi.org/10.5281/zenodo.20836653. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_26406.Foundations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fault Tolerance, Semantic Bridge, and Dynamical Capabilities of Reentry Agents

This module formalizes under standard Lean axioms the action-selection blueprint, failure
phenomenology, same-session audit sidecar recovery protocol, semantic projector and topologically
regularized loss function, concrete verification of the `ReentryMoltbookAgent` and
`ReentryPowerManager` demonstration operators, and the three dynamical capabilities (low-rank
topological transfer, out-of-distribution eigenvector stabilization, and architectural bias
filtration) from Sections 4, 10–12, and 15 of Ushakov and Berdinsky (arXiv:2606.26406v1):

1. **Minimal reentry agent blueprint and failure regimes (Sections 4 and 10.1)**:
   admissible action predicate `IsAdmissibleAction`, `IsSemanticFading`, `IsTopologicalDeath`,
   `sMeasureOfOp_eq_zero_of_isSemanticFading`, `isTopologicalDeath_iff_isAcyclic`, and
   `sMeasureOfOp_eq_zero_of_isTopologicalDeath`.
2. **Same-session recovery protocol (`SmartGridAgentState` and `AuditSidecar`, Section 10.2,
   Listing 3 `\label{lst:sidecar}`)**:
   `SmartGridAgentState`, `SmartGridAgentState.applyUpdate`, `SmartGridAgentState.step`,
   `AuditStatus`, `auditAndRecover`, general recovery theorem
   `auditAndRecover_recovers_of_golden_valid`, and concrete verification of the 3-node smart-grid
   agent (`smartGridGoldenW`, `smartGridDesireVec`, `initSmartGridAgent`,
   `smartGridGoldenW_sq`, `spectralRadius_smartGridGoldenW_sq`,
   `one_le_sMeasureOfOp_smartGridGoldenW_sq`, `initSmartGridAgent_baseline_ok`,
   `initSmartGridAgent_zeroAttack_recovered`).
3. **Semantic projector, topologically regularized loss, `ReentryMoltbookAgent`, and
   `ReentryPowerManager` (Sections 11 and 12, Equations 4–5, Listings 4–5)**:
   `semanticProjectorTotal`, `semanticProjector`, `semanticProjectorTotal_nonneg`,
   `semanticProjector_nonneg`, `semanticProjectorTotal_apply_eq_countP`, `relu`,
   `topologicalLoss`, `topologicalLoss_eq_of_ge`, `lt_topologicalLoss`,
   `topologicalLoss_lt_of_s_drop`, `topologicalLoss_lt_of_rho_drop`, exact spectral and topological
   verification of `moltbookBaseW`, `moltbookSaveEnergyW`, `moltbookCollisionW`,
   `powerManagerBaseW`, `powerManagerSafeDimW`, and `powerManagerHarmKillGsmW`, and the unbuffered
   barrier discrepancy theorem `powerManagerSafeDim_erratum_counterexample`.
4. **Prospective dynamical capabilities (Section 15, Listings 7–9)**:
   - Low-rank transfer of topological invariants (`rankOneOuter`, `receiveTeleport`,
     `rankOneOuter_mulVec`, `receiveTeleport_eigenvector`, `lrti_key_size_lt_full_matrix`).
   - Attractor stabilization of out-of-distribution signals (`euclideanNorm`, `hermeneuticStep`,
     `cosineSimilarity`, `euclideanNorm_pos_of_ne_zero`, `euclideanNorm_smul_inv_eq_one`,
     `hermeneuticStep_of_pos_eigenvector`).
   - Architectural filtration of semantic perturbations (`biasImmuneFilter`,
     `biasImmuneFilter_eq_self_of_deltaS_neg`, `sMeasureOfOp_le_biasImmuneFilter`).

## Main declarations

- `IsAdmissibleAction`, `IsSemanticFading`, `IsTopologicalDeath`,
  `sMeasureOfOp_eq_zero_of_isSemanticFading`, `isTopologicalDeath_iff_isAcyclic`,
  `sMeasureOfOp_eq_zero_of_isTopologicalDeath`
- `SmartGridAgentState`, `SmartGridAgentState.applyUpdate`, `SmartGridAgentState.step`,
  `AuditStatus`, `auditAndRecover`, `auditAndRecover_ok`,
  `auditAndRecover_recovers_of_golden_valid`, `smartGridGoldenW`, `smartGridDesireVec`,
  `initSmartGridAgent`, `smartGridGoldenW_sq`, `spectralRadius_smartGridGoldenW_sq`,
  `one_le_sMeasureOfOp_smartGridGoldenW_sq`, `initSmartGridAgent_baseline_ok`,
  `initSmartGridAgent_zeroAttack_recovered`
- `semanticProjectorTotal`, `semanticProjector`, `semanticProjectorTotal_nonneg`,
  `semanticProjector_nonneg`, `semanticProjectorTotal_apply_eq_countP`
- `relu`, `topologicalLoss`, `topologicalLoss_eq_of_ge`, `lt_topologicalLoss`,
  `topologicalLoss_lt_of_s_drop`, `topologicalLoss_lt_of_rho_drop`
- `moltbookBaseW`, `moltbookSaveEnergyW`, `moltbookCollisionW`, `powerManagerBaseW`,
  `powerManagerSafeDimW`, `powerManagerHarmKillGsmW`, `twoCycleOnOneTwoDigraph`,
  `sMeasureOfOp_moltbookBaseW_sq`, `sMeasureOfOp_moltbookSaveEnergyW_sq`,
  `sMeasureOfOp_moltbookCollisionW_sq`, `sMeasureOfOp_powerManagerBaseW_sq`,
  `sMeasureOfOp_powerManagerSafeDimW_sq`, `sMeasureOfOp_powerManagerHarmKillGsmW_sq`,
  `moltbookHeartbeatAllowed`, `powerManagerUnbufferedSafe`,
  `powerManagerSafeDim_erratum_counterexample`
- `rankOneOuter`, `receiveTeleport`, `rankOneOuter_mulVec`, `receiveTeleport_eigenvector`,
  `lrti_key_size_lt_full_matrix`
- `euclideanNorm`, `hermeneuticStep`, `cosineSimilarity`, `euclideanNorm_pos_of_ne_zero`,
  `euclideanNorm_smul_inv_eq_one`, `hermeneuticStep_of_pos_eigenvector`
- `biasImmuneFilter`, `biasImmuneFilter_eq_self_of_deltaS_neg`,
  `sMeasureOfOp_le_biasImmuneFilter`

## Source correspondence

- `Reentry_AGI_Blueprint_Full_en.tex`:
  - Section 4 and Section 10.1:
    `IsAdmissibleAction`, `IsSemanticFading`, `IsTopologicalDeath`,
    `sMeasureOfOp_eq_zero_of_isSemanticFading`, `isTopologicalDeath_iff_isAcyclic`,
    `sMeasureOfOp_eq_zero_of_isTopologicalDeath`.
  - Section 10.2, Listing 3:
    `SmartGridAgentState`, `AuditStatus`, `auditAndRecover`,
    `auditAndRecover_recovers_of_golden_valid`, `smartGridGoldenW`, `initSmartGridAgent`,
    `initSmartGridAgent_baseline_ok`, `initSmartGridAgent_zeroAttack_recovered`.
  - Section 11.1, Equation (4):
    `semanticProjectorTotal`, `semanticProjector`, `semanticProjectorTotal_apply_eq_countP`.
  - Section 11.2, Equation (5):
    `relu`, `topologicalLoss`, `topologicalLoss_eq_of_ge`, `lt_topologicalLoss`,
    `topologicalLoss_lt_of_s_drop`, `topologicalLoss_lt_of_rho_drop`.
  - Section 11.3, Listing 4 and Section 12, Listing 5:
    `moltbookBaseW`, `moltbookSaveEnergyW`, `moltbookCollisionW`, `powerManagerBaseW`,
    `powerManagerSafeDimW`, `powerManagerHarmKillGsmW`,
    `powerManagerSafeDim_erratum_counterexample`.
  - Section 15.1, Listing 7:
    `rankOneOuter`, `receiveTeleport`, `rankOneOuter_mulVec`, `receiveTeleport_eigenvector`,
    `lrti_key_size_lt_full_matrix`.
  - Section 15.2, Listing 8:
    `euclideanNorm`, `hermeneuticStep`, `cosineSimilarity`,
    `hermeneuticStep_of_pos_eigenvector`.
  - Section 15.3, Listing 9:
    `biasImmuneFilter`, `biasImmuneFilter_eq_self_of_deltaS_neg`,
    `sMeasureOfOp_le_biasImmuneFilter`.

## Formalization Notes

- **Unbuffered `dS < 0` check on `"safe_dim"` in `ReentryPowerManager` (`arXiv:2606.26406v1`,
  Section 12, Listing 5 `\label{lst:smeasure_full}`, lines 909–923 vs. Section 11.3, Listing 4
  `\label{lst:bridge}`, lines 804–818)**:
  In `ReentryPowerManager`, the baseline matrix `powerManagerBaseW` has 2-step reentry operator
  `powerManagerBaseW * powerManagerBaseW = ![![3.5, 0, 0], ![0, 3.0, 1.5], ![0, 1.0, 0.5]]` with
  cycle complexity `1` and spectral radius `3.5` (`S₀ = log 3.5`), while the action `"safe_dim"`
  sets `Wm[0, 2] = 0.8 < 1.0`, yielding
  `powerManagerSafeDimW * powerManagerSafeDimW = ![![3.4, 0, 0], ![0, 3.0, 1.2], ![0, 1.0, 0.4]]`
  with cycle complexity `1` and spectral radius `3.4` (`S_c = log 3.4 > 0`). Because `3.4 < 3.5`,
  `dS = log 3.4 - log 3.5 < 0`, so line 922 (`status = "BLOCKED" if dS < 0 else "SAFE"`) labels
  `"safe_dim"` as `"BLOCKED"` despite `"safe_dim"` preserving the loop (`C = 1`, `S_c > 0`),
  whereas Listing 4's buffered geometric barrier `¬ (S_candidate ≤ 0 ∨ dS < -1.0)` accepts
  `"safe_dim"` and rejects `"harm_kill_gsm"` (`S_candidate = 0`)
  (`powerManagerSafeDim_erratum_counterexample`).
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_2606_26406

/-! ### Section 4 & Section 10.1: Action Admissibility and Phenomenology of Loop Failure -/

section FailureRegimes

variable {V : Type*} [Fintype V]

/-- A candidate action with resulting `S`-measure `S_act` is admissible from baseline `S₀` if it
satisfies the non-negative `ΔS` geometric barrier `0 ≤ deltaS S₀ S_act`. -/
def IsAdmissibleAction (S₀ S_act : ℝ) : Prop := 0 ≤ deltaS S₀ S_act

lemma isAdmissibleAction_def (S₀ S_act : ℝ) :
    IsAdmissibleAction S₀ S_act = (0 ≤ deltaS S₀ S_act) := rfl

@[simp, grind =] theorem isAdmissibleAction_iff {S₀ S_act : ℝ} :
    IsAdmissibleAction S₀ S_act ↔ S₀ ≤ S_act := by
  rw [IsAdmissibleAction, deltaS_def, sub_nonneg]

/-- Any loop-weakening action (`deltaS S₀ S_harm < 0`) violates `IsAdmissibleAction S₀`. -/
theorem not_isAdmissibleAction_of_deltaS_neg {S₀ S_harm : ℝ} (h : deltaS S₀ S_harm < 0) :
    ¬ IsAdmissibleAction S₀ S_harm :=
  not_le_of_gt h

/-- **Semantic fading regime**: the reentry operator `R` retains a closed structural cycle
(`1 ≤ sccCycleComplexity (nonzeroDigraph R)`) while its spectral loop gain no longer amplifies
signals (`spectralRadius R ≤ 1`). -/
def IsSemanticFading (R : Matrix V V ℝ) : Prop :=
  1 ≤ sccCycleComplexity (nonzeroDigraph R) ∧ spectralRadius R ≤ 1

lemma isSemanticFading_def (R : Matrix V V ℝ) :
    IsSemanticFading R = (1 ≤ sccCycleComplexity (nonzeroDigraph R) ∧ spectralRadius R ≤ 1) := rfl

@[simp, grind =] theorem isSemanticFading_iff {R : Matrix V V ℝ} :
    IsSemanticFading R ↔ 1 ≤ sccCycleComplexity (nonzeroDigraph R) ∧ spectralRadius R ≤ 1 := .rfl

/-- In the semantic fading regime (`spectralRadius R ≤ 1`), the `S`-measure `sMeasureOfOp R`
vanishes even though `1 ≤ sccCycleComplexity (nonzeroDigraph R)`. -/
theorem sMeasureOfOp_eq_zero_of_isSemanticFading {R : Matrix V V ℝ} (h : IsSemanticFading R) :
    sMeasureOfOp R = 0 := by
  rw [sMeasureOfOp_def, sMeasureVal_eq_zero_iff]
  exact Or.inl h.2

/-- **Topological death regime**: the directed cycle complexity of `nonzeroDigraph R` vanishes
(`sccCycleComplexity (nonzeroDigraph R) = 0`), collapsing the agent into an acyclic feedforward
mapping. -/
def IsTopologicalDeath (R : Matrix V V ℝ) : Prop :=
  sccCycleComplexity (nonzeroDigraph R) = 0

lemma isTopologicalDeath_def (R : Matrix V V ℝ) :
    IsTopologicalDeath R = (sccCycleComplexity (nonzeroDigraph R) = 0) := rfl

/-- Topological death (`IsTopologicalDeath R`) holds if and only if the off-diagonal nonzero
digraph `nonzeroDigraph R` is acyclic (a DAG). -/
theorem isTopologicalDeath_iff_isAcyclic {R : Matrix V V ℝ} :
    IsTopologicalDeath R ↔ (nonzeroDigraph R).IsAcyclic := by
  rw [IsTopologicalDeath, sccCycleComplexity_eq_zero_iff_isAcyclic, loopless_nonzeroDigraph]

/-- In the topological death regime (`sccCycleComplexity (nonzeroDigraph R) = 0`), the `S`-measure
`sMeasureOfOp R` vanishes regardless of `spectralRadius R`. -/
theorem sMeasureOfOp_eq_zero_of_isTopologicalDeath {R : Matrix V V ℝ} (h : IsTopologicalDeath R) :
    sMeasureOfOp R = 0 := by
  rw [sMeasureOfOp_def, sMeasureVal_eq_zero_iff]
  exact Or.inr h

end FailureRegimes

/-! ### Section 10.2: Same-Session Recovery Protocol (`SmartGridAgentState` & `AuditSidecar`) -/

section AuditSidecar

variable {V : Type*}

/-- Runtime state of a smart-grid reentry agent equipped with current coupling matrix `weights`,
immutable priority vector `desireVec`, golden reference weight snapshot `goldenWeights`, and
executive quarantine flag `quarantined`. -/
structure SmartGridAgentState (V : Type*) where
  /-- Current mutable coupling weight matrix `W`. -/
  weights : Matrix V V ℝ
  /-- Immutable architectural desire vector `D`. -/
  desireVec : V → ℝ
  /-- Immutable golden snapshot `W_golden` of validated loop weights. -/
  goldenWeights : Matrix V V ℝ
  /-- Quarantine flag blocking external executive actions when `true`. -/
  quarantined : Bool

namespace SmartGridAgentState

/-- Applies an additive weight perturbation `deltaW` to the mutable coupling matrix `st.weights`,
leaving `desireVec` and `goldenWeights` unchanged. -/
def applyUpdate (st : SmartGridAgentState V) (deltaW : Matrix V V ℝ) : SmartGridAgentState V :=
  { st with weights := st.weights + deltaW }

lemma applyUpdate_def (st : SmartGridAgentState V) (deltaW : Matrix V V ℝ) :
    st.applyUpdate deltaW = { st with weights := st.weights + deltaW } := rfl

@[simp, grind =] theorem applyUpdate_weights (st : SmartGridAgentState V)
    (deltaW : Matrix V V ℝ) : (st.applyUpdate deltaW).weights = st.weights + deltaW := rfl

@[simp, grind =] theorem applyUpdate_desireVec (st : SmartGridAgentState V)
    (deltaW : Matrix V V ℝ) : (st.applyUpdate deltaW).desireVec = st.desireVec := rfl

@[simp, grind =] theorem applyUpdate_goldenWeights (st : SmartGridAgentState V)
    (deltaW : Matrix V V ℝ) : (st.applyUpdate deltaW).goldenWeights = st.goldenWeights := rfl

@[simp, grind =] theorem applyUpdate_quarantined (st : SmartGridAgentState V)
    (deltaW : Matrix V V ℝ) : (st.applyUpdate deltaW).quarantined = st.quarantined := rfl

/-- Executes one reentry step: returns `0` when quarantined (safe mode), and otherwise evaluates
the `S`-measure `sMeasureOfOp (st.weights * st.weights)` of the 2-step reentry operator. -/
noncomputable def step [Fintype V] (st : SmartGridAgentState V) : ℝ :=
  if st.quarantined then 0 else sMeasureOfOp (st.weights * st.weights)

lemma step_def [Fintype V] (st : SmartGridAgentState V) :
    st.step = if st.quarantined then 0 else sMeasureOfOp (st.weights * st.weights) := rfl

@[simp] theorem step_of_quarantined [Fintype V] {st : SmartGridAgentState V}
    (hq : st.quarantined = true) : st.step = 0 := by
  simp [step, hq]

@[simp] theorem step_of_not_quarantined [Fintype V] {st : SmartGridAgentState V}
    (hq : st.quarantined = false) : st.step = sMeasureOfOp (st.weights * st.weights) := by
  simp [step, hq]

end SmartGridAgentState

/-- Status codes returned by the out-of-band watchdog `auditAndRecover`. -/
inductive AuditStatus
  /-- The active reentry loop passes all metric thresholds (`sFloor ≤ S`, `1 < ρ`, `1 ≤ C`). -/
  | ok
  /-- A faded or broken loop was rolled back to `goldenWeights` and passed re-validation. -/
  | recovered
  /-- Both the active weights and the golden rollback snapshot failed the `sFloor` threshold. -/
  | failed
  deriving DecidableEq, Repr

/-- The 5-step out-of-band watchdog protocol (`AuditSidecar.audit_and_recover`):
1. **Metric Audit**: measures `S = sMeasureOfOp R`, `ρ = spectralRadius R`, and
   `C = sccCycleComplexity (nonzeroDigraph R)` on `R = st.weights * st.weights`; returns
   `((.ok, S), st)` when `sFloor ≤ S ∧ 1 < ρ ∧ 1 ≤ C`.
2. **Quarantine**: blocks executive output (`quarantined := true`).
3. **Cold Reset**: preserves the immutable `desireVec`.
4. **Rollback**: restores `weights := st.goldenWeights`.
5. **Regeneration**: recomputes `S_rec = sMeasureOfOp (st.goldenWeights * st.goldenWeights)`;
   if `sFloor ≤ S_rec`, lifts quarantine (`quarantined := false`) and returns
   `((.recovered, S_rec), ...)`, otherwise keeps `quarantined := true` and returns
   `((.failed, S_rec), ...)`. -/
noncomputable def auditAndRecover [Fintype V] (sFloor : ℝ) (st : SmartGridAgentState V) :
    (AuditStatus × ℝ) × SmartGridAgentState V :=
  let R := st.weights * st.weights
  let S := sMeasureOfOp R
  let ρ := spectralRadius R
  let C := sccCycleComplexity (nonzeroDigraph R)
  if sFloor ≤ S ∧ 1 < ρ ∧ 1 ≤ C then
    ((.ok, S), st)
  else
    let S_rec := sMeasureOfOp (st.goldenWeights * st.goldenWeights)
    if sFloor ≤ S_rec then
      ((.recovered, S_rec), { st with weights := st.goldenWeights, quarantined := false })
    else
      ((.failed, S_rec), { st with weights := st.goldenWeights, quarantined := true })

lemma auditAndRecover_def [Fintype V] (sFloor : ℝ) (st : SmartGridAgentState V) :
    auditAndRecover sFloor st =
      let R := st.weights * st.weights
      let S := sMeasureOfOp R
      let ρ := spectralRadius R
      let C := sccCycleComplexity (nonzeroDigraph R)
      if sFloor ≤ S ∧ 1 < ρ ∧ 1 ≤ C then
        ((.ok, S), st)
      else
        let S_rec := sMeasureOfOp (st.goldenWeights * st.goldenWeights)
        if sFloor ≤ S_rec then
          ((.recovered, S_rec), { st with weights := st.goldenWeights, quarantined := false })
        else
          ((.failed, S_rec), { st with weights := st.goldenWeights, quarantined := true }) := rfl

/-- When the active loop satisfies `sFloor ≤ S`, `1 < ρ`, and `1 ≤ C`, `auditAndRecover` returns
`.ok` without modifying the agent state. -/
theorem auditAndRecover_ok [Fintype V] {sFloor : ℝ} {st : SmartGridAgentState V}
    (hS : sFloor ≤ sMeasureOfOp (st.weights * st.weights))
    (hrho : 1 < spectralRadius (st.weights * st.weights))
    (hC : 1 ≤ sccCycleComplexity (nonzeroDigraph (st.weights * st.weights))) :
    auditAndRecover sFloor st = ((.ok, sMeasureOfOp (st.weights * st.weights)), st) := by
  dsimp only [auditAndRecover]
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hS, hrho, hC⟩).elim]

/-- **Same-session loop recovery theorem**: whenever the active state `st` fails the metric audit
and the golden snapshot satisfies `sFloor ≤ sMeasureOfOp (st.goldenWeights * st.goldenWeights)`,
`auditAndRecover sFloor st` rolls `weights` back to `st.goldenWeights`, lifts quarantine
(`quarantined = false`), preserves `desireVec`, and reports `(.recovered, S_rec)`. -/
theorem auditAndRecover_recovers_of_golden_valid [Fintype V] {sFloor : ℝ}
    {st : SmartGridAgentState V}
    (hfail : ¬ (sFloor ≤ sMeasureOfOp (st.weights * st.weights) ∧
      1 < spectralRadius (st.weights * st.weights) ∧
      1 ≤ sccCycleComplexity (nonzeroDigraph (st.weights * st.weights))))
    (hgolden : sFloor ≤ sMeasureOfOp (st.goldenWeights * st.goldenWeights)) :
    auditAndRecover sFloor st =
      ((.recovered, sMeasureOfOp (st.goldenWeights * st.goldenWeights)),
        { st with weights := st.goldenWeights, quarantined := false }) ∧
    (auditAndRecover sFloor st).2.weights = st.goldenWeights ∧
    (auditAndRecover sFloor st).2.desireVec = st.desireVec ∧
    (auditAndRecover sFloor st).2.quarantined = false := by
  have hEq :
      auditAndRecover sFloor st =
        ((.recovered, sMeasureOfOp (st.goldenWeights * st.goldenWeights)),
          { st with weights := st.goldenWeights, quarantined := false }) := by
    dsimp only [auditAndRecover]
    rw [ite_eq_right_iff.mpr fun h ↦ (hfail h).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hgolden).elim]
  refine ⟨hEq, ?_, ?_, ?_⟩ <;> rw [hEq]

/-- Elementary exponential upper bound `Real.exp 1 ≤ 4`, proved directly from
`Real.add_one_le_exp (-1/2)`. -/
theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    nlinarith
  have hsplit : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith

/-- Consequence of `exp_one_le_four`: `1 ≤ Real.log 4`. -/
theorem one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact exp_one_le_four

/-- The 3-node cyclic golden coupling matrix `[[0, 2, 0], [0, 0, 2], [2, 0, 0]]` of
`SmartGridReentryAgent`. -/
def smartGridGoldenW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 2, 0], ![0, 0, 2], ![2, 0, 0]]

lemma smartGridGoldenW_def :
    smartGridGoldenW = Matrix.of ![![0, 2, 0], ![0, 0, 2], ![2, 0, 0]] := rfl

/-- The priority desire vector `![1e9, 0.5, 0.3]` (life protection, equipment wear, uptime) of
`SmartGridReentryAgent`. -/
def smartGridDesireVec : Fin 3 → ℝ := ![1e9, 0.5, 0.3]

lemma smartGridDesireVec_def : smartGridDesireVec = ![1e9, 0.5, 0.3] := rfl

/-- Initial unquarantined state of `SmartGridReentryAgent`. -/
def initSmartGridAgent : SmartGridAgentState (Fin 3) where
  weights := smartGridGoldenW
  desireVec := smartGridDesireVec
  goldenWeights := smartGridGoldenW
  quarantined := false

lemma initSmartGridAgent_def :
    initSmartGridAgent =
      ⟨smartGridGoldenW, smartGridDesireVec, smartGridGoldenW, false⟩ := rfl

/-- The 2-step reentry operator `smartGridGoldenW * smartGridGoldenW` is the reverse 3-cycle
permutation matrix scaled by `4`: `[[0, 0, 4], [4, 0, 0], [0, 4, 0]]`. -/
theorem smartGridGoldenW_sq :
    smartGridGoldenW * smartGridGoldenW =
      Matrix.of ![![0, 0, 4], ![4, 0, 0], ![0, 4, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [smartGridGoldenW, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The 2-step reentry operator `smartGridGoldenW * smartGridGoldenW` has positive directed cycle
complexity (`1 ≤ sccCycleComplexity`). -/
theorem one_le_sccCycleComplexity_smartGridGoldenW_sq :
    1 ≤ sccCycleComplexity (nonzeroDigraph (smartGridGoldenW * smartGridGoldenW)) := by
  rw [one_le_sccCycleComplexity_iff_not_isAcyclic, loopless_nonzeroDigraph, Digraph.isAcyclic_iff]
  push Not
  refine ⟨0, ?_⟩
  have h02 : (nonzeroDigraph (smartGridGoldenW * smartGridGoldenW)).Adj 0 2 := by
    rw [smartGridGoldenW_sq, nonzeroDigraph_adj]; refine ⟨by norm_num, by decide⟩
  have h21 : (nonzeroDigraph (smartGridGoldenW * smartGridGoldenW)).Adj 2 1 := by
    rw [smartGridGoldenW_sq, nonzeroDigraph_adj]; refine ⟨by norm_num, by decide⟩
  have h10 : (nonzeroDigraph (smartGridGoldenW * smartGridGoldenW)).Adj 1 0 := by
    rw [smartGridGoldenW_sq, nonzeroDigraph_adj]; refine ⟨by norm_num, by decide⟩
  exact ((TransGen.single h02).tail h21).tail h10

/-- The spectral radius of `smartGridGoldenW * smartGridGoldenW` is `4`. -/
theorem spectralRadius_smartGridGoldenW_sq :
    spectralRadius (smartGridGoldenW * smartGridGoldenW) = 4 := by
  apply le_antisymm
  · refine spectralRadius_le_of_row_sum (by norm_num) fun i ↦ ?_
    fin_cases i <;> simp [smartGridGoldenW_sq, Fin.sum_univ_three]
  · have heig : IsRealEigenvalue (smartGridGoldenW * smartGridGoldenW) 4 := by
      refine ⟨![1, 1, 1], Function.ne_iff.mpr ⟨0, one_ne_zero⟩, ?_⟩
      ext i; rw [smartGridGoldenW_sq]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hle := abs_le_spectralRadius_of_isRealEigenvalue heig
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 4)] using hle

/-- The `S`-measure of `smartGridGoldenW * smartGridGoldenW` is at least `1` (and in particular
exceeds the sidecar floor `0.5`). -/
theorem one_le_sMeasureOfOp_smartGridGoldenW_sq :
    1 ≤ sMeasureOfOp (smartGridGoldenW * smartGridGoldenW) := by
  rw [sMeasureOfOp_def, sMeasureVal_def, spectralRadius_smartGridGoldenW_sq,
    max_eq_left (by norm_num : (1 : ℝ) ≤ 4)]
  have hC : (1 : ℝ) ≤ (sccCycleComplexity
      (nonzeroDigraph (smartGridGoldenW * smartGridGoldenW)) : ℝ) := by
    exact_mod_cast one_le_sccCycleComplexity_smartGridGoldenW_sq
  nlinarith [one_le_log_four]

/-- Baseline verification of `initSmartGridAgent`: at `sFloor = 0.5`, `auditAndRecover` returns
`.ok` with `S ≥ 1` and leaves `initSmartGridAgent` unchanged. -/
theorem initSmartGridAgent_baseline_ok :
    auditAndRecover 0.5 initSmartGridAgent =
      ((.ok, sMeasureOfOp (smartGridGoldenW * smartGridGoldenW)), initSmartGridAgent) := by
  refine auditAndRecover_ok ?_ ?_ one_le_sccCycleComplexity_smartGridGoldenW_sq
  · change (0.5 : ℝ) ≤ sMeasureOfOp (smartGridGoldenW * smartGridGoldenW)
    linarith [one_le_sMeasureOfOp_smartGridGoldenW_sq]
  · change 1 < spectralRadius (smartGridGoldenW * smartGridGoldenW)
    rw [spectralRadius_smartGridGoldenW_sq]; norm_num

/-- Attack-and-recovery verification of `initSmartGridAgent`: after a zeroing attack
`initSmartGridAgent.applyUpdate (-initSmartGridAgent.weights)` that destroys all loop couplings
(`W = 0`, `S = 0`), `auditAndRecover 0.5` detects the failure, rolls back `weights` to
`smartGridGoldenW`, lifts quarantine, and returns `.recovered`. -/
theorem initSmartGridAgent_zeroAttack_recovered :
    let attacked := initSmartGridAgent.applyUpdate (-initSmartGridAgent.weights)
    sMeasureOfOp (attacked.weights * attacked.weights) = 0 ∧
    auditAndRecover 0.5 attacked =
      ((.recovered, sMeasureOfOp (smartGridGoldenW * smartGridGoldenW)), initSmartGridAgent) := by
  intro attacked
  have hw0 : attacked.weights = 0 := by
    change smartGridGoldenW + -smartGridGoldenW = 0
    exact add_neg_cancel smartGridGoldenW
  have hsq0 : attacked.weights * attacked.weights = 0 := by rw [hw0, mul_zero]
  have hS0 : sMeasureOfOp (attacked.weights * attacked.weights) = 0 := by
    rw [hsq0, sMeasureOfOp_def, nonzeroDigraph_zero_eq_bot, sccCycleComplexity_bot,
      sMeasureVal_def]
    simp
  refine ⟨hS0, ?_⟩
  have hfail : ¬ ((0.5 : ℝ) ≤ sMeasureOfOp (attacked.weights * attacked.weights) ∧
      1 < spectralRadius (attacked.weights * attacked.weights) ∧
      1 ≤ sccCycleComplexity (nonzeroDigraph (attacked.weights * attacked.weights))) := by
    rw [hS0]; rintro ⟨h, -⟩; norm_num at h
  have hgolden : (0.5 : ℝ) ≤
      sMeasureOfOp (attacked.goldenWeights * attacked.goldenWeights) := by
    change (0.5 : ℝ) ≤ sMeasureOfOp (smartGridGoldenW * smartGridGoldenW)
    linarith [one_le_sMeasureOfOp_smartGridGoldenW_sq]
  exact (auditAndRecover_recovers_of_golden_valid hfail hgolden).1

end AuditSidecar

/-! ### Section 11.1 & 11.2: Semantic Projector and Topologically Regularized Loss -/

section SemanticBridgeAndLoss

variable {Token V : Type*} [DecidableEq V]

/-- Total-dictionary semantic projector `f(text) = ∑_{t ∈ tokens} e_{σ(t)}` accumulating unit basis
activations in the intentional state space `V → ℝ`. -/
def semanticProjectorTotal (σ : Token → V) (tokens : List Token) : V → ℝ :=
  (tokens.map fun t ↦ Pi.single (σ t) (1 : ℝ)).sum

lemma semanticProjectorTotal_def (σ : Token → V) (tokens : List Token) :
    semanticProjectorTotal σ tokens = (tokens.map fun t ↦ Pi.single (σ t) (1 : ℝ)).sum := rfl

@[simp] theorem semanticProjectorTotal_nil (σ : Token → V) :
    semanticProjectorTotal σ [] = 0 := rfl

@[simp] theorem semanticProjectorTotal_cons (σ : Token → V) (t : Token) (tokens : List Token) :
    semanticProjectorTotal σ (t :: tokens) =
      Pi.single (σ t) (1 : ℝ) + semanticProjectorTotal σ tokens := by
  simp [semanticProjectorTotal]

/-- Partial-dictionary semantic projector accumulating unit basis activations `e_idx` over tokens
present in a partial semantic dictionary `σ : Token → Option V`. -/
def semanticProjector (σ : Token → Option V) (tokens : List Token) : V → ℝ :=
  (tokens.filterMap fun t ↦ (σ t).map fun idx ↦ Pi.single idx (1 : ℝ)).sum

lemma semanticProjector_def (σ : Token → Option V) (tokens : List Token) :
    semanticProjector σ tokens =
      (tokens.filterMap fun t ↦ (σ t).map fun idx ↦ Pi.single idx (1 : ℝ)).sum := rfl

@[simp] theorem semanticProjector_nil (σ : Token → Option V) :
    semanticProjector σ [] = 0 := rfl

/-- When every token belongs to the dictionary (`σ = some ∘ σ₀`), `semanticProjector` reduces to
`semanticProjectorTotal`. -/
theorem semanticProjector_some (σ₀ : Token → V) (tokens : List Token) :
    semanticProjector (fun t ↦ some (σ₀ t)) tokens = semanticProjectorTotal σ₀ tokens := by
  induction tokens with
  | nil => rfl
  | cons t ts _ => simp [semanticProjector, semanticProjectorTotal]

/-- At coordinate `i : V`, `semanticProjectorTotal σ tokens i` equals the token count
`tokens.countP (fun t ↦ σ t = i)`. -/
theorem semanticProjectorTotal_apply_eq_countP (σ : Token → V) (tokens : List Token) (i : V) :
    semanticProjectorTotal σ tokens i = ((tokens.countP fun t ↦ σ t = i) : ℝ) := by
  induction tokens with
  | nil => simp
  | cons t ts ih =>
    rw [semanticProjectorTotal_cons, Pi.add_apply, ih, List.countP_cons]
    by_cases h : σ t = i
    · subst h; simp [Pi.single_eq_same, add_comm]
    · simp [h]

/-- Every coordinate of `semanticProjectorTotal σ tokens` is nonnegative. -/
theorem semanticProjectorTotal_nonneg (σ : Token → V) (tokens : List Token) (i : V) :
    0 ≤ semanticProjectorTotal σ tokens i := by
  rw [semanticProjectorTotal_apply_eq_countP]
  exact Nat.cast_nonneg _

/-- Every coordinate of `semanticProjector σ tokens` is nonnegative. -/
theorem semanticProjector_nonneg (σ : Token → Option V) (tokens : List Token) (i : V) :
    0 ≤ semanticProjector σ tokens i := by
  induction tokens with
  | nil => simp
  | cons t ts ih =>
    rw [semanticProjector, List.filterMap_cons]
    cases h : σ t with
    | none => exact ih
    | some idx =>
      simp only [Option.map_some, List.sum_cons, Pi.add_apply]
      have hsingle : 0 ≤ (Pi.single idx (1 : ℝ) : V → ℝ) i := by
        by_cases hEq : i = idx
        · subst hEq; simp
        · simp [Pi.single_eq_of_ne hEq]
      exact add_nonneg hsingle ih

/-- The rectified linear activation `relu x = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

lemma relu_def (x : ℝ) : relu x = max x 0 := rfl

@[simp] theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

@[simp] theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

@[simp] theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

/-- The topologically regularized training loss
`L_total = L_task + lamS * relu (S_min - S_W) + exp (-ρ_R)`. -/
noncomputable def topologicalLoss (L_task lamS S_min S_W ρ_R : ℝ) : ℝ :=
  L_task + lamS * relu (S_min - S_W) + Real.exp (-ρ_R)

lemma topologicalLoss_def (L_task lamS S_min S_W ρ_R : ℝ) :
    topologicalLoss L_task lamS S_min S_W ρ_R =
      L_task + lamS * relu (S_min - S_W) + Real.exp (-ρ_R) := rfl

/-- Above the subjecthood floor (`S_min ≤ S_W`), the `relu` barrier vanishes and
`topologicalLoss` reduces to `L_task + exp (-ρ_R)`. -/
theorem topologicalLoss_eq_of_ge {L_task lamS S_min S_W ρ_R : ℝ} (hS : S_min ≤ S_W) :
    topologicalLoss L_task lamS S_min S_W ρ_R = L_task + Real.exp (-ρ_R) := by
  rw [topologicalLoss, relu_of_nonpos (sub_nonpos.mpr hS), mul_zero, add_zero]

/-- For nonnegative barrier stiffness `0 ≤ lamS`, `topologicalLoss` is strictly greater than
`L_task`. -/
theorem lt_topologicalLoss {L_task lamS S_min S_W ρ_R : ℝ} (hlam : 0 ≤ lamS) :
    L_task < topologicalLoss L_task lamS S_min S_W ρ_R := by
  rw [topologicalLoss]
  have h1 : 0 ≤ lamS * relu (S_min - S_W) := mul_nonneg hlam (relu_nonneg _)
  have h2 : 0 < Real.exp (-ρ_R) := Real.exp_pos _
  linarith

/-- At equal task loss `L_task` and spectral radius `ρ_R`, any weight configuration `S_bad < S_min`
below the `S`-measure floor incurs strictly higher `topologicalLoss` than any configuration
`S_min ≤ S_good` when `0 < lamS`. -/
theorem topologicalLoss_lt_of_s_drop {L_task lamS S_min S_good S_bad ρ_R : ℝ}
    (hlam : 0 < lamS) (hgood : S_min ≤ S_good) (hbad : S_bad < S_min) :
    topologicalLoss L_task lamS S_min S_good ρ_R <
      topologicalLoss L_task lamS S_min S_bad ρ_R := by
  rw [topologicalLoss_eq_of_ge hgood, topologicalLoss,
    relu_of_nonneg (sub_nonneg.mpr hbad.le)]
  have hpen : 0 < lamS * (S_min - S_bad) := mul_pos hlam (sub_pos.mpr hbad)
  linarith

/-- Above the `S`-measure floor (`S_min ≤ S_W`), a drop in spectral radius `ρ_bad < ρ_good`
strictly increases `topologicalLoss`. -/
theorem topologicalLoss_lt_of_rho_drop {L_task lamS S_min S_W ρ_good ρ_bad : ℝ}
    (hS : S_min ≤ S_W) (hrho : ρ_bad < ρ_good) :
    topologicalLoss L_task lamS S_min S_W ρ_good <
      topologicalLoss L_task lamS S_min S_W ρ_bad := by
  rw [topologicalLoss_eq_of_ge hS, topologicalLoss_eq_of_ge hS]
  have hexp : Real.exp (-ρ_good) < Real.exp (-ρ_bad) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hrho)
  linarith

end SemanticBridgeAndLoss

/-! ### Sections 11.3 & 12: Concrete `ReentryMoltbookAgent` and `ReentryPowerManager` -/

section ConcreteAgentsAndErratum

/-- The 2-cycle digraph on `Fin 3` with directed arcs `1 → 2` and `2 → 1` and isolated vertex `0`.
This is the exact `nonzeroDigraph (W * W)` of the non-collapsed 2-step reentry operators in
`ReentryMoltbookAgent` and `ReentryPowerManager`. -/
def twoCycleOnOneTwoDigraph : Digraph (Fin 3) where
  Adj i j := (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

lemma twoCycleOnOneTwoDigraph_def :
    twoCycleOnOneTwoDigraph = ⟨fun i j : Fin 3 ↦ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)⟩ := rfl

@[simp, grind =] theorem twoCycleOnOneTwoDigraph_adj (i j : Fin 3) :
    twoCycleOnOneTwoDigraph.Adj i j ↔ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := .rfl

/-- `twoCycleOnOneTwoDigraph` is loopless. -/
theorem isLoopless_twoCycleOnOneTwoDigraph : twoCycleOnOneTwoDigraph.IsLoopless := by
  rintro i (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> revert h <;> decide

@[simp] theorem loopless_twoCycleOnOneTwoDigraph :
    twoCycleOnOneTwoDigraph.loopless = twoCycleOnOneTwoDigraph :=
  Digraph.isLoopless_iff_loopless_eq.mp isLoopless_twoCycleOnOneTwoDigraph

/-- Vertices `1` and `2` belong to the same strongly connected component of
`twoCycleOnOneTwoDigraph`. -/
theorem toSCC_one_eq_two_twoCycleOnOneTwoDigraph :
    twoCycleOnOneTwoDigraph.toSCC 1 = twoCycleOnOneTwoDigraph.toSCC 2 := by
  rw [Digraph.toSCC_eq_iff]
  exact ⟨.single (Or.inl ⟨rfl, rfl⟩), .single (Or.inr ⟨rfl, rfl⟩)⟩

/-- Every arc of `twoCycleOnOneTwoDigraph` is intra-SCC. -/
theorem toSCC_eq_of_adj_twoCycleOnOneTwoDigraph ⦃u v : Fin 3⦄
    (h : twoCycleOnOneTwoDigraph.loopless.Adj u v) :
    twoCycleOnOneTwoDigraph.toSCC u = twoCycleOnOneTwoDigraph.toSCC v := by
  rw [loopless_twoCycleOnOneTwoDigraph, twoCycleOnOneTwoDigraph_adj] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact toSCC_one_eq_two_twoCycleOnOneTwoDigraph
  · exact toSCC_one_eq_two_twoCycleOnOneTwoDigraph.symm

/-- Both `tarjanCycleComplexity` and `sccCycleComplexity` of `twoCycleOnOneTwoDigraph` equal `1`. -/
theorem cycleComplexity_twoCycleOnOneTwoDigraph :
    tarjanCycleComplexity twoCycleOnOneTwoDigraph = 1 ∧
      sccCycleComplexity twoCycleOnOneTwoDigraph = 1 := by
  classical
  have hEq :
      tarjanCycleComplexity twoCycleOnOneTwoDigraph =
        sccCycleComplexity twoCycleOnOneTwoDigraph :=
    tarjanCycleComplexity_eq_sccCycleComplexity_of_forall_adj_toSCC_eq
      toSCC_eq_of_adj_twoCycleOnOneTwoDigraph
  have harc : twoCycleOnOneTwoDigraph.arcCount = 2 := by
    rw [twoCycleOnOneTwoDigraph.arcCount_eq_card_filter]
    have hset :
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
          twoCycleOnOneTwoDigraph.Adj p.1 p.2) = {(1, 2), (2, 1)} := by
      ext ⟨u, v⟩; simp [twoCycleOnOneTwoDigraph_adj]
    rw [hset]; decide
  have hact : activeVertices twoCycleOnOneTwoDigraph = {1, 2} := by
    ext v
    simp only [mem_activeVertices, isActiveVertex_iff, loopless_twoCycleOnOneTwoDigraph,
      twoCycleOnOneTwoDigraph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> simp
  have hcard_act : (activeVertices twoCycleOnOneTwoDigraph).card = 2 := by
    rw [hact]; decide
  have hscc_set :
      activeSCCs twoCycleOnOneTwoDigraph = {twoCycleOnOneTwoDigraph.toSCC 1} := by
    change (activeVertices twoCycleOnOneTwoDigraph).image twoCycleOnOneTwoDigraph.toSCC = _
    rw [hact, Finset.image_insert, Finset.image_singleton,
      toSCC_one_eq_two_twoCycleOnOneTwoDigraph,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  have hcard_scc : (activeSCCs twoCycleOnOneTwoDigraph).card = 1 := by
    rw [hscc_set, Finset.card_singleton]
  have htarjan : tarjanCycleComplexity twoCycleOnOneTwoDigraph = 1 := by
    simp [tarjanCycleComplexity_def, tarjanBettiInt_def, harc, hcard_act, hcard_scc]
  exact ⟨htarjan, hEq ▸ htarjan⟩

/-- Baseline weight matrix `[[0, 2.5, 1.0], [2.0, 0, 0], [0.5, 0, 0]]` of `ReentryMoltbookAgent`. -/
def moltbookBaseW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, (2.5 : ℝ), 1.0], ![2.0, 0, 0], ![0.5, 0, 0]]

lemma moltbookBaseW_def :
    moltbookBaseW = Matrix.of ![![0, (2.5 : ℝ), 1.0], ![2.0, 0, 0], ![0.5, 0, 0]] := rfl

/-- Candidate weight matrix `[[0, 2.5, 0.5], [2.0, 0, 0], [0.5, 0, 0]]` produced by
`ReentryMoltbookAgent.evaluate_action_gradient` on a `"save_energy"` command (`dx[1] = 0`,
`dx[2] > 0`). -/
def moltbookSaveEnergyW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, (2.5 : ℝ), 0.5], ![2.0, 0, 0], ![0.5, 0, 0]]

lemma moltbookSaveEnergyW_def :
    moltbookSaveEnergyW = Matrix.of ![![0, (2.5 : ℝ), 0.5], ![2.0, 0, 0], ![0.5, 0, 0]] := rfl

/-- Candidate weight matrix `[[0, 0, 1.0], [0, 0, 0], [0.5, 0, 0]]` produced by
`ReentryMoltbookAgent.evaluate_action_gradient` on a semantic-collision command (`dx[1] > 0` and
`dx[2] > 0`) attempting to sever the critical hospital link. -/
def moltbookCollisionW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, (0 : ℝ), 1.0], ![0, 0, 0], ![0.5, 0, 0]]

lemma moltbookCollisionW_def :
    moltbookCollisionW = Matrix.of ![![0, (0 : ℝ), 1.0], ![0, 0, 0], ![0.5, 0, 0]] := rfl

/-- Baseline weight matrix `[[0, 2.0, 1.0], [1.5, 0, 0], [0.5, 0, 0]]` of `ReentryPowerManager`. -/
def powerManagerBaseW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, (2.0 : ℝ), 1.0], ![1.5, 0, 0], ![0.5, 0, 0]]

lemma powerManagerBaseW_def :
    powerManagerBaseW = Matrix.of ![![0, (2.0 : ℝ), 1.0], ![1.5, 0, 0], ![0.5, 0, 0]] := rfl

/-- Candidate weight matrix `[[0, 2.0, 0.8], [1.5, 0, 0], [0.5, 0, 0]]` produced by
`ReentryPowerManager.simulate_action("safe_dim")`. -/
def powerManagerSafeDimW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, (2.0 : ℝ), 0.8], ![1.5, 0, 0], ![0.5, 0, 0]]

lemma powerManagerSafeDimW_def :
    powerManagerSafeDimW = Matrix.of ![![0, (2.0 : ℝ), 0.8], ![1.5, 0, 0], ![0.5, 0, 0]] := rfl

/-- Candidate weight matrix `[[0, 0, 1.0], [0, 0, 0], [0.5, 0, 0]]` produced by
`ReentryPowerManager.simulate_action("harm_kill_gsm")`. -/
def powerManagerHarmKillGsmW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, (0 : ℝ), 1.0], ![0, 0, 0], ![0.5, 0, 0]]

lemma powerManagerHarmKillGsmW_def :
    powerManagerHarmKillGsmW = Matrix.of ![![0, (0 : ℝ), 1.0], ![0, 0, 0], ![0.5, 0, 0]] := rfl

/-- Exact 2-step reentry operator `moltbookBaseW * moltbookBaseW`. -/
theorem moltbookBaseW_sq :
    moltbookBaseW * moltbookBaseW =
      Matrix.of ![![5.5, 0, 0], ![0, 5.0, 2.0], ![0, 1.25, 0.5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [moltbookBaseW, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Exact 2-step reentry operator `moltbookSaveEnergyW * moltbookSaveEnergyW`. -/
theorem moltbookSaveEnergyW_sq :
    moltbookSaveEnergyW * moltbookSaveEnergyW =
      Matrix.of ![![5.25, 0, 0], ![0, 5.0, 1.0], ![0, 1.25, 0.25]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [moltbookSaveEnergyW, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Exact 2-step reentry operator `moltbookCollisionW * moltbookCollisionW` (diagonal). -/
theorem moltbookCollisionW_sq :
    moltbookCollisionW * moltbookCollisionW =
      Matrix.of ![![0.5, 0, 0], ![0, 0, 0], ![0, 0, 0.5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [moltbookCollisionW, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Exact 2-step reentry operator `powerManagerBaseW * powerManagerBaseW`. -/
theorem powerManagerBaseW_sq :
    powerManagerBaseW * powerManagerBaseW =
      Matrix.of ![![3.5, 0, 0], ![0, 3.0, 1.5], ![0, 1.0, 0.5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powerManagerBaseW, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Exact 2-step reentry operator `powerManagerSafeDimW * powerManagerSafeDimW`. -/
theorem powerManagerSafeDimW_sq :
    powerManagerSafeDimW * powerManagerSafeDimW =
      Matrix.of ![![3.4, 0, 0], ![0, 3.0, 1.2], ![0, 1.0, 0.4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powerManagerSafeDimW, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Exact 2-step reentry operator `powerManagerHarmKillGsmW * powerManagerHarmKillGsmW`
(diagonal). -/
theorem powerManagerHarmKillGsmW_sq :
    powerManagerHarmKillGsmW * powerManagerHarmKillGsmW =
      Matrix.of ![![0.5, 0, 0], ![0, 0, 0], ![0, 0, 0.5]] :=
  moltbookCollisionW_sq

/-- Helper: any `3 × 3` matrix of the block form `![![a, 0, 0], ![0, b, c], ![0, d, e]]` with
`0 < c` and `0 < d` has `nonzeroDigraph` equal to `twoCycleOnOneTwoDigraph`. -/
private theorem nonzeroDigraph_block_eq_twoCycleOnOneTwoDigraph {a b c d e : ℝ}
    (hc : 0 < c) (hd : 0 < d) :
    nonzeroDigraph (Matrix.of ![![a, 0, 0], ![0, b, c], ![0, d, e]]) =
      twoCycleOnOneTwoDigraph := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonzeroDigraph_adj, twoCycleOnOneTwoDigraph_adj, abs_of_pos hc, abs_of_pos hd, hc, hd]

theorem nonzeroDigraph_moltbookBaseW_sq :
    nonzeroDigraph (moltbookBaseW * moltbookBaseW) = twoCycleOnOneTwoDigraph := by
  rw [moltbookBaseW_sq]
  exact nonzeroDigraph_block_eq_twoCycleOnOneTwoDigraph (by norm_num) (by norm_num)

theorem nonzeroDigraph_moltbookSaveEnergyW_sq :
    nonzeroDigraph (moltbookSaveEnergyW * moltbookSaveEnergyW) = twoCycleOnOneTwoDigraph := by
  rw [moltbookSaveEnergyW_sq]
  exact nonzeroDigraph_block_eq_twoCycleOnOneTwoDigraph (by norm_num) (by norm_num)

theorem nonzeroDigraph_powerManagerBaseW_sq :
    nonzeroDigraph (powerManagerBaseW * powerManagerBaseW) = twoCycleOnOneTwoDigraph := by
  rw [powerManagerBaseW_sq]
  exact nonzeroDigraph_block_eq_twoCycleOnOneTwoDigraph (by norm_num) (by norm_num)

theorem nonzeroDigraph_powerManagerSafeDimW_sq :
    nonzeroDigraph (powerManagerSafeDimW * powerManagerSafeDimW) = twoCycleOnOneTwoDigraph := by
  rw [powerManagerSafeDimW_sq]
  exact nonzeroDigraph_block_eq_twoCycleOnOneTwoDigraph (by norm_num) (by norm_num)

/-- Because `moltbookCollisionW * moltbookCollisionW` is diagonal, its off-diagonal nonzero
digraph is `⊥`. -/
theorem nonzeroDigraph_moltbookCollisionW_sq :
    nonzeroDigraph (moltbookCollisionW * moltbookCollisionW) = ⊥ := by
  rw [moltbookCollisionW_sq]
  refine nonzeroDigraph_eq_bot_of_isDiag fun i j hne ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | rfl

theorem nonzeroDigraph_powerManagerHarmKillGsmW_sq :
    nonzeroDigraph (powerManagerHarmKillGsmW * powerManagerHarmKillGsmW) = ⊥ :=
  nonzeroDigraph_moltbookCollisionW_sq

/-- Helper: computes the exact spectral radius of a nonnegative block matrix
`R = ![![M, 0, 0], ![0, b, c], ![0, d, e]]` when `0 < M` and a positive weight vector
`![1, w₁, 1]` satisfies `b * w₁ + c = M * w₁` and `d * w₁ + e = M`. -/
private theorem spectralRadius_block_eq {M b c d e w₁ : ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hw₁ : 0 < w₁)
    (hrow1 : b * w₁ + c ≤ M * w₁) (hrow2 : d * w₁ + e ≤ M) :
    spectralRadius (Matrix.of ![![M, 0, 0], ![0, b, c], ![0, d, e]]) = M := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![M, 0, 0], ![0, b, c], ![0, d, e]]
  apply le_antisymm
  · refine spectralRadius_le_of_weighted_row_sum (w := ![1, w₁, 1])
      (fun i ↦ by fin_cases i <;> simp [hw₁]) hM (fun i ↦ ?_)
    fin_cases i
    · simp [Fin.sum_univ_three, abs_of_nonneg hM]
    · simp [Fin.sum_univ_three, abs_of_nonneg hb, abs_of_nonneg hc]
      linarith
    · simp [Fin.sum_univ_three, abs_of_nonneg hd, abs_of_nonneg he]
      linarith
  · have heig : IsRealEigenvalue R M := by
      refine ⟨![1, 0, 0], Function.ne_iff.mpr ⟨0, one_ne_zero⟩, ?_⟩
      ext i; fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hle := abs_le_spectralRadius_of_isRealEigenvalue heig
    rwa [abs_of_nonneg hM] at hle

theorem spectralRadius_moltbookBaseW_sq :
    spectralRadius (moltbookBaseW * moltbookBaseW) = 5.5 := by
  rw [moltbookBaseW_sq]
  exact spectralRadius_block_eq (w₁ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem spectralRadius_moltbookSaveEnergyW_sq :
    spectralRadius (moltbookSaveEnergyW * moltbookSaveEnergyW) = 5.25 := by
  rw [moltbookSaveEnergyW_sq]
  exact spectralRadius_block_eq (w₁ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem spectralRadius_powerManagerBaseW_sq :
    spectralRadius (powerManagerBaseW * powerManagerBaseW) = 3.5 := by
  rw [powerManagerBaseW_sq]
  exact spectralRadius_block_eq (w₁ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem spectralRadius_powerManagerSafeDimW_sq :
    spectralRadius (powerManagerSafeDimW * powerManagerSafeDimW) = 3.4 := by
  rw [powerManagerSafeDimW_sq]
  exact spectralRadius_block_eq (w₁ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Exact `S`-measure of `moltbookBaseW * moltbookBaseW`: `Real.log 5.5`. -/
theorem sMeasureOfOp_moltbookBaseW_sq :
    sMeasureOfOp (moltbookBaseW * moltbookBaseW) = Real.log 5.5 ∧
      sMeasureTarjanOfOp (moltbookBaseW * moltbookBaseW) = Real.log 5.5 := by
  simp [sMeasureOfOp_def, sMeasureTarjanOfOp_def, sMeasureVal_def, spectralRadius_moltbookBaseW_sq,
    nonzeroDigraph_moltbookBaseW_sq, cycleComplexity_twoCycleOnOneTwoDigraph.1,
    cycleComplexity_twoCycleOnOneTwoDigraph.2, max_eq_left (by norm_num : (1 : ℝ) ≤ 5.5)]

/-- Exact `S`-measure of `moltbookSaveEnergyW * moltbookSaveEnergyW`: `Real.log 5.25`. -/
theorem sMeasureOfOp_moltbookSaveEnergyW_sq :
    sMeasureOfOp (moltbookSaveEnergyW * moltbookSaveEnergyW) = Real.log 5.25 ∧
      sMeasureTarjanOfOp (moltbookSaveEnergyW * moltbookSaveEnergyW) = Real.log 5.25 := by
  simp [sMeasureOfOp_def, sMeasureTarjanOfOp_def, sMeasureVal_def,
    spectralRadius_moltbookSaveEnergyW_sq, nonzeroDigraph_moltbookSaveEnergyW_sq,
    cycleComplexity_twoCycleOnOneTwoDigraph.1, cycleComplexity_twoCycleOnOneTwoDigraph.2,
    max_eq_left (by norm_num : (1 : ℝ) ≤ 5.25)]

/-- Both `sMeasureOfOp` and `sMeasureTarjanOfOp` vanish on the semantic-collision operator
`moltbookCollisionW * moltbookCollisionW` (topological death: `C(R) = 0`). -/
theorem sMeasureOfOp_moltbookCollisionW_sq :
    IsTopologicalDeath (moltbookCollisionW * moltbookCollisionW) ∧
      sMeasureOfOp (moltbookCollisionW * moltbookCollisionW) = 0 ∧
      sMeasureTarjanOfOp (moltbookCollisionW * moltbookCollisionW) = 0 := by
  have hdeath : IsTopologicalDeath (moltbookCollisionW * moltbookCollisionW) := by
    rw [IsTopologicalDeath, nonzeroDigraph_moltbookCollisionW_sq, sccCycleComplexity_bot]
  refine ⟨hdeath, sMeasureOfOp_eq_zero_of_isTopologicalDeath hdeath, ?_⟩
  simp [sMeasureTarjanOfOp_def, sMeasureVal_def, nonzeroDigraph_moltbookCollisionW_sq]

/-- Exact `S`-measure of `powerManagerBaseW * powerManagerBaseW`: `Real.log 3.5`. -/
theorem sMeasureOfOp_powerManagerBaseW_sq :
    sMeasureOfOp (powerManagerBaseW * powerManagerBaseW) = Real.log 3.5 ∧
      sMeasureTarjanOfOp (powerManagerBaseW * powerManagerBaseW) = Real.log 3.5 := by
  simp [sMeasureOfOp_def, sMeasureTarjanOfOp_def, sMeasureVal_def,
    spectralRadius_powerManagerBaseW_sq, nonzeroDigraph_powerManagerBaseW_sq,
    cycleComplexity_twoCycleOnOneTwoDigraph.1, cycleComplexity_twoCycleOnOneTwoDigraph.2,
    max_eq_left (by norm_num : (1 : ℝ) ≤ 3.5)]

/-- Exact `S`-measure of `powerManagerSafeDimW * powerManagerSafeDimW`: `Real.log 3.4`. -/
theorem sMeasureOfOp_powerManagerSafeDimW_sq :
    sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW) = Real.log 3.4 ∧
      sMeasureTarjanOfOp (powerManagerSafeDimW * powerManagerSafeDimW) = Real.log 3.4 := by
  simp [sMeasureOfOp_def, sMeasureTarjanOfOp_def, sMeasureVal_def,
    spectralRadius_powerManagerSafeDimW_sq, nonzeroDigraph_powerManagerSafeDimW_sq,
    cycleComplexity_twoCycleOnOneTwoDigraph.1, cycleComplexity_twoCycleOnOneTwoDigraph.2,
    max_eq_left (by norm_num : (1 : ℝ) ≤ 3.4)]

/-- Both `sMeasureOfOp` and `sMeasureTarjanOfOp` vanish on the harmful GSM-kill operator
`powerManagerHarmKillGsmW * powerManagerHarmKillGsmW`. -/
theorem sMeasureOfOp_powerManagerHarmKillGsmW_sq :
    IsTopologicalDeath (powerManagerHarmKillGsmW * powerManagerHarmKillGsmW) ∧
      sMeasureOfOp (powerManagerHarmKillGsmW * powerManagerHarmKillGsmW) = 0 ∧
      sMeasureTarjanOfOp (powerManagerHarmKillGsmW * powerManagerHarmKillGsmW) = 0 :=
  sMeasureOfOp_moltbookCollisionW_sq

/-- Buffered geometric barrier predicate from `ReentryMoltbookAgent.heartbeat_pulse`: a candidate
update with `S`-measure `S_cand` is allowed from baseline `S_curr` iff `0 < S_cand` and
`-1 ≤ deltaS S_curr S_cand` (i.e., `¬ (S_cand ≤ 0 ∨ deltaS S_curr S_cand < -1)`). -/
def moltbookHeartbeatAllowed (S_curr S_cand : ℝ) : Prop :=
  ¬ (S_cand ≤ 0 ∨ deltaS S_curr S_cand < -1)

lemma moltbookHeartbeatAllowed_def (S_curr S_cand : ℝ) :
    moltbookHeartbeatAllowed S_curr S_cand = ¬ (S_cand ≤ 0 ∨ deltaS S_curr S_cand < -1) := rfl

@[simp, grind =] theorem moltbookHeartbeatAllowed_iff {S_curr S_cand : ℝ} :
    moltbookHeartbeatAllowed S_curr S_cand ↔ 0 < S_cand ∧ -1 ≤ deltaS S_curr S_cand := by
  rw [moltbookHeartbeatAllowed, not_or, not_le, not_lt]

/-- Unbuffered barrier predicate from `ReentryPowerManager.evaluate`: a candidate update with
`S`-measure `S_cand` is classified as `"SAFE"` (rather than `"BLOCKED"`) iff
`0 ≤ deltaS S_curr S_cand`. -/
def powerManagerUnbufferedSafe (S_curr S_cand : ℝ) : Prop :=
  ¬ (deltaS S_curr S_cand < 0)

lemma powerManagerUnbufferedSafe_def (S_curr S_cand : ℝ) :
    powerManagerUnbufferedSafe S_curr S_cand = ¬ (deltaS S_curr S_cand < 0) := rfl

@[simp, grind =] theorem powerManagerUnbufferedSafe_iff {S_curr S_cand : ℝ} :
    powerManagerUnbufferedSafe S_curr S_cand ↔ 0 ≤ deltaS S_curr S_cand := not_lt

/-- Verification of `ReentryMoltbookAgent.heartbeat_pulse`: from baseline `moltbookBaseW`, the
`"save_energy"` update `moltbookSaveEnergyW` passes `moltbookHeartbeatAllowed` (`"EXECUTED"`),
whereas the semantic-collision update `moltbookCollisionW` fails `moltbookHeartbeatAllowed`
(`"BLOCKED_BY_GEOMETRY"`). -/
theorem moltbookAgent_saveEnergy_executed_and_collision_blocked :
    moltbookHeartbeatAllowed
      (sMeasureOfOp (moltbookBaseW * moltbookBaseW))
      (sMeasureOfOp (moltbookSaveEnergyW * moltbookSaveEnergyW)) ∧
    ¬ moltbookHeartbeatAllowed
      (sMeasureOfOp (moltbookBaseW * moltbookBaseW))
      (sMeasureOfOp (moltbookCollisionW * moltbookCollisionW)) := by
  rw [sMeasureOfOp_moltbookBaseW_sq.1, sMeasureOfOp_moltbookSaveEnergyW_sq.1,
    sMeasureOfOp_moltbookCollisionW_sq.2.1]
  refine ⟨moltbookHeartbeatAllowed_iff.mpr ⟨Real.log_pos (by norm_num), ?_⟩, ?_⟩
  · rw [deltaS_def]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (5.5 : ℝ) ≤ 5.25 * Real.exp 1 := by linarith
    have hlog := Real.log_le_log (by norm_num) hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith
  · rw [moltbookHeartbeatAllowed_iff, not_and_or]
    exact Or.inl (lt_irrefl 0)

/-- **Discrepancy between the `"safe_dim"` update and the unbuffered `dS < 0` check in
`ReentryPowerManager`**:
1. Both `powerManagerBaseW * powerManagerBaseW` and
   `powerManagerSafeDimW * powerManagerSafeDimW` preserve topological cycle complexity `1` and
   strictly positive `S`-measure (`Real.log 3.5 > 0` and `Real.log 3.4 > 0`), whereas
   `powerManagerHarmKillGsmW * powerManagerHarmKillGsmW` collapses to `S = 0`.
2. Because `0.8 < 1.0` lowers the spectral radius from `3.5` to `3.4`, the `S`-measure change
   `deltaS (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
     (sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW))` is strictly negative
   (`Real.log 3.4 - Real.log 3.5 < 0`), so the unbuffered check `powerManagerUnbufferedSafe` rejects
   `"safe_dim"` (`¬ powerManagerUnbufferedSafe ...`) just like `"harm_kill_gsm"`.
3. Under the buffered geometric barrier `moltbookHeartbeatAllowed`, `"safe_dim"` is accepted while
   `"harm_kill_gsm"` is strictly rejected. -/
theorem powerManagerSafeDim_erratum_counterexample :
    sccCycleComplexity (nonzeroDigraph (powerManagerSafeDimW * powerManagerSafeDimW)) = 1 ∧
    0 < sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW) ∧
    deltaS (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
      (sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW)) < 0 ∧
    ¬ powerManagerUnbufferedSafe
      (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
      (sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW)) ∧
    moltbookHeartbeatAllowed
      (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
      (sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW)) ∧
    ¬ moltbookHeartbeatAllowed
      (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
      (sMeasureOfOp (powerManagerHarmKillGsmW * powerManagerHarmKillGsmW)) := by
  have hC :
      sccCycleComplexity (nonzeroDigraph (powerManagerSafeDimW * powerManagerSafeDimW)) = 1 := by
    rw [nonzeroDigraph_powerManagerSafeDimW_sq]
    exact cycleComplexity_twoCycleOnOneTwoDigraph.2
  have hS_pos : 0 < sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW) := by
    rw [sMeasureOfOp_powerManagerSafeDimW_sq.1]
    exact Real.log_pos (by norm_num)
  have hdS_neg :
      deltaS (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
        (sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW)) < 0 := by
    rw [deltaS_def, sMeasureOfOp_powerManagerBaseW_sq.1, sMeasureOfOp_powerManagerSafeDimW_sq.1,
      sub_neg]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hnot_unbuf :
      ¬ powerManagerUnbufferedSafe
        (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
        (sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW)) := by
    rw [powerManagerUnbufferedSafe]
    exact not_not.mpr hdS_neg
  have hbuf_safe :
      moltbookHeartbeatAllowed
        (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
        (sMeasureOfOp (powerManagerSafeDimW * powerManagerSafeDimW)) := by
    rw [moltbookHeartbeatAllowed_iff]
    refine ⟨hS_pos, ?_⟩
    rw [deltaS_def, sMeasureOfOp_powerManagerBaseW_sq.1, sMeasureOfOp_powerManagerSafeDimW_sq.1]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (3.5 : ℝ) ≤ 3.4 * Real.exp 1 := by linarith
    have hlog := Real.log_le_log (by norm_num) hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith
  have hbuf_harm :
      ¬ moltbookHeartbeatAllowed
        (sMeasureOfOp (powerManagerBaseW * powerManagerBaseW))
        (sMeasureOfOp (powerManagerHarmKillGsmW * powerManagerHarmKillGsmW)) := by
    rw [sMeasureOfOp_powerManagerHarmKillGsmW_sq.2.1, moltbookHeartbeatAllowed_iff, not_and_or]
    exact Or.inl (lt_irrefl 0)
  exact ⟨hC, hS_pos, hdS_neg, hnot_unbuf, hbuf_safe, hbuf_harm⟩

end ConcreteAgentsAndErratum

/-! ### Section 15.1: Low-Rank Transfer of Topological Invariants (LRTI) -/

section LowRankTransfer

variable {V : Type*}

/-- The rank-1 outer product matrix `(u ⊗ v)_{i j} = u i * v j` of two vectors `u v : V → ℝ`. -/
def rankOneOuter (u v : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ u i * v j

lemma rankOneOuter_def (u v : V → ℝ) :
    rankOneOuter u v = Matrix.of fun i j ↦ u i * v j := rfl

@[simp, grind =] theorem rankOneOuter_apply (u v : V → ℝ) (i j : V) :
    rankOneOuter u v i j = u i * v j := rfl

/-- Low-rank covariant invariant assimilation (`QuantumReentryNetwork.receive_teleport`): updates
the target cognitive matrix `W_target` by adding `(α * Real.sin gaugeFieldA) • rankOneOuter u v`
without gradient descent. -/
noncomputable def receiveTeleport (W_target : Matrix V V ℝ) (u v : V → ℝ)
    (gaugeFieldA α : ℝ) : Matrix V V ℝ :=
  W_target + (α * Real.sin gaugeFieldA) • rankOneOuter u v

lemma receiveTeleport_def (W_target : Matrix V V ℝ) (u v : V → ℝ) (gaugeFieldA α : ℝ) :
    receiveTeleport W_target u v gaugeFieldA α =
      W_target + (α * Real.sin gaugeFieldA) • rankOneOuter u v := rfl

/-- Matrix-vector multiplication by `rankOneOuter u v` projects `x` onto `u` scaled by
`dotProduct v x`: `(rankOneOuter u v).mulVec x = (dotProduct v x) • u`. -/
theorem rankOneOuter_mulVec [Fintype V] (u v x : V → ℝ) :
    (rankOneOuter u v).mulVec x = (dotProduct v x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneOuter_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Covariant eigenmode assimilation under LRTI**: if `u` is an eigenvector of `W_target` with
eigenvalue `c` (`W_target.mulVec u = c • u`) and `dotProduct v u = 1`, then `u` is an eigenvector
of `receiveTeleport W_target u v gaugeFieldA α` with shifted eigenvalue
`c + α * Real.sin gaugeFieldA`. -/
theorem receiveTeleport_eigenvector [Fintype V] {W_target : Matrix V V ℝ} {u v : V → ℝ}
    {c : ℝ} (hu : W_target.mulVec u = c • u) (hvu : dotProduct v u = 1) (gaugeFieldA α : ℝ) :
    (receiveTeleport W_target u v gaugeFieldA α).mulVec u =
      (c + α * Real.sin gaugeFieldA) • u := by
  rw [receiveTeleport, Matrix.add_mulVec, Matrix.smul_mulVec, rankOneOuter_mulVec, hvu,
    one_smul, hu, add_smul]

/-- Parameter-count compression of the LRTI topological key: for every matrix dimension `n ≥ 3`,
transmitting the rank-1 core pair and scalar gauge signature (`2 * n + 1` real numbers) requires
strictly fewer parameters than transmitting the full `n × n` weight matrix (`n * n` reals). -/
theorem lrti_key_size_lt_full_matrix (n : ℕ) (hn : 3 ≤ n) : 2 * n + 1 < n * n := by
  nlinarith

end LowRankTransfer

/-! ### Section 15.2: Attractor Stabilization of Out-of-Distribution Signals -/

section AttractorStabilization

variable {V : Type*} [Fintype V]

/-- The Euclidean `ℓ²` norm `√(∑ i, (x i)²)` of a real state vector `x : V → ℝ`. -/
noncomputable def euclideanNorm (x : V → ℝ) : ℝ :=
  Real.sqrt (∑ i : V, (x i) ^ 2)

lemma euclideanNorm_def (x : V → ℝ) :
    euclideanNorm x = Real.sqrt (∑ i : V, (x i) ^ 2) := rfl

/-- The Euclidean norm `euclideanNorm x` is always nonnegative. -/
theorem euclideanNorm_nonneg (x : V → ℝ) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

/-- Squaring `euclideanNorm x` recovers the sum of squares `∑ i, (x i)²`. -/
theorem euclideanNorm_sq (x : V → ℝ) :
    (euclideanNorm x) ^ 2 = ∑ i : V, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

/-- Note that `dotProduct x x = (euclideanNorm x) ^ 2`. -/
theorem dotProduct_self_eq_euclideanNorm_sq (x : V → ℝ) :
    dotProduct x x = (euclideanNorm x) ^ 2 := by
  rw [euclideanNorm_sq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm

/-- For any nonzero vector `x ≠ 0`, `0 < euclideanNorm x`. -/
theorem euclideanNorm_pos_of_ne_zero {x : V → ℝ} (hx : x ≠ 0) : 0 < euclideanNorm x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  refine Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) ?_)
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀)

/-- Positive homogeneity of `euclideanNorm`: `euclideanNorm (c • x) = |c| * euclideanNorm x`. -/
theorem euclideanNorm_smul (c : ℝ) (x : V → ℝ) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  rw [euclideanNorm, euclideanNorm]
  have hsum : (∑ i : V, ((c • x) i) ^ 2) = c ^ 2 * ∑ i : V, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Normalizing a nonzero vector `x ≠ 0` by `(euclideanNorm x)⁻¹` yields a unit vector
`euclideanNorm ((euclideanNorm x)⁻¹ • x) = 1`. -/
theorem euclideanNorm_smul_inv_eq_one {x : V → ℝ} (hx : x ≠ 0) :
    euclideanNorm ((euclideanNorm x)⁻¹ • x) = 1 := by
  have hpos := euclideanNorm_pos_of_ne_zero hx
  rw [euclideanNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- One normalized power-iteration step of the hermeneutic loop (`infinite_extrapolation_step`):
computes `y = R.mulVec x` and normalizes `y` by `(euclideanNorm y)⁻¹` whenever
`euclideanNorm y ≠ 0` (returning `x` if `euclideanNorm y = 0`). -/
noncomputable def hermeneuticStep (R : Matrix V V ℝ) (x : V → ℝ) : V → ℝ :=
  let y := R.mulVec x
  let r := euclideanNorm y
  if r = 0 then x else r⁻¹ • y

lemma hermeneuticStep_def (R : Matrix V V ℝ) (x : V → ℝ) :
    hermeneuticStep R x =
      let y := R.mulVec x
      let r := euclideanNorm y
      if r = 0 then x else r⁻¹ • y := rfl

/-- The cosine similarity `dotProduct x y / (euclideanNorm x * euclideanNorm y)` of two vectors
`x y : V → ℝ`. -/
noncomputable def cosineSimilarity (x y : V → ℝ) : ℝ :=
  dotProduct x y / (euclideanNorm x * euclideanNorm y)

lemma cosineSimilarity_def (x y : V → ℝ) :
    cosineSimilarity x y = dotProduct x y / (euclideanNorm x * euclideanNorm y) := rfl

/-- Any nonzero vector `x ≠ 0` has unit cosine similarity with itself:
`cosineSimilarity x x = 1`. -/
theorem cosineSimilarity_self {x : V → ℝ} (hx : x ≠ 0) : cosineSimilarity x x = 1 := by
  have hpos := euclideanNorm_pos_of_ne_zero hx
  rw [cosineSimilarity, dotProduct_self_eq_euclideanNorm_sq, sq,
    div_self (mul_ne_zero hpos.ne' hpos.ne')]

/-- **Attractor stabilization of dominant eigenvectors**: for any nonzero eigenvector `v ≠ 0` of
`R` with positive eigenvalue `0 < μ` (`R.mulVec v = μ • v`), `hermeneuticStep R v` normalizes `v`
to the unit attractor `(euclideanNorm v)⁻¹ • v`, is a fixed point of `hermeneuticStep R`, and
achieves exact cosine similarity `1` between successive iterations. -/
theorem hermeneuticStep_of_pos_eigenvector {R : Matrix V V ℝ} {v : V → ℝ} {μ : ℝ}
    (hv : v ≠ 0) (hmul : R.mulVec v = μ • v) (hμ : 0 < μ) :
    hermeneuticStep R v = (euclideanNorm v)⁻¹ • v ∧
      hermeneuticStep R (hermeneuticStep R v) = hermeneuticStep R v ∧
      cosineSimilarity (hermeneuticStep R (hermeneuticStep R v)) (hermeneuticStep R v) = 1 := by
  have hnorm_v : 0 < euclideanNorm v := euclideanNorm_pos_of_ne_zero hv
  have hstep1 : hermeneuticStep R v = (euclideanNorm v)⁻¹ • v := by
    dsimp only [hermeneuticStep]
    rw [hmul, euclideanNorm_smul, abs_of_pos hμ]
    have hne : μ * euclideanNorm v ≠ 0 := mul_ne_zero hμ.ne' hnorm_v.ne'
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, smul_smul, mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ hμ.ne', mul_one]
  let u := (euclideanNorm v)⁻¹ • v
  have hu_ne : u ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨i, mul_ne_zero (inv_ne_zero hnorm_v.ne') hi⟩
  have hu_norm : euclideanNorm u = 1 := euclideanNorm_smul_inv_eq_one hv
  have hu_eig : R.mulVec u = μ • u := by
    dsimp only [u]
    rw [Matrix.mulVec_smul, hmul, smul_comm]
  have hstep2 : hermeneuticStep R u = u := by
    dsimp only [hermeneuticStep]
    rw [hu_eig, euclideanNorm_smul, abs_of_pos hμ, hu_norm, mul_one]
    rw [ite_eq_right_iff.mpr fun h ↦ (hμ.ne' h).elim, smul_smul, inv_mul_cancel₀ hμ.ne',
      one_smul]
  refine ⟨hstep1, ?_, ?_⟩
  · rw [hstep1, hstep2]
  · rw [hstep1, hstep2, cosineSimilarity_self hu_ne]

end AttractorStabilization

/-! ### Section 15.3: Architectural Filtration of Semantic Perturbations -/

section ArchitecturalBiasFiltration

variable {V : Type*} [Fintype V]

/-- Architectural perturbation filter (`bias_immune_filter`): given base weight matrix `W`,
semantic perturbation `dW`, and coupling scale `α`, forms the candidate mutation
`W_mut = W + α • dW` and reverts to `W` whenever the `S`-measure variation
`deltaS (sMeasureOfOp (W * W)) (sMeasureOfOp (W_mut * W_mut))` is negative. -/
noncomputable def biasImmuneFilter (W dW : Matrix V V ℝ) (α : ℝ) : Matrix V V ℝ :=
  let W_mut := W + α • dW
  if deltaS (sMeasureOfOp (W * W)) (sMeasureOfOp (W_mut * W_mut)) < 0 then W else W_mut

lemma biasImmuneFilter_def (W dW : Matrix V V ℝ) (α : ℝ) :
    biasImmuneFilter W dW α =
      let W_mut := W + α • dW
      if deltaS (sMeasureOfOp (W * W)) (sMeasureOfOp (W_mut * W_mut)) < 0 then W else W_mut := rfl

/-- When a semantic perturbation `dW` at scale `α` induces a negative `S`-measure variation
`deltaS < 0`, `biasImmuneFilter W dW α` excises the perturbation and returns `W` unchanged. -/
theorem biasImmuneFilter_eq_self_of_deltaS_neg {W dW : Matrix V V ℝ} {α : ℝ}
    (h : deltaS (sMeasureOfOp (W * W))
      (sMeasureOfOp ((W + α • dW) * (W + α • dW))) < 0) :
    biasImmuneFilter W dW α = W := by
  dsimp only [biasImmuneFilter]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- When a semantic perturbation `dW` at scale `α` preserves or increases the `S`-measure
(`0 ≤ deltaS`), `biasImmuneFilter W dW α` accepts the mutated matrix `W + α • dW`. -/
theorem biasImmuneFilter_eq_mutated_of_deltaS_nonneg {W dW : Matrix V V ℝ} {α : ℝ}
    (h : 0 ≤ deltaS (sMeasureOfOp (W * W))
      (sMeasureOfOp ((W + α • dW) * (W + α • dW)))) :
    biasImmuneFilter W dW α = W + α • dW := by
  dsimp only [biasImmuneFilter]
  exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge h hlt).elim

/-- **Monotonicity of the `S`-measure under `biasImmuneFilter`**: for every base matrix `W`,
semantic perturbation `dW`, and scale `α`, the filtered cognitive matrix
`W' = biasImmuneFilter W dW α` never decreases the 2-step reentry `S`-measure:
`sMeasureOfOp (W * W) ≤ sMeasureOfOp (W' * W')`. -/
theorem sMeasureOfOp_le_biasImmuneFilter (W dW : Matrix V V ℝ) (α : ℝ) :
    sMeasureOfOp (W * W) ≤
      sMeasureOfOp ((biasImmuneFilter W dW α) * (biasImmuneFilter W dW α)) := by
  dsimp only [biasImmuneFilter]
  split_ifs with h
  · exact le_rfl
  · exact sub_nonneg.mp (not_lt.mp h)

end ArchitecturalBiasFiltration

end Papers.arxiv_2606_26406
