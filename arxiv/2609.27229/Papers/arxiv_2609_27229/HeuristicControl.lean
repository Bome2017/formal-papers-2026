module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao
   Cao, Guannan Zhang, "Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control
   under Load Uncertainty", arXiv:2609.27229 (v1), https://arxiv.org/abs/2609.27229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   equations, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_27229.DCPowerFlow
public import Papers.arxiv_2609_27229.EnsembleScoreFilter
public import Papers.arxiv_2609_27229.LoadAssimilation
public import Papers.arxiv_2609_27229.StorageProtection

/-!
# Coupled Network Evolution and EnSF-Assisted Heuristic Control (`arXiv:2609.27229v1`)

This module formalizes the sequential coupled network-protection-storage simulator dynamics,
post-protection topology-change DC power flow recomputation, rollout termination and survival
metrics, the Experiment 1 proportional-clipping heuristic feedback controller and uncontrolled
Do-Nothing reference, paired operational survival comparisons, the passive-storage headroom
reversal phenomenon between EnSF and oracle Truth load information, and the end-to-end score-based
EnSF-to-heuristic-dispatch pipeline from *Data-Assimilation-Assisted Reinforcement Learning for
Power Grid Control under Load Uncertainty* (`arXiv:2609.27229`, version `v1`).

## Main declarations

- **Coupled sequential network evolution and rollout survival**:
  `PowerGrid.GridOperationalState`, `PowerGrid.relaysAfterReconnection`,
  `PowerGrid.preStorageSurplus`, `PowerGrid.singleBusStorageInjection`,
  `PowerGrid.coupledNodalInjection`, `PowerGrid.sum_coupledNodalInjection`,
  `PowerGrid.isPowerBalanced_coupledNodalInjection_iff`,
  `PowerGrid.isPowerBalanced_coupledNodalInjection_of_residualPowerMismatch_eq_zero`,
  `PowerGrid.preProtectionDcLineFlow`, `PowerGrid.postStepRelays`,
  `PowerGrid.stepGridOperationalState`, `PowerGrid.postStepDcLineFlow`,
  `PowerGrid.postStepDcLineFlow_of_topology_unchanged`,
  `PowerGrid.postStepDcLineFlow_of_topology_changed`,
  `PowerGrid.postStepDcLineFlow_eq_dcSolvedLineFlow`,
  `PowerGrid.postStepRelays_online_eq_of_lineLoadingRatio_le`,
  `PowerGrid.postStepDcLineFlow_eq_preProtection_of_le`, `PowerGrid.isGridStepTerminated`,
  `PowerGrid.isGridStepTerminated_eq_true_iff`, `PowerGrid.isGridStepTerminated_eq_false_iff`,
  `PowerGrid.isGridStepTerminated_eq_true_iff_not_isUnit_det`, `PowerGrid.rolloutSurvivalSteps`,
  `PowerGrid.rolloutSurvivalSteps_le_horizon`, `PowerGrid.rolloutSurvivalSteps_eq_horizon_iff`,
  `PowerGrid.rolloutSurvivalSteps_eq_iff_of_lt`, `PowerGrid.rolloutSurvivalSteps_mono`.
- **Experiment 1 heuristic feedback controller and load-error sensitivity**:
  `PowerGrid.exp1ControllableGenCount`, `PowerGrid.exp1FixedGenCount`,
  `PowerGrid.exp1FixedGenPerUnit`, `PowerGrid.exp1FixedTotalGen`,
  `PowerGrid.exp1FixedTotalGen_eq_mul`, `PowerGrid.heuristicDoNothingTotalGen`,
  `PowerGrid.heuristicTotalControllableGen`, `PowerGrid.heuristicPerGenDispatch`,
  `PowerGrid.heuristicTotalDispatch`, `PowerGrid.heuristicPreStorageSurplus`,
  `PowerGrid.doNothingPreStorageSurplus`, `PowerGrid.heuristicPerGenDispatch_mem_Icc`,
  `PowerGrid.heuristicTotalDispatch_eq`, `PowerGrid.heuristicPreStorageSurplus_self_eq_zero_iff`,
  `PowerGrid.abs_heuristicTotalControllableGen_sub_le`,
  `PowerGrid.abs_heuristicPerGenDispatch_sub_le`, `PowerGrid.abs_heuristicTotalDispatch_sub_le`,
  `PowerGrid.abs_heuristicPreStorageSurplus_le_of_mem_Icc`,
  `PowerGrid.abs_sum_sub_le_card_mul_instantaneousLoadRmse`,
  `PowerGrid.abs_heuristicPreStorageSurplus_le_card_mul_instantaneousLoadRmse`.
- **Paired survival ordering, passive-storage headroom reversal, and EnSF-dispatch bridge**:
  `PowerGrid.heuristicStorageRollout`, `PowerGrid.doNothingStorageRollout`,
  `PowerGrid.heuristicStorageRollout_mem_Icc`,
  `PowerGrid.doNothingStorageRollout_eq_heuristicStorageRollout`,
  `PowerGrid.heuristicStepTerminated`, `PowerGrid.doNothingStepTerminated`,
  `PowerGrid.heuristicStorageRollout_exp1_const_charge`,
  `PowerGrid.exists_exp1_survival_ordering_witness`,
  `PowerGrid.exists_exp1_ensf_outsurvives_truth_witness`,
  `PowerGrid.ensf_posterior_to_heuristic_dispatch_bridge`.

## Source correspondence

- Section 4.2 (`\label{sec:numerical_network_dynamics}`): sequential reconnection, generation,
  passive storage balancing at a single substation, DC power flow solve, overload relay update, and
  topology-change DC power flow recomputation (`GridOperationalState`, `coupledNodalInjection`,
  `stepGridOperationalState`, `postStepDcLineFlow`, `postStepDcLineFlow_eq_preProtection_of_le`).
- Section 5.1 (`\label{sec:heuristic_results}`) and `\label{eq:heuristic_truth_load}`:
  fixed $680\;\mathrm{MW}$ plus $5 \times [0, 100]\;\mathrm{MW}$ heuristic feedback rule and
  Do-Nothing reference (`heuristicPerGenDispatch`, `heuristicTotalDispatch`,
  `heuristicPreStorageSurplus`, `abs_heuristicPreStorageSurplus_le_card_mul_instantaneousLoadRmse`),
  rollout termination and survival (`isGridStepTerminated`, `rolloutSurvivalSteps`), paired survival
  ordering (`exists_exp1_survival_ordering_witness`), passive-storage headroom reversal
  (`exists_exp1_ensf_outsurvives_truth_witness`), and EnSF-to-dispatch integration
  (`ensf_posterior_to_heuristic_dispatch_bridge`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_27229

namespace PowerGrid

/-! ### 1. Coupled Sequential Network Step, Flow Recomputation, and Rollout Survival -/

/-- Operational physical state of the grid simulator at step $t_n$, pairing stored energy $E_n$
with the protection/cooldown relay state of every transmission line. -/
@[ext]
structure GridOperationalState (L : Type*) where
  /-- Current stored energy $E_n$ (in MWh) of the grid-connected storage device. -/
  storedEnergy : ℝ
  /-- Current overload/cooldown relay state of each transmission line $\ell$. -/
  relays : L → LineRelayState

section CoupledNodalInjections
variable {V L G R D : Type*}

/-- Line relay states immediately after applying admissible controller reconnection requests. -/
def relaysAfterReconnection (relays : L → LineRelayState) (recReq : L → Bool) (ℓ : L) :
    LineRelayState :=
  applyLineReconnection (relays ℓ) (recReq ℓ)
/-- Definitional expansion of `relaysAfterReconnection`. -/
theorem relaysAfterReconnection_def (relays : L → LineRelayState) (recReq : L → Bool) :
    relaysAfterReconnection relays recReq = fun ℓ ↦ applyLineReconnection (relays ℓ) (recReq ℓ) :=
  rfl
/-- Pointwise evaluation of `relaysAfterReconnection`. -/
@[simp, grind =] theorem relaysAfterReconnection_apply (relays : L → LineRelayState)
    (recReq : L → Bool) (ℓ : L) :
    relaysAfterReconnection relays recReq ℓ = applyLineReconnection (relays ℓ) (recReq ℓ) := rfl

/-- Pre-storage active power surplus $\sum_g P_g + \sum_r P_r^{\mathrm{ren}} - \sum_d L_d$. -/
def preStorageSurplus [Fintype G] [Fintype R] [Fintype D]
    (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) : ℝ :=
  (∑ g : G, pGen g) + (∑ r : R, pRen r) - (∑ d : D, pLoad d)
/-- Definitional expansion of `preStorageSurplus`. -/
theorem preStorageSurplus_def [Fintype G] [Fintype R] [Fintype D]
    (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    preStorageSurplus pGen pRen pLoad =
      (∑ g : G, pGen g) + (∑ r : R, pRen r) - (∑ d : D, pLoad d) := rfl

/-- Substation storage injection profile placing net storage power `pS` at `storageBus`. -/
def singleBusStorageInjection [DecidableEq V] (storageBus : V) (pS : ℝ) (v : V) : ℝ :=
  if v = storageBus then pS else 0
/-- Definitional expansion of `singleBusStorageInjection`. -/
theorem singleBusStorageInjection_def [DecidableEq V] (storageBus : V) (pS : ℝ) (v : V) :
    singleBusStorageInjection storageBus pS v = if v = storageBus then pS else 0 := rfl
/-- Evaluation of `singleBusStorageInjection` at `storageBus`. -/
@[simp, grind =] theorem singleBusStorageInjection_self [DecidableEq V]
    (storageBus : V) (pS : ℝ) : singleBusStorageInjection storageBus pS storageBus = pS := by
  simp [singleBusStorageInjection]
/-- Evaluation of `singleBusStorageInjection` away from `storageBus`. -/
@[simp, grind =] theorem singleBusStorageInjection_of_ne [DecidableEq V]
    {storageBus v : V} (pS : ℝ) (hne : v ≠ storageBus) :
    singleBusStorageInjection storageBus pS v = 0 := by simp [singleBusStorageInjection, hne]
/-- Summing `singleBusStorageInjection` across all substations recovers `pS`. -/
@[simp, grind =] theorem sum_singleBusStorageInjection [Fintype V] [DecidableEq V]
    (storageBus : V) (pS : ℝ) : ∑ v : V, singleBusStorageInjection storageBus pS v = pS := by
  simp [singleBusStorageInjection]

/-- Substation nodal active power injection vector resulting from generator dispatch `pGen`,
renewable output `pRen`, physical demand `pLoad`, and passive storage balancing at `storageBus`. -/
noncomputable def coupledNodalInjection [DecidableEq V] [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus : V)
    (sp : StorageSpec) (E : ℝ) (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) : V → ℝ :=
  busInjection genBus renBus loadBus pGen pRen
    (singleBusStorageInjection storageBus
      (passiveStoragePower sp E (preStorageSurplus pGen pRen pLoad))) pLoad
/-- Definitional expansion of `coupledNodalInjection`. -/
theorem coupledNodalInjection_def [DecidableEq V] [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus : V)
    (sp : StorageSpec) (E : ℝ) (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    coupledNodalInjection genBus renBus loadBus storageBus sp E pGen pRen pLoad =
      busInjection genBus renBus loadBus pGen pRen
        (singleBusStorageInjection storageBus
          (passiveStoragePower sp E (preStorageSurplus pGen pRen pLoad))) pLoad := rfl

/-- Total nodal active power injection across the network equals `residualPowerMismatch`. -/
theorem sum_coupledNodalInjection [Fintype V] [DecidableEq V] [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus : V)
    (sp : StorageSpec) (E : ℝ) (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    ∑ v : V, coupledNodalInjection genBus renBus loadBus storageBus sp E pGen pRen pLoad v =
      residualPowerMismatch sp E (preStorageSurplus pGen pRen pLoad) := by
  rw [coupledNodalInjection_def, sum_busInjection, sum_singleBusStorageInjection,
    residualPowerMismatch_def, preStorageSurplus_def]; ring

/-- `coupledNodalInjection` satisfies `IsPowerBalanced` iff `residualPowerMismatch` vanishes. -/
theorem isPowerBalanced_coupledNodalInjection_iff [Fintype V] [DecidableEq V]
    [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus : V)
    (sp : StorageSpec) (E : ℝ) (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    IsPowerBalanced
        (coupledNodalInjection genBus renBus loadBus storageBus sp E pGen pRen pLoad) ↔
      residualPowerMismatch sp E (preStorageSurplus pGen pRen pLoad) = 0 := by
  rw [isPowerBalanced_iff, sum_coupledNodalInjection]

/-- Whenever `residualPowerMismatch = 0`, `coupledNodalInjection` is power-balanced. -/
theorem isPowerBalanced_coupledNodalInjection_of_residualPowerMismatch_eq_zero
    [Fintype V] [DecidableEq V] [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus : V)
    {sp : StorageSpec} {E : ℝ} {pGen : G → ℝ} {pRen : R → ℝ} {pLoad : D → ℝ}
    (hRes : residualPowerMismatch sp E (preStorageSurplus pGen pRen pLoad) = 0) :
    IsPowerBalanced
      (coupledNodalInjection genBus renBus loadBus storageBus sp E pGen pRen pLoad) :=
  (isPowerBalanced_coupledNodalInjection_iff genBus renBus loadBus storageBus sp E pGen pRen
    pLoad).mpr hRes

end CoupledNodalInjections

section FlowRecomputationAndTermination
variable {V L G R D : Type*}

/-- Pre-protection DC line flow solved on the post-reconnection network topology. -/
noncomputable def preProtectionDcLineFlow [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (vRef : V) (relays : L → LineRelayState)
    (recReq : L → Bool) (nodalInj : V → ℝ) : L → ℝ :=
  net.dcSolvedLineFlow (fun ℓ ↦ (relaysAfterReconnection relays recReq ℓ).online) vRef nodalInj
/-- Definitional expansion of `preProtectionDcLineFlow`. -/
theorem preProtectionDcLineFlow_def [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (vRef : V) (relays : L → LineRelayState)
    (recReq : L → Bool) (nodalInj : V → ℝ) :
    preProtectionDcLineFlow net vRef relays recReq nodalInj =
      net.dcSolvedLineFlow (fun ℓ ↦ (relaysAfterReconnection relays recReq ℓ).online)
        vRef nodalInj := rfl

/-- Post-step line relay states updated using loading ratios of `preProtectionDcLineFlow`. -/
noncomputable def postStepRelays [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    (relays : L → LineRelayState) (recReq : L → Bool) (nodalInj : V → ℝ) (ℓ : L) :
    LineRelayState :=
  stepLineProtection ps (relaysAfterReconnection relays recReq ℓ)
    (net.lineLoadingRatio (preProtectionDcLineFlow net vRef relays recReq nodalInj) ℓ)
/-- Definitional expansion of `postStepRelays`. -/
theorem postStepRelays_def [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    (relays : L → LineRelayState) (recReq : L → Bool) (nodalInj : V → ℝ) :
    postStepRelays net ps vRef relays recReq nodalInj = fun ℓ ↦
      stepLineProtection ps (relaysAfterReconnection relays recReq ℓ)
        (net.lineLoadingRatio (preProtectionDcLineFlow net vRef relays recReq nodalInj) ℓ) := rfl
/-- Pointwise evaluation of `postStepRelays`. -/
@[simp, grind =] theorem postStepRelays_apply [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    (relays : L → LineRelayState) (recReq : L → Bool) (nodalInj : V → ℝ) (ℓ : L) :
    postStepRelays net ps vRef relays recReq nodalInj ℓ =
      stepLineProtection ps (relaysAfterReconnection relays recReq ℓ)
        (net.lineLoadingRatio (preProtectionDcLineFlow net vRef relays recReq nodalInj) ℓ) := rfl

/-- Single-step sequential state transition of the coupled grid simulator. -/
noncomputable def stepGridOperationalState [Fintype V] [DecidableEq V] [Fintype L]
    [Fintype G] [Fintype R] [Fintype D]
    (net : TransmissionGrid V L) (sp : StorageSpec) (ps : ProtectionSpec)
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus vRef : V)
    (st : GridOperationalState L) (recReq : L → Bool)
    (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) : GridOperationalState L where
  storedEnergy := passiveNextEnergy sp st.storedEnergy (preStorageSurplus pGen pRen pLoad)
  relays := postStepRelays net ps vRef st.relays recReq
    (coupledNodalInjection genBus renBus loadBus storageBus sp st.storedEnergy pGen pRen pLoad)
/-- Stored energy component of `stepGridOperationalState`. -/
@[simp, grind =] theorem stepGridOperationalState_storedEnergy [Fintype V] [DecidableEq V]
    [Fintype L] [Fintype G] [Fintype R] [Fintype D]
    (net : TransmissionGrid V L) (sp : StorageSpec) (ps : ProtectionSpec)
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus vRef : V)
    (st : GridOperationalState L) (recReq : L → Bool)
    (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    (stepGridOperationalState net sp ps genBus renBus loadBus storageBus vRef st recReq
      pGen pRen pLoad).storedEnergy =
      passiveNextEnergy sp st.storedEnergy (preStorageSurplus pGen pRen pLoad) := rfl
/-- Relay map component of `stepGridOperationalState`. -/
@[simp, grind =] theorem stepGridOperationalState_relays [Fintype V] [DecidableEq V]
    [Fintype L] [Fintype G] [Fintype R] [Fintype D]
    (net : TransmissionGrid V L) (sp : StorageSpec) (ps : ProtectionSpec)
    (genBus : G → V) (renBus : R → V) (loadBus : D → V) (storageBus vRef : V)
    (st : GridOperationalState L) (recReq : L → Bool)
    (pGen : G → ℝ) (pRen : R → ℝ) (pLoad : D → ℝ) :
    (stepGridOperationalState net sp ps genBus renBus loadBus storageBus vRef st recReq
      pGen pRen pLoad).relays =
      postStepRelays net ps vRef st.relays recReq
        (coupledNodalInjection genBus renBus loadBus storageBus sp st.storedEnergy
          pGen pRen pLoad) := rfl

/-- End-of-step DC line flow: retains `preProtectionDcLineFlow` if line protection leaves every
line's online status unchanged, and recomputes `dcSolvedLineFlow` on the updated post-protection
network topology whenever any line trips. -/
noncomputable def postStepDcLineFlow [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    (relays : L → LineRelayState) (recReq : L → Bool) (nodalInj : V → ℝ) : L → ℝ := by
  classical
  let flow₁ := preProtectionDcLineFlow net vRef relays recReq nodalInj
  let relaysNext := postStepRelays net ps vRef relays recReq nodalInj
  exact if ∀ ℓ : L, (relaysNext ℓ).online = (relaysAfterReconnection relays recReq ℓ).online
    then flow₁
    else net.dcSolvedLineFlow (fun ℓ ↦ (relaysNext ℓ).online) vRef nodalInj
/-- Definitional conditional expansion of `postStepDcLineFlow`. -/
theorem postStepDcLineFlow_def [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    (relays : L → LineRelayState) (recReq : L → Bool) (nodalInj : V → ℝ) :
    postStepDcLineFlow net ps vRef relays recReq nodalInj = by
      classical
      exact if ∀ ℓ : L, (postStepRelays net ps vRef relays recReq nodalInj ℓ).online =
          (relaysAfterReconnection relays recReq ℓ).online
        then preProtectionDcLineFlow net vRef relays recReq nodalInj
        else net.dcSolvedLineFlow
          (fun ℓ ↦ (postStepRelays net ps vRef relays recReq nodalInj ℓ).online)
          vRef nodalInj := rfl

/-- When line protection preserves every line's online status, `postStepDcLineFlow` coincides with
`preProtectionDcLineFlow`. -/
theorem postStepDcLineFlow_of_topology_unchanged [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    {relays : L → LineRelayState} {recReq : L → Bool} {nodalInj : V → ℝ}
    (hSame : ∀ ℓ : L, (postStepRelays net ps vRef relays recReq nodalInj ℓ).online =
      (relaysAfterReconnection relays recReq ℓ).online) :
    postStepDcLineFlow net ps vRef relays recReq nodalInj =
      preProtectionDcLineFlow net vRef relays recReq nodalInj := by
  unfold postStepDcLineFlow; simp only [hSame, implies_true, ↓reduceIte]

/-- When line protection changes the active topology, `postStepDcLineFlow` recomputes
`dcSolvedLineFlow` on the updated post-protection online topology. -/
theorem postStepDcLineFlow_of_topology_changed [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    {relays : L → LineRelayState} {recReq : L → Bool} {nodalInj : V → ℝ}
    (hChanged : ∃ ℓ : L, (postStepRelays net ps vRef relays recReq nodalInj ℓ).online ≠
      (relaysAfterReconnection relays recReq ℓ).online) :
    postStepDcLineFlow net ps vRef relays recReq nodalInj =
      net.dcSolvedLineFlow
        (fun ℓ ↦ (postStepRelays net ps vRef relays recReq nodalInj ℓ).online)
        vRef nodalInj := by
  have hNotAll : ¬∀ ℓ : L, (postStepRelays net ps vRef relays recReq nodalInj ℓ).online =
      (relaysAfterReconnection relays recReq ℓ).online := by
    rcases hChanged with ⟨ℓ, hne⟩; exact fun hAll ↦ hne (hAll ℓ)
  unfold postStepDcLineFlow; simp only [hNotAll, ↓reduceIte]

/-- Unified characterization: `postStepDcLineFlow` always equals `dcSolvedLineFlow` on the
post-protection online status map `(postStepRelays ... ℓ).online`. -/
theorem postStepDcLineFlow_eq_dcSolvedLineFlow [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    (relays : L → LineRelayState) (recReq : L → Bool) (nodalInj : V → ℝ) :
    postStepDcLineFlow net ps vRef relays recReq nodalInj =
      net.dcSolvedLineFlow
        (fun ℓ ↦ (postStepRelays net ps vRef relays recReq nodalInj ℓ).online)
        vRef nodalInj := by
  classical
  by_cases hSame : ∀ ℓ : L, (postStepRelays net ps vRef relays recReq nodalInj ℓ).online =
      (relaysAfterReconnection relays recReq ℓ).online
  · rw [postStepDcLineFlow_of_topology_unchanged net ps vRef hSame, preProtectionDcLineFlow_def]
    congr 1; exact funext fun ℓ ↦ (hSame ℓ).symm
  · push Not at hSame; exact postStepDcLineFlow_of_topology_changed net ps vRef hSame

/-- When no line exceeds `ps.overloadThreshold` under `preProtectionDcLineFlow`, line protection
leaves every line's online status unchanged. -/
theorem postStepRelays_online_eq_of_lineLoadingRatio_le [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    {relays : L → LineRelayState} {recReq : L → Bool} {nodalInj : V → ℝ}
    (hLe : ∀ ℓ : L,
      net.lineLoadingRatio (preProtectionDcLineFlow net vRef relays recReq nodalInj) ℓ ≤
        ps.overloadThreshold) (ℓ : L) :
    (postStepRelays net ps vRef relays recReq nodalInj ℓ).online =
      (relaysAfterReconnection relays recReq ℓ).online := by
  rw [postStepRelays_apply]
  cases hOn : (relaysAfterReconnection relays recReq ℓ).online
  · rw [stepLineProtection_of_offline ps hOn]
  · rw [stepLineProtection_of_online_of_le ps hOn (hLe ℓ), healthyRelayState_online]

/-- When every line's loading ratio under `preProtectionDcLineFlow` is at most
`ps.overloadThreshold`, no line trips and `postStepDcLineFlow` equals `preProtectionDcLineFlow`. -/
theorem postStepDcLineFlow_eq_preProtection_of_le [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (ps : ProtectionSpec) (vRef : V)
    {relays : L → LineRelayState} {recReq : L → Bool} {nodalInj : V → ℝ}
    (hLe : ∀ ℓ : L,
      net.lineLoadingRatio (preProtectionDcLineFlow net vRef relays recReq nodalInj) ℓ ≤
        ps.overloadThreshold) :
    postStepDcLineFlow net ps vRef relays recReq nodalInj =
      preProtectionDcLineFlow net vRef relays recReq nodalInj :=
  postStepDcLineFlow_of_topology_unchanged net ps vRef
    (postStepRelays_online_eq_of_lineLoadingRatio_le net ps vRef hLe)

/-- Step-level rollout termination check: returns `true` when the active network graph is
disconnected, when post-storage residual active power mismatch exceeds `mismatchTol`, or (when
`enforcedStorageBoundary = true`) when next-step stored energy reaches or crosses $0$ or
$\overline{E}$. -/
noncomputable def isGridStepTerminated (net : TransmissionGrid V L) (sp : StorageSpec)
    (mismatchTol : ℝ) (enforcedStorageBoundary : Bool) (onlineNext : L → Bool)
    (E surplus : ℝ) : Bool := by
  classical
  let E' := passiveNextEnergy sp E surplus
  exact decide (¬(net.activeSimpleGraph onlineNext).Connected ∨
    mismatchTol < |residualPowerMismatch sp E surplus| ∨
    (enforcedStorageBoundary = true ∧ (E' ≤ 0 ∨ sp.cap ≤ E')))
/-- Definitional expansion of `isGridStepTerminated`. -/
theorem isGridStepTerminated_def (net : TransmissionGrid V L) (sp : StorageSpec)
    (mismatchTol : ℝ) (enforcedStorageBoundary : Bool) (onlineNext : L → Bool) (E surplus : ℝ) :
    isGridStepTerminated net sp mismatchTol enforcedStorageBoundary onlineNext E surplus = by
      classical
      exact decide (¬(net.activeSimpleGraph onlineNext).Connected ∨
        mismatchTol < |residualPowerMismatch sp E surplus| ∨
        (enforcedStorageBoundary = true ∧
          (passiveNextEnergy sp E surplus ≤ 0 ∨ sp.cap ≤ passiveNextEnergy sp E surplus))) := rfl

/-- Characterization of `isGridStepTerminated = true` as active-graph disconnection, excessive
residual power mismatch, or enforced storage-boundary saturation. -/
@[simp, grind =] theorem isGridStepTerminated_eq_true_iff (net : TransmissionGrid V L)
    (sp : StorageSpec) (mismatchTol : ℝ) (enforcedStorageBoundary : Bool)
    (onlineNext : L → Bool) (E surplus : ℝ) :
    isGridStepTerminated net sp mismatchTol enforcedStorageBoundary onlineNext E surplus = true ↔
      ¬(net.activeSimpleGraph onlineNext).Connected ∨
        mismatchTol < |residualPowerMismatch sp E surplus| ∨
        (enforcedStorageBoundary = true ∧
          (passiveNextEnergy sp E surplus ≤ 0 ∨ sp.cap ≤ passiveNextEnergy sp E surplus)) := by
  unfold isGridStepTerminated; classical exact decide_eq_true_iff

/-- Characterization of `isGridStepTerminated = false` (step survival). -/
@[simp, grind =] theorem isGridStepTerminated_eq_false_iff (net : TransmissionGrid V L)
    (sp : StorageSpec) (mismatchTol : ℝ) (enforcedStorageBoundary : Bool)
    (onlineNext : L → Bool) (E surplus : ℝ) :
    isGridStepTerminated net sp mismatchTol enforcedStorageBoundary onlineNext E surplus = false ↔
      (net.activeSimpleGraph onlineNext).Connected ∧
        |residualPowerMismatch sp E surplus| ≤ mismatchTol ∧
        (enforcedStorageBoundary = true →
          0 < passiveNextEnergy sp E surplus ∧ passiveNextEnergy sp E surplus < sp.cap) := by
  rw [Bool.eq_false_iff, ne_eq, isGridStepTerminated_eq_true_iff]; push Not; rfl

/-- Grounded-susceptance singularity bridge: under positive online susceptances, step termination
is equivalent to grounded susceptance matrix singularity (`¬IsUnit det`), excessive residual power
mismatch, or enforced storage-boundary saturation. -/
theorem isGridStepTerminated_eq_true_iff_not_isUnit_det [Fintype V] [DecidableEq V] [Fintype L]
    (net : TransmissionGrid V L) (sp : StorageSpec) (mismatchTol : ℝ)
    (enforcedStorageBoundary : Bool) (onlineNext : L → Bool) (vRef : V) (E surplus : ℝ)
    (hb : ∀ ℓ : L, onlineNext ℓ = true → 0 < net.susceptance ℓ) :
    isGridStepTerminated net sp mismatchTol enforcedStorageBoundary onlineNext E surplus = true ↔
      ¬IsUnit (net.groundedSusceptanceMatrix onlineNext vRef).det ∨
        mismatchTol < |residualPowerMismatch sp E surplus| ∨
        (enforcedStorageBoundary = true ∧
          (passiveNextEnergy sp E surplus ≤ 0 ∨ sp.cap ≤ passiveNextEnergy sp E surplus)) := by
  rw [isGridStepTerminated_eq_true_iff,
    net.isUnit_det_groundedSusceptanceMatrix_iff_connected onlineNext vRef hb]

/-- Rollout survival step count up to evaluation `horizon`: returns the first step index
`n < horizon` at which `terminated n = true`, or `horizon` if no step in `{0, ..., horizon - 1}`
terminates. -/
def rolloutSurvivalSteps (terminated : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | H + 1 => if terminated 0 then 0 else 1 + rolloutSurvivalSteps (fun n ↦ terminated (n + 1)) H
/-- Zero-horizon base case for `rolloutSurvivalSteps`. -/
@[simp, grind =] theorem rolloutSurvivalSteps_zero (terminated : ℕ → Bool) :
    rolloutSurvivalSteps terminated 0 = 0 := rfl
/-- Recursive unfolding of `rolloutSurvivalSteps` on `H + 1`. -/
theorem rolloutSurvivalSteps_succ (terminated : ℕ → Bool) (H : ℕ) :
    rolloutSurvivalSteps terminated (H + 1) =
      if terminated 0 then 0 else 1 + rolloutSurvivalSteps (fun n ↦ terminated (n + 1)) H := rfl

/-- Rollout survival never exceeds the evaluation horizon. -/
theorem rolloutSurvivalSteps_le_horizon (terminated : ℕ → Bool) (horizon : ℕ) :
    rolloutSurvivalSteps terminated horizon ≤ horizon := by
  induction horizon generalizing terminated with
  | zero => exact le_rfl
  | succ H ih =>
    rw [rolloutSurvivalSteps_succ]
    have hTail := ih (fun n ↦ terminated (n + 1))
    split_ifs <;> omega

/-- A rollout reaches the full evaluation `horizon` iff `terminated n = false` for all
`n < horizon`. -/
theorem rolloutSurvivalSteps_eq_horizon_iff (terminated : ℕ → Bool) (horizon : ℕ) :
    rolloutSurvivalSteps terminated horizon = horizon ↔
      ∀ n < horizon, terminated n = false := by
  induction horizon generalizing terminated with
  | zero => simp
  | succ H ih =>
    rw [rolloutSurvivalSteps_succ]
    cases h0 : terminated 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hEq n hn ↦ ?_, fun hAll ↦ ?_⟩
      · have hAll := (ih (fun n ↦ terminated (n + 1))).mp (by omega)
        cases n with
        | zero => exact h0
        | succ m => exact hAll m (Nat.lt_of_succ_lt_succ hn)
      · have hTail := (ih (fun n ↦ terminated (n + 1))).mpr
          fun m hm ↦ hAll (m + 1) (Nat.succ_lt_succ hm)
        omega
    · simp only [↓reduceIte, Nat.zero_ne_add_one, false_iff]
      intro hAll
      have hFalse := hAll 0 (Nat.zero_lt_succ H)
      rw [h0] at hFalse; exact Bool.noConfusion hFalse

/-- Exact first-stopping-time characterization: for `k < horizon`, `rolloutSurvivalSteps` equals
`k` iff step `k` terminates and all earlier steps `j < k` survive. -/
theorem rolloutSurvivalSteps_eq_iff_of_lt (terminated : ℕ → Bool) {k horizon : ℕ}
    (hk : k < horizon) :
    rolloutSurvivalSteps terminated horizon = k ↔
      terminated k = true ∧ ∀ j < k, terminated j = false := by
  induction horizon generalizing terminated k with
  | zero => omega
  | succ H ih =>
    rw [rolloutSurvivalSteps_succ]
    cases k with
    | zero => cases h0 : terminated 0 <;> simp
    | succ m =>
      have hm : m < H := Nat.lt_of_succ_lt_succ hk
      cases h0 : terminated 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_comm 1, Nat.add_right_cancel_iff,
          ih (fun n ↦ terminated (n + 1)) hm]
        refine ⟨fun ⟨hTerm, hPrev⟩ ↦ ⟨hTerm, fun j hj ↦ ?_⟩,
          fun ⟨hTerm, hPrev⟩ ↦ ⟨hTerm, fun j hj ↦ hPrev (j + 1) (Nat.succ_lt_succ hj)⟩⟩
        cases j with
        | zero => exact h0
        | succ r => exact hPrev r (Nat.lt_of_succ_lt_succ hj)
      · simp only [↓reduceIte, Nat.zero_ne_add_one, false_iff, not_and]
        intro _ hPrev
        have hFalse := hPrev 0 (Nat.zero_lt_succ m)
        rw [h0] at hFalse; exact Bool.noConfusion hFalse

/-- Survival monotonicity: if every termination event of `terminated₂` before `horizon` also
triggers `terminated₁`, then `terminated₁` survives no longer than `terminated₂`. -/
theorem rolloutSurvivalSteps_mono {terminated₁ terminated₂ : ℕ → Bool} {horizon : ℕ}
    (hImp : ∀ n < horizon, terminated₂ n = true → terminated₁ n = true) :
    rolloutSurvivalSteps terminated₁ horizon ≤ rolloutSurvivalSteps terminated₂ horizon := by
  induction horizon generalizing terminated₁ terminated₂ with
  | zero => exact le_rfl
  | succ H ih =>
    rw [rolloutSurvivalSteps_succ, rolloutSurvivalSteps_succ]
    cases h1 : terminated₁ 0
    · have h2 : terminated₂ 0 = false := by
        cases h2c : terminated₂ 0
        · rfl
        · exact absurd (hImp 0 (Nat.zero_lt_succ H) h2c) (by simp [h1])
      rw [h2]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.add_le_add_left (ih fun n hn ↦ hImp (n + 1) (Nat.succ_lt_succ hn)) 1
    · simp

end FlowRecomputationAndTermination

/-! ### 2. Heuristic Feedback Controller, Do-Nothing Reference, and Load-Error Sensitivity -/

section HeuristicFeedbackController

/-- Number of continuously controlled generators ($5$) in Experiment 1. -/
def exp1ControllableGenCount : ℕ := 5
/-- Definitional value of `exp1ControllableGenCount`. -/
@[simp, grind =] theorem exp1ControllableGenCount_eq : exp1ControllableGenCount = 5 := rfl

/-- Number of fixed-output generators ($17$) in Experiment 1. -/
def exp1FixedGenCount : ℕ := 17
/-- Definitional value of `exp1FixedGenCount`. -/
@[simp, grind =] theorem exp1FixedGenCount_eq : exp1FixedGenCount = 17 := rfl

/-- Constant active power output ($40\;\mathrm{MW}$) of each fixed generator in Experiment 1. -/
def exp1FixedGenPerUnit : ℝ := 40
/-- Definitional value of `exp1FixedGenPerUnit`. -/
@[simp, grind =] theorem exp1FixedGenPerUnit_eq : exp1FixedGenPerUnit = 40 := rfl

/-- Aggregate fixed active power generation ($17 \times 40 = 680\;\mathrm{MW}$) in Experiment 1. -/
def exp1FixedTotalGen : ℝ := 680
/-- Definitional value of `exp1FixedTotalGen`. -/
@[simp, grind =] theorem exp1FixedTotalGen_eq : exp1FixedTotalGen = 680 := rfl

/-- Aggregate fixed generation equals `exp1FixedGenCount * exp1FixedGenPerUnit = 680` MW. -/
theorem exp1FixedTotalGen_eq_mul :
    (exp1FixedGenCount : ℝ) * exp1FixedGenPerUnit = exp1FixedTotalGen := by norm_num

/-- Total generation under the uncontrolled Do-Nothing reference ($680\;\mathrm{MW}$ fixed). -/
def heuristicDoNothingTotalGen : ℝ := exp1FixedTotalGen
/-- Definitional expansion of `heuristicDoNothingTotalGen`. -/
@[simp, grind =] theorem heuristicDoNothingTotalGen_eq : heuristicDoNothingTotalGen = 680 := rfl

/-- Aggregate controllable generation request (in MW) computed from `totalVisLoad` by subtracting
`exp1FixedTotalGen` and clipping to $[0, 500]\;\mathrm{MW}$. -/
noncomputable def heuristicTotalControllableGen (totalVisLoad : ℝ) : ℝ :=
  max 0 (min 500 (totalVisLoad - exp1FixedTotalGen))
/-- Definitional expansion of `heuristicTotalControllableGen`. -/
theorem heuristicTotalControllableGen_def (totalVisLoad : ℝ) :
    heuristicTotalControllableGen totalVisLoad =
      max 0 (min 500 (totalVisLoad - exp1FixedTotalGen)) := rfl

/-- Equal per-generator active power dispatch (in MW) allocated to each of the five controllable
generators under the Experiment 1 heuristic feedback rule. -/
noncomputable def heuristicPerGenDispatch (totalVisLoad : ℝ) : ℝ :=
  heuristicTotalControllableGen totalVisLoad / 5
/-- Definitional expansion of `heuristicPerGenDispatch`. -/
theorem heuristicPerGenDispatch_def (totalVisLoad : ℝ) :
    heuristicPerGenDispatch totalVisLoad = heuristicTotalControllableGen totalVisLoad / 5 := rfl

/-- Total system active power generation (in MW) combining the five heuristic-dispatched
controllable generators with `exp1FixedTotalGen`. -/
noncomputable def heuristicTotalDispatch (totalVisLoad : ℝ) : ℝ :=
  5 * heuristicPerGenDispatch totalVisLoad + exp1FixedTotalGen
/-- Definitional expansion of `heuristicTotalDispatch`. -/
theorem heuristicTotalDispatch_def (totalVisLoad : ℝ) :
    heuristicTotalDispatch totalVisLoad =
      5 * heuristicPerGenDispatch totalVisLoad + exp1FixedTotalGen := rfl

/-- Pre-storage active power surplus (in MW) under heuristic generator feedback when the controller
observes `totalVisLoad` and the physical network demands `totalTrueLoad`. -/
noncomputable def heuristicPreStorageSurplus (totalVisLoad totalTrueLoad : ℝ) : ℝ :=
  heuristicTotalDispatch totalVisLoad - totalTrueLoad
/-- Definitional expansion of `heuristicPreStorageSurplus`. -/
theorem heuristicPreStorageSurplus_def (totalVisLoad totalTrueLoad : ℝ) :
    heuristicPreStorageSurplus totalVisLoad totalTrueLoad =
      heuristicTotalDispatch totalVisLoad - totalTrueLoad := rfl

/-- Pre-storage active power surplus (in MW) under the uncontrolled Do-Nothing reference. -/
def doNothingPreStorageSurplus (totalTrueLoad : ℝ) : ℝ :=
  heuristicDoNothingTotalGen - totalTrueLoad
/-- Definitional expansion of `doNothingPreStorageSurplus`. -/
theorem doNothingPreStorageSurplus_def (totalTrueLoad : ℝ) :
    doNothingPreStorageSurplus totalTrueLoad = heuristicDoNothingTotalGen - totalTrueLoad := rfl

/-- `heuristicTotalControllableGen` always lies in $[0, 500]\;\mathrm{MW}$. -/
theorem heuristicTotalControllableGen_mem_Icc (totalVisLoad : ℝ) :
    heuristicTotalControllableGen totalVisLoad ∈ Set.Icc 0 500 :=
  ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 500 _)⟩

/-- Each controllable generator's heuristic dispatch always lies in $[0, 100]\;\mathrm{MW}$. -/
theorem heuristicPerGenDispatch_mem_Icc (totalVisLoad : ℝ) :
    heuristicPerGenDispatch totalVisLoad ∈ Set.Icc 0 100 := by
  rcases heuristicTotalControllableGen_mem_Icc totalVisLoad with ⟨h0, h500⟩
  rw [heuristicPerGenDispatch_def]; exact ⟨by linarith, by linarith⟩

/-- Closed-form clipping identity: total heuristic generation clips `totalVisLoad` to the system
generation range $[680, 1180]\;\mathrm{MW}$. -/
theorem heuristicTotalDispatch_eq (totalVisLoad : ℝ) :
    heuristicTotalDispatch totalVisLoad = max 680 (min 1180 totalVisLoad) := by
  rw [heuristicTotalDispatch_def, heuristicPerGenDispatch_def, heuristicTotalControllableGen_def,
    exp1FixedTotalGen_eq]
  have hCancel : 5 * (max 0 (min 500 (totalVisLoad - 680)) / 5) + 680 =
      max 0 (min 500 (totalVisLoad - 680)) + 680 := by ring
  rw [hCancel]
  rcases le_total totalVisLoad 680 with hLow | hMid
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_left hLow]; ring
  · rcases le_total totalVisLoad 1180 with hLe | hHigh
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right hLe,
        max_eq_right hMid]; ring
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_left hHigh,
        max_eq_right (by norm_num)]; ring

/-- Total heuristic dispatch always lies in $[680, 1180]\;\mathrm{MW}$. -/
theorem heuristicTotalDispatch_mem_Icc (totalVisLoad : ℝ) :
    heuristicTotalDispatch totalVisLoad ∈ Set.Icc 680 1180 := by
  rw [heuristicTotalDispatch_eq]
  exact ⟨le_max_left 680 _, max_le (by norm_num) (min_le_left 1180 _)⟩

/-- Below $680\;\mathrm{MW}$ visible load, total heuristic dispatch equals $680\;\mathrm{MW}$. -/
theorem heuristicTotalDispatch_of_le_fixed {totalVisLoad : ℝ} (hLe : totalVisLoad ≤ 680) :
    heuristicTotalDispatch totalVisLoad = 680 := by
  rw [heuristicTotalDispatch_eq, min_eq_right (by linarith), max_eq_left hLe]

/-- Within $[680, 1180]\;\mathrm{MW}$, total heuristic dispatch matches visible load identically. -/
theorem heuristicTotalDispatch_of_mem_Icc {totalVisLoad : ℝ}
    (hMem : totalVisLoad ∈ Set.Icc 680 1180) :
    heuristicTotalDispatch totalVisLoad = totalVisLoad := by
  rw [heuristicTotalDispatch_eq, min_eq_right hMem.2, max_eq_right hMem.1]

/-- Above $1180\;\mathrm{MW}$ visible load, total heuristic dispatch equals $1180\;\mathrm{MW}$. -/
theorem heuristicTotalDispatch_of_ge_max {totalVisLoad : ℝ} (hGe : 1180 ≤ totalVisLoad) :
    heuristicTotalDispatch totalVisLoad = 1180 := by
  rw [heuristicTotalDispatch_eq, min_eq_left hGe, max_eq_right (by norm_num)]

/-- Under oracle load information (`totalVisLoad = totalTrueLoad`), pre-storage surplus vanishes if
and only if total load lies within $[680, 1180]\;\mathrm{MW}$. -/
theorem heuristicPreStorageSurplus_self_eq_zero_iff (totalLoad : ℝ) :
    heuristicPreStorageSurplus totalLoad totalLoad = 0 ↔ totalLoad ∈ Set.Icc 680 1180 := by
  rw [heuristicPreStorageSurplus_def, sub_eq_zero]
  refine ⟨fun hEq ↦ ?_, heuristicTotalDispatch_of_mem_Icc⟩
  have hMem := heuristicTotalDispatch_mem_Icc totalLoad
  rwa [hEq] at hMem

private lemma abs_clip_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hMin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · simp [min_eq_left hbx, min_eq_left hby]
    · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hxb, min_eq_right hyb]
  refine le_trans ?_ hMin
  rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · simp [max_eq_left hxa, max_eq_left hya]

/-- Non-expansiveness ($1$-Lipschitz continuity) of `heuristicTotalControllableGen`. -/
theorem abs_heuristicTotalControllableGen_sub_le (L₁ L₂ : ℝ) :
    |heuristicTotalControllableGen L₁ - heuristicTotalControllableGen L₂| ≤ |L₁ - L₂| := by
  rw [heuristicTotalControllableGen_def, heuristicTotalControllableGen_def]
  have hSub : |(L₁ - exp1FixedTotalGen) - (L₂ - exp1FixedTotalGen)| = |L₁ - L₂| := by
    congr 1; ring
  exact (abs_clip_sub_le 0 500 _ _).trans_eq hSub

/-- Per-generator heuristic dispatch sensitivity: load-estimation differences are attenuated by
$1/5$. -/
theorem abs_heuristicPerGenDispatch_sub_le (L₁ L₂ : ℝ) :
    |heuristicPerGenDispatch L₁ - heuristicPerGenDispatch L₂| ≤ |L₁ - L₂| / 5 := by
  rw [heuristicPerGenDispatch_def, heuristicPerGenDispatch_def, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  exact div_le_div_of_nonneg_right (abs_heuristicTotalControllableGen_sub_le L₁ L₂) (by norm_num)

/-- Non-expansiveness ($1$-Lipschitz continuity) of `heuristicTotalDispatch`. -/
theorem abs_heuristicTotalDispatch_sub_le (L₁ L₂ : ℝ) :
    |heuristicTotalDispatch L₁ - heuristicTotalDispatch L₂| ≤ |L₁ - L₂| := by
  rw [heuristicTotalDispatch_eq, heuristicTotalDispatch_eq]
  exact abs_clip_sub_le 680 1180 L₁ L₂

/-- When physical total load lies inside $[680, 1180]\;\mathrm{MW}$, the magnitude of the
pre-storage active power mismatch is bounded above by $|L^{\mathrm{vis}} - L^{\mathrm{true}}|$. -/
theorem abs_heuristicPreStorageSurplus_le_of_mem_Icc (totalVisLoad : ℝ) {totalTrueLoad : ℝ}
    (hMem : totalTrueLoad ∈ Set.Icc 680 1180) :
    |heuristicPreStorageSurplus totalVisLoad totalTrueLoad| ≤
      |totalVisLoad - totalTrueLoad| := by
  rw [heuristicPreStorageSurplus_def]
  nth_rw 1 [← heuristicTotalDispatch_of_mem_Icc hMem]
  exact abs_heuristicTotalDispatch_sub_le totalVisLoad totalTrueLoad

/-- Spatial Cauchy–Schwarz bound: aggregate load-estimation error across device set `D` is bounded
by `|D| * instantaneousLoadRmse lVis lTrue`. -/
theorem abs_sum_sub_le_card_mul_instantaneousLoadRmse {D : Type*} [Fintype D]
    (lVis lTrue : D → ℝ) :
    |(∑ d : D, lVis d) - (∑ d : D, lTrue d)| ≤
      (Fintype.card D : ℝ) * instantaneousLoadRmse lVis lTrue := by
  have hUnit := totalLoadRmse_le_card_mul_pooledDeviceRmse
    (fun _ : Unit ↦ lVis) (fun _ : Unit ↦ lTrue)
  have hLhs : totalLoadRmse (fun _ : Unit ↦ lVis) (fun _ : Unit ↦ lTrue) =
      |(∑ d : D, lVis d) - (∑ d : D, lTrue d)| := by
    rw [totalLoadRmse_def, Fintype.card_unit, Nat.cast_one, div_one, Finset.univ_unique,
      Finset.sum_singleton, Finset.sum_sub_distrib, Real.sqrt_sq_eq_abs]
  have hRhs : pooledDeviceRmse (fun _ : Unit ↦ lVis) (fun _ : Unit ↦ lTrue) =
      instantaneousLoadRmse lVis lTrue := by
    rw [pooledDeviceRmse_def, Fintype.card_unit, Nat.cast_one, div_one, Finset.univ_unique,
      Finset.sum_singleton, Real.sqrt_sq (instantaneousLoadRmse_nonneg lVis lTrue)]
  rwa [hLhs, hRhs] at hUnit

/-- Device-RMSE pre-storage mismatch bound: whenever true aggregate load lies in
$[680, 1180]\;\mathrm{MW}$, pre-storage power mismatch magnitude under heuristic control is bounded
by `|D| * instantaneousLoadRmse lVis lTrue`. -/
theorem abs_heuristicPreStorageSurplus_le_card_mul_instantaneousLoadRmse {D : Type*} [Fintype D]
    (lVis : D → ℝ) {lTrue : D → ℝ} (hMem : (∑ d : D, lTrue d) ∈ Set.Icc 680 1180) :
    |heuristicPreStorageSurplus (∑ d : D, lVis d) (∑ d : D, lTrue d)| ≤
      (Fintype.card D : ℝ) * instantaneousLoadRmse lVis lTrue :=
  (abs_heuristicPreStorageSurplus_le_of_mem_Icc (∑ d : D, lVis d) hMem).trans
    (abs_sum_sub_le_card_mul_instantaneousLoadRmse lVis lTrue)

end HeuristicFeedbackController

/-! ### 3. Paired Rollouts, Survival Ordering, Headroom Reversal, and EnSF-Dispatch Bridge -/

section PairedRolloutsAndMainTheorems

/-- Multi-step passive storage energy rollout $E_n$ under heuristic generator feedback. -/
noncomputable def heuristicStorageRollout (sp : StorageSpec) (E₀ : ℝ)
    (totalVisLoad totalTrueLoad : ℕ → ℝ) : ℕ → ℝ
  | 0 => E₀
  | n + 1 =>
    passiveNextEnergy sp (heuristicStorageRollout sp E₀ totalVisLoad totalTrueLoad n)
      (heuristicPreStorageSurplus (totalVisLoad n) (totalTrueLoad n))
/-- Initial energy of `heuristicStorageRollout`. -/
@[simp, grind =] theorem heuristicStorageRollout_zero (sp : StorageSpec) (E₀ : ℝ)
    (totalVisLoad totalTrueLoad : ℕ → ℝ) :
    heuristicStorageRollout sp E₀ totalVisLoad totalTrueLoad 0 = E₀ := rfl
/-- Single-step recursion of `heuristicStorageRollout`. -/
@[simp, grind =] theorem heuristicStorageRollout_succ (sp : StorageSpec) (E₀ : ℝ)
    (totalVisLoad totalTrueLoad : ℕ → ℝ) (n : ℕ) :
    heuristicStorageRollout sp E₀ totalVisLoad totalTrueLoad (n + 1) =
      passiveNextEnergy sp (heuristicStorageRollout sp E₀ totalVisLoad totalTrueLoad n)
        (heuristicPreStorageSurplus (totalVisLoad n) (totalTrueLoad n)) := rfl

/-- Multi-step passive storage energy rollout $E_n$ under the uncontrolled Do-Nothing reference. -/
noncomputable def doNothingStorageRollout (sp : StorageSpec) (E₀ : ℝ)
    (totalTrueLoad : ℕ → ℝ) : ℕ → ℝ
  | 0 => E₀
  | n + 1 =>
    passiveNextEnergy sp (doNothingStorageRollout sp E₀ totalTrueLoad n)
      (doNothingPreStorageSurplus (totalTrueLoad n))
/-- Initial energy of `doNothingStorageRollout`. -/
@[simp, grind =] theorem doNothingStorageRollout_zero (sp : StorageSpec) (E₀ : ℝ)
    (totalTrueLoad : ℕ → ℝ) : doNothingStorageRollout sp E₀ totalTrueLoad 0 = E₀ := rfl
/-- Single-step recursion of `doNothingStorageRollout`. -/
@[simp, grind =] theorem doNothingStorageRollout_succ (sp : StorageSpec) (E₀ : ℝ)
    (totalTrueLoad : ℕ → ℝ) (n : ℕ) :
    doNothingStorageRollout sp E₀ totalTrueLoad (n + 1) =
      passiveNextEnergy sp (doNothingStorageRollout sp E₀ totalTrueLoad n)
        (doNothingPreStorageSurplus (totalTrueLoad n)) := rfl

/-- Forward invariance of $[0, \overline{E}]$ along any `heuristicStorageRollout`. -/
theorem heuristicStorageRollout_mem_Icc {sp : StorageSpec} {E₀ : ℝ}
    (hsp : IsPhysicalStorageSpec sp) (hE₀ : E₀ ∈ Set.Icc 0 sp.cap)
    (totalVisLoad totalTrueLoad : ℕ → ℝ) (n : ℕ) :
    heuristicStorageRollout sp E₀ totalVisLoad totalTrueLoad n ∈ Set.Icc 0 sp.cap := by
  induction n with
  | zero => exact hE₀
  | succ _ ih => rw [heuristicStorageRollout_succ]; exact passiveNextEnergy_mem_Icc hsp ih.1 ih.2

/-- `doNothingStorageRollout` coincides with `heuristicStorageRollout` at constant visible load
`exp1FixedTotalGen = 680` MW. -/
theorem doNothingStorageRollout_eq_heuristicStorageRollout (sp : StorageSpec) (E₀ : ℝ)
    (totalTrueLoad : ℕ → ℝ) (n : ℕ) :
    doNothingStorageRollout sp E₀ totalTrueLoad n =
      heuristicStorageRollout sp E₀ (fun _ ↦ exp1FixedTotalGen) totalTrueLoad n := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [doNothingStorageRollout_succ, heuristicStorageRollout_succ, ih]; congr 1
    rw [doNothingPreStorageSurplus_def, heuristicPreStorageSurplus_def,
      heuristicDoNothingTotalGen_eq, exp1FixedTotalGen_eq,
      heuristicTotalDispatch_of_le_fixed le_rfl]

/-- Step-level termination sequence along a heuristic-controlled rollout. -/
noncomputable def heuristicStepTerminated {V L : Type*} (net : TransmissionGrid V L)
    (sp : StorageSpec) (mismatchTol E₀ : ℝ) (enforcedStorageBoundary : Bool)
    (onlineSeq : ℕ → L → Bool) (totalVisLoad totalTrueLoad : ℕ → ℝ) (n : ℕ) : Bool :=
  isGridStepTerminated net sp mismatchTol enforcedStorageBoundary (onlineSeq n)
    (heuristicStorageRollout sp E₀ totalVisLoad totalTrueLoad n)
    (heuristicPreStorageSurplus (totalVisLoad n) (totalTrueLoad n))
/-- Definitional expansion of `heuristicStepTerminated`. -/
theorem heuristicStepTerminated_def {V L : Type*} (net : TransmissionGrid V L)
    (sp : StorageSpec) (mismatchTol E₀ : ℝ) (enforcedStorageBoundary : Bool)
    (onlineSeq : ℕ → L → Bool) (totalVisLoad totalTrueLoad : ℕ → ℝ) (n : ℕ) :
    heuristicStepTerminated net sp mismatchTol E₀ enforcedStorageBoundary onlineSeq
        totalVisLoad totalTrueLoad n =
      isGridStepTerminated net sp mismatchTol enforcedStorageBoundary (onlineSeq n)
        (heuristicStorageRollout sp E₀ totalVisLoad totalTrueLoad n)
        (heuristicPreStorageSurplus (totalVisLoad n) (totalTrueLoad n)) := rfl

/-- Step-level termination sequence along an uncontrolled Do-Nothing rollout. -/
noncomputable def doNothingStepTerminated {V L : Type*} (net : TransmissionGrid V L)
    (sp : StorageSpec) (mismatchTol E₀ : ℝ) (enforcedStorageBoundary : Bool)
    (onlineSeq : ℕ → L → Bool) (totalTrueLoad : ℕ → ℝ) (n : ℕ) : Bool :=
  isGridStepTerminated net sp mismatchTol enforcedStorageBoundary (onlineSeq n)
    (doNothingStorageRollout sp E₀ totalTrueLoad n)
    (doNothingPreStorageSurplus (totalTrueLoad n))
/-- Definitional expansion of `doNothingStepTerminated`. -/
theorem doNothingStepTerminated_def {V L : Type*} (net : TransmissionGrid V L)
    (sp : StorageSpec) (mismatchTol E₀ : ℝ) (enforcedStorageBoundary : Bool)
    (onlineSeq : ℕ → L → Bool) (totalTrueLoad : ℕ → ℝ) (n : ℕ) :
    doNothingStepTerminated net sp mismatchTol E₀ enforcedStorageBoundary onlineSeq
        totalTrueLoad n =
      isGridStepTerminated net sp mismatchTol enforcedStorageBoundary (onlineSeq n)
        (doNothingStorageRollout sp E₀ totalTrueLoad n)
        (doNothingPreStorageSurplus (totalTrueLoad n)) := rfl

private lemma exp1_maxFeasibleCharge_eq (E : ℝ) :
    maxFeasibleCharge exp1StorageSpec E = min 1000 ((240 / 19) * (4000 - E)) := by
  rw [maxFeasibleCharge_def, exp1StorageSpec_maxCharge, exp1StorageSpec_cap, exp1StorageSpec_dt,
    exp1StorageSpec_etaCharge]; congr 1; ring

private lemma exp1_maxFeasibleDischarge_eq (E : ℝ) :
    maxFeasibleDischarge exp1StorageSpec E = min 1000 ((57 / 5) * E) := by
  rw [maxFeasibleDischarge_def, exp1StorageSpec_maxDischarge, exp1StorageSpec_etaDischarge,
    exp1StorageSpec_dt]; congr 1; ring

private lemma exp1_step_of_feasible_discharge {E surplus : ℝ}
    (hE0 : 0 ≤ E) (hEcap : E ≤ 4000) (hSur0 : surplus ≤ 0) (hSurMin : -1000 ≤ surplus)
    (hNextPos : 0 < E + (5 / 57) * surplus) :
    residualPowerMismatch exp1StorageSpec E surplus = 0 ∧
      passiveNextEnergy exp1StorageSpec E surplus = E + (5 / 57) * surplus := by
  have hCap : E ≤ exp1StorageSpec.cap := by rw [exp1StorageSpec_cap]; exact hEcap
  have hFeasDis : -surplus ≤ maxFeasibleDischarge exp1StorageSpec E := by
    rw [exp1_maxFeasibleDischarge_eq]; exact le_min (by linarith) (by linarith)
  have hFeasCh : 0 ≤ maxFeasibleCharge exp1StorageSpec E := by
    rw [exp1_maxFeasibleCharge_eq]; exact le_min (by norm_num) (by linarith)
  have hRes := (residualPowerMismatch_eq_zero_iff isPhysicalStorageSpec_exp1StorageSpec
    hE0 hCap).mpr ⟨by linarith, hSur0.trans hFeasCh⟩
  have hCh : passiveChargePower exp1StorageSpec E surplus = 0 := by
    rw [passiveChargePower_def, max_eq_right hSur0, min_eq_left hFeasCh]
  have hDis : passiveDischargePower exp1StorageSpec E surplus = -surplus := by
    rw [passiveDischargePower_def, max_eq_left (by linarith), min_eq_left hFeasDis]
  refine ⟨hRes, ?_⟩
  rw [passiveNextEnergy_def, storageNextEnergy_def, hCh, hDis, exp1StorageSpec_dt,
    exp1StorageSpec_etaCharge, exp1StorageSpec_etaDischarge]; ring

private lemma exp1_step_of_feasible_charge {E surplus : ℝ}
    (hE0 : 0 ≤ E) (hSur0 : 0 ≤ surplus) (hSurMax : surplus ≤ 1000)
    (hNextLe : E + (19 / 240) * surplus ≤ 4000) :
    residualPowerMismatch exp1StorageSpec E surplus = 0 ∧
      passiveNextEnergy exp1StorageSpec E surplus = E + (19 / 240) * surplus := by
  have hEcap : E ≤ exp1StorageSpec.cap := by rw [exp1StorageSpec_cap]; linarith
  have hFeasCh : surplus ≤ maxFeasibleCharge exp1StorageSpec E := by
    rw [exp1_maxFeasibleCharge_eq]; exact le_min hSurMax (by linarith)
  have hFeasDis : 0 ≤ maxFeasibleDischarge exp1StorageSpec E := by
    rw [exp1_maxFeasibleDischarge_eq]; exact le_min (by norm_num) (by linarith)
  have hRes := (residualPowerMismatch_eq_zero_iff isPhysicalStorageSpec_exp1StorageSpec
    hE0 hEcap).mpr ⟨by linarith, hFeasCh⟩
  have hDis : passiveDischargePower exp1StorageSpec E surplus = 0 := by
    rw [passiveDischargePower_def, max_eq_right (by linarith), min_eq_left hFeasDis]
  have hCh : passiveChargePower exp1StorageSpec E surplus = surplus := by
    rw [passiveChargePower_def, max_eq_left hSur0, min_eq_left hFeasCh]
  refine ⟨hRes, ?_⟩
  rw [passiveNextEnergy_def, storageNextEnergy_def, hCh, hDis, exp1StorageSpec_dt,
    exp1StorageSpec_etaCharge, exp1StorageSpec_etaDischarge]; ring

private lemma exp1_mismatch_gt_one_of_deficit {E surplus : ℝ}
    (hEcap : E ≤ 4000) (hSur : surplus < -1001) :
    1 < |residualPowerMismatch exp1StorageSpec E surplus| := by
  have hFeasCh : 0 ≤ maxFeasibleCharge exp1StorageSpec E := by
    rw [exp1_maxFeasibleCharge_eq]; exact le_min (by norm_num) (by linarith)
  have hCh : passiveChargePower exp1StorageSpec E surplus = 0 := by
    rw [passiveChargePower_def, max_eq_right (by linarith), min_eq_left hFeasCh]
  have hDisLe : passiveDischargePower exp1StorageSpec E surplus ≤ 1000 := by
    rw [passiveDischargePower_def, exp1_maxFeasibleDischarge_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hResNeg : residualPowerMismatch exp1StorageSpec E surplus < -1 := by
    rw [residualPowerMismatch_def, passiveStoragePower_def, storageNetPower_def, hCh]; linarith
  rw [abs_of_neg (by linarith)]; linarith

private lemma exp1_headroom_saturation_terminates {E surplus : ℝ}
    (hHeadMax : (240 / 19) * (4000 - E) ≤ 1000)
    (hSur : (240 / 19) * (4000 - E) + 1 < surplus) (hEcap : E ≤ 4000) :
    1 < |residualPowerMismatch exp1StorageSpec E surplus| ∧
      passiveNextEnergy exp1StorageSpec E surplus = 4000 := by
  have hSurPos : 0 ≤ surplus := by linarith
  have hFeasDis : 0 ≤ maxFeasibleDischarge exp1StorageSpec E := by
    rw [exp1_maxFeasibleDischarge_eq]; exact le_min (by norm_num) (by linarith)
  have hDis : passiveDischargePower exp1StorageSpec E surplus = 0 := by
    rw [passiveDischargePower_def, max_eq_right (by linarith), min_eq_left hFeasDis]
  have hCh : passiveChargePower exp1StorageSpec E surplus = (240 / 19) * (4000 - E) := by
    rw [passiveChargePower_def, max_eq_left hSurPos, exp1_maxFeasibleCharge_eq,
      min_eq_right hHeadMax, min_eq_right (by linarith)]
  have hResGt : 1 < residualPowerMismatch exp1StorageSpec E surplus := by
    rw [residualPowerMismatch_def, passiveStoragePower_def, storageNetPower_def, hCh, hDis]
    linarith
  refine ⟨by rw [abs_of_pos (by linarith)]; exact hResGt, ?_⟩
  rw [passiveNextEnergy_def, storageNextEnergy_def, hCh, hDis, exp1StorageSpec_dt,
    exp1StorageSpec_etaCharge, exp1StorageSpec_etaDischarge]; ring

/-- Multi-step linear energy accumulation on `exp1StorageSpec`: if over `K` consecutive steps
starting at `n₀` the heuristic pre-storage surplus is constant `c ∈ [0, 1000]` and accumulated
energy remains strictly below $4000\;\mathrm{MWh}$, then stored energy grows linearly by
$(19 / 240) c\;\mathrm{MWh}$ per step and every step in `{n₀, ..., n₀ + K - 1}` survives on any
connected active network with `0 ≤ mismatchTol`. -/
theorem heuristicStorageRollout_exp1_const_charge {V L : Type*}
    (net : TransmissionGrid V L) {mismatchTol E₀ : ℝ} (hTol : 0 ≤ mismatchTol)
    (enforcedStorageBoundary : Bool) {onlineSeq : ℕ → L → Bool}
    {totalVisLoad totalTrueLoad : ℕ → ℝ} {c : ℝ} {n₀ K : ℕ}
    (hConn : ∀ k < K, (net.activeSimpleGraph (onlineSeq (n₀ + k))).Connected)
    (hc0 : 0 ≤ c) (hcMax : c ≤ 1000)
    (hSur : ∀ k < K,
      heuristicPreStorageSurplus (totalVisLoad (n₀ + k)) (totalTrueLoad (n₀ + k)) = c)
    (hE_pos : 0 < heuristicStorageRollout exp1StorageSpec E₀ totalVisLoad totalTrueLoad n₀)
    (hE_cap : heuristicStorageRollout exp1StorageSpec E₀ totalVisLoad totalTrueLoad n₀ +
      (K : ℝ) * ((19 / 240) * c) < 4000) :
    heuristicStorageRollout exp1StorageSpec E₀ totalVisLoad totalTrueLoad (n₀ + K) =
      heuristicStorageRollout exp1StorageSpec E₀ totalVisLoad totalTrueLoad n₀ +
        (K : ℝ) * ((19 / 240) * c) ∧
    ∀ k < K,
      heuristicStepTerminated net exp1StorageSpec mismatchTol E₀ enforcedStorageBoundary
        onlineSeq totalVisLoad totalTrueLoad (n₀ + k) = false := by
  induction K with
  | zero => exact ⟨by simp, fun _ hk ↦ by omega⟩
  | succ m ih =>
    have hGainNonneg : 0 ≤ (19 / 240 : ℝ) * c := by positivity
    have hCapM : heuristicStorageRollout exp1StorageSpec E₀ totalVisLoad totalTrueLoad n₀ +
        (m : ℝ) * ((19 / 240) * c) < 4000 := by push_cast at hE_cap; linarith
    obtain ⟨hEm, hSurvM⟩ := ih (fun k hk ↦ hConn k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hSur k (Nat.lt_succ_of_lt hk)) hCapM
    have hEmPos : 0 < heuristicStorageRollout exp1StorageSpec E₀ totalVisLoad totalTrueLoad
        (n₀ + m) := by
      rw [hEm]
      have hMul0 : 0 ≤ (m : ℝ) * ((19 / 240) * c) := mul_nonneg (Nat.cast_nonneg m) hGainNonneg
      linarith
    have hNextLt : heuristicStorageRollout exp1StorageSpec E₀ totalVisLoad totalTrueLoad
        (n₀ + m) + (19 / 240) * c < 4000 := by rw [hEm]; push_cast at hE_cap; linarith
    obtain ⟨hResM, hNextM⟩ := exp1_step_of_feasible_charge hEmPos.le hc0 hcMax hNextLt.le
    have hSurAtM := hSur m (Nat.lt_succ_self m)
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [← Nat.add_assoc, heuristicStorageRollout_succ, hSurAtM, hNextM, hEm]; push_cast; ring
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hSurvM k hlt
      · rw [heuristicStepTerminated_def, isGridStepTerminated_eq_false_iff, hSurAtM, hResM,
          abs_zero, hNextM, exp1StorageSpec_cap]
        exact ⟨hConn k (Nat.lt_succ_self k), hTol, fun _ ↦ ⟨by linarith, hNextLt⟩⟩

private noncomputable def centeredPosteriorEnsemble
    (nom lTarget : Fin paperLoadDeviceCount → ℝ) :
    Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
  let raw : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
    fun m _ ↦ (0.03 : ℝ) * (m.1 : ℝ)
  ensfInitialPrior (normalizeLoad nom lTarget)
    (fun m i ↦ raw m i - ProbabilityTheory.ensembleMean raw i)

private lemma ensfLoadEstimate_centeredPosteriorEnsemble
    {nom : Fin paperLoadDeviceCount → ℝ} (hnom : ∀ i, nom i ≠ 0)
    (lTarget : Fin paperLoadDeviceCount → ℝ) :
    ensfLoadEstimate nom (centeredPosteriorEnsemble nom lTarget) = lTarget := by
  let raw : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
    fun m _ ↦ (0.03 : ℝ) * (m.1 : ℝ)
  have hAnomZero : ProbabilityTheory.ensembleMean
      (fun m i ↦ raw m i - ProbabilityTheory.ensembleMean raw i) = 0 := by
    ext i; rw [ProbabilityTheory.ensembleMean_apply, Pi.zero_apply]
    exact mul_eq_zero_of_right (paperEnsfEnsembleSize : ℝ)⁻¹
      (ProbabilityTheory.sum_ensembleAnomalyMatrix_eq_zero
        (by decide : 0 < paperEnsfEnsembleSize) raw i)
  have hMean : ProbabilityTheory.ensembleMean (centeredPosteriorEnsemble nom lTarget) =
      normalizeLoad nom lTarget := by
    unfold centeredPosteriorEnsemble
    rw [ensembleMean_ensfInitialPrior (by decide : 0 < paperEnsfEnsembleSize), hAnomZero, add_zero]
  rw [ensfLoadEstimate_def, hMean, reconstructLoad_normalizeLoad hnom]

private lemma sum_const_paperLoadDeviceCount (c : ℝ) :
    (∑ _ : Fin paperLoadDeviceCount, c) = 37 * c := by
  have hEq : paperLoadDeviceCount = 37 := rfl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hEq, nsmul_eq_mul]; norm_num

private lemma exp1_survival_of_step0_and_surplus480 {vis lTrueSum : ℕ → ℝ} {K : ℕ}
    (hK : 1 + K < 55)
    (hSurv0 : heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
      (fun _ _ ↦ true) vis lTrueSum 0 = false)
    (hE1Pos : 0 < heuristicStorageRollout exp1StorageSpec 2000 vis lTrueSum 1)
    (hE1Sub : heuristicStorageRollout exp1StorageSpec 2000 vis lTrueSum 1 + (K : ℝ) * 38 < 4000)
    (hE1Sat : (240 / 19) *
      (4000 - (heuristicStorageRollout exp1StorageSpec 2000 vis lTrueSum 1 + (K : ℝ) * 38)) ≤ 1000)
    (hE1Over : (240 / 19) *
      (4000 - (heuristicStorageRollout exp1StorageSpec 2000 vis lTrueSum 1 + (K : ℝ) * 38)) + 1 <
        480)
    (hSur : ∀ {n : ℕ}, n ≠ 0 → heuristicPreStorageSurplus (vis n) (lTrueSum n) = 480) :
    rolloutSurvivalSteps
      (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        (fun _ _ ↦ true) vis lTrueSum) 55 = 1 + K := by
  have hCapK : heuristicStorageRollout exp1StorageSpec 2000 vis lTrueSum 1 +
      (K : ℝ) * ((19 / 240) * 480) < 4000 := by linarith
  obtain ⟨hEK, hSurv1K⟩ := heuristicStorageRollout_exp1_const_charge customizedGrid36Bus59Line
    (mismatchTol := 1) (E₀ := 2000) (by norm_num) true (onlineSeq := fun _ _ ↦ true)
    (totalVisLoad := vis) (totalTrueLoad := lTrueSum) (c := 480) (n₀ := 1) (K := K)
    (fun _ _ ↦ connected_customizedGrid36Bus59Line) (by norm_num) (by norm_num)
    (fun _ _ ↦ hSur (by omega)) hE1Pos hCapK
  have hEKVal : heuristicStorageRollout exp1StorageSpec 2000 vis lTrueSum (1 + K) =
      heuristicStorageRollout exp1StorageSpec 2000 vis lTrueSum 1 + (K : ℝ) * 38 := by
    rw [hEK]; ring
  obtain ⟨hMis, _⟩ := exp1_headroom_saturation_terminates hE1Sat hE1Over hE1Sub.le
  rw [rolloutSurvivalSteps_eq_iff_of_lt _ hK]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [heuristicStepTerminated_def, isGridStepTerminated_eq_true_iff, hEKVal, hSur (by omega)]
    exact Or.inr (Or.inl hMis)
  · cases j with
    | zero => exact hSurv0
    | succ r => simpa [Nat.add_comm 1 r] using hSurv1K r (by omega)

/-- Paired Experiment 1 operational survival ordering witness on `customizedGrid36Bus59Line` and
`exp1StorageSpec` ($E_0 = 2000\;\mathrm{MWh}$) over $37$ load devices (`Fin paperLoadDeviceCount`):
exhibits a positive nominal load profile `nom`, a forward load trajectory `lFwd`, a stochastic
multiplier `s` satisfying `IsNominalMultiplierBound s`, and a 50-member posterior ensemble
trajectory `postEns` whose reconstructed `ensfLoadEstimate` strictly reduces both `pooledDeviceRmse`
and `totalLoadRmse` relative to Forward while achieving operational survival ordering
`0 < survival(DoNothing) < survival(Forward) < survival(EnSF) ≤ survival(Truth)` (and `<`). -/
theorem exists_exp1_survival_ordering_witness :
    ∃ (nom : Fin paperLoadDeviceCount → ℝ)
      (lFwd : ℕ → Fin paperLoadDeviceCount → ℝ)
      (s : ℕ → ℝ)
      (postEns : ℕ → Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ)
      (H : ℕ),
      (∀ i, 0 < nom i) ∧
      IsNominalMultiplierBound s ∧
      let lTrue : ℕ → Fin paperLoadDeviceCount → ℝ := scaledTrueLoad s lFwd
      let lEnsf : ℕ → Fin paperLoadDeviceCount → ℝ := fun n ↦ ensfLoadEstimate nom (postEns n)
      let onlineAll : ℕ → Fin 59 → Bool := fun _ _ ↦ true
      let survDoNothing := rolloutSurvivalSteps
        (doNothingStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
          onlineAll (fun n ↦ ∑ i, lTrue n i)) H
      let survForward := rolloutSurvivalSteps
        (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
          onlineAll (fun n ↦ ∑ i, lFwd n i) (fun n ↦ ∑ i, lTrue n i)) H
      let survEnsf := rolloutSurvivalSteps
        (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
          onlineAll (fun n ↦ ∑ i, lEnsf n i) (fun n ↦ ∑ i, lTrue n i)) H
      let survTruth := rolloutSurvivalSteps
        (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
          onlineAll (fun n ↦ ∑ i, lTrue n i) (fun n ↦ ∑ i, lTrue n i)) H
      pooledDeviceRmse (fun n : Fin H ↦ lEnsf n) (fun n : Fin H ↦ lTrue n) <
        pooledDeviceRmse (fun n : Fin H ↦ lFwd n) (fun n : Fin H ↦ lTrue n) ∧
      totalLoadRmse (fun n : Fin H ↦ lEnsf n) (fun n : Fin H ↦ lTrue n) <
        totalLoadRmse (fun n : Fin H ↦ lFwd n) (fun n : Fin H ↦ lTrue n) ∧
      0 < survDoNothing ∧
      survDoNothing < survForward ∧
      survForward < survEnsf ∧
      survEnsf < survTruth ∧
      survEnsf ≤ survTruth := by
  let i₀ : Fin paperLoadDeviceCount := ⟨0, by decide⟩
  let nom : Fin paperLoadDeviceCount → ℝ := fun _ ↦ 24
  let lFwd : ℕ → Fin paperLoadDeviceCount → ℝ := fun _ _ ↦ 24
  let s : ℕ → ℝ := fun n ↦ match n with | 0 => 1.5 | 1 => 1.95 | 2 => 2.15 | _ => 2.42
  let lTarget : ℕ → Fin paperLoadDeviceCount → ℝ := fun n i ↦ (0.8 + 0.2 * s n) * lFwd n i
  let postEns : ℕ → Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
    fun n ↦ centeredPosteriorEnsemble nom (lTarget n)
  have hnom_pos : ∀ i, 0 < nom i := fun _ ↦ by norm_num [nom]
  have hs_bound : IsNominalMultiplierBound s := by
    rw [isNominalMultiplierBound_iff]; intro n
    match n with | 0 | 1 | 2 | _ + 3 => norm_num [s, Set.mem_Ioo]
  have hEnsfEq : ∀ n, ensfLoadEstimate nom (postEns n) = lTarget n := fun n ↦
    ensfLoadEstimate_centeredPosteriorEnsemble (fun i ↦ (hnom_pos i).ne') (lTarget n)
  have hSumFwd : ∀ n, ∑ i : Fin paperLoadDeviceCount, lFwd n i = 888 := fun _ ↦ by
    dsimp only [lFwd]; rw [sum_const_paperLoadDeviceCount]; norm_num
  have hSumTrue : ∀ n, ∑ i : Fin paperLoadDeviceCount, scaledTrueLoad s lFwd n i = 888 * s n :=
    fun n ↦ by simp only [scaledTrueLoad_apply, ← Finset.mul_sum, hSumFwd]; ring
  have hSumEnsf : ∀ n, ∑ i : Fin paperLoadDeviceCount, ensfLoadEstimate nom (postEns n) i =
      (0.8 + 0.2 * s n) * 888 := fun n ↦ by
    rw [hEnsfEq n]; simp only [lTarget, ← Finset.mul_sum, hSumFwd]
  have hPoolPos : 0 < pooledDeviceRmse (fun n : Fin 4 ↦ lFwd n)
      (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) := by
    rw [pooledDeviceRmse_eq_product_rootMeanSquareError]
    refine (NumericalAnalysis.rootMeanSquareError_pos_iff _ _).mpr fun hEq ↦ ?_
    have h0 := congrFun hEq (0, i₀)
    change lFwd 0 i₀ = scaledTrueLoad s lFwd 0 i₀ at h0
    rw [scaledTrueLoad_apply] at h0; norm_num [lFwd, s] at h0
  have hPoolScale : pooledDeviceRmse (fun n : Fin 4 ↦ ensfLoadEstimate nom (postEns n))
      (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) =
      (4 / 5 : ℝ) * pooledDeviceRmse (fun n : Fin 4 ↦ lFwd n)
        (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) := by
    simp_rw [hEnsfEq, pooledDeviceRmse_eq_product_rootMeanSquareError,
      NumericalAnalysis.rootMeanSquareError_def]
    have hSq : ∑ p : Fin 4 × Fin paperLoadDeviceCount,
        (Function.uncurry (fun n : Fin 4 ↦ lTarget n) p -
          Function.uncurry (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) p) ^ 2 =
        (4 / 5 : ℝ) ^ 2 * ∑ p : Fin 4 × Fin paperLoadDeviceCount,
          (Function.uncurry (fun n : Fin 4 ↦ lFwd n) p -
            Function.uncurry (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) p) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [Function.uncurry, lTarget]; rw [scaledTrueLoad_apply]; ring
    rw [hSq, mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hTotPos : 0 < totalLoadRmse (fun n : Fin 4 ↦ lFwd n)
      (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) := by
    rw [totalLoadRmse_eq_rootMeanSquareError_sum]
    refine (NumericalAnalysis.rootMeanSquareError_pos_iff _ _).mpr fun hEq ↦ ?_
    have h0 := congrFun hEq 0
    change (∑ i, lFwd 0 i) = ∑ i, scaledTrueLoad s lFwd 0 i at h0
    rw [hSumFwd 0, hSumTrue 0] at h0; norm_num [s] at h0
  have hTotScale : totalLoadRmse (fun n : Fin 4 ↦ ensfLoadEstimate nom (postEns n))
      (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) =
      (4 / 5 : ℝ) * totalLoadRmse (fun n : Fin 4 ↦ lFwd n)
        (fun n : Fin 4 ↦ scaledTrueLoad s lFwd n) := by
    rw [totalLoadRmse_def, totalLoadRmse_def]
    have hSq : ∑ n : Fin 4,
        (∑ i : Fin paperLoadDeviceCount,
          (ensfLoadEstimate nom (postEns n) i - scaledTrueLoad s lFwd n i)) ^ 2 =
        (4 / 5 : ℝ) ^ 2 * ∑ n : Fin 4,
          (∑ i : Fin paperLoadDeviceCount, (lFwd n i - scaledTrueLoad s lFwd n i)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hSumEnsf n, hSumFwd n, hSumTrue n]; ring
    rw [hSq, mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  let onlineAll : ℕ → Fin 59 → Bool := fun _ _ ↦ true
  have hSurviveIfFeas : ∀ (vis : ℕ → ℝ) (k : ℕ), k ≤ 4 →
      (∀ j < k, heuristicPreStorageSurplus (vis j) (∑ i, scaledTrueLoad s lFwd j i) ∈
        Set.Icc (-1000) 0) →
      (∀ j < k, heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        onlineAll vis (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) j = false) ∧
      2000 - 90 * (k : ℝ) ≤ heuristicStorageRollout exp1StorageSpec 2000 vis
        (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) k ∧
      heuristicStorageRollout exp1StorageSpec 2000 vis
        (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) k ≤ 2000 := by
    intro vis k hk hSur
    induction k with
    | zero => exact ⟨fun _ hj ↦ by omega, by norm_num, by norm_num⟩
    | succ m ih =>
      obtain ⟨hPrev, hLowM, hHighM⟩ := ih (Nat.le_of_succ_le hk)
        fun j hj ↦ hSur j (Nat.lt_succ_of_lt hj)
      rcases hSur m (Nat.lt_succ_self m) with ⟨hMinM, hMaxM⟩
      have hmLe3 : (m : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have hNextPos : 0 < heuristicStorageRollout exp1StorageSpec 2000 vis
          (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) m +
          (5 / 57) * heuristicPreStorageSurplus (vis m) (∑ i, scaledTrueLoad s lFwd m i) := by
        linarith
      obtain ⟨hRes, hNext⟩ := exp1_step_of_feasible_discharge (by linarith) (by linarith)
        hMaxM hMinM hNextPos
      refine ⟨fun j hj ↦ ?_, by rw [heuristicStorageRollout_succ, hNext]; push_cast; linarith,
        by rw [heuristicStorageRollout_succ, hNext]; linarith⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hPrev j hlt
      · rw [heuristicStepTerminated_def, isGridStepTerminated_eq_false_iff, hRes, abs_zero,
          hNext, exp1StorageSpec_cap]
        exact ⟨connected_customizedGrid36Bus59Line, by norm_num,
          fun _ ↦ ⟨hNextPos, by linarith⟩⟩
  have hFailIfDeficit : ∀ (vis : ℕ → ℝ) (k : ℕ),
      heuristicPreStorageSurplus (vis k) (∑ i, scaledTrueLoad s lFwd k i) < -1001 →
      heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        onlineAll vis (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) k = true := by
    intro vis k hDef
    have hMem := heuristicStorageRollout_mem_Icc (E₀ := 2000)
      isPhysicalStorageSpec_exp1StorageSpec
      (by rw [Set.mem_Icc, exp1StorageSpec_cap]; norm_num)
      vis (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) k
    have hCap4000 : heuristicStorageRollout exp1StorageSpec 2000 vis
        (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) k ≤ 4000 := by
      have h2 := hMem.2; rwa [exp1StorageSpec_cap] at h2
    rw [heuristicStepTerminated_def, isGridStepTerminated_eq_true_iff]
    exact Or.inr (Or.inl (exp1_mismatch_gt_one_of_deficit hCap4000 hDef))
  have hDoNothingEq : doNothingStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000
      true onlineAll (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) =
      heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        onlineAll (fun _ ↦ exp1FixedTotalGen) (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) := by
    ext n; unfold doNothingStepTerminated heuristicStepTerminated
    rw [doNothingStorageRollout_eq_heuristicStorageRollout]; congr 1
    rw [doNothingPreStorageSurplus_def, heuristicPreStorageSurplus_def,
      heuristicDoNothingTotalGen_eq, exp1FixedTotalGen_eq,
      heuristicTotalDispatch_of_le_fixed le_rfl]
  have hSurvDN : rolloutSurvivalSteps
      (doNothingStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        onlineAll (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i)) 4 = 1 := by
    rw [hDoNothingEq, rolloutSurvivalSteps_eq_iff_of_lt _ (by decide : 1 < 4)]
    refine ⟨hFailIfDeficit _ 1 ?_, (hSurviveIfFeas _ 1 (by decide) fun j hj ↦ ?_).1⟩
    · rw [heuristicPreStorageSurplus_def, exp1FixedTotalGen_eq,
        heuristicTotalDispatch_of_le_fixed le_rfl, hSumTrue 1]; norm_num [s]
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [heuristicPreStorageSurplus_def, exp1FixedTotalGen_eq,
        heuristicTotalDispatch_of_le_fixed le_rfl, hSumTrue 0]; norm_num [s, Set.mem_Icc]
  have hSurvFwd : rolloutSurvivalSteps
      (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        onlineAll (fun n ↦ ∑ i, lFwd n i) (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i)) 4 = 2 := by
    rw [rolloutSurvivalSteps_eq_iff_of_lt _ (by decide : 2 < 4)]
    refine ⟨hFailIfDeficit _ 2 ?_, (hSurviveIfFeas _ 2 (by decide) fun j hj ↦ ?_).1⟩
    · rw [heuristicPreStorageSurplus_def, hSumFwd 2, hSumTrue 2,
        heuristicTotalDispatch_of_mem_Icc (by norm_num [Set.mem_Icc])]; norm_num [s]
    · rw [heuristicPreStorageSurplus_def, hSumFwd j, hSumTrue j,
        heuristicTotalDispatch_of_mem_Icc (by norm_num [Set.mem_Icc])]
      interval_cases j <;> norm_num [s, Set.mem_Icc]
  have hSurvEnsf : rolloutSurvivalSteps
      (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        onlineAll (fun n ↦ ∑ i, ensfLoadEstimate nom (postEns n) i)
        (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i)) 4 = 3 := by
    rw [rolloutSurvivalSteps_eq_iff_of_lt _ (by decide : 3 < 4)]
    refine ⟨hFailIfDeficit _ 3 ?_, (hSurviveIfFeas _ 3 (by decide) fun j hj ↦ ?_).1⟩
    · rw [heuristicPreStorageSurplus_def, hSumEnsf 3, hSumTrue 3,
        heuristicTotalDispatch_of_mem_Icc (by norm_num [s, Set.mem_Icc])]; norm_num [s]
    · rw [heuristicPreStorageSurplus_def, hSumEnsf j, hSumTrue j]
      interval_cases j <;>
        rw [heuristicTotalDispatch_of_mem_Icc (by norm_num [s, Set.mem_Icc])] <;>
        norm_num [s, Set.mem_Icc]
  have hSurvTruth : rolloutSurvivalSteps
      (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
        onlineAll (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i)
        (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i)) 4 = 4 := by
    rw [rolloutSurvivalSteps_eq_horizon_iff]
    refine (hSurviveIfFeas _ 4 le_rfl fun j hj ↦ ?_).1
    rw [heuristicPreStorageSurplus_def, hSumTrue j]
    interval_cases j <;>
      rw [heuristicTotalDispatch_of_ge_max (by norm_num [s])] <;> norm_num [s, Set.mem_Icc]
  refine ⟨nom, lFwd, s, postEns, 4, hnom_pos, hs_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; linarith
  · dsimp only; linarith
  · dsimp only [onlineAll] at hSurvDN ⊢; omega
  · dsimp only [onlineAll] at hSurvDN hSurvFwd ⊢; omega
  · dsimp only [onlineAll] at hSurvFwd hSurvEnsf ⊢; omega
  · dsimp only [onlineAll] at hSurvEnsf hSurvTruth ⊢; omega
  · dsimp only [onlineAll] at hSurvEnsf hSurvTruth ⊢; omega

/-- Rigorous formalization of the Section 5.1 passive-storage headroom reversal phenomenon on
`customizedGrid36Bus59Line` and `exp1StorageSpec` ($E_0 = 2000\;\mathrm{MWh}$) over $37$ load
devices (`Fin paperLoadDeviceCount`): constructs a valid physical load trajectory
`lTrue = scaledTrueLoad s lFwd` with `IsNominalMultiplierBound s` and a 50-member posterior
ensemble trajectory `postEns` whose imperfect load estimate `lEst = ensfLoadEstimate nom postEns`
satisfies `0 < pooledDeviceRmse lEst lTrue < pooledDeviceRmse lFwd lTrue`, yet under passive
storage balancing `lEst` discharges slightly at step `0` ($E_1^{\mathrm{Est}} = 1980 < 2000 =
E_1^{\mathrm{Truth}}$), leaving extra charging headroom before a sustained low-load generation
surplus so that `Truth` saturates `exp1StorageSpec.cap = 4000` MWh and exceeds the $1\;\mathrm{MW}$
mismatch tolerance strictly earlier than `lEst` (`survTruth < survEst`). -/
theorem exists_exp1_ensf_outsurvives_truth_witness :
    ∃ (nom : Fin paperLoadDeviceCount → ℝ)
      (lFwd : ℕ → Fin paperLoadDeviceCount → ℝ)
      (s : ℕ → ℝ)
      (postEns : ℕ → Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ)
      (H : ℕ),
      (∀ i, 0 < nom i) ∧
      IsNominalMultiplierBound s ∧
      let lTrue : ℕ → Fin paperLoadDeviceCount → ℝ := scaledTrueLoad s lFwd
      let lEst : ℕ → Fin paperLoadDeviceCount → ℝ := fun n ↦ ensfLoadEstimate nom (postEns n)
      let onlineAll : ℕ → Fin 59 → Bool := fun _ _ ↦ true
      let survEst := rolloutSurvivalSteps
        (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
          onlineAll (fun n ↦ ∑ i, lEst n i) (fun n ↦ ∑ i, lTrue n i)) H
      let survTruth := rolloutSurvivalSteps
        (heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000 true
          onlineAll (fun n ↦ ∑ i, lTrue n i) (fun n ↦ ∑ i, lTrue n i)) H
      0 < pooledDeviceRmse (fun n : Fin H ↦ lEst n) (fun n : Fin H ↦ lTrue n) ∧
      pooledDeviceRmse (fun n : Fin H ↦ lEst n) (fun n : Fin H ↦ lTrue n) <
        pooledDeviceRmse (fun n : Fin H ↦ lFwd n) (fun n : Fin H ↦ lTrue n) ∧
      heuristicStorageRollout exp1StorageSpec 2000 (fun n ↦ ∑ i, lEst n i)
          (fun n ↦ ∑ i, lTrue n i) 1 <
        heuristicStorageRollout exp1StorageSpec 2000 (fun n ↦ ∑ i, lTrue n i)
          (fun n ↦ ∑ i, lTrue n i) 1 ∧
      survTruth < survEst := by
  have h0_37 : 0 < paperLoadDeviceCount := by decide
  let i₀ : Fin paperLoadDeviceCount := ⟨0, h0_37⟩
  let nom : Fin paperLoadDeviceCount → ℝ := fun _ ↦ 40
  let lFwd : ℕ → Fin paperLoadDeviceCount → ℝ := fun _ _ ↦ 40
  let s : ℕ → ℝ := fun n ↦ if n = 0 then 142 / 185 else 5 / 37
  let lTarget : ℕ → Fin paperLoadDeviceCount → ℝ :=
    fun n _ ↦ if n = 0 then 908 / 37 else 6
  let postEns : ℕ → Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
    fun n ↦ centeredPosteriorEnsemble nom (lTarget n)
  have hnom_pos : ∀ i, 0 < nom i := fun _ ↦ by norm_num [nom]
  have hs_bound : IsNominalMultiplierBound s := by
    rw [isNominalMultiplierBound_iff]; intro n
    by_cases hn : n = 0 <;> simp [s, hn, Set.mem_Ioo] <;> norm_num
  have hEstEq : ∀ n, ensfLoadEstimate nom (postEns n) = lTarget n := fun n ↦
    ensfLoadEstimate_centeredPosteriorEnsemble (fun i ↦ (hnom_pos i).ne') (lTarget n)
  have hSumTrue0 : ∑ i : Fin paperLoadDeviceCount, scaledTrueLoad s lFwd 0 i = 1136 := by
    simp only [scaledTrueLoad_apply, lFwd, s, ↓reduceIte, sum_const_paperLoadDeviceCount]; norm_num
  have hSumTruePos : ∀ {n : ℕ}, n ≠ 0 →
      ∑ i : Fin paperLoadDeviceCount, scaledTrueLoad s lFwd n i = 200 := fun {n} hn ↦ by
    simp only [scaledTrueLoad_apply, lFwd, s, hn, ↓reduceIte, sum_const_paperLoadDeviceCount]
    norm_num
  have hSumEst0 : ∑ i : Fin paperLoadDeviceCount, ensfLoadEstimate nom (postEns 0) i = 908 := by
    rw [hEstEq 0]; simp only [lTarget, ↓reduceIte, sum_const_paperLoadDeviceCount]; norm_num
  have hSumEstPos : ∀ {n : ℕ}, n ≠ 0 →
      ∑ i : Fin paperLoadDeviceCount, ensfLoadEstimate nom (postEns n) i = 222 := fun {n} hn ↦ by
    rw [hEstEq n]; simp only [lTarget, hn, ↓reduceIte, sum_const_paperLoadDeviceCount]; norm_num
  have hPoolEstPos : 0 < pooledDeviceRmse (fun n : Fin 55 ↦ ensfLoadEstimate nom (postEns n))
      (fun n : Fin 55 ↦ scaledTrueLoad s lFwd n) := by
    rw [pooledDeviceRmse_eq_product_rootMeanSquareError]
    refine (NumericalAnalysis.rootMeanSquareError_pos_iff _ _).mpr fun hEq ↦ ?_
    have h0 := congrFun hEq (0, i₀)
    change ensfLoadEstimate nom (postEns 0) i₀ = scaledTrueLoad s lFwd 0 i₀ at h0
    rw [hEstEq 0, scaledTrueLoad_apply] at h0; norm_num [lTarget, lFwd, s] at h0
  have hPoolEstLtFwd : pooledDeviceRmse (fun n : Fin 55 ↦ ensfLoadEstimate nom (postEns n))
      (fun n : Fin 55 ↦ scaledTrueLoad s lFwd n) <
      pooledDeviceRmse (fun n : Fin 55 ↦ lFwd n)
        (fun n : Fin 55 ↦ scaledTrueLoad s lFwd n) := by
    simp_rw [hEstEq, pooledDeviceRmse_eq_product_rootMeanSquareError,
      NumericalAnalysis.rootMeanSquareError_def]
    have hCardPos : (0 : ℝ) < Fintype.card (Fin 55 × Fin paperLoadDeviceCount) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; positivity
    have : Nonempty (Fin paperLoadDeviceCount) := ⟨i₀⟩
    have hSumLt : ∑ p : Fin 55 × Fin paperLoadDeviceCount,
        (Function.uncurry (fun n : Fin 55 ↦ lTarget n) p -
          Function.uncurry (fun n : Fin 55 ↦ scaledTrueLoad s lFwd n) p) ^ 2 <
        ∑ p : Fin 55 × Fin paperLoadDeviceCount,
          (Function.uncurry (fun n : Fin 55 ↦ lFwd n) p -
            Function.uncurry (fun n : Fin 55 ↦ scaledTrueLoad s lFwd n) p) ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ ?_
      dsimp only [Function.uncurry, lTarget, lFwd]; rw [scaledTrueLoad_apply]
      by_cases hn : (p.1 : ℕ) = 0 <;> simp only [s, hn, ↓reduceIte] <;> norm_num
    have hNonneg : 0 ≤ (∑ p : Fin 55 × Fin paperLoadDeviceCount,
        (Function.uncurry (fun n : Fin 55 ↦ lTarget n) p -
          Function.uncurry (fun n : Fin 55 ↦ scaledTrueLoad s lFwd n) p) ^ 2) /
        Fintype.card (Fin 55 × Fin paperLoadDeviceCount) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hCardPos.le
    exact Real.sqrt_lt_sqrt hNonneg ((div_lt_div_iff_of_pos_right hCardPos).mpr hSumLt)
  have hSurTruth0 : heuristicPreStorageSurplus (∑ i, scaledTrueLoad s lFwd 0 i)
      (∑ i, scaledTrueLoad s lFwd 0 i) = 0 := by
    rw [hSumTrue0, (heuristicPreStorageSurplus_self_eq_zero_iff 1136).mpr
      (by norm_num [Set.mem_Icc])]
  obtain ⟨hResTruth0, hNextTruth0⟩ := exp1_step_of_feasible_charge
    (E := 2000) (surplus := 0) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hE1Truth : heuristicStorageRollout exp1StorageSpec 2000
      (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i)
      (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) 1 = 2000 := by
    rw [heuristicStorageRollout_succ, heuristicStorageRollout_zero, hSurTruth0, hNextTruth0]
    norm_num
  have hSurvTruth0 : heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000
      true (fun _ _ ↦ true) (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i)
      (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) 0 = false := by
    rw [heuristicStepTerminated_def, isGridStepTerminated_eq_false_iff,
      heuristicStorageRollout_zero, hSurTruth0, hResTruth0, abs_zero, hNextTruth0,
      exp1StorageSpec_cap]
    exact ⟨connected_customizedGrid36Bus59Line, by norm_num, fun _ ↦ by norm_num⟩
  have hSurEst0 : heuristicPreStorageSurplus (∑ i, ensfLoadEstimate nom (postEns 0) i)
      (∑ i, scaledTrueLoad s lFwd 0 i) = -228 := by
    rw [heuristicPreStorageSurplus_def, hSumEst0, hSumTrue0,
      heuristicTotalDispatch_of_mem_Icc (by norm_num [Set.mem_Icc])]; norm_num
  obtain ⟨hResEst0, hNextEst0⟩ := exp1_step_of_feasible_discharge
    (E := 2000) (surplus := -228) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hE1Est : heuristicStorageRollout exp1StorageSpec 2000
      (fun n ↦ ∑ i, ensfLoadEstimate nom (postEns n) i)
      (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) 1 = 1980 := by
    rw [heuristicStorageRollout_succ, heuristicStorageRollout_zero, hSurEst0, hNextEst0]; norm_num
  have hSurvEst0 : heuristicStepTerminated customizedGrid36Bus59Line exp1StorageSpec 1 2000
      true (fun _ _ ↦ true) (fun n ↦ ∑ i, ensfLoadEstimate nom (postEns n) i)
      (fun n ↦ ∑ i, scaledTrueLoad s lFwd n i) 0 = false := by
    rw [heuristicStepTerminated_def, isGridStepTerminated_eq_false_iff,
      heuristicStorageRollout_zero, hSurEst0, hResEst0, abs_zero, hNextEst0,
      exp1StorageSpec_cap]
    exact ⟨connected_customizedGrid36Bus59Line, by norm_num, fun _ ↦ by norm_num⟩
  have hSurvTruthCount := exp1_survival_of_step0_and_surplus480 (K := 52) (by decide) hSurvTruth0
    (by rw [hE1Truth]; norm_num) (by rw [hE1Truth]; norm_num)
    (by rw [hE1Truth]; norm_num) (by rw [hE1Truth]; norm_num) fun {n} hn ↦ by
      rw [heuristicPreStorageSurplus_def, hSumTruePos hn,
        heuristicTotalDispatch_of_le_fixed (by norm_num)]; norm_num
  have hSurvEstCount := exp1_survival_of_step0_and_surplus480 (K := 53) (by decide) hSurvEst0
    (by rw [hE1Est]; norm_num) (by rw [hE1Est]; norm_num)
    (by rw [hE1Est]; norm_num) (by rw [hE1Est]; norm_num) fun {n} hn ↦ by
      rw [heuristicPreStorageSurplus_def, hSumEstPos hn, hSumTruePos hn,
        heuristicTotalDispatch_of_le_fixed (by norm_num)]; norm_num
  refine ⟨nom, lFwd, s, postEns, 55, hnom_pos, hs_bound, hPoolEstPos, hPoolEstLtFwd, ?_, ?_⟩
  · dsimp only; rw [hE1Est, hE1Truth]; norm_num
  · dsimp only; omega

/-- End-to-end mathematical integration of the score-based EnSF assimilation update and the
Experiment 1 heuristic generator feedback controller on the $37$-load system (`Fin 37`):
1. For the unnormalized Gaussian arctangent observation likelihood
   `ℓ(z) = exp (arctanLogLikelihood σObs y z.ofLp)` and Monte Carlo prior score
   `priorScore z τ = ensfMcScore 37 τ (xPred ∘ batch) z`, the damped EnSF posterior score
   `ensfPosteriorScore priorScore ensfDamping ℓ z τ` incorporates `arctanLikelihoodScore` scaled by
   `ensfDamping τ` at every pseudo-time `τ`, gives unit weight to `arctanLikelihoodScore` at
   `τ = 0`, and collapses to the pure diffused prior score `-z` at terminal pseudo-time `τ = 1`
   (`0 < J`).
2. Reconstructing physical load via `ensfLoadEstimate nom postEns` and applying
   `heuristicPerGenDispatch` produces feasible per-unit generator outputs in
   $[0, 100]\;\mathrm{MW}$, total dispatch in $[680, 1180]\;\mathrm{MW}$, and pre-storage power
   mismatch bounded by $37 \cdot \mathrm{instantaneousLoadRmse}(\widehat{L}^{\mathrm{EnSF}},
   L^{\mathrm{true}})$ whenever true aggregate load lies in $[680, 1180]\;\mathrm{MW}$. -/
theorem ensf_posterior_to_heuristic_dispatch_bridge {M J : ℕ} (hJ : 0 < J) (σObs : ℝ)
    (y nom lTrue : Fin 37 → ℝ) (xPred : Fin M → EuclideanSpace ℝ (Fin 37))
    (batch : Fin J → Fin M) (z : EuclideanSpace ℝ (Fin 37)) (τ : ℝ)
    (postEns : Fin M → Fin 37 → ℝ) :
    let likelihood : EuclideanSpace ℝ (Fin 37) → ℝ :=
      fun z' ↦ Real.exp (arctanLogLikelihood σObs y z'.ofLp)
    let priorScore : EuclideanSpace ℝ (Fin 37) → ℝ → EuclideanSpace ℝ (Fin 37) :=
      fun z' τ' ↦ ProbabilityTheory.ensfMcScore 37 τ' (xPred ∘ batch) z'
    let lHat : Fin 37 → ℝ := ensfLoadEstimate nom postEns
    let totalHat : ℝ := ∑ i : Fin 37, lHat i
    ProbabilityTheory.ensfPosteriorScore priorScore ProbabilityTheory.ensfDamping
        likelihood z τ =
      ProbabilityTheory.ensfMcScore 37 τ (xPred ∘ batch) z +
        ProbabilityTheory.ensfDamping τ •
          WithLp.toLp 2 (arctanLikelihoodScore σObs y z.ofLp) ∧
    ProbabilityTheory.ensfPosteriorScore priorScore ProbabilityTheory.ensfDamping
        likelihood z 0 =
      ProbabilityTheory.ensfMcScore 37 0 (xPred ∘ batch) z +
        WithLp.toLp 2 (arctanLikelihoodScore σObs y z.ofLp) ∧
    ProbabilityTheory.ensfPosteriorScore priorScore ProbabilityTheory.ensfDamping
        likelihood z 1 =
      ProbabilityTheory.ensfMcScore 37 1 (xPred ∘ batch) z ∧
    ProbabilityTheory.ensfPosteriorScore priorScore ProbabilityTheory.ensfDamping
        likelihood z 1 = -z ∧
    heuristicPerGenDispatch totalHat ∈ Set.Icc 0 100 ∧
    heuristicTotalDispatch totalHat ∈ Set.Icc 680 1180 ∧
    ((∑ i : Fin 37, lTrue i) ∈ Set.Icc 680 1180 →
      |heuristicPreStorageSurplus totalHat (∑ i : Fin 37, lTrue i)| ≤
        37 * instantaneousLoadRmse lHat lTrue) := by
  let likelihood : EuclideanSpace ℝ (Fin 37) → ℝ :=
    fun z' ↦ Real.exp (arctanLogLikelihood σObs y z'.ofLp)
  let priorScore : EuclideanSpace ℝ (Fin 37) → ℝ → EuclideanSpace ℝ (Fin 37) :=
    fun z' τ' ↦ ProbabilityTheory.ensfMcScore 37 τ' (xPred ∘ batch) z'
  have hLog : (fun z' : EuclideanSpace ℝ (Fin 37) ↦ Real.log (likelihood z')) =
      fun z' ↦ arctanLogLikelihood σObs y z'.ofLp := by
    ext z'; exact Real.log_exp (arctanLogLikelihood σObs y z'.ofLp)
  have hGrad : gradient (fun z' : EuclideanSpace ℝ (Fin 37) ↦ Real.log (likelihood z')) z =
      WithLp.toLp 2 (arctanLikelihoodScore σObs y z.ofLp) := by
    rw [hLog]; exact gradient_arctanLogLikelihood σObs y z
  have hScoreτ : ProbabilityTheory.ensfPosteriorScore priorScore ProbabilityTheory.ensfDamping
      likelihood z τ =
      ProbabilityTheory.ensfMcScore 37 τ (xPred ∘ batch) z +
        ProbabilityTheory.ensfDamping τ •
          WithLp.toLp 2 (arctanLikelihoodScore σObs y z.ofLp) := by
    rw [ProbabilityTheory.ensfPosteriorScore_apply, hGrad]
  have hScore0 : ProbabilityTheory.ensfPosteriorScore priorScore ProbabilityTheory.ensfDamping
      likelihood z 0 =
      ProbabilityTheory.ensfMcScore 37 0 (xPred ∘ batch) z +
        WithLp.toLp 2 (arctanLikelihoodScore σObs y z.ofLp) := by
    rw [ProbabilityTheory.ensfPosteriorScore_zero priorScore
      ProbabilityTheory.isEnsfDamping_ensfDamping likelihood z, hGrad]
  have hScore1 : ProbabilityTheory.ensfPosteriorScore priorScore ProbabilityTheory.ensfDamping
      likelihood z 1 = ProbabilityTheory.ensfMcScore 37 1 (xPred ∘ batch) z :=
    ProbabilityTheory.ensfPosteriorScore_one priorScore
      ProbabilityTheory.isEnsfDamping_ensfDamping likelihood z
  refine ⟨hScoreτ, hScore0, hScore1, ?_,
    heuristicPerGenDispatch_mem_Icc _, heuristicTotalDispatch_mem_Icc _, fun hMem ↦ ?_⟩
  · rw [hScore1]; exact ProbabilityTheory.ensfMcScore_one 37 hJ (xPred ∘ batch) z
  · simpa using abs_heuristicPreStorageSurplus_le_card_mul_instantaneousLoadRmse
      (ensfLoadEstimate nom postEns) hMem

end PairedRolloutsAndMainTheorems

end PowerGrid

end Papers.arxiv_2609_27229

end
