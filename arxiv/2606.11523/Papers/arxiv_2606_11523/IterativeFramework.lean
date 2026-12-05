module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2606_11523.LinkSelection
public import Papers.arxiv_2606_11523.RisPartitioning
public import Papers.arxiv_2606_11523.UavPositioning

import Mathlib.Tactic.Positivity

/-!
# Three-Subproblem Alternating Optimization Framework

Formalization of the Section IV (`\label{PS}`, `\eqref{P0}`) alternating three-subproblem
framework of Mohammed Saif and Shahrokh Valaee, *Maximizing Connectivity of Uplink RIS-Assisted
UAV Networks* (`arXiv:2606.11523v1`), unifying `LinkSelection.lean`, `RisPartitioning.lean`, and
`UavPositioning.lean` (see `SectionVWitness.lean` for the concrete 5-node Section V witness):

- Subproblem 1 (`alternatingStepLinks`, `alternatingStepLinkNet`): greedy Fiedler perturbation
  link selection via `greedyLinkSequence` and `greedyAugmentedNetwork`.
- Subproblem 2 (`alternatingStepPartition`): closed-form RIS partitioning via
  `closedFormPartition`, optimal for `sumExpectedSinr`.
- Subproblem 3 (`alternatingStepJointSchedule`): top-$K_{\mathrm{RIS}}$ UAV positioning via
  `roundTopK` on a 3D candidate grid, yielding a `JointSchedule C` proved to satisfy both
  `IsStaticJointFeasible` and the full 3D geometry-coupled `IsJointFeasible` (`\eqref{P0}`).
- Monotone-guarded outer iteration (`monotoneOuterNetwork`, `monotoneOuterFiedler`): proved
  monotone, bounded above by total maximum link conductance, and convergent
  (`tendsto_atTop_ciSup`).

## Source correspondence

Corresponds to `Globecom2027.tex`, Section IV (lines 390–392,
`\eqref{P0}`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11523

/-! ### 1. Three-Subproblem Alternating Step and Monotone Outer Iteration (Section IV) -/

section AlternatingFramework

/-- Subproblem 1 link list: greedy Fiedler-perturbation UE-RIS-UAV link sequence using node
reliabilities $\mathcal{R}_k = \lambda_2(\mathcal{G}_{-k})$ of `N_base` and budget
$K_{\mathrm{RIS}}$. -/
noncomputable def alternatingStepLinks (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) :
    List (Fin C.numUes × Fin C.numUavs) :=
  greedyLinkSequence (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw C.numPartitions
    N_base cand

lemma alternatingStepLinks_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) :
    alternatingStepLinks C N_base w hw cand =
      greedyLinkSequence (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw C.numPartitions
        N_base cand := rfl

/-- Subproblem 1 augmented network after adding the RIS-assisted links in
`alternatingStepLinks`. -/
noncomputable def alternatingStepLinkNet (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) :
    ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs) :=
  greedyAugmentedNetwork (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw C.numPartitions
    N_base cand

lemma alternatingStepLinkNet_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) :
    alternatingStepLinkNet C N_base w hw cand =
      greedyAugmentedNetwork (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw C.numPartitions
        N_base cand := rfl

/-- Selected UAV subset `S ⊆ Fin C.numUavs` produced by Subproblem 1. -/
noncomputable def alternatingStepUavSet (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) : Finset (Fin C.numUavs) :=
  ((alternatingStepLinks C N_base w hw cand).map Prod.snd).toFinset

lemma alternatingStepUavSet_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) :
    alternatingStepUavSet C N_base w hw cand =
      ((alternatingStepLinks C N_base w hw cand).map Prod.snd).toFinset := rfl

/-- Selected UE `m*` chosen at the first greedy perturbation step when `cand` is nonempty. -/
noncomputable def alternatingStepUe (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {cand : Finset (Fin C.numUes × Fin C.numUavs)} (hcand : cand.Nonempty) :
    Fin C.numUes :=
  (greedyStepLink (fun k ↦ nodeReliability N_base (Sum.inr k)) N_base hcand).1

lemma alternatingStepUe_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    {cand : Finset (Fin C.numUes × Fin C.numUavs)} (hcand : cand.Nonempty) :
    alternatingStepUe C N_base hcand =
      (greedyStepLink (fun k ↦ nodeReliability N_base (Sum.inr k)) N_base hcand).1 := rfl

/-- When `0 < C.numPartitions` and `cand.Nonempty`, `alternatingStepLinks` is nonempty and its
head is `greedyStepLink`. -/
lemma alternatingStepLinks_eq_cons (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    {cand : Finset (Fin C.numUes × Fin C.numUavs)} (hcand : cand.Nonempty)
    (hpart : 0 < C.numPartitions) :
    ∃ rest,
      alternatingStepLinks C N_base w hw cand =
        greedyStepLink (fun k ↦ nodeReliability N_base (Sum.inr k)) N_base hcand :: rest := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hpart.ne'
  refine ⟨greedyLinkSequence (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw p
      (greedyStepNetwork (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw N_base hcand)
      (cand.filter fun q ↦
        q.1 = (greedyStepLink (fun k ↦ nodeReliability N_base (Sum.inr k)) N_base hcand).1 ∧
          q.2 ≠ (greedyStepLink (fun k ↦ nodeReliability N_base (Sum.inr k)) N_base hcand).2),
    ?_⟩
  rw [alternatingStepLinks_def, hp]
  exact greedyLinkSequence_succ_of_nonempty _ w hw p N_base hcand

/-- Every link in `alternatingStepLinks` is incident to the selected UE `alternatingStepUe`. -/
theorem alternatingStepLinks_mem_ue_eq (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    {cand : Finset (Fin C.numUes × Fin C.numUavs)} (hcand : cand.Nonempty)
    (hpart : 0 < C.numPartitions) :
    ∀ p ∈ alternatingStepLinks C N_base w hw cand,
      p.1 = alternatingStepUe C N_base hcand := by
  obtain ⟨rest, hseq⟩ := alternatingStepLinks_eq_cons C N_base w hw hcand hpart
  set head := greedyStepLink (fun k ↦ nodeReliability N_base (Sum.inr k)) N_base hcand
  have hhead_mem : head ∈ alternatingStepLinks C N_base w hw cand := by
    rw [hseq]; exact List.mem_cons_self
  intro p hp
  exact greedyLinkSequence_same_ue (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw
    C.numPartitions N_base cand p hp head hhead_mem

/-- Subproblem 1 budget and monotonicity theorem (`\eqref{P0}`): when `0 < C.numPartitions` and
`cand.Nonempty`, at most one UE is assigned, `1 ≤ S.card ≤ C.numPartitions`, and algebraic
connectivity does not decrease. -/
theorem alternatingStep_link_budget (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    {cand : Finset (Fin C.numUes × Fin C.numUavs)} (hcand : cand.Nonempty)
    (hpart : 0 < C.numPartitions) :
    (Finset.univ.filter fun m : Fin C.numUes ↦
        decide (∃ p ∈ alternatingStepLinks C N_base w hw cand, p.1 = m)).card ≤ 1 ∧
      1 ≤ (alternatingStepUavSet C N_base w hw cand).card ∧
      (alternatingStepUavSet C N_base w hw cand).card ≤ C.numPartitions ∧
      N_base.algebraicConnectivity ≤
        (alternatingStepLinkNet C N_base w hw cand).algebraicConnectivity := by
  have hbud := greedyLinkSequence_p0_budget (fun k ↦ nodeReliability N_base (Sum.inr k)) w hw
    C.numPartitions N_base cand
  obtain ⟨rest, hseq⟩ := alternatingStepLinks_eq_cons C N_base w hw hcand hpart
  have hS_ne : (alternatingStepUavSet C N_base w hw cand).Nonempty := by
    refine ⟨(greedyStepLink (fun k ↦ nodeReliability N_base (Sum.inr k)) N_base hcand).2, ?_⟩
    rw [alternatingStepUavSet_def, hseq, List.map_cons, List.toFinset_cons]
    exact Finset.mem_insert_self _ _
  have hS_le : (alternatingStepUavSet C N_base w hw cand).card ≤ C.numPartitions := by
    rw [alternatingStepUavSet_def]
    calc ((alternatingStepLinks C N_base w hw cand).map Prod.snd).toFinset.card
        ≤ ((alternatingStepLinks C N_base w hw cand).map Prod.snd).length :=
          List.toFinset_card_le _
      _ = (alternatingStepLinks C N_base w hw cand).length := List.length_map _
      _ ≤ C.numPartitions :=
          greedyLinkSequence_length_le _ w hw C.numPartitions N_base cand
  exact ⟨hbud.1, Finset.one_le_card.mpr hS_ne, hS_le,
    greedyAugmentedNetwork_fiedlerValue_ge _ w hw C.numPartitions N_base cand⟩

/-- Subproblem 2 RIS partition: closed-form RIS allocation `\eqref{closed}` over `S` using node
reliabilities of `N_base` and priority UAV `kStar`. -/
noncomputable def alternatingStepPartition (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ)
    (kStar : Fin C.numUavs) : Fin C.numUavs → ℝ :=
  closedFormPartition C m S zNak γTh (fun k ↦ nodeReliability N_base (Sum.inr k)) kStar

lemma alternatingStepPartition_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ)
    (kStar : Fin C.numUavs) :
    alternatingStepPartition C N_base m S zNak γTh kStar =
      closedFormPartition C m S zNak γTh (fun k ↦ nodeReliability N_base (Sum.inr k)) kStar :=
  rfl

/-- Subproblem 2 optimality theorem: when cascaded RIS gains on `S` are positive,
`∑ j ∈ S, risPartitionMinAlpha ... ≤ 1`, and `kStar ∈ S` maximizes the vertex marginal gain
$k \mapsto d_k (2 m_k + \Delta)$, `alternatingStepPartition` is feasible, sums to `1`, and
maximizes `sumExpectedSinr`. -/
theorem alternatingStep_partition_optimal (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ)
    {kStar : Fin C.numUavs} (hkStar : kStar ∈ S)
    (hpos : ∀ k ∈ S,
      0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hsum_le : ∑ j ∈ S,
      risPartitionMinAlpha C m j zNak γTh (nodeReliability N_base (Sum.inr j)) ≤ 1)
    (hmax : ∀ k ∈ S,
      sinrQuadCoeff C m k zNak *
          (2 * risPartitionMinAlpha C m k zNak γTh (nodeReliability N_base (Sum.inr k)) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh
              (nodeReliability N_base (Sum.inr j)))) ≤
        sinrQuadCoeff C m kStar zNak *
          (2 * risPartitionMinAlpha C m kStar zNak γTh
              (nodeReliability N_base (Sum.inr kStar)) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh
              (nodeReliability N_base (Sum.inr j))))) :
    IsRisPartitionFeasible C m S zNak γTh (fun k ↦ nodeReliability N_base (Sum.inr k))
        (alternatingStepPartition C N_base m S zNak γTh kStar) ∧
      ∑ k ∈ S, alternatingStepPartition C N_base m S zNak γTh kStar k = 1 ∧
      ∀ α, IsRisPartitionFeasible C m S zNak γTh (fun k ↦ nodeReliability N_base (Sum.inr k)) α →
        sumExpectedSinr C m S zNak α ≤
          sumExpectedSinr C m S zNak (alternatingStepPartition C N_base m S zNak γTh kStar) := by
  have hfeas := closedFormPartition_feasible C m S zNak γTh
    (fun k ↦ nodeReliability N_base (Sum.inr k)) hkStar hpos hsum_le
  refine ⟨hfeas.1, hfeas.2, fun α hα ↦ ?_⟩
  exact closedFormPartition_maximizes_sumExpectedSinr C m S zNak γTh
    (fun k ↦ nodeReliability N_base (Sum.inr k)) hkStar hpos hmax hα

/-- Existence of a sum-SINR optimal closed-form partition whenever `S` is nonempty, cascaded
RIS gains on `S` are positive, and minimal partition fractions sum to at most `1`. -/
theorem alternatingStep_exists_partition_optimal (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) (hS : S.Nonempty) (zNak γTh : ℝ)
    (hpos : ∀ k ∈ S,
      0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hsum_le : ∑ j ∈ S,
      risPartitionMinAlpha C m j zNak γTh (nodeReliability N_base (Sum.inr j)) ≤ 1) :
    ∃ kStar ∈ S,
      IsRisPartitionFeasible C m S zNak γTh (fun k ↦ nodeReliability N_base (Sum.inr k))
          (alternatingStepPartition C N_base m S zNak γTh kStar) ∧
        ∑ k ∈ S, alternatingStepPartition C N_base m S zNak γTh kStar k = 1 ∧
        ∀ α, IsRisPartitionFeasible C m S zNak γTh
            (fun k ↦ nodeReliability N_base (Sum.inr k)) α →
          sumExpectedSinr C m S zNak α ≤
            sumExpectedSinr C m S zNak
              (alternatingStepPartition C N_base m S zNak γTh kStar) := by
  obtain ⟨kStar, hkStar, hfeas, hopt⟩ :=
    exists_closedFormPartition_maximizes_sumExpectedSinr C m S hS zNak γTh
      (fun k ↦ nodeReliability N_base (Sum.inr k)) hpos hsum_le
  exact ⟨kStar, hkStar, hfeas,
    sum_closedFormPartition C m S zNak γTh (fun k ↦ nodeReliability N_base (Sum.inr k)) hkStar,
    hopt⟩

/-- Joint schedule combining Subproblem 1 (`alternatingStepLinks`), Subproblem 2
(`alternatingStepPartition`), and Subproblem 3 (`roundTopK` placement of selected UAVs on the
candidate grid `gridPts`). -/
noncomputable def alternatingStepJointSchedule (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) (hcand : cand.Nonempty)
    (zNak γTh : ℝ) (kStar : Fin C.numUavs) {J : ℕ}
    (gridPts : Fin J → EuclideanSpace ℝ (Fin 3)) (x : Fin J → ℝ)
    (basePos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) : JointSchedule C :=
  let links := alternatingStepLinks C N_base w hw cand
  let S := alternatingStepUavSet C N_base w hw cand
  let mStar := alternatingStepUe C N_base hcand
  { ueAssign := fun m ↦ decide (∃ p ∈ links, p.1 = m)
    uavAssign := fun k ↦ decide (k ∈ S)
    alpha := alternatingStepPartition C N_base mStar S zNak γTh kStar
    uavPos := fun k ↦
      if k ∈ S then
        let r := (S.filter fun j ↦ j < k).card
        if hr : r < J then gridPts (topKSortPerm x ⟨r, hr⟩) else basePos k
      else basePos k }

@[simp, grind =]
lemma alternatingStepJointSchedule_ueAssign_eq_true_iff (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) (hcand : cand.Nonempty)
    (zNak γTh : ℝ) (kStar : Fin C.numUavs) {J : ℕ}
    (gridPts : Fin J → EuclideanSpace ℝ (Fin 3)) (x : Fin J → ℝ)
    (basePos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) (m : Fin C.numUes) :
    (alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
        gridPts x basePos).ueAssign m = true ↔
      ∃ p ∈ alternatingStepLinks C N_base w hw cand, p.1 = m :=
  decide_eq_true_iff

@[simp, grind =]
lemma alternatingStepJointSchedule_uavAssign_eq_true_iff (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) (hcand : cand.Nonempty)
    (zNak γTh : ℝ) (kStar : Fin C.numUavs) {J : ℕ}
    (gridPts : Fin J → EuclideanSpace ℝ (Fin 3)) (x : Fin J → ℝ)
    (basePos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) (k : Fin C.numUavs) :
    (alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
        gridPts x basePos).uavAssign k = true ↔
      k ∈ alternatingStepUavSet C N_base w hw cand :=
  decide_eq_true_iff

/-- When `S.card ≤ J`, every selected UAV `k ∈ S` in `alternatingStepJointSchedule` is placed at
a distinct top-`S.card` grid point selected by `roundTopK x S.card`. -/
theorem alternatingStep_uavPos_mem_roundTopK (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) (hcand : cand.Nonempty)
    (zNak γTh : ℝ) (kStar : Fin C.numUavs) {J : ℕ}
    (gridPts : Fin J → EuclideanSpace ℝ (Fin 3)) (x : Fin J → ℝ)
    (basePos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3))
    (hSJ : (alternatingStepUavSet C N_base w hw cand).card ≤ J) :
    let S := alternatingStepUavSet C N_base w hw cand
    let sched := alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
      gridPts x basePos
    ∀ k ∈ S, ∃ i : Fin J, roundTopK x S.card i = 1 ∧ sched.uavPos k = gridPts i := by
  intro S sched k hk
  let r := (S.filter fun j ↦ j < k).card
  have hssub : S.filter (fun j ↦ j < k) ⊂ S := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨k, hk, by simp⟩
  have hr_lt_S : r < S.card := Finset.card_lt_card hssub
  have hr_lt_J : r < J := lt_of_lt_of_le hr_lt_S hSJ
  refine ⟨topKSortPerm x ⟨r, hr_lt_J⟩, ?_, ?_⟩
  · simp [roundTopK_apply, hr_lt_S]
  · dsimp only [sched, alternatingStepJointSchedule]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
      dite_eq_left_of_eq_true (eq_true hr_lt_J)]

/-- Static-channel joint feasibility theorem for `\eqref{P0}`: the `JointSchedule C` assembled
from the three subproblems satisfies `IsStaticJointFeasible C N_base zNak γTh`. -/
theorem alternatingStep_isStaticJointFeasible (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) (hcand : cand.Nonempty)
    (hpart : 0 < C.numPartitions) (zNak γTh : ℝ) {kStar : Fin C.numUavs}
    (hkStar : kStar ∈ alternatingStepUavSet C N_base w hw cand)
    (hpos : ∀ k ∈ alternatingStepUavSet C N_base w hw cand,
      0 < C.ueRisPathLoss (alternatingStepUe C N_base hcand) *
        C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hsum_le : ∑ j ∈ alternatingStepUavSet C N_base w hw cand,
      risPartitionMinAlpha C (alternatingStepUe C N_base hcand) j zNak γTh
        (nodeReliability N_base (Sum.inr j)) ≤ 1)
    {J : ℕ} (gridPts : Fin J → EuclideanSpace ℝ (Fin 3)) (x : Fin J → ℝ)
    (basePos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3)) :
    IsStaticJointFeasible C N_base zNak γTh
      (alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
        gridPts x basePos) := by
  let S := alternatingStepUavSet C N_base w hw cand
  let mStar := alternatingStepUe C N_base hcand
  let sched := alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
    gridPts x basePos
  have hbud := alternatingStep_link_budget C N_base w hw hcand hpart
  have hfeas := (closedFormPartition_feasible C mStar S zNak γTh
    (fun k ↦ nodeReliability N_base (Sum.inr k)) hkStar hpos hsum_le).1
  have hfilter_uav : (Finset.univ.filter fun k ↦ sched.uavAssign k) = S := by
    ext k
    simp [sched, alternatingStepJointSchedule, S]
  rw [isStaticJointFeasible_def]
  refine ⟨hbud.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfilter_uav]; exact hbud.2.1
  · rw [hfilter_uav]; exact hbud.2.2.1
  · intro k
    by_cases hk : k ∈ S
    · obtain ⟨h0, h1, _⟩ := hfeas.1 k hk
      exact ⟨h0, h1⟩
    · have h0 : sched.alpha k = 0 := hfeas.2.1 k hk
      rw [h0]
      exact ⟨le_rfl, zero_le_one⟩
  · intro k hk
    have hk_not : k ∉ S := by simpa [sched, alternatingStepJointSchedule, S] using hk
    exact hfeas.2.1 k hk_not
  · have hsum_univ : ∑ k : Fin C.numUavs, sched.alpha k = ∑ k ∈ S, sched.alpha k := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro k _ hk_not
      exact hfeas.2.1 k hk_not
    rw [hsum_univ]
    exact hfeas.2.2
  · intro m k hm hk
    have hm_ex : ∃ p ∈ alternatingStepLinks C N_base w hw cand, p.1 = m := by
      simpa [sched, alternatingStepJointSchedule] using hm
    obtain ⟨p, hp_mem, rfl⟩ := hm_ex
    have hm_eq : p.1 = mStar := alternatingStepLinks_mem_ue_eq C N_base w hw hcand hpart p hp_mem
    have hk_mem : k ∈ S := by simpa [sched, alternatingStepJointSchedule, S] using hk
    rw [hm_eq]
    exact (hfeas.1 k hk_mem).2.2

/-- Full 3D geometry-coupled joint feasibility theorem for `\eqref{P0}`: when candidate grid
points and baseline UAV positions avoid `risPos` and `uePos` and relocating selected UAVs `k ∈ S`
to `sched.uavPos k` meets the updated `channelAtUavPos` SINR thresholds,
`alternatingStepJointSchedule` satisfies `IsJointFeasible C N_base hβ₀ hβDir uePos risPos`. -/
theorem alternatingStep_isJointFeasible (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (w : Fin C.numUes → Fin C.numUavs → ℝ) (hw : ∀ m k, 0 ≤ w m k)
    (cand : Finset (Fin C.numUes × Fin C.numUavs)) (hcand : cand.Nonempty)
    (hpart : 0 < C.numPartitions) {β₀ βDir : ℝ} (hβ₀ : 0 ≤ β₀) (hβDir : 0 ≤ βDir)
    (uePos : Fin C.numUes → EuclideanSpace ℝ (Fin 3))
    (risPos : EuclideanSpace ℝ (Fin 3))
    (zNak γTh : ℝ) {kStar : Fin C.numUavs}
    (hkStar : kStar ∈ alternatingStepUavSet C N_base w hw cand)
    (hpos : ∀ k ∈ alternatingStepUavSet C N_base w hw cand,
      0 < C.ueRisPathLoss (alternatingStepUe C N_base hcand) *
        C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hsum_le : ∑ j ∈ alternatingStepUavSet C N_base w hw cand,
      risPartitionMinAlpha C (alternatingStepUe C N_base hcand) j zNak γTh
        (nodeReliability N_base (Sum.inr j)) ≤ 1)
    {J : ℕ} (gridPts : Fin J → EuclideanSpace ℝ (Fin 3)) (x : Fin J → ℝ)
    (basePos : Fin C.numUavs → EuclideanSpace ℝ (Fin 3))
    (hgrid_ne_ris : ∀ i, gridPts i ≠ risPos)
    (hgrid_ne_ue : ∀ m i, gridPts i ≠ uePos m)
    (hbase_ne_ris : ∀ k, basePos k ≠ risPos)
    (hbase_ne_ue : ∀ m k, basePos k ≠ uePos m)
    (hsinr_pos : ∀ k ∈ alternatingStepUavSet C N_base w hw cand,
      nodeReliability N_base (Sum.inr k) * γTh ≤
        expectedSinr
          (channelAtUavPos C hβ₀ hβDir uePos risPos
            (alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
              gridPts x basePos).uavPos)
          (alternatingStepUe C N_base hcand) k zNak
          ((alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
              gridPts x basePos).alpha k)) :
    IsJointFeasible C N_base hβ₀ hβDir uePos risPos zNak γTh
      (alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
        gridPts x basePos) := by
  let S := alternatingStepUavSet C N_base w hw cand
  let mStar := alternatingStepUe C N_base hcand
  let sched := alternatingStepJointSchedule C N_base w hw cand hcand zNak γTh kStar
    gridPts x basePos
  have hstat := alternatingStep_isStaticJointFeasible C N_base w hw cand hcand hpart zNak γTh
    hkStar hpos hsum_le gridPts x basePos
  rw [isJointFeasible_def]
  refine ⟨?_, ?_⟩
  · intro m k _ _
    dsimp only [sched, alternatingStepJointSchedule]
    split_ifs with hk hr
    · exact ⟨hgrid_ne_ris _, hgrid_ne_ue m _⟩
    · exact ⟨hbase_ne_ris k, hbase_ne_ue m k⟩
    · exact ⟨hbase_ne_ris k, hbase_ne_ue m k⟩
  · rw [isStaticJointFeasible_def] at hstat
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hstat.1
    · exact hstat.2.1
    · rw [channelAtUavPos_numPartitions]
      exact hstat.2.2.1
    · exact hstat.2.2.2.1
    · exact hstat.2.2.2.2.1
    · exact hstat.2.2.2.2.2.1
    · intro m k hm hk
      obtain ⟨p, hp_mem, hpm⟩ :=
        (alternatingStepJointSchedule_ueAssign_eq_true_iff C N_base w hw cand hcand zNak γTh kStar
          gridPts x basePos m).mp hm
      have hm_eq : p.1 = mStar := alternatingStepLinks_mem_ue_eq C N_base w hw hcand hpart p hp_mem
      have hm_eq_m : m = mStar := hpm.symm.trans hm_eq
      exact hm_eq_m ▸ hsinr_pos k
        ((alternatingStepJointSchedule_uavAssign_eq_true_iff C N_base w hw cand hcand zNak γTh kStar
          gridPts x basePos k).mp hk)

/-- Monotone-guarded outer iteration on networks: accepts `step t curr` only when its Fiedler
value is at least `curr.algebraicConnectivity`. -/
noncomputable def monotoneOuterNetwork {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) : ℕ → ElectricalNetwork.ResistorNetwork V
  | 0 => N₀
  | t + 1 =>
    let curr := monotoneOuterNetwork step N₀ t
    let cand := step t curr
    if curr.algebraicConnectivity ≤ cand.algebraicConnectivity then cand else curr

@[simp, grind =]
lemma monotoneOuterNetwork_zero {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) :
    monotoneOuterNetwork step N₀ 0 = N₀ := rfl

lemma monotoneOuterNetwork_succ {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) (t : ℕ) :
    monotoneOuterNetwork step N₀ (t + 1) =
      let curr := monotoneOuterNetwork step N₀ t
      let cand := step t curr
      if curr.algebraicConnectivity ≤ cand.algebraicConnectivity then cand else curr := rfl

/-- Fiedler value sequence of the monotone-guarded outer iteration. -/
noncomputable def monotoneOuterFiedler {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) (t : ℕ) : ℝ :=
  (monotoneOuterNetwork step N₀ t).algebraicConnectivity

lemma monotoneOuterFiedler_def {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) (t : ℕ) :
    monotoneOuterFiedler step N₀ t =
      (monotoneOuterNetwork step N₀ t).algebraicConnectivity := rfl

/-- Stepwise monotonicity of `monotoneOuterFiedler`. -/
theorem monotoneOuterFiedler_succ_ge {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) (t : ℕ) :
    monotoneOuterFiedler step N₀ t ≤ monotoneOuterFiedler step N₀ (t + 1) := by
  rw [monotoneOuterFiedler_def, monotoneOuterFiedler_def, monotoneOuterNetwork_succ]
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Full monotonicity of `monotoneOuterFiedler` over `t : ℕ`. -/
theorem monotone_monotoneOuterFiedler {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) :
    Monotone (monotoneOuterFiedler step N₀) :=
  monotone_nat_of_le_succ (monotoneOuterFiedler_succ_ge step N₀)

/-- General upper bound on algebraic connectivity by twice the total edge conductance. -/
theorem algebraicConnectivity_le_two_mul_sum_conductance {V : Type*} [Fintype V]
    (N : ElectricalNetwork.ResistorNetwork V) :
    N.algebraicConnectivity ≤ 2 * ∑ x : V, ∑ y : V, N.conductance x y := by
  by_cases hsub : Subsingleton V
  · rw [N.algebraicConnectivity_of_subsingleton]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ N.conductance_nonneg x y)
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    classical
    let u := fiedlerVector N
    have hu1 : (∑ x : V, u x ^ 2) = 1 := fiedlerVector_sum_sq N
    have hdir : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2 =
        N.algebraicConnectivity := fiedlerVector_dirichletEnergy N
    have hu_abs : ∀ z : V, |u z| ≤ 1 := fun z ↦ by
      have hsq : u z ^ 2 ≤ 1 := by
        rw [← hu1]
        exact Finset.single_le_sum (fun x _ ↦ sq_nonneg (u x)) (Finset.mem_univ z)
      have hsq1 : u z ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq1 (by norm_num))
    have hdiff_sq : ∀ x y : V, (u x - u y) ^ 2 ≤ 4 := fun x y ↦ by
      have hx := abs_le.mp (hu_abs x)
      have hy := abs_le.mp (hu_abs y)
      nlinarith
    have hsum_le :
        ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2 ≤
          ∑ x : V, ∑ y : V, N.conductance x y * 4 :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hdiff_sq x y) (N.conductance_nonneg x y)
    rw [← hdir]
    calc (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * 4 := by
          linarith
      _ = 2 * ∑ x : V, ∑ y : V, N.conductance x y := by
          simp_rw [← Finset.sum_mul]; ring

/-- Conductance cap invariance along `monotoneOuterNetwork`. -/
theorem monotoneOuterNetwork_conductance_le {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) (maxCond : V → V → ℝ)
    (hN₀ : ∀ x y, N₀.conductance x y ≤ maxCond x y)
    (hstep : ∀ t N, (∀ x y, N.conductance x y ≤ maxCond x y) →
      ∀ x y, (step t N).conductance x y ≤ maxCond x y) :
    ∀ t x y, (monotoneOuterNetwork step N₀ t).conductance x y ≤ maxCond x y := by
  intro t
  induction t with
  | zero => exact hN₀
  | succ k ih =>
    intro x y
    rw [monotoneOuterNetwork_succ]
    dsimp only
    split_ifs
    · exact hstep k (monotoneOuterNetwork step N₀ k) ih x y
    · exact ih x y

/-- Boundedness above of `monotoneOuterFiedler` under a uniform conductance bound `maxCond`. -/
theorem bddAbove_monotoneOuterFiedler {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) (maxCond : V → V → ℝ)
    (hN₀ : ∀ x y, N₀.conductance x y ≤ maxCond x y)
    (hstep : ∀ t N, (∀ x y, N.conductance x y ≤ maxCond x y) →
      ∀ x y, (step t N).conductance x y ≤ maxCond x y) :
    BddAbove (Set.range (monotoneOuterFiedler step N₀)) := by
  refine ⟨2 * ∑ x : V, ∑ y : V, maxCond x y, ?_⟩
  rintro r ⟨t, rfl⟩
  have h1 := algebraicConnectivity_le_two_mul_sum_conductance (monotoneOuterNetwork step N₀ t)
  have h2 : ∑ x : V, ∑ y : V, (monotoneOuterNetwork step N₀ t).conductance x y ≤
      ∑ x : V, ∑ y : V, maxCond x y :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      monotoneOuterNetwork_conductance_le step N₀ maxCond hN₀ hstep t x y
  rw [monotoneOuterFiedler_def]
  linarith

/-- Convergence of the monotone-guarded outer iteration Fiedler sequence to its supremum. -/
theorem tendsto_monotoneOuterFiedler {V : Type*} [Fintype V]
    (step : ℕ → ElectricalNetwork.ResistorNetwork V → ElectricalNetwork.ResistorNetwork V)
    (N₀ : ElectricalNetwork.ResistorNetwork V) (maxCond : V → V → ℝ)
    (hN₀ : ∀ x y, N₀.conductance x y ≤ maxCond x y)
    (hstep : ∀ t N, (∀ x y, N.conductance x y ≤ maxCond x y) →
      ∀ x y, (step t N).conductance x y ≤ maxCond x y) :
    Filter.Tendsto (monotoneOuterFiedler step N₀) Filter.atTop
      (nhds (⨆ t, monotoneOuterFiedler step N₀ t)) :=
  tendsto_atTop_ciSup (monotone_monotoneOuterFiedler step N₀)
    (bddAbove_monotoneOuterFiedler step N₀ maxCond hN₀ hstep)

end AlternatingFramework

end Papers.arxiv_2606_11523
