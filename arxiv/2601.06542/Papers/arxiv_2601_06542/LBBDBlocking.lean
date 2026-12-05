module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.Generalizations
public import Papers.arxiv_2601_06542.LBBDModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.1 LBBD Generalization: Blocking RCPSP + Weighted Tardiness with Machine States & TOU

Formalization of the Section 7.1 Logic-Based Benders Decomposition (LBBD) model for the blocking
RCPSP with time-of-use (TOU) energy tariffs, three-state machine transitions, and total weighted
tardiness (`PSm, 1TOU | intree, states | TEC, ∑ w_j T_j`) from Corentin Juvigny, Antonín Novák,
Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project Scheduling with Time-of-Use Energy
Tariffs and Machine States: A Logic-based Benders Decomposition Approach*, Section 7.1,
`arXiv:2601.06542v2`):

1. **Full feasibility & fixed-start subproblem**:
   `Papers.arxiv_2601_06542.IsBlockingFullFeasible`,
   `Papers.arxiv_2601_06542.IsBlockingLBBDSubFeasible`, and
   `Papers.arxiv_2601_06542.blockingSubFeasStartSet`.
2. **Horizon Big-$M$ optimality cuts & minimum attainment**:
   `Papers.arxiv_2601_06542.blockingHorizonBound`,
   `Papers.arxiv_2601_06542.blockingSubOptTardiness`,
   `Papers.arxiv_2601_06542.exists_blocking_subproblem_eq_optTardiness`, and
   `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_blocking`.
3. **Soundness, completeness, two-way equivalence, finite global convergence & non-vacuity
   witness**:
   `Papers.arxiv_2601_06542.isBlockingFullFeasible_of_master_and_sub`,
   `Papers.arxiv_2601_06542.exists_master_and_blockingSub_of_isBlockingFullFeasible`,
   `Papers.arxiv_2601_06542.isBlockingFullFeasible_iff_master_and_sub`,
   `Papers.arxiv_2601_06542.exists_isBlockingFullFeasible_iff_master_and_sub`,
   `Papers.arxiv_2601_06542.lbbd_blockingRCPSP_finite_optimal`, and
   `Papers.arxiv_2601_06542.exists_blockingFullFeasible_witness_fin2`.

## Main declarations

- `Papers.arxiv_2601_06542.IsBlockingFullFeasible`
- `Papers.arxiv_2601_06542.IsBlockingLBBDSubFeasible`
- `Papers.arxiv_2601_06542.blockingSubFeasStartSet`
- `Papers.arxiv_2601_06542.blockingHorizonBound`
- `Papers.arxiv_2601_06542.blockingSubOptTardiness`
- `Papers.arxiv_2601_06542.exists_blocking_subproblem_eq_optTardiness`
- `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_blocking`
- `Papers.arxiv_2601_06542.isBlockingFullFeasible_of_master_and_sub`
- `Papers.arxiv_2601_06542.exists_master_and_blockingSub_of_isBlockingFullFeasible`
- `Papers.arxiv_2601_06542.isBlockingFullFeasible_iff_master_and_sub`
- `Papers.arxiv_2601_06542.exists_isBlockingFullFeasible_iff_master_and_sub`
- `Papers.arxiv_2601_06542.lbbd_blockingRCPSP_finite_optimal`
- `Papers.arxiv_2601_06542.exists_blockingFullFeasible_witness_fin2`

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 7.1
(`\label{subsection:RCPSP-with-blocking-time}`, lines 1470–1485, `arXiv:2601.06542v2`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary IsBendersCut)

lemma lbbdMinMasterTEC_le_of_isLBBDMasterFeasible {Task Res : Type*} [Fintype Task]
    {I : RCPSPTOUInstance Task Res} {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ}
    {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I (masterLiftOneHot I s₁) z) :
    lbbdMinMasterTEC I s₁ ≤ lbbdMasterTEC I (masterLiftOneHot I s₁) z := by
  let x := masterLiftOneHot I s₁
  have hBdd :
      BddBelow {c : ℝ | ∃ z', IsLBBDMasterFeasible I x z' ∧ lbbdMasterTEC I x z' = c} := by
    let B : ℝ :=
      (∑ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon,
        jobEnergyCost I j (i - 1) * x j i) -
      ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
        |spacesSegCostReal I (l - 1) (m - 1)|
    refine ⟨B, ?_⟩
    rintro c ⟨z', hm', rfl⟩
    rw [lbbdMasterTEC_def, spacesTilingTEC_def]
    have hsum :
        - ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
            |spacesSegCostReal I (l - 1) (m - 1)| ≤
          ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
            spacesSegCostReal I (l - 1) (m - 1) * z' l m := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun m hm'' ↦ ?_
      rcases hm'.2.1 l hl m hm'' with hz0 | hz1
      · simp [hz0]
      · simp [hz1, neg_abs_le]
    linarith
  rw [lbbdMinMasterTEC_def]
  exact csInf_le hBdd ⟨z, hm, rfl⟩

/-! ### Section 7.1 — Blocking RCPSP + Weighted Tardiness with Machine States & TOU -/

section BlockingGeneralization

variable {Task Res : Type*} [Fintype Task]

/-- Full schedule-and-trajectory feasibility for the Section 7.1 Blocking RCPSP + Total Weighted
Tardiness + TOU Machine-State problem: `σ` is feasible for the blocking RCPSP subproblem `B`, and
`p` is an `.off → .off` SPACES state path on `I.diagram` traversing `(.proc, .proc)` across every
execution interval of `energyTasks I`. -/
def IsBlockingFullFeasible (I : RCPSPTOUInstance Task Res) (B : BlockingRCPSPInstance Task Res)
    (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon) : Prop :=
  IsBlockingSubproblemFeasible B σ ∧
    p.startsOff ∧ p.endsOff ∧
    ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j), p.isProcInterval i

lemma isBlockingFullFeasible_def (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res) (σ : Task → ℕ)
    (p : StatePath I.diagram .off 0 .off I.horizon) :
    IsBlockingFullFeasible I B σ p =
      (IsBlockingSubproblemFeasible B σ ∧ p.startsOff ∧ p.endsOff ∧
        ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j),
          p.isProcInterval i) := rfl

@[simp, grind =]
lemma isBlockingFullFeasible_iff {I : RCPSPTOUInstance Task Res}
    {B : BlockingRCPSPInstance Task Res} {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon} :
    IsBlockingFullFeasible I B σ p ↔
      IsBlockingSubproblemFeasible B σ ∧ p.startsOff ∧ p.endsOff ∧
        ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j),
          p.isProcInterval i := Iff.rfl

/-- Section 7.1 Blocking RCPSP subproblem feasibility with fixed master energy-task starts
`xhat`. -/
def IsBlockingLBBDSubFeasible (I : RCPSPTOUInstance Task Res) (B : BlockingRCPSPInstance Task Res)
    (xhat : Task → ℕ → ℝ) (σ : Task → ℕ) : Prop :=
  IsBlockingSubproblemFeasible B σ ∧
    ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, xhat j i = 1 → σ j + 1 = i

lemma isBlockingLBBDSubFeasible_def (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res) (xhat : Task → ℕ → ℝ) (σ : Task → ℕ) :
    IsBlockingLBBDSubFeasible I B xhat σ =
      (IsBlockingSubproblemFeasible B σ ∧
        ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
          xhat j i = 1 → σ j + 1 = i) := rfl

@[simp, grind =]
lemma isBlockingLBBDSubFeasible_iff {I : RCPSPTOUInstance Task Res}
    {B : BlockingRCPSPInstance Task Res} {xhat : Task → ℕ → ℝ} {σ : Task → ℕ} :
    IsBlockingLBBDSubFeasible I B xhat σ ↔
      IsBlockingSubproblemFeasible B σ ∧
        ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
          xhat j i = 1 → σ j + 1 = i := Iff.rfl

/-- Subproblem-feasible master start assignments `W_feas` for Section 7.1 Blocking RCPSP. -/
def blockingSubFeasStartSet (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res) :
    Set ({j : Task // j ∈ energyTasksFinset I} → ℕ) :=
  {s₁ ∈ lbbdMasterStartSet I | ∃ σ, IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ}

lemma blockingSubFeasStartSet_def (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res) :
    blockingSubFeasStartSet I B =
      {s₁ ∈ lbbdMasterStartSet I |
        ∃ σ, IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ} := rfl

/-- Big-$M$ horizon upper bound `∑ j, w_j · max(h - d_j, 0)` on total weighted tardiness for
Section 7.1 LBBD optimality cuts. -/
noncomputable def blockingHorizonBound (B : BlockingRCPSPInstance Task Res) : ℝ :=
  ∑ j : Task, B.weight j * taskTardinessReal (B.dueDate j) B.horizon

lemma blockingHorizonBound_nonneg (B : BlockingRCPSPInstance Task Res) :
    0 ≤ blockingHorizonBound B :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (B.weight_nonneg j) (taskTardinessReal_nonneg _ _)

/-- Optimal subproblem total weighted tardiness `sInf` for fixed master start map `s₁`. -/
noncomputable def blockingSubOptTardiness (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) : ℝ :=
  sInf {v : ℝ | ∃ σ : Task → ℕ,
    IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ ∧ totalWeightedTardiness B σ = v}

lemma blockingSubOptTardiness_def (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) :
    blockingSubOptTardiness I B s₁ =
      sInf {v : ℝ | ∃ σ : Task → ℕ,
        IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ ∧
          totalWeightedTardiness B σ = v} := rfl

private lemma finite_blockingSub_tardiness_set (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res) (xhat : Task → ℕ → ℝ) :
    {v : ℝ | ∃ σ : Task → ℕ, IsBlockingLBBDSubFeasible I B xhat σ ∧
      totalWeightedTardiness B σ = v}.Finite := by
  let g : (Task → Fin (B.horizon + 1)) → ℝ :=
    fun f ↦ totalWeightedTardiness B (fun j ↦ (f j).val)
  refine (Set.finite_range g).subset ?_
  rintro v ⟨σ, hsub, rfl⟩
  refine ⟨fun j ↦ ⟨σ j, ?_⟩, ?_⟩
  · have hh := hsub.1.1 j
    omega
  · simp [g]

/-- Any feasible schedule `σ` for `IsBlockingLBBDSubFeasible` satisfies
`blockingSubOptTardiness ≤ totalWeightedTardiness`. -/
theorem blockingSubOptTardiness_le {I : RCPSPTOUInstance Task Res}
    {B : BlockingRCPSPInstance Task Res}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ} {σ : Task → ℕ}
    (hsub : IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ) :
    blockingSubOptTardiness I B s₁ ≤ totalWeightedTardiness B σ := by
  rw [blockingSubOptTardiness_def]
  exact csInf_le ⟨0, fun v ⟨σ', _, hv⟩ ↦ hv ▸ totalWeightedTardiness_nonneg B σ'⟩ ⟨σ, hsub, rfl⟩

/-- `0 ≤ blockingSubOptTardiness` whenever `IsBlockingLBBDSubFeasible` is nonempty. -/
theorem blockingSubOptTardiness_nonneg {I : RCPSPTOUInstance Task Res}
    {B : BlockingRCPSPInstance Task Res}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ}
    (hex : ∃ σ : Task → ℕ, IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ) :
    0 ≤ blockingSubOptTardiness I B s₁ := by
  obtain ⟨σ₀, hσ₀⟩ := hex
  rw [blockingSubOptTardiness_def]
  exact le_csInf ⟨totalWeightedTardiness B σ₀, σ₀, hσ₀, rfl⟩
    fun v ⟨σ', _, hv⟩ ↦ hv ▸ totalWeightedTardiness_nonneg B σ'

/-- Whenever `IsBlockingLBBDSubFeasible` is nonempty, `blockingSubOptTardiness` is attained by a
feasible schedule `σ`. -/
theorem exists_blocking_subproblem_eq_optTardiness {I : RCPSPTOUInstance Task Res}
    {B : BlockingRCPSPInstance Task Res}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ}
    (hex : ∃ σ : Task → ℕ, IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ) :
    ∃ σ : Task → ℕ,
      IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ ∧
        totalWeightedTardiness B σ = blockingSubOptTardiness I B s₁ := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hfin := finite_blockingSub_tardiness_set I B (masterLiftOneHot I s₁)
  have hne : hfin.toFinset.Nonempty :=
    ⟨totalWeightedTardiness B σ₀, hfin.mem_toFinset.mpr ⟨σ₀, hσ₀, rfl⟩⟩
  obtain ⟨vMin, hvMin_mem, hvMin_le⟩ := Finset.exists_min_image hfin.toFinset id hne
  have hvMin_in := hfin.mem_toFinset.mp hvMin_mem
  have hleast : IsLeast
      {v : ℝ | ∃ σ : Task → ℕ, IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ ∧
        totalWeightedTardiness B σ = v} vMin :=
    ⟨hvMin_in, fun v hv ↦ hvMin_le v (hfin.mem_toFinset.mpr hv)⟩
  obtain ⟨σ, hsub, hv⟩ := hvMin_in
  exact ⟨σ, hsub, hv.trans hleast.csInf_eq.symm⟩

/-- When `IsBlockingLBBDSubFeasible` is nonempty, `blockingSubOptTardiness` is bounded above by
`blockingHorizonBound B`. -/
theorem blockingSubOptTardiness_le_bound {I : RCPSPTOUInstance Task Res}
    {B : BlockingRCPSPInstance Task Res}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ}
    (hex : ∃ σ : Task → ℕ, IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s₁) σ) :
    blockingSubOptTardiness I B s₁ ≤ blockingHorizonBound B := by
  obtain ⟨σ, hsub⟩ := hex
  exact (blockingSubOptTardiness_le hsub).trans
    (totalWeightedTardiness_le_horizonBound B hsub.1.1)

/-- **Big-$M$ optimality cut validity on Blocking RCPSP (`M = blockingHorizonBound B`)**:
for any reference `sHat ∈ blockingSubFeasStartSet I B`, `lbbdOptCut` with
`M = blockingHorizonBound B` is a valid `Optimization.IsBendersCut` over the one-hot encodings of
`blockingSubFeasStartSet`. -/
theorem isBendersCut_lbbdOptCut_blocking (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res)
    {sHat : {j : Task // j ∈ energyTasksFinset I} → ℕ}
    (hsHat : sHat ∈ blockingSubFeasStartSet I B) :
    let P : Set ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) :=
      {x | ∃ s₁ ∈ blockingSubFeasStartSet I B,
        ∀ e : {j : Task // j ∈ energyTasksFinset I}, ∀ i ∈ Finset.Icc 1 I.horizon,
          x e i = oneHotOfStart s₁ e i}
    let v : ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) → ℝ := by
      classical
      exact fun x ↦
        if hx : ∃ s₁ ∈ blockingSubFeasStartSet I B,
            ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i then
          blockingSubOptTardiness I B hx.choose
        else 0
    IsBendersCut P v (lbbdOptCut I.horizon (oneHotOfStart sHat)
      (v (oneHotOfStart sHat)) (blockingHorizonBound B)) := by
  classical
  intro P v
  have hP : P ⊆ {x | IsOneHotAssignment I.horizon x} := by
    rintro x ⟨s₁, hs₁, hEq⟩
    rw [Set.mem_ofPred_eq, isOneHotAssignment_iff]
    refine ⟨fun e i hi ↦ ?_, fun e ↦ ?_⟩
    · rw [hEq e i hi]; exact isBinary_oneHotOfStart s₁ e i
    · rw [Finset.sum_congr rfl fun i hi ↦ hEq e i hi]
      exact (isOneHotAssignment_oneHotOfStart.mpr hs₁.1.1).2 e
  have hHat : IsOneHotAssignment I.horizon (oneHotOfStart sHat) :=
    isOneHotAssignment_oneHotOfStart.mpr hsHat.1.1
  have hv_eq : ∀ {x : {j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ}
      {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ}
      (hs₁ : s₁ ∈ blockingSubFeasStartSet I B)
      (hx : ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i),
      v x = blockingSubOptTardiness I B s₁ := by
    intro x s₁ hs₁ hx
    have hex : ∃ s₂ ∈ blockingSubFeasStartSet I B,
        ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₂ e i := ⟨s₁, hs₁, hx⟩
    have hch := hex.choose_spec
    have hs_eq : hex.choose = s₁ := by
      funext e
      have h1 : oneHotOfStart hex.choose e (s₁ e) = 1 := by
        rw [← hch.2 e (s₁ e) (hs₁.1.1 e), hx e (s₁ e) (hs₁.1.1 e), oneHotOfStart_self]
      rw [oneHotOfStart_apply] at h1
      split_ifs at h1 with h
      · exact h.symm
      · norm_num at h1
    dsimp only [v]
    split_ifs
    rw [← hs_eq]
  have hCongr : ∀ x ∈ P, (∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart sHat e i) →
      v (oneHotOfStart sHat) ≤ v x := by
    rintro x _ hEq
    rw [hv_eq hsHat (fun _ _ _ ↦ rfl), hv_eq hsHat hEq]
  have hNonneg : ∀ x ∈ P, 0 ≤ v x := by
    rintro x ⟨s₁, hs₁, hx⟩
    rw [hv_eq hs₁ hx]
    exact blockingSubOptTardiness_nonneg hs₁.2
  have hLeB : v (oneHotOfStart sHat) ≤ blockingHorizonBound B := by
    rw [hv_eq hsHat (fun _ _ _ ↦ rfl)]
    exact blockingSubOptTardiness_le_bound hsHat.2
  exact isBendersCut_lbbdOptCut hP hHat hCongr hNonneg (blockingHorizonBound_nonneg B) hLeB

/-- Soundness of Section 7.1 Blocking RCPSP master+subproblem decomposition: reconstructs a full
feasible pair `(σ, p)` preserving exact Master TEC. -/
theorem isBlockingFullFeasible_of_master_and_sub {I : RCPSPTOUInstance Task Res}
    {B : BlockingRCPSPInstance Task Res} (hpos : 0 < I.horizon)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z)
    {σ : Task → ℕ} (hsub : IsBlockingLBBDSubFeasible I B x σ) :
    ∃ p : StatePath I.diagram .off 0 .off I.horizon,
      IsBlockingFullFeasible I B σ p ∧ p.energyCost I.energyCost = lbbdMasterTEC I x z := by
  obtain ⟨σJ, p, hred, hxJ, hcost⟩ :=
    isEnergyReducedFeasible_of_isLBBDMasterFeasible I hpos hproc hm
  have hσ_eq : ∀ j ∈ energyTasks I, σ j = σJ j := fun j hj ↦ by
    have hjF := (mem_energyTasksFinset I).mpr hj
    obtain ⟨s₁, ⟨hs₁_mem, hx1⟩, _⟩ :=
      exists_unique_binary_one_Icc (hm.1 j hjF) (hm.2.2.2.1 j hjF)
    have h1 := hsub.2 j hjF s₁ hs₁_mem hx1
    have h2 : σJ j + 1 = s₁ := by
      have hm_eq := hxJ j hjF
      have hp := I.procTime_pos j
      have hh := hred.1 j hj
      obtain ⟨u, _, hu_uniq⟩ := exists_unique_binary_one_Icc (hm.1 j hjF) (hm.2.2.2.1 j hjF)
      exact (hu_uniq (σJ j + 1) ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm_eq⟩).trans
        (hu_uniq s₁ ⟨hs₁_mem, hx1⟩).symm
    omega
  refine ⟨p, ⟨hsub.1, hred.2.2.2.2.2.1, hred.2.2.2.2.2.2.1, fun j hj i hi ↦ ?_⟩, hcost⟩
  rw [hσ_eq j hj] at hi
  exact hred.2.2.2.2.2.2.2 j hj i hi

/-- Completeness of Section 7.1 Blocking RCPSP master+subproblem decomposition: every full
feasible pair `(σ, p)` lifts to a Master ILP solution `(x, z)` and a compatible subproblem
schedule `σ` without increasing Master TEC. -/
theorem exists_master_and_blockingSub_of_isBlockingFullFeasible
    (I : RCPSPTOUInstance Task Res) (B : BlockingRCPSPInstance Task Res)
    (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hHorEq : B.horizon = I.horizon) (hProcEq : B.procTime = I.procTime) (hPrecEq : B.prec = I.prec)
    (hReqUnit : ∀ j ∈ energyTasks I, ∀ i ∈ horizonSet I.horizon,
      I.req j I.energyRes ≤ B.timeReq j B.energyRes (i - 1))
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsBlockingFullFeasible I B σ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterFeasible I x z ∧
        IsBlockingLBBDSubFeasible I B x σ ∧
        lbbdMasterTEC I x z ≤ p.energyCost I.energyCost := by
  have hWithin : ∀ j : Task, σ j + I.procTime j ≤ I.horizon := fun j ↦ by
    have hj := hfull.1.1 j
    rw [hHorEq, hProcEq] at hj
    exact hj
  have hPrec : SatisfiesPrec (precRel I) I.procTime σ := fun u v huv ↦ by
    have hp := hfull.1.2.1 u v (hPrecEq ▸ huv)
    rw [hProcEq] at hp
    exact hp
  have hred : IsEnergyReducedFeasible I σ p := by
    refine ⟨fun j _ ↦ hWithin j,
      fun u _ v _ d hmd ↦ benders_precedence_valid hacy hPrec hmd,
      fun j' j _ d hmd ↦ start_ge_minDist_of_pred hacy hPrec hmd,
      fun j _ j' d hmd ↦ completion_le_horizon_sub_minDist_of_succ hacy hPrec hWithin hmd,
      fun i hi ↦ ?_, hfull.2.1, hfull.2.2.1, hfull.2.2.2⟩
    have hi' := (mem_horizonSet).mp hi
    have hiB : i - 1 < B.horizon := by omega
    have hcap1 :
        ∑ j ∈ Finset.univ.filter (fun j ↦ IsActiveAt B σ j (i - 1)),
          B.timeReq j B.energyRes (i - 1) ≤ 1 :=
      (hfull.1.2.2 B.energyRes (i - 1) hiB).trans_eq (B.energyRes_timeCap (i - 1))
    have hsub_act :
        (energyTasksFinset I).filter (fun j ↦ σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j) ⊆
          Finset.univ.filter (fun j ↦ IsActiveAt B σ j (i - 1)) := by
      intro j hj
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [isActiveAt_iff, hProcEq]
      omega
    rw [I.energyRes_cap]
    exact (Finset.sum_le_sum fun j hj ↦
      hReqUnit j ((mem_energyTasksFinset I).mp (Finset.mem_filter.mp hj).1) i hi).trans
      ((Finset.sum_le_sum_of_subset hsub_act).trans hcap1)
  obtain ⟨x, z, hm, hagree, htec⟩ :=
    isLBBDMasterFeasible_of_isEnergyReducedFeasible I hproc h_out h_in hred
  have hsub : IsBlockingLBBDSubFeasible I B x σ :=
    ⟨hfull.1, fun j hj i hi hx1 ↦ ((hagree j hj i hi).mp hx1).symm⟩
  exact ⟨x, z, hm, hsub, htec⟩

/-- Exact per-schedule two-way equivalence between full schedule-trajectory feasibility for
Section 7.1 Blocking RCPSP and the Master–Subproblem LBBD decomposition. -/
theorem isBlockingFullFeasible_iff_master_and_sub
    (I : RCPSPTOUInstance Task Res) (B : BlockingRCPSPInstance Task Res)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hHorEq : B.horizon = I.horizon) (hProcEq : B.procTime = I.procTime) (hPrecEq : B.prec = I.prec)
    (hReqUnit : ∀ j ∈ energyTasks I, ∀ i ∈ horizonSet I.horizon,
      I.req j I.energyRes ≤ B.timeReq j B.energyRes (i - 1))
    (σ : Task → ℕ) :
    (∃ p : StatePath I.diagram .off 0 .off I.horizon, IsBlockingFullFeasible I B σ p) ↔
      (∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
        IsLBBDMasterFeasible I x z ∧ IsBlockingLBBDSubFeasible I B x σ) := by
  constructor
  · rintro ⟨p, hfull⟩
    obtain ⟨x, z, hm, hsub, _⟩ :=
      exists_master_and_blockingSub_of_isBlockingFullFeasible
        I B hacy hproc h_out h_in hHorEq hProcEq hPrecEq hReqUnit hfull
    exact ⟨x, z, hm, hsub⟩
  · rintro ⟨x, z, hm, hsub⟩
    obtain ⟨p, hfull, _⟩ := isBlockingFullFeasible_of_master_and_sub hpos hproc hm hsub
    exact ⟨p, hfull⟩

/-- Exact global existential equivalence between full schedule-trajectory feasibility for
Section 7.1 Blocking RCPSP and existence of a compatible Master–Subproblem LBBD solution pair. -/
theorem exists_isBlockingFullFeasible_iff_master_and_sub
    (I : RCPSPTOUInstance Task Res) (B : BlockingRCPSPInstance Task Res)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hHorEq : B.horizon = I.horizon) (hProcEq : B.procTime = I.procTime) (hPrecEq : B.prec = I.prec)
    (hReqUnit : ∀ j ∈ energyTasks I, ∀ i ∈ horizonSet I.horizon,
      I.req j I.energyRes ≤ B.timeReq j B.energyRes (i - 1)) :
    (∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
        IsBlockingFullFeasible I B σ p) ↔
      (∃ (σ : Task → ℕ) (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
        IsLBBDMasterFeasible I x z ∧ IsBlockingLBBDSubFeasible I B x σ) :=
  exists_congr fun σ ↦
    isBlockingFullFeasible_iff_master_and_sub
      I B hpos hacy hproc h_out h_in hHorEq hProcEq hPrecEq hReqUnit σ

/-- **Finite convergence & global optimality of Section 7.1 Blocking RCPSP LBBD**:
under acyclic precedences, compatible master-subproblem data (`B.horizon = I.horizon`,
`B.procTime = I.procTime`, `B.prec = I.prec`,
`I.req j I.energyRes ≤ B.timeReq j B.energyRes (i - 1)`), and `w_sub = (1 - α) * (1 / lbTWT)`, any
LBBD iterate sequence using `M = blockingHorizonBound B` terminates in
`≤ I.horizon ^ (energyTasksFinset I).card` steps at a globally `IsBlockingFullFeasible`
schedule-trajectory pair `(σ*, p*)` minimizing the normalized TEC + weighted tardiness objective. -/
theorem lbbd_blockingRCPSP_finite_optimal (I : RCPSPTOUInstance Task Res)
    (B : BlockingRCPSPInstance Task Res)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hHorEq : B.horizon = I.horizon) (hProcEq : B.procTime = I.procTime) (hPrecEq : B.prec = I.prec)
    (hReqUnit : ∀ j ∈ energyTasks I, ∀ i ∈ horizonSet I.horizon,
      I.req j I.energyRes ≤ B.timeReq j B.energyRes (i - 1))
    {α lbTEC lbTWT : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (htec_pos : 0 < lbTEC) (htwt_pos : 0 < lbTWT)
    {s : ℕ → {j : Task // j ∈ energyTasksFinset I} → ℕ} {q : ℕ → ℝ}
    (hIterMem : ∀ t, s t ∈ lbbdMasterStartSet I)
    (hMasterMin : ∀ t, ∀ s' ∈ blockingSubFeasStartSet I B,
      α * (1 / lbTEC) * lbbdMinMasterTEC I (s t) + (1 - α) * (1 / lbTWT) * q t ≤
        α * (1 / lbTEC) * lbbdMinMasterTEC I s' +
          (1 - α) * (1 / lbTWT) * blockingSubOptTardiness I B s')
    (hFeasCut : ∀ t, s t ∉ blockingSubFeasStartSet I B → ∀ u, t < u →
      (∃ Inf : Finset {j : Task // j ∈ energyTasksFinset I}, Inf.Nonempty ∧
        SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut I.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u)))
    (hOptCut : ∀ t, s t ∈ blockingSubFeasStartSet I B →
      q t < blockingSubOptTardiness I B (s t) → ∀ u, t < u →
      SatisfiesOptCut I.horizon (oneHotOfStart (s t)) (blockingSubOptTardiness I B (s t))
        (blockingHorizonBound B) (oneHotOfStart (s u)) (q u)) :
    (lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card ∧
      ∃ T ≤ (lbbdMasterStartSet I).ncard,
        s T ∈ blockingSubFeasStartSet I B ∧ blockingSubOptTardiness I B (s T) ≤ q T ∧
        ∃ (σStar : Task → ℕ) (pStar : StatePath I.diagram .off 0 .off I.horizon),
          IsBlockingFullFeasible I B σStar pStar ∧
          ∀ (σ' : Task → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
            IsBlockingFullFeasible I B σ' p' →
              α * (1 / lbTEC) * pStar.energyCost I.energyCost +
                  (1 - α) * (1 / lbTWT) * totalWeightedTardiness B σStar ≤
                α * (1 / lbTEC) * p'.energyCost I.energyCost +
                  (1 - α) * (1 / lbTWT) * totalWeightedTardiness B σ' := by
  classical
  have hwSub : 0 ≤ (1 - α) * (1 / lbTWT) :=
    mul_nonneg (sub_nonneg.mpr hα1) (one_div_nonneg.mpr htwt_pos.le)
  have hconv := lbbd_finite_convergence_optimal
    (hMasterValid := lbbdMasterStartSet_subset I) (w_sub := (1 - α) * (1 / lbTWT))
    (M := blockingHorizonBound B) (f_master := fun s' ↦ α * (1 / lbTEC) * lbbdMinMasterTEC I s')
    (objSub := blockingSubOptTardiness I B) hwSub hIterMem hMasterMin hFeasCut hOptCut
  have hcard : Fintype.card {j : Task // j ∈ energyTasksFinset I} = (energyTasksFinset I).card :=
    Fintype.card_coe (energyTasksFinset I)
  obtain ⟨T, hTle, hTfeas, hTq, hTmin⟩ := hconv.2.2.2.2.1
  obtain ⟨zStar, hmStar, htecStar⟩ := exists_master_tec_eq_min hTfeas.1
  obtain ⟨σStar, hsubStar, htwtStar⟩ := exists_blocking_subproblem_eq_optTardiness hTfeas.2
  obtain ⟨pStar, hfullStar, hpStar_cost⟩ :=
    isBlockingFullFeasible_of_master_and_sub hpos hproc hmStar hsubStar
  refine ⟨hcard ▸ hconv.2.2.2.1, T, hTle, hTfeas, hTq, σStar, pStar, hfullStar,
    fun σ' p' hfull' ↦ ?_⟩
  let s' : {j : Task // j ∈ energyTasksFinset I} → ℕ := fun e ↦ σ' e.1 + 1
  obtain ⟨x', z', hm', hsub', htec'⟩ :=
    exists_master_and_blockingSub_of_isBlockingFullFeasible
      I B hacy hproc h_out h_in hHorEq hProcEq hPrecEq hReqUnit hfull'
  have hs'_mem : ∀ e : {j : Task // j ∈ energyTasksFinset I}, s' e ∈ Finset.Icc 1 I.horizon := by
    intro e
    dsimp only [s']
    have hp := I.procTime_pos e.1
    have hh := hfull'.1.1 e.1
    rw [hHorEq, hProcEq] at hh
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hxEq : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      x' j i = masterLiftOneHot I s' j i := by
    intro j hj i hi
    obtain ⟨u, ⟨hu_mem, hu1⟩, _⟩ := exists_unique_binary_one_Icc (hm'.1 j hj) (hm'.2.2.2.1 j hj)
    have hu_eq : σ' j + 1 = u := hsub'.2 j hj u hu_mem hu1
    rw [masterLiftOneHot_apply I s' hj i]
    dsimp only [s']
    split_ifs with heq
    · rw [heq, hu_eq]; exact hu1
    · exact (hm'.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ heq (hsub'.2 j hj i hi h1).symm
  have hmLift : IsLBBDMasterFeasible I (masterLiftOneHot I s') z' :=
    (isLBBDMasterFeasible_congr_on_energy hxEq).mp hm'
  have hsubLift : IsBlockingLBBDSubFeasible I B (masterLiftOneHot I s') σ' := by
    refine ⟨hsub'.1, fun j hj i hi hx1 ↦ ?_⟩
    rw [← hxEq j hj i hi] at hx1
    exact hsub'.2 j hj i hi hx1
  have hs'_in : s' ∈ blockingSubFeasStartSet I B := ⟨⟨hs'_mem, ⟨z', hmLift⟩⟩, ⟨σ', hsubLift⟩⟩
  have hmin_le : lbbdMinMasterTEC I s' ≤ p'.energyCost I.energyCost := by
    have hinf := lbbdMinMasterTEC_le_of_isLBBDMasterFeasible hmLift
    rw [← lbbdMasterTEC_congr_on_energy hxEq] at hinf
    exact hinf.trans htec'
  have htwt_le : blockingSubOptTardiness I B s' ≤ totalWeightedTardiness B σ' :=
    blockingSubOptTardiness_le hsubLift
  have hopt := hTmin hs'_in
  change α * (1 / lbTEC) * lbbdMinMasterTEC I (s T) +
      (1 - α) * (1 / lbTWT) * blockingSubOptTardiness I B (s T) ≤
    α * (1 / lbTEC) * lbbdMinMasterTEC I s' +
      (1 - α) * (1 / lbTWT) * blockingSubOptTardiness I B s' at hopt
  have hLHS : α * (1 / lbTEC) * pStar.energyCost I.energyCost +
      (1 - α) * (1 / lbTWT) * totalWeightedTardiness B σStar =
      α * (1 / lbTEC) * lbbdMinMasterTEC I (s T) +
        (1 - α) * (1 / lbTWT) * blockingSubOptTardiness I B (s T) := by
    rw [hpStar_cost, htecStar, htwtStar]
  have hRHS : α * (1 / lbTEC) * lbbdMinMasterTEC I s' +
      (1 - α) * (1 / lbTWT) * blockingSubOptTardiness I B s' ≤
      α * (1 / lbTEC) * p'.energyCost I.energyCost +
        (1 - α) * (1 / lbTWT) * totalWeightedTardiness B σ' := by
    have hw1 : 0 ≤ α * (1 / lbTEC) := mul_nonneg hα0 (one_div_nonneg.mpr htec_pos.le)
    exact add_le_add (mul_le_mul_of_nonneg_left hmin_le hw1)
      (mul_le_mul_of_nonneg_left htwt_le hwSub)
  exact hLHS ▸ hopt.trans hRHS

/-- Concrete non-vacuity witness for Section 7.1 Blocking RCPSP + TOU + Machine States on
`Task = Fin 2`, `Res = Fin 2`, `horizon = 6` (`exampleDiagram`): resource `1` is blocked at `t = 3`,
energy-intensive task `0` (`p₀ = 1`) executes at `σ 0 = 3`, non-energy task `1` (`p₁ = 2`) shifts
past the blocked interval to `σ 1 = 4`, and `(σ, p)` simultaneously witnesses
`IsBlockingFullFeasible`, `IsLBBDMasterFeasible`, and `IsBlockingLBBDSubFeasible`. -/
theorem exists_blockingFullFeasible_witness_fin2 :
    ∃ (I : RCPSPTOUInstance (Fin 2) (Fin 2)) (B : BlockingRCPSPInstance (Fin 2) (Fin 2))
      (σ : Fin 2 → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon)
      (x : Fin 2 → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      B.timeCap 1 3 = 0 ∧ 0 < B.timeReq 1 1 3 ∧
      IsBlockingFullFeasible I B σ p ∧
      IsLBBDMasterFeasible I x z ∧
      IsBlockingLBBDSubFeasible I B x σ ∧
      0 < totalWeightedTardiness B σ := by
  let I : RCPSPTOUInstance (Fin 2) (Fin 2) := {
    horizon := 6
    energyCost := exampleCosts
    energyRes := 0
    cap := ![1, 2]
    energyRes_cap := rfl
    procTime := ![1, 2]
    procTime_pos := fun j ↦ by fin_cases j <;> decide
    req := fun j k ↦ if j = 0 then (if k = 0 then 1 else 0) else (if k = 0 then 0 else 2)
    prec := {(0, 1)}
    diagram := exampleDiagram
  }
  let B : BlockingRCPSPInstance (Fin 2) (Fin 2) := {
    horizon := 6
    energyRes := 0
    procTime := ![1, 2]
    procTime_pos := fun j ↦ by fin_cases j <;> decide
    dueDate := ![2, 2]
    weight := ![1, 1]
    weight_nonneg := fun j ↦ by fin_cases j <;> norm_num
    nominalCap := ![1, 2]
    nominalCap_pos := fun k ↦ by fin_cases k <;> decide
    timeCap := fun k t ↦ if k = 0 then 1 else if t = 3 then 0 else 2
    timeCap_blocking := fun k t ↦ by
      fin_cases k
      · right; simp
      · by_cases ht : t = 3 <;> simp [ht]
    energyRes_timeCap := fun _ ↦ rfl
    timeReq := fun j k _ ↦ I.req j k
    prec := {(0, 1)}
  }
  let σ : Fin 2 → ℕ := ![3, 4]
  let p0 := StatePath.nil (D := exampleDiagram) .off 0
  let p1 := p0.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p2 := p1.cons (s₃ := .proc) 2 exampleDiagram_transTime.2.1
  let p3 := p2.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p4 := p3.cons (s₃ := .off) 1 exampleDiagram_transTime.2.2.2.2.2
  let p : StatePath exampleDiagram .off 0 .off 6 :=
    p4.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  have hB : IsBlockingSubproblemFeasible B σ := by
    rw [isBlockingSubproblemFeasible_iff]
    refine ⟨fun j ↦ by fin_cases j <;> decide, fun u v huv ↦ ?_, fun k t ht ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · dsimp [B] at ht
      fin_cases k <;> interval_cases t <;> decide
  have hp_start : p.startsOff := by rw [StatePath.startsOff_iff]; exact ⟨by decide, by decide⟩
  have hp_end : p.endsOff := by rw [StatePath.endsOff_iff]; exact ⟨by decide, by decide⟩
  have hfull : IsBlockingFullFeasible I B σ p := by
    refine ⟨hB, hp_start, hp_end, fun j hj i hi ↦ ?_⟩
    fin_cases j
    · rw [Finset.mem_Icc] at hi
      have hi4 : i = 4 := by change 3 + 1 ≤ i ∧ i ≤ 3 + 1 at hi; omega
      subst hi4; rw [StatePath.isProcInterval_iff]; exact ⟨by decide, by decide, by decide⟩
    · rw [mem_energyTasks_iff] at hj; exact absurd hj (by decide)
  have hWithin : ∀ j : Fin 2, σ j + I.procTime j ≤ I.horizon := fun j ↦ by fin_cases j <;> decide
  have hacy : IsAcyclicPrec (precRel I) := by
    intro u ⟨path⟩
    have hlt : ∀ {a b : Fin 2}, PrecPath (precRel I) a b → a < b := by
      intro a b pt
      induction pt with
      | @single a b h =>
        rw [precRel_iff] at h
        change (a, b) = (0, 1) at h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide
      | @cons x y z h _ ih =>
        rw [precRel_iff] at h
        change (x, y) = (0, 1) at h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_trans (by decide) ih
    exact lt_irrefl u (hlt path)
  have hPrec : SatisfiesPrec (precRel I) I.procTime σ := fun u v huv ↦ by
    rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
  have hred : IsEnergyReducedFeasible I σ p := by
    refine ⟨fun j _ ↦ hWithin j,
      fun u _ v _ d hmd ↦ benders_precedence_valid hacy hPrec hmd,
      fun j' j _ d hmd ↦ start_ge_minDist_of_pred hacy hPrec hmd,
      fun j _ j' d hmd ↦ completion_le_horizon_sub_minDist_of_succ hacy hPrec hWithin hmd,
      fun i hi ↦ ?_, hp_start, hp_end, hfull.2.2.2⟩
    have hi' := (mem_horizonSet).mp hi
    have hi_lt : i < 7 := by change 1 ≤ i ∧ i ≤ 6 at hi'; omega
    have hi_ge : 1 ≤ i := hi'.1
    interval_cases i <;> decide
  have h_out : ∀ s', exampleDiagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc := fun s' h ↦ by
    cases s' with
    | proc => exact Or.inr rfl
    | idle => exact absurd (rfl : exampleDiagram.transTime .off .idle = ⊤) h
    | off => exact Or.inl rfl
  have h_in : ∀ s, exampleDiagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc := fun s h ↦ by
    cases s with
    | proc => exact Or.inr rfl
    | idle => exact absurd (rfl : exampleDiagram.transTime .idle .off = ⊤) h
    | off => exact Or.inl rfl
  obtain ⟨x, z, hm, hagree, _⟩ :=
    isLBBDMasterFeasible_of_isEnergyReducedFeasible I (by decide) h_out h_in hred
  have hsub : IsBlockingLBBDSubFeasible I B x σ := by
    refine ⟨hB, fun j hj i hi hx1 ↦ ?_⟩
    exact ((hagree j hj i hi).mp hx1).symm
  refine ⟨I, B, σ, p, x, z, rfl, by decide, hfull, hm, hsub, ?_⟩
  rw [totalWeightedTardiness_apply, Fin.sum_univ_two]
  norm_num [B, σ, taskTardinessReal_apply]

end BlockingGeneralization

end Papers.arxiv_2601_06542
