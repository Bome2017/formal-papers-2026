module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.BoundsAndMaster
public import Papers.arxiv_2601_06542.ConstraintModelComplete

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 LBBD Subproblem, Master-Subproblem Equivalence, Warmstarts, and Convergence

Formalization of the Logic-Based Benders Decomposition (LBBD) CP subproblem, exact
master-subproblem decomposition equivalence, finite global convergence for `α = 1` and `α < 1`,
CP/feasible warmstarts (`fsws` and `cpws`), and the 8-task `exampleInstance` LBBD witness for
Corentin Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach*, Section 5, `arXiv:2601.06542v2`):

1. **CP Subproblem & Master-Subproblem Equivalence (Section 5.1.2)**:
   `Papers.arxiv_2601_06542.IsLBBDSubproblemFeasible` (with repaired all-task capacity sum
   `\eqref{eq:cp-capacity}`), `Papers.arxiv_2601_06542.lbbdSubproblemOptCmax`,
   `Papers.arxiv_2601_06542.isFullFeasible_of_master_and_subproblem`,
   `Papers.arxiv_2601_06542.exists_master_and_subproblem_of_isFullFeasible`, and
   `Papers.arxiv_2601_06542.isFullFeasible_iff_master_and_subproblem`.
2. **Concrete LBBD Finite Convergence & Global Optimality (Sections 5.1-5.2)**:
   `Papers.arxiv_2601_06542.masterLiftOneHot`,
   `Papers.arxiv_2601_06542.lbbdMasterStartSet`,
   `Papers.arxiv_2601_06542.lbbdSubFeasStartSet`,
   `Papers.arxiv_2601_06542.lbbdMinMasterTEC`,
   `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_rcpsp`,
   `Papers.arxiv_2601_06542.rcpsp_lbbd_alpha_one_finite_optimal`, and
   `Papers.arxiv_2601_06542.rcpsp_lbbd_alpha_lt_one_finite_optimal` (with v2's critical-path cut
   `\eqref{eq:optimality_cuts}` formalized in `CriticalPathCut.lean`).
3. **Warmstarts `fsws` and `cpws` (Section 5.1.3)**:
   `Papers.arxiv_2601_06542.IsFSWSFeasible`,
   `Papers.arxiv_2601_06542.isFullFeasible_of_isFSWSFeasible`,
   `Papers.arxiv_2601_06542.fsws_warmstarts_models`, and
   `Papers.arxiv_2601_06542.cpws_warmstarts_models`.
4. **8-task `exampleInstance` and convergence witnesses**:
   `Papers.arxiv_2601_06542.isAcyclicPrec_exampleInstance`,
   `Papers.arxiv_2601_06542.example_lbbd_witness`,
   `Papers.arxiv_2601_06542.example_isFSWSFeasible`,
   `Papers.arxiv_2601_06542.example_warmstarts_witness`, and
   `Papers.arxiv_2601_06542.example_rcpsp_lbbd_convergence_witness`.

## Main declarations

- **CP Subproblem & Equivalence**: `Papers.arxiv_2601_06542.IsLBBDSubproblemFeasible`,
  `Papers.arxiv_2601_06542.lbbdSubproblemOptCmax`,
  `Papers.arxiv_2601_06542.isRCPSPFeasible_of_master_and_subproblem`,
  `Papers.arxiv_2601_06542.isLBBDSubproblemFeasible_of_isRCPSPFeasible`,
  `Papers.arxiv_2601_06542.isFullFeasible_of_master_and_subproblem`,
  `Papers.arxiv_2601_06542.exists_master_and_subproblem_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.isFullFeasible_iff_master_and_subproblem`.
- **Concrete LBBD Convergence**: `Papers.arxiv_2601_06542.masterLiftOneHot`,
  `Papers.arxiv_2601_06542.lbbdMasterStartSet`,
  `Papers.arxiv_2601_06542.lbbdSubFeasStartSet`,
  `Papers.arxiv_2601_06542.lbbdMinMasterTEC`,
  `Papers.arxiv_2601_06542.lbbdSubOptCmax`,
  `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_rcpsp`,
  `Papers.arxiv_2601_06542.rcpsp_lbbd_alpha_one_finite_optimal`,
  `Papers.arxiv_2601_06542.rcpsp_lbbd_alpha_lt_one_finite_optimal`.
- **Warmstarts**: `Papers.arxiv_2601_06542.IsFSWSFeasible`,
  `Papers.arxiv_2601_06542.isFullFeasible_of_isFSWSFeasible`,
  `Papers.arxiv_2601_06542.fsws_warmstarts_models`,
  `Papers.arxiv_2601_06542.cpws_warmstarts_models`.
- **Illustrative & joint-hypothesis witnesses**:
  `Papers.arxiv_2601_06542.isAcyclicPrec_exampleInstance`,
  `Papers.arxiv_2601_06542.example_lbbd_witness`,
  `Papers.arxiv_2601_06542.example_isFSWSFeasible`,
  `Papers.arxiv_2601_06542.example_warmstarts_witness`,
  `Papers.arxiv_2601_06542.example_rcpsp_lbbd_convergence_witness`.

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 5 (`arXiv:2601.06542v2`):
- Section 5.1.2 (`\eqref{eq:cp-obj}`–`\eqref{eq:lazy-constraint}`, lines 792–830):
  `IsLBBDSubproblemFeasible`, `lbbdSubproblemOptCmax`,
  `isFullFeasible_iff_master_and_subproblem`.
- Section 5.1.3 (`\label{subsection:warmstart}`, lines 846–850):
  `IsFSWSFeasible`, `fsws_warmstarts_models`, `cpws_warmstarts_models`.
- Section 5.2 & Algorithm 1 (`\label{algo:LBBD}`, lines 698–715 and 852–965):
  `isBendersCut_lbbdOptCut_rcpsp`, `rcpsp_lbbd_alpha_one_finite_optimal`,
  `rcpsp_lbbd_alpha_lt_one_finite_optimal`
  (see `CriticalPathCut.lean` for `\eqref{eq:optimality_cuts}`).

## Source formalization notes

- `\eqref{eq:cp-capacity}` (`main_arxiv.tex`, line 802) sums resource
  demands only over `j ∈ \mathcal{J}` rather than over all tasks `j ∈ \mathcal{T}` (failing to
  enforce resource capacities for non-energy-intensive tasks). `IsLBBDSubproblemFeasible` enforces
  cumulative capacity over all `j ∈ activeTasksAt I σ i` (`erratum_subproblem_cp_capacity`).
- `\eqref{eq:cp-fixed-ee}` (`main_arxiv.tex`, line 805) writes `\textsc{StartOf}(\xi_j) = t`,
  equating 0-indexed `StartOf(\xi_j)` directly to 1-indexed `\hat{x}_{jt} = 1`.
  `IsLBBDSubproblemFeasible` enforces the repaired 0/1-indexed alignment `σ j + 1 = i`
  (`erratum_zero_indexed_fixation_cp_and_fjsp`).
- Section 5.1.3 `fsws` (`main_arxiv.tex`, line 849) cites `\eqref{eq:freecp-endof}` (the optional
  transition horizon bound on `\zeta_{lk}`) instead of `\eqref{eq:freecp-maximum-end}` and
  `\eqref{eq:freecp-horizon}`; `IsFSWSFeasible` enforces `IsRCPSPFeasible` together with
  `\eqref{eq:freecp-minimum-start}` and `\eqref{eq:freecp-maximum-end}`.
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary IsBendersCut)

/-! ### 1. Section 5.1.2 CP subproblem and master–subproblem equivalence -/

section Subproblem

variable {Task Res : Type*} [Fintype Task]

/-- Feasibility predicate for the Section 5.1.2 LBBD CP subproblem given a fixed energy-task
start matrix `xhat : Task → ℕ → ℝ`:
1. cumulative capacity across all tasks (`\eqref{eq:cp-capacity}` repaired over all tasks);
2. all direct precedence constraints (`\eqref{eq:cp-precedences}`);
3. horizon completion bounds for non-energy tasks (`\eqref{eq:cp-horizon}`);
4. fixed 0-indexed start times `σ j + 1 = i` for every energy-intensive task `j` with
   `xhat j i = 1` (`\eqref{eq:cp-fixed-ee}`). -/
def IsLBBDSubproblemFeasible (I : RCPSPTOUInstance Task Res)
    (xhat : Task → ℕ → ℝ) (σ : Task → ℕ) : Prop :=
  (∀ k : Res, ∀ i ∈ horizonSet I.horizon, ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k) ∧
    (∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
    (∀ j ∈ nonEnergyTasks I, σ j + I.procTime j ≤ I.horizon) ∧
    ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, xhat j i = 1 → σ j + 1 = i

lemma isLBBDSubproblemFeasible_def (I : RCPSPTOUInstance Task Res)
    (xhat : Task → ℕ → ℝ) (σ : Task → ℕ) :
    IsLBBDSubproblemFeasible I xhat σ =
      ((∀ k : Res, ∀ i ∈ horizonSet I.horizon,
          ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k) ∧
        (∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
        (∀ j ∈ nonEnergyTasks I, σ j + I.procTime j ≤ I.horizon) ∧
        ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, xhat j i = 1 → σ j + 1 = i) :=
  rfl

@[simp, grind =]
lemma isLBBDSubproblemFeasible_iff {I : RCPSPTOUInstance Task Res}
    {xhat : Task → ℕ → ℝ} {σ : Task → ℕ} :
    IsLBBDSubproblemFeasible I xhat σ ↔
      (∀ k : Res, ∀ i ∈ horizonSet I.horizon, ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k) ∧
        (∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
        (∀ j ∈ nonEnergyTasks I, σ j + I.procTime j ≤ I.horizon) ∧
        ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, xhat j i = 1 → σ j + 1 = i :=
  Iff.rfl

/-- Optimal makespan `C^{sub}_{\max}` (`\eqref{eq:cp-obj}`) of the Section 5.1.2 LBBD CP subproblem
given master solution `xhat`. -/
noncomputable def lbbdSubproblemOptCmax (I : RCPSPTOUInstance Task Res)
    (xhat : Task → ℕ → ℝ) : ℕ :=
  sInf {m : ℕ | ∃ σ : Task → ℕ, IsLBBDSubproblemFeasible I xhat σ ∧ makespan I σ = m}

lemma lbbdSubproblemOptCmax_def (I : RCPSPTOUInstance Task Res) (xhat : Task → ℕ → ℝ) :
    lbbdSubproblemOptCmax I xhat =
      sInf {m : ℕ | ∃ σ : Task → ℕ, IsLBBDSubproblemFeasible I xhat σ ∧ makespan I σ = m} :=
  rfl

/-- `lbbdSubproblemOptCmax I xhat` bounds the makespan of every subproblem-feasible schedule from
below. -/
theorem lbbdSubproblemOptCmax_le_makespan {I : RCPSPTOUInstance Task Res}
    {xhat : Task → ℕ → ℝ} {σ : Task → ℕ} (hsub : IsLBBDSubproblemFeasible I xhat σ) :
    lbbdSubproblemOptCmax I xhat ≤ makespan I σ := by
  rw [lbbdSubproblemOptCmax_def]
  exact Nat.sInf_le ⟨σ, hsub, rfl⟩

/-- Whenever `IsLBBDSubproblemFeasible I xhat` is nonempty, `lbbdSubproblemOptCmax I xhat` is
attained by a feasible subproblem schedule. -/
theorem exists_subproblem_makespan_eq_optCmax {I : RCPSPTOUInstance Task Res}
    {xhat : Task → ℕ → ℝ} (hex : ∃ σ : Task → ℕ, IsLBBDSubproblemFeasible I xhat σ) :
    ∃ σ : Task → ℕ, IsLBBDSubproblemFeasible I xhat σ ∧
      makespan I σ = lbbdSubproblemOptCmax I xhat := by
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hne : {m : ℕ | ∃ σ : Task → ℕ, IsLBBDSubproblemFeasible I xhat σ ∧
      makespan I σ = m}.Nonempty := ⟨makespan I σ₀, σ₀, hσ₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Any compatible Master ILP solution `(x, z)` and CP subproblem schedule `σ` together yield an
RCPSP-feasible schedule `σ` agreeing with `x` on `energyTasksFinset I`. -/
theorem isRCPSPFeasible_of_master_and_subproblem {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z)
    {σ : Task → ℕ} (hsub : IsLBBDSubproblemFeasible I x σ) :
    IsRCPSPFeasible I σ ∧ ∀ j ∈ energyTasksFinset I, x j (σ j + 1) = 1 := by
  have htil := isSpacesTiling_of_isLBBDMasterFeasible hm
  have hE : ∀ j ∈ energyTasksFinset I, σ j + I.procTime j ≤ I.horizon ∧ x j (σ j + 1) = 1 := by
    intro j hj
    obtain ⟨s₁, ⟨hs₁_mem, hx1⟩, _⟩ :=
      exists_unique_binary_one_Icc (hm.1 j hj) (hm.2.2.2.1 j hj)
    have hbd := htil.2.2.1 j hj s₁ hs₁_mem hx1
    have hσeq := hsub.2.2.2 j hj s₁ hs₁_mem hx1
    exact ⟨by omega, hσeq ▸ hx1⟩
  refine ⟨⟨fun j ↦ ?_, hsub.2.1, hsub.1⟩, fun j hj ↦ (hE j hj).2⟩
  by_cases hj : j ∈ energyTasks I
  · exact (hE j ((mem_energyTasksFinset I).mpr hj)).1
  · have hjN : j ∈ nonEnergyTasks I := by
      rw [nonEnergyTasks_eq_compl]
      exact hj
    exact hsub.2.2.1 j hjN

/-- When `IsLBBDMasterFeasible I x z` and the subproblem is feasible, `lbbdSubproblemOptCmax I x` is
at most `I.horizon`. -/
theorem lbbdSubproblemOptCmax_le_horizon {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z)
    (hex : ∃ σ : Task → ℕ, IsLBBDSubproblemFeasible I x σ) :
    lbbdSubproblemOptCmax I x ≤ I.horizon := by
  obtain ⟨σ, hsub⟩ := hex
  have hrcpsp := (isRCPSPFeasible_of_master_and_subproblem hm hsub).1
  exact (lbbdSubproblemOptCmax_le_makespan hsub).trans hrcpsp.makespan_le_horizon

/-- Any RCPSP-feasible schedule `σ` satisfying `xhat j i = 1 ↔ i = σ j + 1` on
`energyTasksFinset I` is feasible for the Section 5.1.2 LBBD subproblem. -/
theorem isLBBDSubproblemFeasible_of_isRCPSPFeasible {I : RCPSPTOUInstance Task Res}
    {xhat : Task → ℕ → ℝ} {σ : Task → ℕ} (hrcpsp : IsRCPSPFeasible I σ)
    (hagree : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      xhat j i = 1 ↔ i = σ j + 1) :
    IsLBBDSubproblemFeasible I xhat σ :=
  ⟨hrcpsp.2.2, hrcpsp.2.1, fun j _ ↦ hrcpsp.1 j, fun j hj i hi hx1 ↦
    ((hagree j hj i hi).mp hx1).symm⟩

/-- **LBBD soundness (Sections 5.1-5.2)**: any compatible pair `(x, z)` feasible for the Master ILP
and `σ` feasible for the CP subproblem reconstructs a full schedule-trajectory pair `(σ, p)`
satisfying `IsFullFeasible I σ p` and `p.energyCost I.energyCost = lbbdMasterTEC I x z`. -/
theorem isFullFeasible_of_master_and_subproblem {I : RCPSPTOUInstance Task Res}
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z)
    {σ : Task → ℕ} (hsub : IsLBBDSubproblemFeasible I x σ) :
    ∃ p : StatePath I.diagram .off 0 .off I.horizon,
      IsFullFeasible I σ p ∧ p.energyCost I.energyCost = lbbdMasterTEC I x z := by
  obtain ⟨hrcpsp, hagree⟩ := isRCPSPFeasible_of_master_and_subproblem hm hsub
  exact isFullFeasible_of_isLBBDMasterFeasible_and_rcpsp hpos hproc hm hrcpsp hagree

/-- Objective upper-bound companion to `isFullFeasible_of_master_and_subproblem` for Section 5.2
epigraph master variables `(x, z, q)`. -/
theorem combinedObj_le_lbbdMasterObj_of_master_and_subproblem {I : RCPSPTOUInstance Task Res}
    {α lbTEC lbRCPSP q : ℝ} (hα1 : α ≤ 1) (hrcpsp_pos : 0 < lbRCPSP)
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon}
    (hcost : p.energyCost I.energyCost = lbbdMasterTEC I x z) (hq : (makespan I σ : ℝ) ≤ q) :
    combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) ≤
      lbbdMasterObj I α lbTEC lbRCPSP x z q := by
  rw [combinedObj_def, lbbdMasterObj_def, hcost]
  have hw2 : 0 ≤ (1 - α) * (1 / lbRCPSP) :=
    mul_nonneg (sub_nonneg.mpr hα1) (one_div_nonneg.mpr hrcpsp_pos.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hw2)

/-- Lift `(σ, p)` satisfying `IsFullFeasible` into an epigraph Master ILP solution
`(IsLBBDMasterOptFeasible)` and compatible subproblem solution `(IsLBBDSubproblemFeasible)`
without increasing TEC or normalized combined objective. -/
theorem exists_master_and_subproblem_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    (hacy : IsAcyclicPrec (precRel I)) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterFeasible I x z ∧
        IsLBBDMasterOptFeasible I x z (makespan I σ : ℝ) ∧
        IsLBBDSubproblemFeasible I x σ ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σ j + 1) ∧
        lbbdMasterTEC I x z ≤ p.energyCost I.energyCost ∧
        lbbdMasterObj I α lbTEC lbRCPSP x z (makespan I σ : ℝ) ≤
          combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) := by
  obtain ⟨x, z, hm, hx, htec⟩ :=
    isLBBDMasterFeasible_of_isFullFeasible I hacy hproc h_out h_in hfull
  have hx_mem : ∀ j ∈ energyTasksFinset I, σ j + 1 ∈ Finset.Icc 1 I.horizon := fun j _ ↦ by
    have hp := I.procTime_pos j
    have hh := hfull.1.within_horizon j
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_eval : ∀ j ∈ energyTasksFinset I,
      ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t = ((σ j + 1 : ℕ) : ℝ) := fun j hj ↦ by
    rw [Finset.sum_eq_single (σ j + 1)]
    · rw [(hx j hj (σ j + 1) (hx_mem j hj)).mpr rfl, mul_one]
    · intro i hi hne
      have h0 := (hm.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ hne ((hx j hj i hi).mp h1)
      rw [h0, mul_zero]
    · intro hnot; exact absurd (hx_mem j hj) hnot
  have hprec : SatisfiesPrec (precRel I) I.procTime σ := fun u v huv ↦ hfull.1.prec_le huv
  have hmk : ∀ k : Task, σ k + I.procTime k ≤ makespan I σ := fun k ↦ by
    rw [← completionTime_def]; exact completionTime_le_makespan I σ k
  have hm_opt : IsLBBDMasterOptFeasible I x z (makespan I σ : ℝ) := by
    refine ⟨hm, Nat.cast_nonneg _, fun j hj s d hmd ↦ ?_⟩
    rw [hx_eval j hj]
    have hnat := prop_benders_minimal_makespan hacy hprec hmk hmd
    have hsub : ((σ j + 1 : ℕ) : ℝ) - 1 = (σ j : ℝ) := by push_cast; ring
    rw [hsub]
    exact_mod_cast hnat
  have hsubp := isLBBDSubproblemFeasible_of_isRCPSPFeasible hfull.1 hx
  have hobj : lbbdMasterObj I α lbTEC lbRCPSP x z (makespan I σ : ℝ) ≤
      combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) := by
    rw [lbbdMasterObj_def]
    exact combinedObj_mono hα0 hα1 htec_pos hrcpsp_pos htec le_rfl
  exact ⟨x, z, hm, hm_opt, hsubp, hx, htec, hobj⟩

/-- Exact two-way feasibility equivalence between full schedule-trajectory feasibility and the
LBBD Master–Subproblem decomposition. -/
theorem isFullFeasible_iff_master_and_subproblem (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc) :
    (∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon), IsFullFeasible I σ p) ↔
      ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (σ : Task → ℕ),
        IsLBBDMasterFeasible I x z ∧ IsLBBDSubproblemFeasible I x σ := by
  constructor
  · rintro ⟨σ, p, hfull⟩
    obtain ⟨x, z, hm, hx, _⟩ :=
      isLBBDMasterFeasible_of_isFullFeasible I hacy hproc h_out h_in hfull
    exact ⟨x, z, σ, hm, isLBBDSubproblemFeasible_of_isRCPSPFeasible hfull.1 hx⟩
  · rintro ⟨x, z, σ, hm, hsub⟩
    obtain ⟨p, hfull, _⟩ := isFullFeasible_of_master_and_subproblem hpos hproc hm hsub
    exact ⟨σ, p, hfull⟩

end Subproblem

/-! ### 2. Concrete LBBD finite convergence and global optimality -/

section ConcreteConvergence

variable {Task Res : Type*} [Fintype Task]

/-- Lift a 1-indexed start map `s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ` over the subtype
of energy-intensive tasks to a sparse `Task → ℕ → ℝ` indicator matrix. -/
noncomputable def masterLiftOneHot (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) : Task → ℕ → ℝ := by
  classical
  exact fun j i ↦ if hj : j ∈ energyTasksFinset I then if i = s₁ ⟨j, hj⟩ then 1 else 0 else 0

lemma masterLiftOneHot_def (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) :
    masterLiftOneHot I s₁ =
      (by classical
        exact fun j i ↦
          if hj : j ∈ energyTasksFinset I then if i = s₁ ⟨j, hj⟩ then 1 else 0 else 0) :=
  rfl

@[simp, grind =]
lemma masterLiftOneHot_apply (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) {j : Task}
    (hj : j ∈ energyTasksFinset I) (i : ℕ) :
    masterLiftOneHot I s₁ j i = if i = s₁ ⟨j, hj⟩ then 1 else 0 := by
  classical
  simp only [masterLiftOneHot, hj, ↓reduceDIte]

lemma masterLiftOneHot_subtype_eq (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ)
    (e : {j : Task // j ∈ energyTasksFinset I}) (i : ℕ) :
    masterLiftOneHot I s₁ e.1 i = oneHotOfStart s₁ e i := by
  rw [masterLiftOneHot_apply I s₁ e.2 i, oneHotOfStart_apply]

lemma isLBBDMasterFeasible_congr_on_energy {I : RCPSPTOUInstance Task Res}
    {x₁ x₂ : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hEq : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x₁ j i = x₂ j i) :
    IsLBBDMasterFeasible I x₁ z ↔ IsLBBDMasterFeasible I x₂ z := by
  have hwinSub : ∀ i ∈ Finset.Icc 1 I.horizon, ∀ j : Task,
      Finset.Icc (max 1 (i + 1 - I.procTime j)) i ⊆ Finset.Icc 1 I.horizon := fun i hi j ↦
    Finset.Icc_subset_Icc (le_max_left _ _) (Finset.mem_Icc.mp hi).2
  have hAux : ∀ y₁ y₂ : Task → ℕ → ℝ,
      (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, y₁ j i = y₂ j i) →
      IsLBBDMasterFeasible I y₁ z → IsLBBDMasterFeasible I y₂ z := by
    intro y₁ y₂ hY hM
    refine ⟨fun j hj i hi ↦ hY j hj i hi ▸ hM.1 j hj i hi, hM.2.1, hM.2.2.1,
      fun j hj ↦ ?_, fun u hu v hv d hmd ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_,
      fun j hj j' d hmd ↦ ?_, fun j hj j' d hmd ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← Finset.sum_congr rfl fun i hi ↦ hY j hj i hi]; exact hM.2.2.2.1 j hj
    · have hp := hM.2.2.2.2.1 u hu v hv d hmd
      have h1 : ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * y₁ v t =
          ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * y₂ v t :=
        Finset.sum_congr rfl fun t ht ↦ congrArg ((t : ℝ) * ·) (hY v hv t ht)
      have h2 : ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * y₁ u t =
          ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * y₂ u t :=
        Finset.sum_congr rfl fun t ht ↦ congrArg ((t : ℝ) * ·) (hY u hu t ht)
      rwa [h1, h2] at hp
    · have hc := hM.2.2.2.2.2.1 i hi
      rwa [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i' hi' ↦ by
        rw [hY j hj i' (hwinSub i hi j hi')]] at hc
    · have hs := hM.2.2.2.2.2.2.1 j hj
      have hsub := Finset.union_subset (ilpStartTimeFinset_subset I) (ilpEndTimeFinset_subset I j)
      rwa [Finset.sum_congr rfl fun i hi ↦ hY j hj i (hsub hi)] at hs
    · have hs := hM.2.2.2.2.2.2.2.1 j hj j' d hmd
      rwa [Finset.sum_congr rfl fun i hi ↦ hY j hj i (masterPredTimeFinset_subset I d hi)] at hs
    · have hs := hM.2.2.2.2.2.2.2.2.1 j hj j' d hmd
      rwa [Finset.sum_congr rfl fun i hi ↦ hY j hj i (masterSuccTimeFinset_subset I j' d hi)] at hs
    · have hs := hM.2.2.2.2.2.2.2.2.2 i hi
      rwa [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i' hi' ↦
        hY j hj i' (hwinSub i hi j hi')] at hs
  exact ⟨hAux x₁ x₂ hEq, hAux x₂ x₁ (fun j hj i hi ↦ (hEq j hj i hi).symm)⟩

lemma lbbdMasterTEC_congr_on_energy {I : RCPSPTOUInstance Task Res}
    {x₁ x₂ : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hEq : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x₁ j i = x₂ j i) :
    lbbdMasterTEC I x₁ z = lbbdMasterTEC I x₂ z := by
  rw [lbbdMasterTEC_def, lbbdMasterTEC_def, spacesTilingTEC_def, spacesTilingTEC_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ by rw [hEq j hj i hi]

/-- Master-feasible 1-indexed start-time assignments over
`{j : Task // j ∈ energyTasksFinset I}`. -/
def lbbdMasterStartSet (I : RCPSPTOUInstance Task Res) :
    Set ({j : Task // j ∈ energyTasksFinset I} → ℕ) :=
  {s₁ | (∀ j, s₁ j ∈ Finset.Icc 1 I.horizon) ∧
    ∃ z, IsLBBDMasterFeasible I (masterLiftOneHot I s₁) z}

lemma lbbdMasterStartSet_def (I : RCPSPTOUInstance Task Res) :
    lbbdMasterStartSet I =
      {s₁ | (∀ j, s₁ j ∈ Finset.Icc 1 I.horizon) ∧
        ∃ z, IsLBBDMasterFeasible I (masterLiftOneHot I s₁) z} := rfl

lemma lbbdMasterStartSet_subset (I : RCPSPTOUInstance Task Res) :
    lbbdMasterStartSet I ⊆ {s₁ | ∀ j, s₁ j ∈ Finset.Icc 1 I.horizon} :=
  fun _ hs ↦ hs.1

/-- Subproblem-feasible master start assignments `W_feas`. -/
def lbbdSubFeasStartSet (I : RCPSPTOUInstance Task Res) :
    Set ({j : Task // j ∈ energyTasksFinset I} → ℕ) :=
  {s₁ ∈ lbbdMasterStartSet I | ∃ σ, IsLBBDSubproblemFeasible I (masterLiftOneHot I s₁) σ}

lemma lbbdSubFeasStartSet_def (I : RCPSPTOUInstance Task Res) :
    lbbdSubFeasStartSet I =
      {s₁ ∈ lbbdMasterStartSet I | ∃ σ, IsLBBDSubproblemFeasible I (masterLiftOneHot I s₁) σ} :=
  rfl

/-- Minimum Master TEC achieved by any SPACES segment matrix `z` compatible with start map `s₁`. -/
noncomputable def lbbdMinMasterTEC (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) : ℝ :=
  sInf {c : ℝ | ∃ z, IsLBBDMasterFeasible I (masterLiftOneHot I s₁) z ∧
    lbbdMasterTEC I (masterLiftOneHot I s₁) z = c}

lemma lbbdMinMasterTEC_def (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) :
    lbbdMinMasterTEC I s₁ =
      sInf {c : ℝ | ∃ z, IsLBBDMasterFeasible I (masterLiftOneHot I s₁) z ∧
        lbbdMasterTEC I (masterLiftOneHot I s₁) z = c} := rfl

private lemma finite_master_tec_set (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) :
    {c : ℝ | ∃ z, IsLBBDMasterFeasible I x z ∧ lbbdMasterTEC I x z = c}.Finite := by
  let BoolIdx := Fin (I.horizon + 1) × Fin (I.horizon + 2)
  let g : (BoolIdx → Bool) → ℝ := fun b ↦
    (∑ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, jobEnergyCost I j (i - 1) * x j i) +
      ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
        spacesSegCostReal I (l - 1) (m - 1) *
          if hl : l < I.horizon + 1 then
            if hm : m < I.horizon + 2 then if b (⟨l, hl⟩, ⟨m, hm⟩) then 1 else 0 else 0
          else 0
  refine (Set.finite_range g).subset ?_
  rintro c ⟨z, hm, rfl⟩
  classical
  refine ⟨fun p ↦ decide (z p.1.1 p.2.1 = 1), ?_⟩
  dsimp only [g]
  rw [lbbdMasterTEC_def, spacesTilingTEC_def]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm' ↦ ?_
  have hl' := Finset.mem_Icc.mp hl
  have hm'' := Finset.mem_Icc.mp hm'
  have hl_lt : l < I.horizon + 1 := by omega
  have hm_lt : m < I.horizon + 2 := by omega
  simp only [hl_lt, hm_lt, ↓reduceDIte]
  congr 1
  rcases hm.2.1 l hl m hm' with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For every `s₁ ∈ lbbdMasterStartSet I`, there exists `z` attaining `lbbdMinMasterTEC I s₁`. -/
theorem exists_master_tec_eq_min {I : RCPSPTOUInstance Task Res}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ} (hs : s₁ ∈ lbbdMasterStartSet I) :
    ∃ z : ℕ → ℕ → ℝ, IsLBBDMasterFeasible I (masterLiftOneHot I s₁) z ∧
      lbbdMasterTEC I (masterLiftOneHot I s₁) z = lbbdMinMasterTEC I s₁ := by
  classical
  obtain ⟨z₀, hz₀⟩ := hs.2
  have hfin := finite_master_tec_set I (masterLiftOneHot I s₁)
  have hne : hfin.toFinset.Nonempty :=
    ⟨lbbdMasterTEC I (masterLiftOneHot I s₁) z₀, hfin.mem_toFinset.mpr ⟨z₀, hz₀, rfl⟩⟩
  obtain ⟨cMin, hcMin_mem, hcMin_le⟩ := Finset.exists_min_image hfin.toFinset id hne
  have hcMin_in := hfin.mem_toFinset.mp hcMin_mem
  have hleast : IsLeast
      {c : ℝ | ∃ z, IsLBBDMasterFeasible I (masterLiftOneHot I s₁) z ∧
        lbbdMasterTEC I (masterLiftOneHot I s₁) z = c} cMin :=
    ⟨hcMin_in, fun c hc ↦ hcMin_le c (hfin.mem_toFinset.mpr hc)⟩
  obtain ⟨z, hz, hcost⟩ := hcMin_in
  exact ⟨z, hz, hcost.trans hleast.csInf_eq.symm⟩

/-- Optimal subproblem makespan `C^{sub}_{\max}` for a master energy-task start map `s₁`. -/
noncomputable def lbbdSubOptCmax (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) : ℕ :=
  lbbdSubproblemOptCmax I (masterLiftOneHot I s₁)

lemma lbbdSubOptCmax_def (I : RCPSPTOUInstance Task Res)
    (s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ) :
    lbbdSubOptCmax I s₁ = lbbdSubproblemOptCmax I (masterLiftOneHot I s₁) := rfl

lemma lbbdSubOptCmax_le_horizon {I : RCPSPTOUInstance Task Res}
    {s₁ : {j : Task // j ∈ energyTasksFinset I} → ℕ} (hs : s₁ ∈ lbbdSubFeasStartSet I) :
    lbbdSubOptCmax I s₁ ≤ I.horizon := by
  obtain ⟨z, hz⟩ := hs.1.2
  exact lbbdSubproblemOptCmax_le_horizon hz hs.2

/-- **Big-$M$ optimality cut validity on RCPSP-TOU (`M = h + 1`)**: for any reference feasible
iterate `sHat ∈ lbbdSubFeasStartSet I`, `lbbdOptCut I.horizon (oneHotOfStart sHat)
(lbbdSubOptCmax I sHat : ℝ) ((I.horizon : ℝ) + 1)` is a valid `Optimization.IsBendersCut` over
the one-hot encodings of `lbbdSubFeasStartSet I`. -/
theorem isBendersCut_lbbdOptCut_rcpsp (I : RCPSPTOUInstance Task Res)
    {sHat : {j : Task // j ∈ energyTasksFinset I} → ℕ} (hsHat : sHat ∈ lbbdSubFeasStartSet I) :
    let P : Set ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) :=
      {x | ∃ s₁ ∈ lbbdSubFeasStartSet I,
        ∀ e : {j : Task // j ∈ energyTasksFinset I}, ∀ i ∈ Finset.Icc 1 I.horizon,
          x e i = oneHotOfStart s₁ e i}
    let v : ({j : Task // j ∈ energyTasksFinset I} → ℕ → ℝ) → ℝ := by
      classical
      exact fun x ↦
        if hx : ∃ s₁ ∈ lbbdSubFeasStartSet I,
            ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i then
          (lbbdSubOptCmax I hx.choose : ℝ)
        else 0
    IsBendersCut P v (lbbdOptCut I.horizon (oneHotOfStart sHat)
      (v (oneHotOfStart sHat)) ((I.horizon : ℝ) + 1)) := by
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
      (hs₁ : s₁ ∈ lbbdSubFeasStartSet I)
      (hx : ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i),
      v x = (lbbdSubOptCmax I s₁ : ℝ) := by
    intro x s₁ hs₁ hx
    have hex : ∃ s₂ ∈ lbbdSubFeasStartSet I,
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
    exact Nat.cast_nonneg _
  have hVLeH : v (oneHotOfStart sHat) ≤ (I.horizon : ℝ) := by
    rw [hv_eq hsHat (fun _ _ _ ↦ rfl)]
    exact_mod_cast lbbdSubOptCmax_le_horizon hsHat
  exact isBendersCut_lbbdOptCut_horizon_succ hP hHat hCongr hNonneg hVLeH

private lemma fullFeasible_to_lbbdSubFeasStartSet {I : RCPSPTOUInstance Task Res}
    (hacy : IsAcyclicPrec (precRel I)) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ' : Task → ℕ} {p' : StatePath I.diagram .off 0 .off I.horizon}
    (hfull' : IsFullFeasible I σ' p') :
    let s' : {j : Task // j ∈ energyTasksFinset I} → ℕ := fun e ↦ σ' e.1 + 1
    s' ∈ lbbdSubFeasStartSet I ∧
      lbbdMinMasterTEC I s' ≤ p'.energyCost I.energyCost ∧
      lbbdSubOptCmax I s' ≤ makespan I σ' := by
  intro s'
  have hs'_mem : ∀ e : {j : Task // j ∈ energyTasksFinset I}, s' e ∈ Finset.Icc 1 I.horizon := by
    intro e
    dsimp only [s']
    have hp := I.procTime_pos e.1
    have hh := hfull'.1.within_horizon e.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨x', z', hm', hagree', htec'⟩ :=
    isLBBDMasterFeasible_of_isFullFeasible I hacy hproc h_out h_in hfull'
  have hxEq : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      x' j i = masterLiftOneHot I s' j i := by
    intro j hj i hi
    rw [masterLiftOneHot_apply I s' hj i]
    dsimp only [s']
    split_ifs with heq
    · exact (hagree' j hj i hi).mpr heq
    · exact (hm'.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ heq ((hagree' j hj i hi).mp h1)
  have hmLift : IsLBBDMasterFeasible I (masterLiftOneHot I s') z' :=
    (isLBBDMasterFeasible_congr_on_energy hxEq).mp hm'
  have hsubLift : IsLBBDSubproblemFeasible I (masterLiftOneHot I s') σ' := by
    refine isLBBDSubproblemFeasible_of_isRCPSPFeasible hfull'.1 fun j hj i _ ↦ ?_
    rw [masterLiftOneHot_apply I s' hj i]
    dsimp only [s']
    split_ifs with heq <;> simp [heq]
  have hs'_in : s' ∈ lbbdSubFeasStartSet I := ⟨⟨hs'_mem, ⟨z', hmLift⟩⟩, ⟨σ', hsubLift⟩⟩
  have hmin_le : lbbdMinMasterTEC I s' ≤ p'.energyCost I.energyCost := by
    have hinf : lbbdMinMasterTEC I s' ≤ lbbdMasterTEC I (masterLiftOneHot I s') z' := by
      rw [lbbdMinMasterTEC_def]
      exact csInf_le (finite_master_tec_set I (masterLiftOneHot I s')).bddBelow ⟨z', hmLift, rfl⟩
    rw [← lbbdMasterTEC_congr_on_energy hxEq] at hinf
    exact hinf.trans htec'
  have hsub_le : lbbdSubOptCmax I s' ≤ makespan I σ' := by
    rw [lbbdSubOptCmax_def]
    exact lbbdSubproblemOptCmax_le_makespan hsubLift
  exact ⟨hs'_in, hmin_le, hsub_le⟩

/-- **Finite convergence & global optimality of RCPSP-TOU LBBD (`α = 1`, TEC only)**:
any LBBD iterate sequence `s : ℕ → {j : Task // j ∈ energyTasksFinset I} → ℕ` respecting master
feasibility, minimal master TEC optimality over `lbbdSubFeasStartSet I`, and valid feasibility or
no-good cuts on subproblem-infeasible iterates satisfies `(lbbdMasterStartSet I).ncard ≤
I.horizon ^ (energyTasksFinset I).card` and either `IsFullFeasible I` is empty or terminates in
at most `(lbbdMasterStartSet I).ncard` iterations at a globally TEC-optimal full schedule
`(σ*, p*)`. -/
theorem rcpsp_lbbd_alpha_one_finite_optimal (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {s : ℕ → {j : Task // j ∈ energyTasksFinset I} → ℕ}
    (hIterMem : ∀ t, (lbbdSubFeasStartSet I).Nonempty → s t ∈ lbbdMasterStartSet I)
    (hMasterMin : ∀ t, ∀ s' ∈ lbbdSubFeasStartSet I,
      lbbdMinMasterTEC I (s t) ≤ lbbdMinMasterTEC I s')
    (hFeasCutProgress : ∀ t, (lbbdSubFeasStartSet I).Nonempty →
      s t ∉ lbbdSubFeasStartSet I → ∀ u, t < u →
      (∃ Inf : Finset {j : Task // j ∈ energyTasksFinset I}, Inf.Nonempty ∧
        SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut I.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u))) :
    (lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card ∧
      ((¬ ∃ (σ' : Task → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
          IsFullFeasible I σ' p') ∨
        ∃ T ≤ (lbbdMasterStartSet I).ncard,
          s T ∈ lbbdSubFeasStartSet I ∧
          ∃ (σStar : Task → ℕ) (pStar : StatePath I.diagram .off 0 .off I.horizon),
            IsFullFeasible I σStar pStar ∧
            ∀ (σ' : Task → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
              IsFullFeasible I σ' p' →
                pStar.energyCost I.energyCost ≤ p'.energyCost I.energyCost) := by
  have hconv := lbbd_alpha_one_finite_optimal
    (hMasterValid := lbbdMasterStartSet_subset I) hIterMem hMasterMin hFeasCutProgress
  have hcard : Fintype.card {j : Task // j ∈ energyTasksFinset I} = (energyTasksFinset I).card :=
    Fintype.card_coe (energyTasksFinset I)
  refine ⟨hcard ▸ hconv.1, ?_⟩
  rcases hconv.2.1 with hEmp | ⟨T, hTle, hTfeas, hTmin⟩
  · left
    rintro ⟨σ', p', hfull'⟩
    have hmem := (fullFeasible_to_lbbdSubFeasStartSet hacy hproc h_out h_in hfull').1
    rw [hEmp] at hmem
    exact hmem
  · right
    obtain ⟨zStar, hmStar, htecStar⟩ := exists_master_tec_eq_min hTfeas.1
    obtain ⟨σStar, hsubStar⟩ := hTfeas.2
    obtain ⟨pStar, hfullStar, hpStar_cost⟩ :=
      isFullFeasible_of_master_and_subproblem hpos hproc hmStar hsubStar
    refine ⟨T, hTle, hTfeas, σStar, pStar, hfullStar, fun σ' p' hfull' ↦ ?_⟩
    obtain ⟨hs'_in, hmin_le, _⟩ := fullFeasible_to_lbbdSubFeasStartSet hacy hproc h_out h_in hfull'
    have hopt := hTmin hs'_in
    change lbbdMinMasterTEC I (s T) ≤ lbbdMinMasterTEC I _ at hopt
    linarith [hpStar_cost, htecStar]

/-- **Finite convergence & global optimality of RCPSP-TOU LBBD (`0 ≤ α ≤ 1`, TEC + makespan)**:
with Big-$M = h + 1$ optimality cuts (`\eqref{eq:lazy-constraint-makespan}`), any LBBD iterate
sequence `(s t, q t)` respecting master feasibility, combined epigraph optimality over
`lbbdSubFeasStartSet I`, feasibility/no-good cuts, and optimality cuts terminates in at most
`(lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card` steps at a globally
`combinedObj`-optimal full schedule-trajectory pair `(σ*, p*)`. -/
theorem rcpsp_lbbd_alpha_lt_one_finite_optimal (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    {s : ℕ → {j : Task // j ∈ energyTasksFinset I} → ℕ} {q : ℕ → ℝ}
    (hIterMem : ∀ t, s t ∈ lbbdMasterStartSet I)
    (hMasterMin : ∀ t, ∀ s' ∈ lbbdSubFeasStartSet I,
      α * (1 / lbTEC) * lbbdMinMasterTEC I (s t) + (1 - α) * (1 / lbRCPSP) * q t ≤
        α * (1 / lbTEC) * lbbdMinMasterTEC I s' +
          (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I s' : ℝ))
    (hFeasCut : ∀ t, s t ∉ lbbdSubFeasStartSet I → ∀ u, t < u →
      (∃ Inf : Finset {j : Task // j ∈ energyTasksFinset I}, Inf.Nonempty ∧
        SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut I.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u)))
    (hOptCut : ∀ t, s t ∈ lbbdSubFeasStartSet I → q t < (lbbdSubOptCmax I (s t) : ℝ) →
      ∀ u, t < u →
      SatisfiesOptCut I.horizon (oneHotOfStart (s t)) (lbbdSubOptCmax I (s t) : ℝ)
        ((I.horizon : ℝ) + 1) (oneHotOfStart (s u)) (q u)) :
    (lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card ∧
      ∃ T ≤ (lbbdMasterStartSet I).ncard,
        s T ∈ lbbdSubFeasStartSet I ∧ (lbbdSubOptCmax I (s T) : ℝ) ≤ q T ∧
        ∃ (σStar : Task → ℕ) (pStar : StatePath I.diagram .off 0 .off I.horizon),
          IsFullFeasible I σStar pStar ∧
          ∀ (σ' : Task → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
            IsFullFeasible I σ' p' →
              combinedObj α lbTEC lbRCPSP (pStar.energyCost I.energyCost) (makespan I σStar) ≤
                combinedObj α lbTEC lbRCPSP
                  (p'.energyCost I.energyCost) (makespan I σ') := by
  have hwSub : 0 ≤ (1 - α) * (1 / lbRCPSP) :=
    mul_nonneg (sub_nonneg.mpr hα1) (one_div_nonneg.mpr hrcpsp_pos.le)
  have hconv := lbbd_finite_convergence_optimal
    (hMasterValid := lbbdMasterStartSet_subset I) (w_sub := (1 - α) * (1 / lbRCPSP))
    (M := (I.horizon : ℝ) + 1) (f_master := fun s' ↦ α * (1 / lbTEC) * lbbdMinMasterTEC I s')
    (objSub := fun s' ↦ (lbbdSubOptCmax I s' : ℝ)) hwSub hIterMem hMasterMin hFeasCut hOptCut
  have hcard : Fintype.card {j : Task // j ∈ energyTasksFinset I} = (energyTasksFinset I).card :=
    Fintype.card_coe (energyTasksFinset I)
  obtain ⟨T, hTle, hTfeas, hTq, hTmin⟩ := hconv.2.2.2.2.1
  obtain ⟨zStar, hmStar, htecStar⟩ := exists_master_tec_eq_min hTfeas.1
  obtain ⟨σStar, hsubStar, hmkStar⟩ := exists_subproblem_makespan_eq_optCmax hTfeas.2
  rw [← lbbdSubOptCmax_def] at hmkStar
  obtain ⟨pStar, hfullStar, hpStar_cost⟩ :=
    isFullFeasible_of_master_and_subproblem hpos hproc hmStar hsubStar
  refine ⟨hcard ▸ hconv.2.2.2.1, T, hTle, hTfeas, hTq, σStar, pStar, hfullStar,
    fun σ' p' hfull' ↦ ?_⟩
  obtain ⟨hs'_in, hmin_le, hsub_le⟩ :=
    fullFeasible_to_lbbdSubFeasStartSet hacy hproc h_out h_in hfull'
  have hopt := hTmin hs'_in
  change α * (1 / lbTEC) * lbbdMinMasterTEC I (s T) +
      (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I (s T) : ℝ) ≤
    α * (1 / lbTEC) * lbbdMinMasterTEC I _ +
      (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I _ : ℝ) at hopt
  have hLHS : combinedObj α lbTEC lbRCPSP (pStar.energyCost I.energyCost) (makespan I σStar) =
      α * (1 / lbTEC) * lbbdMinMasterTEC I (s T) +
        (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I (s T) : ℝ) := by
    rw [combinedObj_def, hpStar_cost, htecStar, hmkStar]
  have hRHS : α * (1 / lbTEC) * lbbdMinMasterTEC I (fun e ↦ σ' e.1 + 1) +
      (1 - α) * (1 / lbRCPSP) * (lbbdSubOptCmax I (fun e ↦ σ' e.1 + 1) : ℝ) ≤
      combinedObj α lbTEC lbRCPSP (p'.energyCost I.energyCost) (makespan I σ') := by
    rw [combinedObj_def]
    have hw1 : 0 ≤ α * (1 / lbTEC) := mul_nonneg hα0 (one_div_nonneg.mpr htec_pos.le)
    exact add_le_add (mul_le_mul_of_nonneg_left hmin_le hw1)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub_le) hwSub)
  exact hLHS ▸ hopt.trans hRHS

end ConcreteConvergence

/-! ### 3. Section 5.1.3 Warmstarts (`fsws` and `cpws`) -/

section Warmstarts

variable {Task Res : Type*} [Fintype Task]

/-- Section 5.1.3 feasible warmstart (`fsws`) schedule predicate: classical RCPSP feasibility
combined with warm-up `\eqref{eq:freecp-minimum-start}` and shut-down
`\eqref{eq:freecp-maximum-end}` bounds on all energy-intensive tasks. -/
def IsFSWSFeasible (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) : Prop :=
  IsRCPSPFeasible I σ ∧
    ∀ j ∈ energyTasksFinset I,
      (match I.diagram.warmUpTime with | ⊤ => False | (t : ℕ) => 1 + t ≤ σ j) ∧
        (match I.diagram.shutDownTime with
          | ⊤ => False | (t : ℕ) => σ j + I.procTime j + t + 1 ≤ I.horizon)

lemma isFSWSFeasible_def (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) :
    IsFSWSFeasible I σ =
      (IsRCPSPFeasible I σ ∧
        ∀ j ∈ energyTasksFinset I,
          (match I.diagram.warmUpTime with | ⊤ => False | (t : ℕ) => 1 + t ≤ σ j) ∧
            (match I.diagram.shutDownTime with
              | ⊤ => False | (t : ℕ) => σ j + I.procTime j + t + 1 ≤ I.horizon)) := rfl

@[simp, grind =]
lemma isFSWSFeasible_iff {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ} :
    IsFSWSFeasible I σ ↔
      IsRCPSPFeasible I σ ∧
        ∀ j ∈ energyTasksFinset I,
          (match I.diagram.warmUpTime with | ⊤ => False | (t : ℕ) => 1 + t ≤ σ j) ∧
            (match I.diagram.shutDownTime with
              | ⊤ => False | (t : ℕ) => σ j + I.procTime j + t + 1 ≤ I.horizon) := Iff.rfl

private def statePathCastEndTime {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ t₂' : ℕ}
    (ht : t₂ = t₂') (p : StatePath D s₁ t₁ s₂ t₂) : StatePath D s₁ t₁ s₂ t₂' :=
  ht ▸ p

@[simp]
private lemma statePathCastEndTime_transAt {D : TransitionDiagram} {s₁ s₂ : MachineState}
    {t₁ t₂ t₂' : ℕ} (ht : t₂ = t₂') (p : StatePath D s₁ t₁ s₂ t₂) (i : ℕ) :
    (statePathCastEndTime ht p).transAt i = p.transAt i := by
  subst ht; rfl

/-- **Section 5.1.3 `fsws` trajectory synthesis**: when `(energyTasksFinset I).Nonempty` and the
transition diagram allows idling in `.off` (`T(off, off) = 1`), idling in `.proc` (`T(proc, proc) =
1`), warming up (`T(off, proc) = T_up`), and shutting down (`T(proc, off) = T_down`), every
`IsFSWSFeasible I σ` upgrades to a fully feasible pair `(σ, p)` (keeping `R₀` in `.proc` across
the full execution envelope `[1 + T_up, h - T_down - 1]`). -/
theorem isFullFeasible_of_isFSWSFeasible {I : RCPSPTOUInstance Task Res}
    (hne : (energyTasksFinset I).Nonempty)
    (hOff : I.diagram.transTime .off .off = (1 : ℕ))
    (hProc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {T_up T_down : ℕ}
    (hUp : I.diagram.transTime .off .proc = (T_up : WithTop ℕ))
    (hDown : I.diagram.transTime .proc .off = (T_down : WithTop ℕ))
    {σ : Task → ℕ} (hfsws : IsFSWSFeasible I σ) :
    ∃ p : StatePath I.diagram .off 0 .off I.horizon, IsFullFeasible I σ p := by
  have hBound : ∀ j ∈ energyTasksFinset I,
      1 + T_up ≤ σ j ∧ σ j + I.procTime j + T_down + 1 ≤ I.horizon := by
    intro j hj
    have hj_spec := hfsws.2 j hj
    have hwu : I.diagram.warmUpTime = (T_up : WithTop ℕ) := hUp
    have hsd : I.diagram.shutDownTime = (T_down : WithTop ℕ) := hDown
    rw [hwu, hsd] at hj_spec
    exact hj_spec
  obtain ⟨j₀, hj₀⟩ := hne
  have hj₀_bd := hBound j₀ hj₀
  have hp₀ := I.procTime_pos j₀
  have hhor : 2 + T_up + T_down ≤ I.horizon := by omega
  let dMid : ℕ := I.horizon - T_down - 1 - (1 + T_up)
  have hMidEq : 1 + T_up + dMid = I.horizon - T_down - 1 := by omega
  have hEnd1 : (I.horizon - T_down - 1) + T_down = I.horizon - 1 := by omega
  have hEnd2 : (I.horizon - 1) + 1 = I.horizon := by omega
  let pStart : StatePath I.diagram .off 0 .off 1 := (StatePath.nil .off 0).cons 1 hOff
  let pWarm : StatePath I.diagram .off 0 .proc (1 + T_up) := pStart.cons T_up hUp
  let pBody : StatePath I.diagram .off 0 .proc (I.horizon - T_down - 1) :=
    statePathCastEndTime hMidEq (pWarm.comp (makeProcPath I.diagram hProc (1 + T_up) dMid))
  let pShut : StatePath I.diagram .off 0 .off (I.horizon - 1) :=
    statePathCastEndTime hEnd1 (pBody.cons T_down hDown)
  let p : StatePath I.diagram .off 0 .off I.horizon :=
    statePathCastEndTime hEnd2 (pShut.cons 1 hOff)
  refine ⟨p, hfsws.1, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, fun j hj i hi ↦ ?_⟩
  · simp only [p, pShut, pBody, pWarm, pStart, statePathCastEndTime_transAt]
    have h1 : 1 ≤ I.horizon - 1 := by omega
    rw [StatePath.transAt_cons_of_le _ hOff h1, statePathCastEndTime_transAt]
    have h2 : 1 ≤ I.horizon - T_down - 1 := by omega
    rw [StatePath.transAt_cons_of_le _ hDown h2, statePathCastEndTime_transAt]
    have h3 : 1 ≤ 1 + T_up := by omega
    rw [StatePath.transAt_comp_left _ _ h3, StatePath.transAt_cons_of_le _ hUp le_rfl]
    exact StatePath.transAt_cons_of_mem _ hOff le_rfl le_rfl
  · simp only [p, statePathCastEndTime_transAt]
    exact StatePath.transAt_cons_of_mem pShut hOff (by omega) (by omega)
  · have hjF := (mem_energyTasksFinset I).mpr hj
    have hbd := hBound j hjF
    have hi' := Finset.mem_Icc.mp hi
    refine ⟨by omega, by omega, ?_⟩
    simp only [p, pShut, pBody, statePathCastEndTime_transAt]
    rw [StatePath.transAt_cons_of_le _ hOff (by omega), statePathCastEndTime_transAt,
      StatePath.transAt_cons_of_le _ hDown (by omega), statePathCastEndTime_transAt,
      StatePath.transAt_comp_right pWarm (makeProcPath I.diagram hProc (1 + T_up) dMid)
        (by omega) (by omega)]
    exact makeProcPath_transAt I.diagram hProc (1 + T_up) dMid i (by omega) (by omega)

/-- Section 5.1.3 `fsws` warmstart for Monolithic ILP and LBBD Master+Subproblem. -/
theorem fsws_warmstarts_models {I : RCPSPTOUInstance Task Res}
    (hne : (energyTasksFinset I).Nonempty)
    (hacy : IsAcyclicPrec (precRel I))
    (hOff : I.diagram.transTime .off .off = (1 : ℕ))
    (hProc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {T_up T_down : ℕ}
    (hUp : I.diagram.transTime .off .proc = (T_up : WithTop ℕ))
    (hDown : I.diagram.transTime .proc .off = (T_down : WithTop ℕ))
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    {σ : Task → ℕ} (hfsws : IsFSWSFeasible I σ) :
    ∃ (p : StatePath I.diagram .off 0 .off I.horizon)
      (xILP : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (zILP : ℕ → ℕ → ℝ)
      (xLBBD : Task → ℕ → ℝ) (zLBBD : ℕ → ℕ → ℝ),
      IsFullFeasible I σ p ∧
        IsMonolithicILPFeasible I xILP xEnd zILP ∧
        IsLBBDMasterOptFeasible I xLBBD zLBBD (makespan I σ : ℝ) ∧
        IsLBBDSubproblemFeasible I xLBBD σ ∧
        lbbdMasterObj I α lbTEC lbRCPSP xLBBD zLBBD (makespan I σ : ℝ) ≤
          combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) := by
  obtain ⟨p, hfull⟩ := isFullFeasible_of_isFSWSFeasible hne hOff hProc hUp hDown hfsws
  obtain ⟨xILP, xEnd, zILP, hILP, _, _, _⟩ :=
    isMonolithicILPFeasible_of_isFullFeasible I hProc h_out h_in hfull
  obtain ⟨xLBBD, zLBBD, _, hmOpt, hsub, _, _, hobj⟩ :=
    exists_master_and_subproblem_of_isFullFeasible I hα0 hα1 htec_pos hrcpsp_pos
      hacy hProc h_out h_in hfull
  exact ⟨p, xILP, xEnd, zILP, xLBBD, zLBBD, hfull, hILP, hmOpt, hsub, hobj⟩

/-- Section 5.1.3 `cpws` warmstart: any feasible solution `(σ, ζ)` of the Section 4 Monolithic CP
model yields warmstarts for `IsFullFeasible`, Monolithic ILP, and LBBD Master+Subproblem without
increasing TEC or normalized combined objective. -/
theorem cpws_warmstarts_models {I : RCPSPTOUInstance Task Res}
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel I))
    (hProc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    {σ : Task → ℕ} {ζ : ℕ → ℕ → OptTransInterval} (hcp : IsMonolithicCPFeasible I σ ζ) :
    ∃ (p : StatePath I.diagram .off 0 .off I.horizon)
      (xILP : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (zILP : ℕ → ℕ → ℝ)
      (xLBBD : Task → ℕ → ℝ) (zLBBD : ℕ → ℕ → ℝ),
      IsFullFeasible I σ p ∧
        p.energyCost I.energyCost = monolithicCPTEC I σ ζ ∧
        IsMonolithicILPFeasible I xILP xEnd zILP ∧
        monolithicILPObj I α lbTEC lbRCPSP xILP xEnd zILP ≤
          monolithicCPObj I α lbTEC lbRCPSP σ ζ ∧
        IsLBBDMasterOptFeasible I xLBBD zLBBD (makespan I σ : ℝ) ∧
        IsLBBDSubproblemFeasible I xLBBD σ ∧
        lbbdMasterObj I α lbTEC lbRCPSP xLBBD zLBBD (makespan I σ : ℝ) ≤
          monolithicCPObj I α lbTEC lbRCPSP σ ζ := by
  obtain ⟨p, hfull, hp_cost⟩ := isFullFeasible_of_isMonolithicCPFeasible I hpos hProc hcp
  obtain ⟨xILP, xEnd, zILP, hILP, _, _, htecILP, hmkILP⟩ :=
    isMonolithicILPFeasible_of_isFullFeasible I hProc h_out h_in hfull
  obtain ⟨xLBBD, zLBBD, _, hmOpt, hsub, _, _, hobjLBBD⟩ :=
    exists_master_and_subproblem_of_isFullFeasible I hα0 hα1 htec_pos hrcpsp_pos
      hacy hProc h_out h_in hfull
  have hobjILP : monolithicILPObj I α lbTEC lbRCPSP xILP xEnd zILP ≤
      monolithicCPObj I α lbTEC lbRCPSP σ ζ := by
    rw [monolithicILPObj_def, monolithicCPObj_def, ← hp_cost]
    have hw1 : 0 ≤ α * (1 / lbTEC) := mul_nonneg hα0 (one_div_nonneg.mpr htec_pos.le)
    exact add_le_add (mul_le_mul_of_nonneg_left htecILP hw1) (by rw [hmkILP])
  have hobjL : lbbdMasterObj I α lbTEC lbRCPSP xLBBD zLBBD (makespan I σ : ℝ) ≤
      monolithicCPObj I α lbTEC lbRCPSP σ ζ := by
    rw [monolithicCPObj_def, ← hp_cost]
    exact hobjLBBD
  exact ⟨p, xILP, xEnd, zILP, xLBBD, zLBBD, hfull, hp_cost, hILP, hobjILP, hmOpt, hsub, hobjL⟩

end Warmstarts

/-! ### 4. End-to-end 8-task `exampleInstance` LBBD witness -/

section ExampleWitness

private def exampleRank (j : Fin 8) : ℕ :=
  match j with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 4 | 6 => 1 | 7 => 5

private lemma examplePrec_rank_edge {a b : Fin 8} (h : precRel exampleInstance a b) :
    exampleRank a < exampleRank b := by
  change (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 6) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 5) ∨
    (a = 6 ∧ b = 3) ∨ (a = 5 ∧ b = 7) at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma examplePrec_rank_lt {u v : Fin 8}
    (path : PrecPath (precRel exampleInstance) u v) :
    exampleRank u < exampleRank v := by
  induction path with
  | single h => exact examplePrec_rank_edge h
  | @cons a b c h _ ih => exact (examplePrec_rank_edge h).trans ih

/-- Precedence graph of `exampleInstance` is acyclic. -/
theorem isAcyclicPrec_exampleInstance : IsAcyclicPrec (precRel exampleInstance) := by
  intro u ⟨path⟩
  exact lt_irrefl _ (examplePrec_rank_lt path)

private lemma exampleDiagram_out (s' : MachineState)
    (hne : exampleDiagram.transTime .off s' ≠ ⊤) : s' = .off ∨ s' = .proc := by
  cases s' with
  | proc => exact Or.inr rfl
  | idle => exact absurd (rfl : exampleDiagram.transTime .off .idle = ⊤) hne
  | off => exact Or.inl rfl

private lemma exampleDiagram_in (s : MachineState)
    (hne : exampleDiagram.transTime s .off ≠ ⊤) : s = .off ∨ s = .proc := by
  cases s with
  | proc => exact Or.inr rfl
  | idle => exact absurd (rfl : exampleDiagram.transTime .idle .off = ⊤) hne
  | off => exact Or.inl rfl

/-- End-to-end LBBD witness on the 8-task `exampleInstance`: admits `(x, z)` simultaneously
satisfying `IsLBBDMasterFeasible`, `IsLBBDMasterOptFeasible` at makespan `q = 12`, and
`IsLBBDSubproblemFeasible exampleInstance x exampleSchedule`, with `lbbdMasterTEC ≤ 172`,
`makespan = 12`, and `lbbdSubproblemOptCmax exampleInstance x ≤ 12`. -/
theorem example_lbbd_witness :
    ∃ (x : Fin 8 → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterFeasible exampleInstance x z ∧
        IsLBBDMasterOptFeasible exampleInstance x z 12 ∧
        IsLBBDSubproblemFeasible exampleInstance x exampleSchedule ∧
        lbbdMasterTEC exampleInstance x z ≤ 172 ∧
        makespan exampleInstance exampleSchedule = 12 ∧
        lbbdSubproblemOptCmax exampleInstance x ≤ 12 := by
  obtain ⟨x, z, hm, hm_opt, hsub, _, htec, _⟩ :=
    exists_master_and_subproblem_of_isFullFeasible exampleInstance
      (α := (3 / 4 : ℝ)) (lbTEC := 172) (lbRCPSP := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isAcyclicPrec_exampleInstance rfl exampleDiagram_out exampleDiagram_in isFullFeasible_example
  rw [makespan_example, Nat.cast_ofNat] at hm_opt
  change lbbdMasterTEC exampleInstance x z ≤ exampleStatePath.energyCost exampleInstance.energyCost
    at htec
  rw [energyCost_example] at htec
  exact ⟨x, z, hm, hm_opt, hsub, htec, makespan_example,
    (lbbdSubproblemOptCmax_le_makespan hsub).trans (le_of_eq makespan_example)⟩

/-- Concrete Section 5.1.3 `fsws` witness on `exampleInstance`: `exampleSchedule` satisfies
`IsFSWSFeasible` with `warmUpTime = 2`, `shutDownTime = 1`, and
`energyTasksFinset exampleInstance = {1, 5, 6}`. -/
theorem example_isFSWSFeasible : IsFSWSFeasible exampleInstance exampleSchedule := by
  rw [isFSWSFeasible_iff]
  refine ⟨isFullFeasible_example.1, fun j hj ↦ ?_⟩
  have hE : energyTasksFinset exampleInstance = ({1, 5, 6} : Finset (Fin 8)) := by decide
  have hwu : exampleInstance.diagram.warmUpTime = (2 : WithTop ℕ) := rfl
  have hsd : exampleInstance.diagram.shutDownTime = (1 : WithTop ℕ) := rfl
  rw [hwu, hsd]
  rw [hE] at hj
  rcases Finset.mem_insert.mp hj with rfl | hj1
  · constructor <;> decide
  · rcases Finset.mem_insert.mp hj1 with rfl | hj2
    · constructor <;> decide
    · rw [Finset.mem_singleton.mp hj2]
      constructor <;> decide

/-- Concrete Section 5.1.3 `fsws` and `cpws` warmstart witness on `exampleInstance`,
`exampleSchedule`, and `exampleCPIntervals` (`T_up = 2`, `T_down = 1`, `α = 3 / 4`, `lbTEC = 172`,
`lbRCPSP = 12`). -/
theorem example_warmstarts_witness :
    (∃ p : StatePath exampleInstance.diagram .off 0 .off exampleInstance.horizon,
      IsFullFeasible exampleInstance exampleSchedule p) ∧
    (∃ (p : StatePath exampleInstance.diagram .off 0 .off exampleInstance.horizon)
      (xILP : Fin 8 → ℕ → ℝ) (xEnd : ℕ → ℝ) (zILP : ℕ → ℕ → ℝ)
      (xLBBD : Fin 8 → ℕ → ℝ) (zLBBD : ℕ → ℕ → ℝ),
      IsFullFeasible exampleInstance exampleSchedule p ∧
        IsMonolithicILPFeasible exampleInstance xILP xEnd zILP ∧
        IsLBBDMasterOptFeasible exampleInstance xLBBD zLBBD
          (makespan exampleInstance exampleSchedule : ℝ) ∧
        IsLBBDSubproblemFeasible exampleInstance xLBBD exampleSchedule ∧
        lbbdMasterObj exampleInstance (3 / 4 : ℝ) 172 12 xLBBD zLBBD
            (makespan exampleInstance exampleSchedule : ℝ) ≤
          combinedObj (3 / 4 : ℝ) 172 12 (p.energyCost exampleInstance.energyCost)
            (makespan exampleInstance exampleSchedule)) ∧
    (∃ (p : StatePath exampleInstance.diagram .off 0 .off exampleInstance.horizon)
      (xILP : Fin 8 → ℕ → ℝ) (xEnd : ℕ → ℝ) (zILP : ℕ → ℕ → ℝ)
      (xLBBD : Fin 8 → ℕ → ℝ) (zLBBD : ℕ → ℕ → ℝ),
      IsFullFeasible exampleInstance exampleSchedule p ∧
        p.energyCost exampleInstance.energyCost =
          monolithicCPTEC exampleInstance exampleSchedule exampleCPIntervals ∧
        IsMonolithicILPFeasible exampleInstance xILP xEnd zILP ∧
        monolithicILPObj exampleInstance (3 / 4 : ℝ) 172 12 xILP xEnd zILP ≤
          monolithicCPObj exampleInstance (3 / 4 : ℝ) 172 12
            exampleSchedule exampleCPIntervals ∧
        IsLBBDMasterOptFeasible exampleInstance xLBBD zLBBD
          (makespan exampleInstance exampleSchedule : ℝ) ∧
        IsLBBDSubproblemFeasible exampleInstance xLBBD exampleSchedule ∧
        lbbdMasterObj exampleInstance (3 / 4 : ℝ) 172 12 xLBBD zLBBD
            (makespan exampleInstance exampleSchedule : ℝ) ≤
          monolithicCPObj exampleInstance (3 / 4 : ℝ) 172 12
            exampleSchedule exampleCPIntervals) := by
  have hne : (energyTasksFinset exampleInstance).Nonempty := ⟨1, by decide⟩
  exact ⟨isFullFeasible_of_isFSWSFeasible hne rfl rfl (T_up := 2) (T_down := 1) rfl rfl
      example_isFSWSFeasible,
    fsws_warmstarts_models hne isAcyclicPrec_exampleInstance rfl rfl
      exampleDiagram_out exampleDiagram_in (T_up := 2) (T_down := 1) rfl rfl
      (α := (3 / 4 : ℝ)) (lbTEC := 172) (lbRCPSP := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) example_isFSWSFeasible,
    cpws_warmstarts_models (by decide) isAcyclicPrec_exampleInstance rfl
      exampleDiagram_out exampleDiagram_in
      (α := (3 / 4 : ℝ)) (lbTEC := 172) (lbRCPSP := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) example_monolithic_cp_witness.2.1⟩

private def lbbdConvInstance : RCPSPTOUInstance (Fin 2) (Fin 2) where
  horizon := 6
  energyCost := exampleCosts
  energyRes := 0
  cap := ![1, 1]
  energyRes_cap := rfl
  procTime := ![1, 2]
  procTime_pos j := by fin_cases j <;> decide
  req j k := if j = 0 then 1 else if k = 0 then 0 else 1
  prec := {(0, 1)}
  diagram := exampleDiagram

private def lbbdConvSchedule : Fin 2 → ℕ := ![3, 4]

private def lbbdConvPath :
    StatePath lbbdConvInstance.diagram .off 0 .off lbbdConvInstance.horizon :=
  let p0 := StatePath.nil (D := exampleDiagram) .off 0
  let p1 := p0.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p2 := p1.cons (s₃ := .proc) 2 exampleDiagram_transTime.2.1
  let p3 := p2.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p4 := p3.cons (s₃ := .off) 1 exampleDiagram_transTime.2.2.2.2.2
  p4.cons (s₃ := .off) 1 exampleDiagram_transTime.1

private lemma lbbdConvPrec_lt {a b : Fin 2} (path : PrecPath (precRel lbbdConvInstance) a b) :
    a < b := by
  induction path with
  | @single u v h =>
    rw [precRel_iff] at h
    change (u, v) = (0, 1) at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    decide
  | @cons u v w h _ ih =>
    rw [precRel_iff] at h
    change (u, v) = (0, 1) at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact lt_trans (by decide) ih

private lemma isAcyclicPrec_lbbdConv : IsAcyclicPrec (precRel lbbdConvInstance) := by
  intro u ⟨path⟩
  exact lt_irrefl u (lbbdConvPrec_lt path)

private lemma isFullFeasible_lbbdConv :
    IsFullFeasible lbbdConvInstance lbbdConvSchedule lbbdConvPath := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> decide
  · intro u v huv
    rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩
    decide
  · intro k i hi
    rw [mem_horizonSet] at hi
    dsimp only [lbbdConvInstance] at hi
    rcases hi with ⟨hi1, hi2⟩
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> decide
  · rw [StatePath.startsOff_iff]; exact ⟨by decide, by decide⟩
  · rw [StatePath.endsOff_iff]; exact ⟨by decide, by decide⟩
  · intro j hj i hi
    fin_cases j
    · rw [Finset.mem_Icc] at hi
      have hi4 : i = 4 := by
        change 3 + 1 ≤ i ∧ i ≤ 3 + 1 at hi
        omega
      subst hi4
      rw [StatePath.isProcInterval_iff]
      exact ⟨by decide, by decide, by decide⟩
    · rw [mem_energyTasks_iff] at hj
      exact absurd hj (by decide)

private def lbbdConvSUnique :
    {j : Fin 2 // j ∈ energyTasksFinset lbbdConvInstance} → ℕ :=
  fun _ ↦ 4

private lemma lbbdConv_energy_eq_zero
    (e : {j : Fin 2 // j ∈ energyTasksFinset lbbdConvInstance}) : e.1 = 0 := by
  obtain ⟨j, hj⟩ := e
  rw [mem_energyTasksFinset] at hj
  fin_cases j
  · rfl
  · exact absurd hj (by decide)

private lemma lbbdConv_masterStart_eq_unique
    {s₁ : {j : Fin 2 // j ∈ energyTasksFinset lbbdConvInstance} → ℕ}
    (hs₁ : s₁ ∈ lbbdMasterStartSet lbbdConvInstance) :
    s₁ = lbbdConvSUnique := by
  obtain ⟨hs₁_mem, z, hm⟩ := hs₁
  have h0 : (0 : Fin 2) ∈ energyTasksFinset lbbdConvInstance := by decide
  have hsum := hm.2.2.2.2.2.2.1 0 h0
  have hnonneg : ∀ i ∈ ilpStartTimeFinset lbbdConvInstance ∪ ilpEndTimeFinset lbbdConvInstance 0,
      0 ≤ masterLiftOneHot lbbdConvInstance s₁ 0 i := fun i _ ↦ by
    rw [masterLiftOneHot_apply lbbdConvInstance s₁ h0 i]
    split_ifs <;> norm_num
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  have hnot_mem : s₁ ⟨0, h0⟩ ∉
      ilpStartTimeFinset lbbdConvInstance ∪ ilpEndTimeFinset lbbdConvInstance 0 := by
    intro hmem
    have hval := hzero (s₁ ⟨0, h0⟩) hmem
    rw [masterLiftOneHot_apply lbbdConvInstance s₁ h0 (s₁ ⟨0, h0⟩)] at hval
    simp at hval
  have hwu : lbbdConvInstance.diagram.warmUpTime = (2 : WithTop ℕ) := rfl
  have hsd : lbbdConvInstance.diagram.shutDownTime = (1 : WithTop ℕ) := rfl
  have hstart_eq : ilpStartTimeFinset lbbdConvInstance = Finset.Icc 1 3 := by
    rw [ilpStartTimeFinset_def, hwu]
    decide
  have hend_eq : ilpEndTimeFinset lbbdConvInstance 0 = Finset.Icc 5 6 := by
    rw [ilpEndTimeFinset_def, hsd]
    decide
  rw [hstart_eq, hend_eq, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hnot_mem
  have hmem0 := Finset.mem_Icc.mp (hs₁_mem ⟨0, h0⟩)
  have hhor : lbbdConvInstance.horizon = 6 := rfl
  have hs0_eq : s₁ ⟨0, h0⟩ = 4 := by omega
  funext e
  have he : e = ⟨0, h0⟩ := Subtype.ext (lbbdConv_energy_eq_zero e)
  rw [he, hs0_eq]
  rfl

/-- Concrete non-degenerate joint-hypothesis witness on `Task = Fin 2`, `Res = Fin 2`,
`horizon = 6`, `diagram = exampleDiagram`, `procTime = ![1, 2]`, and `prec = {(0, 1)}` where
`lbbdSubFeasStartSet I = {sUnique}` (`sUnique ⟨0, _⟩ = 4`, corresponding to `σ 0 = 3`, `σ 1 = 4`),
proving all hypotheses and instantiating both `rcpsp_lbbd_alpha_one_finite_optimal` and
`rcpsp_lbbd_alpha_lt_one_finite_optimal`. -/
theorem example_rcpsp_lbbd_convergence_witness :
    ∃ (I : RCPSPTOUInstance (Fin 2) (Fin 2))
      (sUnique : {j : Fin 2 // j ∈ energyTasksFinset I} → ℕ)
      (s : ℕ → {j : Fin 2 // j ∈ energyTasksFinset I} → ℕ)
      (q : ℕ → ℝ),
      0 < I.horizon ∧
      (energyTasksFinset I).Nonempty ∧
      (nonEnergyTasksFinset I).Nonempty ∧
      I.prec.Nonempty ∧
      IsAcyclicPrec (precRel I) ∧
      I.diagram.transTime .proc .proc = (1 : ℕ) ∧
      (∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc) ∧
      (∀ s', I.diagram.transTime s' .off ≠ ⊤ → s' = .off ∨ s' = .proc) ∧
      lbbdSubFeasStartSet I = {sUnique} ∧
      (∀ t, s t = sUnique ∧ q t = (lbbdSubOptCmax I sUnique : ℝ)) ∧
      (∃ (σ₀ : Fin 2 → ℕ) (p₀ : StatePath I.diagram .off 0 .off I.horizon),
        IsFullFeasible I σ₀ p₀) ∧
      (∀ t, s t ∈ lbbdMasterStartSet I) ∧
      (∀ t, ∀ s' ∈ lbbdSubFeasStartSet I,
        lbbdMinMasterTEC I (s t) ≤ lbbdMinMasterTEC I s') ∧
      (∀ t, ∀ s' ∈ lbbdSubFeasStartSet I,
        (3 / 4 : ℝ) * (1 / 172) * lbbdMinMasterTEC I (s t) +
          (1 - (3 / 4 : ℝ)) * (1 / 6) * q t ≤
          (3 / 4 : ℝ) * (1 / 172) * lbbdMinMasterTEC I s' +
            (1 - (3 / 4 : ℝ)) * (1 / 6) * (lbbdSubOptCmax I s' : ℝ)) ∧
      ((lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card ∧
        ((¬ ∃ (σ' : Fin 2 → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
            IsFullFeasible I σ' p') ∨
          ∃ T ≤ (lbbdMasterStartSet I).ncard,
            s T ∈ lbbdSubFeasStartSet I ∧
            ∃ (σStar : Fin 2 → ℕ) (pStar : StatePath I.diagram .off 0 .off I.horizon),
              IsFullFeasible I σStar pStar ∧
              ∀ (σ' : Fin 2 → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
                IsFullFeasible I σ' p' →
                  pStar.energyCost I.energyCost ≤ p'.energyCost I.energyCost)) ∧
      ((lbbdMasterStartSet I).ncard ≤ I.horizon ^ (energyTasksFinset I).card ∧
        ∃ T ≤ (lbbdMasterStartSet I).ncard,
          s T ∈ lbbdSubFeasStartSet I ∧ (lbbdSubOptCmax I (s T) : ℝ) ≤ q T ∧
          ∃ (σStar : Fin 2 → ℕ) (pStar : StatePath I.diagram .off 0 .off I.horizon),
            IsFullFeasible I σStar pStar ∧
            ∀ (σ' : Fin 2 → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
              IsFullFeasible I σ' p' →
                combinedObj (3 / 4 : ℝ) 172 6 (pStar.energyCost I.energyCost) (makespan I σStar) ≤
                  combinedObj (3 / 4 : ℝ) 172 6
                    (p'.energyCost I.energyCost) (makespan I σ')) := by
  let s : ℕ → {j : Fin 2 // j ∈ energyTasksFinset lbbdConvInstance} → ℕ :=
    fun _ ↦ lbbdConvSUnique
  let q : ℕ → ℝ := fun _ ↦ (lbbdSubOptCmax lbbdConvInstance lbbdConvSUnique : ℝ)
  have hs_sub_raw := (fullFeasible_to_lbbdSubFeasStartSet isAcyclicPrec_lbbdConv rfl
    exampleDiagram_out exampleDiagram_in isFullFeasible_lbbdConv).1
  have hs_eq_unique : (fun e : {j : Fin 2 // j ∈ energyTasksFinset lbbdConvInstance} ↦
      lbbdConvSchedule e.1 + 1) = lbbdConvSUnique := by
    funext e
    dsimp [lbbdConvSUnique]
    rw [lbbdConv_energy_eq_zero e]
    rfl
  rw [hs_eq_unique] at hs_sub_raw
  have hs_sub_set : lbbdSubFeasStartSet lbbdConvInstance = {lbbdConvSUnique} := by
    ext s₁
    constructor
    · intro hs₁
      exact Set.mem_singleton_iff.mpr (lbbdConv_masterStart_eq_unique hs₁.1)
    · intro hs₁
      rw [Set.mem_singleton_iff.mp hs₁]
      exact hs_sub_raw
  have hIterMem : ∀ t, s t ∈ lbbdMasterStartSet lbbdConvInstance := fun _ ↦ hs_sub_raw.1
  have hMasterMin1 : ∀ t, ∀ s' ∈ lbbdSubFeasStartSet lbbdConvInstance,
      lbbdMinMasterTEC lbbdConvInstance (s t) ≤ lbbdMinMasterTEC lbbdConvInstance s' := by
    intro _ s' hs'
    rw [hs_sub_set, Set.mem_singleton_iff] at hs'
    rw [hs']
  have hMasterMinLt : ∀ t, ∀ s' ∈ lbbdSubFeasStartSet lbbdConvInstance,
      (3 / 4 : ℝ) * (1 / 172) * lbbdMinMasterTEC lbbdConvInstance (s t) +
        (1 - (3 / 4 : ℝ)) * (1 / 6) * q t ≤
        (3 / 4 : ℝ) * (1 / 172) * lbbdMinMasterTEC lbbdConvInstance s' +
          (1 - (3 / 4 : ℝ)) * (1 / 6) * (lbbdSubOptCmax lbbdConvInstance s' : ℝ) := by
    intro _ s' hs'
    rw [hs_sub_set, Set.mem_singleton_iff] at hs'
    rw [hs']
  have hFeasCut1 : ∀ t, (lbbdSubFeasStartSet lbbdConvInstance).Nonempty →
      s t ∉ lbbdSubFeasStartSet lbbdConvInstance → ∀ u, t < u →
      (∃ Inf : Finset {j : Fin 2 // j ∈ energyTasksFinset lbbdConvInstance}, Inf.Nonempty ∧
        SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut lbbdConvInstance.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u)) :=
    fun _ _ hnot ↦ absurd hs_sub_raw hnot
  have hFeasCutLt : ∀ t, s t ∉ lbbdSubFeasStartSet lbbdConvInstance → ∀ u, t < u →
      (∃ Inf : Finset {j : Fin 2 // j ∈ energyTasksFinset lbbdConvInstance}, Inf.Nonempty ∧
        SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut lbbdConvInstance.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u)) :=
    fun _ hnot ↦ absurd hs_sub_raw hnot
  have hOptCut : ∀ t, s t ∈ lbbdSubFeasStartSet lbbdConvInstance →
      q t < (lbbdSubOptCmax lbbdConvInstance (s t) : ℝ) → ∀ u, t < u →
      SatisfiesOptCut lbbdConvInstance.horizon (oneHotOfStart (s t))
        (lbbdSubOptCmax lbbdConvInstance (s t) : ℝ) ((lbbdConvInstance.horizon : ℝ) + 1)
        (oneHotOfStart (s u)) (q u) :=
    fun _ _ hlt ↦ absurd hlt (lt_irrefl _)
  have hOne := rcpsp_lbbd_alpha_one_finite_optimal lbbdConvInstance (by decide)
    isAcyclicPrec_lbbdConv rfl exampleDiagram_out exampleDiagram_in
    (fun t _ ↦ hIterMem t) hMasterMin1 hFeasCut1
  have hLt := rcpsp_lbbd_alpha_lt_one_finite_optimal lbbdConvInstance (by decide)
    isAcyclicPrec_lbbdConv rfl exampleDiagram_out exampleDiagram_in
    (α := (3 / 4 : ℝ)) (lbTEC := 172) (lbRCPSP := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hIterMem hMasterMinLt hFeasCutLt hOptCut
  exact ⟨lbbdConvInstance, lbbdConvSUnique, s, q, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩,
    ⟨(0, 1), rfl⟩, isAcyclicPrec_lbbdConv, rfl, exampleDiagram_out, exampleDiagram_in,
    hs_sub_set, fun _ ↦ ⟨rfl, rfl⟩, ⟨lbbdConvSchedule, lbbdConvPath, isFullFeasible_lbbdConv⟩,
    hIterMem, hMasterMin1, hMasterMinLt, hOne, hLt⟩

end ExampleWitness

end Papers.arxiv_2601_06542
