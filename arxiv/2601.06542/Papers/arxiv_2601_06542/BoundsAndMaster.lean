module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.LBBD
public import Papers.arxiv_2601_06542.MonolithicModels
public import Papers.arxiv_2601_06542.Precedence

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Normalization Lower Bounds and Section 5.1.1 LBBD Master Problem

Formalization of the normalization bounds (`lb_RCPSP`, `lb_TEC`, and the positive-normalized
denominator `lbTECNorm`) from Section 3 and the Logic-Based Benders Decomposition (LBBD) Master ILP
formulation from Section 5.1.1 and Section 5.2 of Corentin Juvigny, Antonín Novák, Jan Mandík, and
Zdeněk Hanzálek (*Resource-constrained Project Scheduling with Time-of-Use Energy Tariffs and
Machine States: A Logic-based Benders Decomposition Approach*, `arXiv:2601.06542v2`):

1. **Normalization bounds (`lbRCPSP`, `lbTEC`, `lbTECNorm`)**:
   - `Papers.arxiv_2601_06542.lbRCPSP`, `Papers.arxiv_2601_06542.lbRCPSP_le_makespan`, and
     attainment `Papers.arxiv_2601_06542.exists_rcpsp_makespan_eq_lbRCPSP`.
   - `Papers.arxiv_2601_06542.IsEnergyReducedFeasible`, modeling the energy-only relaxation
     retaining energy-intensive tasks, `R₀` unit capacity, SPACES machine trajectories, and
     `minDist` precedence delays (`MD`), together with the infinite non-`R₀`-capacity lifting
     theorem `Papers.arxiv_2601_06542.exists_rcpspPrec_extension_of_energyReduced` and the
     finite-minimum bound `Papers.arxiv_2601_06542.lbTEC`,
     `Papers.arxiv_2601_06542.lbTEC_le_energyCost`, attainment
     `Papers.arxiv_2601_06542.exists_energyReduced_eq_lbTEC`, and the strictly positive
     normalized denominator `Papers.arxiv_2601_06542.lbTECNorm`.
   - Normalized-objective monolithic and master specializations using `lbTECNorm` and `lbRCPSP`:
     `Papers.arxiv_2601_06542.lbRCPSP_le_monolithicILPCmax`,
     `Papers.arxiv_2601_06542.combinedObj_norm_le_monolithicILPObj`,
     `Papers.arxiv_2601_06542.isMonolithicILPFeasible_with_norm_bounds_of_isFullFeasible`,
     `Papers.arxiv_2601_06542.isLBBDMasterOptFeasible_with_valid_ineqs_norm_of_isFullFeasible`,
     and negative-TOU witness `Papers.arxiv_2601_06542.exists_negative_tou_lbTECNorm_witness`.
2. **LBBD Master ILP (`IsLBBDMasterFeasible`, `IsLBBDMasterOptFeasible`)**:
   - Predecessor/successor time-window pruning sets `Papers.arxiv_2601_06542.masterPredTimeFinset`
     and `Papers.arxiv_2601_06542.masterSuccTimeFinset`, master feasibility
     `Papers.arxiv_2601_06542.IsLBBDMasterFeasible` (Eqs.
     `\eqref{eq:benders_all_jobs_done}`–`\eqref{eq:benders_startAndEndLimitations2}` and SPACES
     state tiling), and combined epigraph master feasibility
     `Papers.arxiv_2601_06542.IsLBBDMasterOptFeasible` (`\eqref{eq:benders-minimal-makespan-1}`),
     plus the valid inequalities (`\eqref{eq:benders-minimal-makespan-2}` and
     `\eqref{eq:makespan_lb_global}`).
   - Equivalence theorems connecting `IsLBBDMasterFeasible` with `IsSpacesTiling`,
     `IsEnergyReducedFeasible`, and `IsFullFeasible`, plus `lbTEC ≤ lbbdMasterTEC`.

## Main declarations

- **Normalization lower bounds**: `Papers.arxiv_2601_06542.precRel`,
  `Papers.arxiv_2601_06542.lbRCPSP`, `Papers.arxiv_2601_06542.lbRCPSP_le_makespan`,
  `Papers.arxiv_2601_06542.exists_rcpsp_makespan_eq_lbRCPSP`,
  `Papers.arxiv_2601_06542.lbRCPSP_pos_of_nonempty`,
  `Papers.arxiv_2601_06542.IsEnergyReducedFeasible`,
  `Papers.arxiv_2601_06542.exists_rcpspPrec_extension_of_energyReduced`,
  `Papers.arxiv_2601_06542.lbTEC`, `Papers.arxiv_2601_06542.lbTEC_le_energyCost`,
  `Papers.arxiv_2601_06542.exists_energyReduced_eq_lbTEC`,
  `Papers.arxiv_2601_06542.lbTECNorm`, `Papers.arxiv_2601_06542.lbTECNorm_pos`,
  `Papers.arxiv_2601_06542.lbTECNorm_eq_of_pos`,
  `Papers.arxiv_2601_06542.lbTECNorm_eq_neg_of_neg`,
  `Papers.arxiv_2601_06542.lbRCPSP_le_monolithicILPCmax`,
  `Papers.arxiv_2601_06542.combinedObj_norm_le_monolithicILPObj`,
  `Papers.arxiv_2601_06542.isMonolithicILPFeasible_with_norm_bounds_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.exists_negative_tou_lbTECNorm_witness`.
- **Master ILP, pruning & valid inequalities**: `Papers.arxiv_2601_06542.masterPredTimeFinset`,
  `Papers.arxiv_2601_06542.masterSuccTimeFinset`,
  `Papers.arxiv_2601_06542.IsLBBDMasterFeasible`,
  `Papers.arxiv_2601_06542.lbbdMasterTEC`,
  `Papers.arxiv_2601_06542.IsLBBDMasterOptFeasible`,
  `Papers.arxiv_2601_06542.lbbdMasterObj`,
  `Papers.arxiv_2601_06542.isSpacesTiling_of_isLBBDMasterFeasible`,
  `Papers.arxiv_2601_06542.isEnergyReducedFeasible_of_isLBBDMasterFeasible`,
  `Papers.arxiv_2601_06542.isLBBDMasterFeasible_of_isEnergyReducedFeasible`,
  `Papers.arxiv_2601_06542.isLBBDMasterFeasible_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.isLBBDMasterOptFeasible_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.cor_benders_minimal_makespan_maxMinDist_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.isLBBDMasterOptFeasible_with_valid_ineqs_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.isLBBDMasterOptFeasible_with_valid_ineqs_norm_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.lbTEC_le_lbbdMasterTEC_of_isLBBDMasterFeasible`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2601.06542v2`), Section 3
(lines 468–477), Section 5.1.1 (`Proposition 1`, `\eqref{eq:benders_all_jobs_done}`–
`\eqref{eq:benders_startAndEndLimitations2}`, lines 722–787), and Section 5.2 (`Proposition 3`,
`\eqref{eq:benders-minimal-makespan-1}`, `Corollary 1`, `\eqref{eq:benders-minimal-makespan-2}`,
and `\eqref{eq:makespan_lb_global}`, lines 913–955).

## Source formalization notes

In Section 5.1.1 and Section 5.2 of `main_arxiv.tex`
(`arXiv:2601.06542v2`), revision v2 fixed `= 1` to `= 0` in
`\eqref{eq:benders_startAndEndLimitations2}` (`main_arxiv.tex:781`), while retaining the union
`\cup \overline{\mathcal{J}}`, lower index `t = 0`, and missing `- p_{j'}` in the successor bound;
`\eqref{eq:benders-minimal-makespan-1}` (`main_arxiv.tex:921`) still omits the `- 1` shift from
1-indexed start sums to 0-indexed makespan `q`, whereas `Corollary 1`
(`\eqref{eq:benders-minimal-makespan-2}`, `main_arxiv.tex:942`) holds literally without shift
because `1 ≤ p_s`. `IsLBBDMasterFeasible` and `IsLBBDMasterOptFeasible` formalize the sharp
repaired constraints (counterexamples in `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary)

/-! ### 1. Normalization lower bounds `lbRCPSP` and `lbTEC` -/

section PrecRel

variable {Task Res : Type*}

/-- Precedence relation `(u, v) ∈ I.prec` on `Task`. -/
def precRel (I : RCPSPTOUInstance Task Res) (u v : Task) : Prop :=
  (u, v) ∈ I.prec

lemma precRel_def (I : RCPSPTOUInstance Task Res) (u v : Task) :
    precRel I u v = ((u, v) ∈ I.prec) := rfl

@[simp, grind =]
lemma precRel_iff {I : RCPSPTOUInstance Task Res} {u v : Task} :
    precRel I u v ↔ (u, v) ∈ I.prec := Iff.rfl

end PrecRel

section Bounds

variable {Task Res : Type*} [Fintype Task]

/-- Optimal RCPSP makespan lower bound `lb_{RCPSP}` from Section 3 (`\eqref{eq:full_obj}`). -/
noncomputable def lbRCPSP (I : RCPSPTOUInstance Task Res) : ℕ :=
  sInf {m : ℕ | ∃ σ : Task → ℕ, IsRCPSPFeasible I σ ∧ makespan I σ = m}

lemma lbRCPSP_def (I : RCPSPTOUInstance Task Res) :
    lbRCPSP I = sInf {m : ℕ | ∃ σ : Task → ℕ, IsRCPSPFeasible I σ ∧ makespan I σ = m} := rfl

/-- `lbRCPSP I` bounds the makespan of every RCPSP-feasible schedule from below. -/
theorem lbRCPSP_le_makespan {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    (h : IsRCPSPFeasible I σ) : lbRCPSP I ≤ makespan I σ := by
  rw [lbRCPSP_def]
  exact Nat.sInf_le ⟨σ, h, rfl⟩

/-- `lbRCPSP I` bounds the makespan of every fully feasible schedule from below. -/
theorem lbRCPSP_le_makespan_of_isFullFeasible {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon} (h : IsFullFeasible I σ p) :
    lbRCPSP I ≤ makespan I σ :=
  lbRCPSP_le_makespan h.1

/-- Whenever `IsRCPSPFeasible I` is nonempty, `lbRCPSP I` is attained by a feasible schedule. -/
theorem exists_rcpsp_makespan_eq_lbRCPSP {I : RCPSPTOUInstance Task Res}
    (hex : ∃ σ : Task → ℕ, IsRCPSPFeasible I σ) :
    ∃ σ : Task → ℕ, IsRCPSPFeasible I σ ∧ makespan I σ = lbRCPSP I := by
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hne : {m : ℕ | ∃ σ : Task → ℕ, IsRCPSPFeasible I σ ∧ makespan I σ = m}.Nonempty :=
    ⟨makespan I σ₀, σ₀, hσ₀, rfl⟩
  exact Nat.sInf_mem hne

/-- When `Task` is nonempty and an RCPSP-feasible schedule exists, `0 < lbRCPSP I`. -/
theorem lbRCPSP_pos_of_nonempty [Nonempty Task] {I : RCPSPTOUInstance Task Res}
    (hex : ∃ σ : Task → ℕ, IsRCPSPFeasible I σ) : 0 < lbRCPSP I := by
  obtain ⟨σ, _, hmk⟩ := exists_rcpsp_makespan_eq_lbRCPSP hex
  obtain ⟨j₀⟩ := ‹Nonempty Task›
  have hp := I.procTime_pos j₀
  have hle := completionTime_le_makespan I σ j₀
  rw [completionTime_def, hmk] at hle
  omega

/-- Energy-only reduced feasibility from Section 3 (`lb_{TEC}`) and Section 5.1.1: retains
energy-intensive start times `σJ`, `minDist` precedence constraints (`MD`) across all ancestors
and descendants, unitary `R₀` capacity over `energyTasksFinset I`, and a valid SPACES state
trajectory `p` matching `σJ` on `energyTasks I`. -/
def IsEnergyReducedFeasible (I : RCPSPTOUInstance Task Res)
    (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon) : Prop :=
  (∀ j ∈ energyTasks I, σJ j + I.procTime j ≤ I.horizon) ∧
    (∀ u ∈ energyTasks I, ∀ v ∈ energyTasks I, ∀ d : ℕ,
      minDist (precRel I) I.procTime u v = (d : WithTop ℕ) → σJ u + d ≤ σJ v) ∧
    (∀ j' : Task, ∀ j ∈ energyTasks I, ∀ d : ℕ,
      minDist (precRel I) I.procTime j' j = (d : WithTop ℕ) → d ≤ σJ j) ∧
    (∀ j ∈ energyTasks I, ∀ j' : Task, ∀ d : ℕ,
      minDist (precRel I) I.procTime j j' = (d : WithTop ℕ) →
        σJ j + d + I.procTime j' ≤ I.horizon) ∧
    (∀ i ∈ horizonSet I.horizon,
      ∑ j ∈ (energyTasksFinset I).filter (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j),
        I.req j I.energyRes ≤ I.cap I.energyRes) ∧
    p.startsOff ∧ p.endsOff ∧
    ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σJ j + 1) (σJ j + I.procTime j), p.isProcInterval i

lemma isEnergyReducedFeasible_def (I : RCPSPTOUInstance Task Res)
    (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon) :
    IsEnergyReducedFeasible I σJ p =
      ((∀ j ∈ energyTasks I, σJ j + I.procTime j ≤ I.horizon) ∧
        (∀ u ∈ energyTasks I, ∀ v ∈ energyTasks I, ∀ d : ℕ,
          minDist (precRel I) I.procTime u v = (d : WithTop ℕ) → σJ u + d ≤ σJ v) ∧
        (∀ j' : Task, ∀ j ∈ energyTasks I, ∀ d : ℕ,
          minDist (precRel I) I.procTime j' j = (d : WithTop ℕ) → d ≤ σJ j) ∧
        (∀ j ∈ energyTasks I, ∀ j' : Task, ∀ d : ℕ,
          minDist (precRel I) I.procTime j j' = (d : WithTop ℕ) →
            σJ j + d + I.procTime j' ≤ I.horizon) ∧
        (∀ i ∈ horizonSet I.horizon,
          ∑ j ∈ (energyTasksFinset I).filter (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j),
            I.req j I.energyRes ≤ I.cap I.energyRes) ∧
        p.startsOff ∧ p.endsOff ∧
        ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σJ j + 1) (σJ j + I.procTime j),
          p.isProcInterval i) := rfl

/-- Under acyclic precedences, every fully feasible schedule-trajectory pair `(σ, p)` is
energy-reduced feasible. -/
theorem isEnergyReducedFeasible_of_isFullFeasible {I : RCPSPTOUInstance Task Res}
    (hacy : IsAcyclicPrec (precRel I)) {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon} (hfull : IsFullFeasible I σ p) :
    IsEnergyReducedFeasible I σ p := by
  classical
  have hprec : SatisfiesPrec (precRel I) I.procTime σ := fun u v huv ↦ hfull.1.prec_le huv
  refine ⟨fun j _ ↦ hfull.1.within_horizon j,
    fun u _ v _ d hmd ↦ benders_precedence_valid hacy hprec hmd,
    fun j' j _ d hmd ↦ start_ge_minDist_of_pred hacy hprec hmd,
    fun j _ j' d hmd ↦ completion_le_horizon_sub_minDist_of_succ hacy hprec
      hfull.1.within_horizon hmd,
    fun i hi ↦ ?_, hfull.2.1, hfull.2.2.1, hfull.2.2.2⟩
  have hsub : (energyTasksFinset I).filter (fun j ↦ σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j) ⊆
      activeTasksAt I σ i := fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    exact (mem_activeTasksAt I σ).mpr hj.2
  exact (Finset.sum_le_sum_of_subset hsub (f := fun j ↦ I.req j I.energyRes)).trans
    (hfull.1.cap_le I.energyRes hi)

/-- **Infinite non-`R₀`-capacity lifting (Section 3, line 324)**: under acyclic precedences and the
earliest-start horizon condition `earliestStart + p ≤ h`, any `IsEnergyReducedFeasible I σJ p`
extends to a schedule `σ : Task → ℕ` agreeing with `σJ` on `energyTasks I`, satisfying all
precedence constraints and horizon bounds, preserving `R₀` unit capacity, and sharing trajectory
`p`. -/
theorem exists_rcpspPrec_extension_of_energyReduced {I : RCPSPTOUInstance Task Res}
    (hacy : IsAcyclicPrec (precRel I))
    (hEarliest : ∀ w : Task, earliestStart (precRel I) I.procTime w + I.procTime w ≤ I.horizon)
    {σJ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hred : IsEnergyReducedFeasible I σJ p) :
    ∃ σ : Task → ℕ,
      (∀ j ∈ energyTasks I, σ j = σJ j) ∧
      (∀ j : Task, σ j + I.procTime j ≤ I.horizon) ∧
      (∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
      (∀ i ∈ horizonSet I.horizon,
        ∑ j ∈ activeTasksAt I σ i, I.req j I.energyRes ≤ I.cap I.energyRes) ∧
      p.startsOff ∧ p.endsOff ∧
      ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j), p.isProcInterval i := by
  classical
  let ancEnergy (v : Task) : Finset Task :=
    (energyTasksFinset I).filter fun a ↦ IsAncestor (precRel I) a v
  let distTerm (v a : Task) : ℕ :=
    σJ a + (I.procTime a + maxIntermediateTime (precRel I) I.procTime a v)
  let extVal (v : Task) : ℕ :=
    max (earliestStart (precRel I) I.procTime v) ((ancEnergy v).sup (distTerm v))
  let σ : Task → ℕ := fun v ↦ if v ∈ energyTasks I then σJ v else extVal v
  have hext_eq : ∀ v : Task, extVal v ≤ σ v := by
    intro v
    dsimp [σ]
    split_ifs with hv
    · refine max_le ?_ (Finset.sup_le fun a ha ↦ ?_)
      · rw [earliestStart_def]
        refine Finset.sup_le fun u hu ↦ ?_
        have hanc := (Finset.mem_filter.mp hu).2
        have hmd := minDist_eq_coe_of_isAncestor I.procTime hanc
        exact hred.2.2.1 u v hv _ hmd
      · have hmem := Finset.mem_filter.mp ha
        have haJ := (mem_energyTasksFinset I).mp hmem.1
        have hmd := minDist_eq_coe_of_isAncestor I.procTime hmem.2
        exact hred.2.1 a haJ v hv _ hmd
    · exact le_rfl
  have hσ_eq : ∀ j ∈ energyTasks I, σ j = σJ j := fun j hj ↦ by simp only [σ, hj, ↓reduceIte]
  have hext_mono : ∀ u v : Task, (u, v) ∈ I.prec → extVal u + I.procTime u ≤ extVal v := by
    intro u v huv
    have huv_anc : IsAncestor (precRel I) u v := IsAncestor.of_prec huv
    have hes := earliestStart_satisfiesPrec hacy I.procTime u v huv
    dsimp only [extVal]
    rw [← max_add_add_right]
    refine max_le (hes.trans (le_max_left _ _)) ?_
    by_cases hne : (ancEnergy u).Nonempty
    · obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup (ancEnergy u) hne (distTerm u)
      rw [ha_eq]
      have ha_anc : IsAncestor (precRel I) a u := (Finset.mem_filter.mp ha_mem).2
      have haJ : a ∈ energyTasksFinset I := (Finset.mem_filter.mp ha_mem).1
      have hav : IsAncestor (precRel I) a v := ha_anc.trans huv_anc
      have hmd1 := minDist_eq_coe_of_isAncestor I.procTime ha_anc
      have hmd2 := minDist_eq_coe_of_isAncestor I.procTime huv_anc
      have hmd3 := minDist_eq_coe_of_isAncestor I.procTime hav
      have hsup := (minDist_superadditive hacy I.procTime hmd1 hmd2).2 _ hmd3
      have hmemv : a ∈ ancEnergy v := Finset.mem_filter.mpr ⟨haJ, hav⟩
      have hle := Finset.le_sup (f := distTerm v) hmemv
      refine le_trans ?_ (le_max_right _ _)
      dsimp only [distTerm] at hle ⊢
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sup_empty, Nat.bot_eq_zero, zero_add]
      exact (by omega : I.procTime u ≤ earliestStart (precRel I) I.procTime v).trans
        (le_max_left _ _)
  have hprec : ∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v := by
    intro u v huv
    have huv_anc : IsAncestor (precRel I) u v := IsAncestor.of_prec huv
    by_cases hu : u ∈ energyTasks I
    · have h1 : σJ u + I.procTime u ≤ extVal v := by
        refine le_trans ?_ (le_max_right _ _)
        have hmem : u ∈ ancEnergy v :=
          Finset.mem_filter.mpr ⟨(mem_energyTasksFinset I).mpr hu, huv_anc⟩
        have hle := Finset.le_sup (f := distTerm v) hmem
        dsimp only [distTerm] at hle ⊢
        omega
      rw [hσ_eq u hu]
      exact h1.trans (hext_eq v)
    · have hu_val : σ u = extVal u := by simp only [σ, hu, ↓reduceIte]
      rw [hu_val]
      exact (hext_mono u v huv).trans (hext_eq v)
  refine ⟨σ, hσ_eq, fun v ↦ ?_, hprec, fun i hi ↦ ?_, hred.2.2.2.2.2.1, hred.2.2.2.2.2.2.1,
    fun j hj i hi ↦ ?_⟩
  · by_cases hv : v ∈ energyTasks I
    · rw [hσ_eq v hv]; exact hred.1 v hv
    · have hv_val : σ v = extVal v := by simp only [σ, hv, ↓reduceIte]
      rw [hv_val]
      dsimp only [extVal]
      rw [← max_add_add_right]
      refine max_le (hEarliest v) ?_
      by_cases hne : (ancEnergy v).Nonempty
      · obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup (ancEnergy v) hne (distTerm v)
        rw [ha_eq]
        have hmem := Finset.mem_filter.mp ha_mem
        have haJ := (mem_energyTasksFinset I).mp hmem.1
        have hmd := minDist_eq_coe_of_isAncestor I.procTime hmem.2
        exact hred.2.2.2.1 a haJ v _ hmd
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sup_empty, Nat.bot_eq_zero, zero_add]
        exact (Nat.le_add_left _ _).trans (hEarliest v)
  · have hsum_filt : ∑ j ∈ activeTasksAt I σ i, I.req j I.energyRes =
        ∑ j ∈ (energyTasksFinset I).filter (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j),
          I.req j I.energyRes := by
      have heq_set : (activeTasksAt I σ i).filter (fun j ↦ j ∈ energyTasks I) =
          (energyTasksFinset I).filter (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j) := by
        ext j
        simp only [Finset.mem_filter, mem_activeTasksAt, mem_energyTasksFinset, mem_energyTasks_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hj⟩
          rw [hσ_eq j hj] at h1 h2
          exact ⟨hj, h1, h2⟩
        · rintro ⟨hj, h1, h2⟩
          rw [← hσ_eq j hj] at h1 h2
          exact ⟨⟨h1, h2⟩, hj⟩
      rw [← Finset.sum_filter_add_sum_filter_not (activeTasksAt I σ i) (fun j ↦ j ∈ energyTasks I)]
      have h0 : ∑ j ∈ (activeTasksAt I σ i).filter (fun j ↦ j ∉ energyTasks I),
          I.req j I.energyRes = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hnot := (Finset.mem_filter.mp hj).2
        rw [mem_energyTasks_iff] at hnot
        omega
      rw [h0, add_zero, heq_set]
    rw [hsum_filt]
    exact hred.2.2.2.2.1 i hi
  · rw [hσ_eq j hj] at hi
    exact hred.2.2.2.2.2.2.2 j hj i hi

/-- Optimal total energy cost lower bound `lb_{TEC}` of the energy-only reduced problem from
Section 3 (`\eqref{eq:full_obj}`). -/
noncomputable def lbTEC (I : RCPSPTOUInstance Task Res) : ℝ :=
  sInf {c : ℝ | ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
    IsEnergyReducedFeasible I σJ p ∧ p.energyCost I.energyCost = c}

lemma lbTEC_def (I : RCPSPTOUInstance Task Res) :
    lbTEC I =
      sInf {c : ℝ | ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
        IsEnergyReducedFeasible I σJ p ∧ p.energyCost I.energyCost = c} := rfl

private lemma finite_energyReduced_costs (I : RCPSPTOUInstance Task Res) :
    {c : ℝ | ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsEnergyReducedFeasible I σJ p ∧ p.energyCost I.energyCost = c}.Finite :=
  (finite_range_statePath_energyCost I.energyCost I.diagram .off 0 .off I.horizon).subset
    fun _ ⟨_, p, _, hp⟩ ↦ ⟨p, hp⟩

/-- `lbTEC I` bounds the energy cost of every energy-reduced feasible solution from below. -/
theorem lbTEC_le_energyCost_of_energyReduced {I : RCPSPTOUInstance Task Res}
    {σJ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hred : IsEnergyReducedFeasible I σJ p) :
    lbTEC I ≤ p.energyCost I.energyCost := by
  rw [lbTEC_def]
  exact csInf_le (finite_energyReduced_costs I).bddBelow ⟨σJ, p, hred, rfl⟩

/-- Under acyclic precedences, `lbTEC I` bounds the energy cost of every fully feasible
schedule-trajectory pair `(σ, p)` from below. -/
theorem lbTEC_le_energyCost {I : RCPSPTOUInstance Task Res}
    (hacy : IsAcyclicPrec (precRel I)) {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon} (hfull : IsFullFeasible I σ p) :
    lbTEC I ≤ p.energyCost I.energyCost :=
  lbTEC_le_energyCost_of_energyReduced (isEnergyReducedFeasible_of_isFullFeasible hacy hfull)

/-- Whenever `IsEnergyReducedFeasible I` is nonempty, `lbTEC I` is attained. -/
theorem exists_energyReduced_eq_lbTEC {I : RCPSPTOUInstance Task Res}
    (hex : ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsEnergyReducedFeasible I σJ p) :
    ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsEnergyReducedFeasible I σJ p ∧ p.energyCost I.energyCost = lbTEC I := by
  classical
  obtain ⟨σ₀, p₀, h₀⟩ := hex
  have hfin := finite_energyReduced_costs I
  have hne : hfin.toFinset.Nonempty :=
    ⟨p₀.energyCost I.energyCost, hfin.mem_toFinset.mpr ⟨σ₀, p₀, h₀, rfl⟩⟩
  obtain ⟨cMin, hcMin_mem, hcMin_le⟩ := Finset.exists_min_image hfin.toFinset id hne
  have hcMin_in : cMin ∈ {c : ℝ | ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsEnergyReducedFeasible I σJ p ∧ p.energyCost I.energyCost = c} :=
    hfin.mem_toFinset.mp hcMin_mem
  have hleast : IsLeast
      {c : ℝ | ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
        IsEnergyReducedFeasible I σJ p ∧ p.energyCost I.energyCost = c} cMin :=
    ⟨hcMin_in, fun c hc ↦ hcMin_le c (hfin.mem_toFinset.mpr hc)⟩
  obtain ⟨σJ, p, hred, hcost⟩ := hcMin_in
  exact ⟨σJ, p, hred, hcost.trans hleast.csInf_eq.symm⟩

/-- Positive-normalized total energy cost denominator from Section 3 (`\eqref{eq:full_obj}`):
uses `|lbTEC I|` when `lbTEC I ≠ 0` and falls back to `ε > 0` when `lbTEC I = 0`. -/
noncomputable def lbTECNorm (I : RCPSPTOUInstance Task Res) (ε : ℝ) : ℝ :=
  if lbTEC I = 0 then ε else |lbTEC I|

lemma lbTECNorm_def (I : RCPSPTOUInstance Task Res) (ε : ℝ) :
    lbTECNorm I ε = if lbTEC I = 0 then ε else |lbTEC I| := rfl

/-- For any `ε > 0`, the positive-normalized energy-cost denominator `lbTECNorm I ε` is strictly
positive. -/
theorem lbTECNorm_pos {I : RCPSPTOUInstance Task Res} {ε : ℝ} (hε : 0 < ε) :
    0 < lbTECNorm I ε := by
  rw [lbTECNorm_def]
  split_ifs with h0
  · exact hε
  · exact abs_pos.mpr h0

/-- When `lbTEC I > 0`, `lbTECNorm I ε` equals `lbTEC I`. -/
theorem lbTECNorm_eq_of_pos {I : RCPSPTOUInstance Task Res} {ε : ℝ} (hpos : 0 < lbTEC I) :
    lbTECNorm I ε = lbTEC I := by
  rw [lbTECNorm_def]
  split_ifs with h0
  · linarith
  · exact abs_of_pos hpos

/-- When `lbTEC I < 0`, `lbTECNorm I ε` equals `-lbTEC I`. -/
theorem lbTECNorm_eq_neg_of_neg {I : RCPSPTOUInstance Task Res} {ε : ℝ} (hneg : lbTEC I < 0) :
    lbTECNorm I ε = -lbTEC I := by
  rw [lbTECNorm_def]
  split_ifs with h0
  · linarith
  · exact abs_of_neg hneg

/-- For nonempty task sets and `T(proc, proc) = 1`, `lbRCPSP I` bounds the monolithic ILP
makespan `monolithicILPCmax I xEnd` from below for every feasible monolithic ILP solution. -/
theorem lbRCPSP_le_monolithicILPCmax [Nonempty Task] {I : RCPSPTOUInstance Task Res}
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hfeas : IsMonolithicILPFeasible I x xEnd z) :
    (lbRCPSP I : ℝ) ≤ monolithicILPCmax I xEnd := by
  obtain ⟨σ, _, hfull, _, _, hcmax⟩ :=
    isFullFeasible_of_isMonolithicILPFeasible_nonempty I hproc hfeas
  exact (Nat.cast_le.mpr (lbRCPSP_le_makespan hfull.1)).trans hcmax

/-- Normalized monolithic ILP soundness: under nonempty task sets and valid normalization
parameters `α ∈ [0, 1]`, `ε > 0`, any feasible monolithic ILP solution yields a fully feasible
`(σ, p)` satisfying `(lbRCPSP I : ℝ) ≤ monolithicILPCmax I xEnd` and
`combinedObj α (lbTECNorm I ε) (lbRCPSP I : ℝ) ... ≤ monolithicILPObj ...`. -/
theorem combinedObj_norm_le_monolithicILPObj [Nonempty Task] {I : RCPSPTOUInstance Task Res}
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hfeas : IsMonolithicILPFeasible I x xEnd z)
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsFullFeasible I σ p ∧
        (lbRCPSP I : ℝ) ≤ monolithicILPCmax I xEnd ∧
        combinedObj α (lbTECNorm I ε) (lbRCPSP I : ℝ) (p.energyCost I.energyCost)
            (makespan I σ) ≤
          monolithicILPObj I α (lbTECNorm I ε) (lbRCPSP I : ℝ) x xEnd z := by
  obtain ⟨σ, p, hfull, _, htec, hcmax⟩ :=
    isFullFeasible_of_isMonolithicILPFeasible_nonempty I hproc hfeas
  have htec_pos : 0 < lbTECNorm I ε := lbTECNorm_pos hε
  have hrcpsp_pos : (0 : ℝ) < (lbRCPSP I : ℝ) :=
    Nat.cast_pos.mpr (lbRCPSP_pos_of_nonempty ⟨σ, hfull.1⟩)
  have hlb : (lbRCPSP I : ℝ) ≤ monolithicILPCmax I xEnd :=
    (Nat.cast_le.mpr (lbRCPSP_le_makespan hfull.1)).trans hcmax
  refine ⟨σ, p, hfull, hlb, ?_⟩
  rw [combinedObj_def, monolithicILPObj_def, htec]
  have hc1 : 0 ≤ α * (1 / lbTECNorm I ε) := mul_nonneg hα0 (one_div_nonneg.mpr htec_pos.le)
  have hc2 : 0 ≤ (1 - α) * (1 / (lbRCPSP I : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hα1) (one_div_nonneg.mpr hrcpsp_pos.le)
  exact add_le_add (mul_le_mul_of_nonneg_left le_rfl hc1) (mul_le_mul_of_nonneg_left hcmax hc2)

/-- Normalized monolithic ILP completeness: under nonempty task sets, `T(proc, proc) = 1`,
single-entry/exit `.off ↔ .proc` conditions, and `α ∈ [0, 1]`, `ε > 0`, any `IsFullFeasible`
pair `(σ, p)` induces a feasible monolithic ILP solution satisfying
`(lbRCPSP I : ℝ) ≤ monolithicILPCmax I xEnd` and `monolithicILPObj ≤ combinedObj` with
denominators `lbTECNorm I ε` and `(lbRCPSP I : ℝ)`. -/
theorem isMonolithicILPFeasible_with_norm_bounds_of_isFullFeasible [Nonempty Task]
    {I : RCPSPTOUInstance Task Res}
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsFullFeasible I σ p)
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsMonolithicILPFeasible I x xEnd z ∧
        (lbRCPSP I : ℝ) ≤ monolithicILPCmax I xEnd ∧
        monolithicILPObj I α (lbTECNorm I ε) (lbRCPSP I : ℝ) x xEnd z ≤
          combinedObj α (lbTECNorm I ε) (lbRCPSP I : ℝ) (p.energyCost I.energyCost)
            (makespan I σ) := by
  obtain ⟨x, xEnd, z, hmilp, _, _, htec, hcmax⟩ :=
    isMonolithicILPFeasible_of_isFullFeasible I hproc h_out h_in hfull
  have hlb : (lbRCPSP I : ℝ) ≤ monolithicILPCmax I xEnd := by
    rw [hcmax]
    exact Nat.cast_le.mpr (lbRCPSP_le_makespan hfull.1)
  have htec_pos : 0 < lbTECNorm I ε := lbTECNorm_pos hε
  have hrcpsp_pos : (0 : ℝ) < (lbRCPSP I : ℝ) :=
    Nat.cast_pos.mpr (lbRCPSP_pos_of_nonempty ⟨σ, hfull.1⟩)
  refine ⟨x, xEnd, z, hmilp, hlb, ?_⟩
  rw [monolithicILPObj_def, hcmax]
  exact combinedObj_mono hα0 hα1 htec_pos hrcpsp_pos htec le_rfl

end Bounds

/-- Concrete negative-TOU witness (`horizon = 5`, constant negative price `-5`, single task and
resource) exhibiting `lbTEC I < 0`, `0 < lbRCPSP I`, and positive `lbTECNorm I ε = -lbTEC I`. -/
theorem exists_negative_tou_lbTECNorm_witness :
    ∃ (I : RCPSPTOUInstance (Fin 1) (Fin 1)) (σ : Fin 1 → ℕ)
      (p : StatePath I.diagram .off 0 .off I.horizon),
      (∃ i ∈ horizonSet I.horizon, I.energyCost i < 0) ∧
      IsFullFeasible I σ p ∧
      lbTEC I < 0 ∧
      0 < lbRCPSP I ∧
      ∀ ε : ℝ, 0 < ε → 0 < lbTECNorm I ε ∧ lbTECNorm I ε = -lbTEC I := by
  let D : TransitionDiagram := {
    transTime := fun _ _ ↦ (1 : ℕ)
    transPower := fun s s' ↦ if s = .proc ∧ s' = .proc then (1 : ℕ) else (0 : ℕ)
    transTime_pos := fun _ _ d hd ↦ by
      have hd1 : d = 1 := WithTop.coe_inj.mp hd.symm
      omega
    transTime_eq_top_iff := fun _ _ ↦
      iff_of_false WithTop.coe_ne_top (by split_ifs <;> exact WithTop.coe_ne_top)
  }
  let I : RCPSPTOUInstance (Fin 1) (Fin 1) := {
    horizon := 5
    energyCost := fun _ ↦ (-5 : ℝ)
    energyRes := 0
    cap := fun _ ↦ 1
    energyRes_cap := rfl
    procTime := fun _ ↦ 1
    procTime_pos := fun _ ↦ Nat.zero_lt_one
    req := fun _ _ ↦ 1
    prec := ∅
    diagram := D
  }
  let σ : Fin 1 → ℕ := fun _ ↦ 2
  let p₀ : StatePath D .off 0 .off 0 := .nil .off 0
  let p₁ : StatePath D .off 0 .off 1 := p₀.cons 1 (rfl : D.transTime .off .off = (1 : ℕ))
  let p₂ : StatePath D .off 0 .proc 2 := p₁.cons 1 (rfl : D.transTime .off .proc = (1 : ℕ))
  let p₃ : StatePath D .off 0 .proc 3 := p₂.cons 1 (rfl : D.transTime .proc .proc = (1 : ℕ))
  let p₄ : StatePath D .off 0 .off 4 := p₃.cons 1 (rfl : D.transTime .proc .off = (1 : ℕ))
  let p₅ : StatePath D .off 0 .off 5 := p₄.cons 1 (rfl : D.transTime .off .off = (1 : ℕ))
  have hrcpsp : IsRCPSPFeasible I σ := by
    refine ⟨fun _ ↦ by dsimp [I, σ]; omega, fun _ _ h ↦ False.elim h, fun k i _ ↦ ?_⟩
    calc ∑ j ∈ activeTasksAt I σ i, I.req j k
        = (activeTasksAt I σ i).card := by simp [I]
      _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ = 1 := Fintype.card_fin 1
  have hstarts : p₅.startsOff := by
    refine ⟨by omega, ?_⟩
    rw [StatePath.transAt_cons_of_le p₄ _ (by omega),
      StatePath.transAt_cons_of_le p₃ _ (by omega),
      StatePath.transAt_cons_of_le p₂ _ (by omega),
      StatePath.transAt_cons_of_le p₁ _ (by omega),
      StatePath.transAt_cons_of_mem p₀ _ le_rfl le_rfl]
  have hends : p₅.endsOff :=
    ⟨by omega, StatePath.transAt_cons_of_mem p₄ _ le_rfl le_rfl⟩
  have hproc_p₅ : p₅.isProcInterval 3 := by
    refine ⟨by omega, by omega, ?_⟩
    rw [StatePath.transAt_cons_of_le p₄ _ (by omega),
      StatePath.transAt_cons_of_le p₃ _ (by omega),
      StatePath.transAt_cons_of_mem p₂ _ le_rfl le_rfl]
  have hfull : IsFullFeasible I σ p₅ := by
    refine ⟨hrcpsp, hstarts, hends, fun j _ i hi ↦ ?_⟩
    have hi3 : i = 3 := by
      simp only [Finset.mem_Icc, σ, I] at hi
      omega
    exact hi3 ▸ hproc_p₅
  have hacy : IsAcyclicPrec (precRel I) := by
    intro u ⟨q⟩
    cases q with
    | single h => exact h
    | cons h _ => exact h
  have hred₀ : IsEnergyReducedFeasible I σ p₅ :=
    isEnergyReducedFeasible_of_isFullFeasible hacy hfull
  have hcost_le : ∀ (σJ : Fin 1 → ℕ) (p' : StatePath I.diagram .off 0 .off I.horizon),
      IsEnergyReducedFeasible I σJ p' → p'.energyCost I.energyCost ≤ -5 := by
    intro σJ p' hred
    have h0 : (0 : Fin 1) ∈ energyTasks I := by
      rw [mem_energyTasks_iff]
      exact Nat.zero_lt_one
    have hbd : σJ 0 + 1 ≤ 5 := hred.1 0 h0
    have hpi : p'.isProcInterval (σJ 0 + 1) :=
      hred.2.2.2.2.2.2.2 0 h0 (σJ 0 + 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    rw [StatePath.isProcInterval_iff] at hpi
    let f : ℕ → ℝ :=
      fun i ↦ (5 : ℝ) * (D.transPowerNat (p'.transAt i).1 (p'.transAt i).2 : ℝ)
    have hf_nonneg : ∀ i : ℕ, 0 ≤ f i := fun i ↦
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hi_mem : σJ 0 + 1 ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨hpi.1, hbd⟩
    have hf_at : f (σJ 0 + 1) = 5 := by
      dsimp only [f]
      rw [hpi.2.2]
      have htp : D.transPowerNat .proc .proc = 1 := by
        apply TransitionDiagram.transPowerNat_coe D
        simp [D]
      rw [htp, Nat.cast_one, mul_one]
    have hsum_ge : 5 ≤ ∑ i ∈ Finset.Icc 1 5, f i := by
      rw [← hf_at]
      exact Finset.single_le_sum (fun i _ ↦ hf_nonneg i) hi_mem
    have heq : p'.energyCost I.energyCost = -∑ i ∈ Finset.Icc 1 5, f i := by
      rw [StatePath.energyCost_eq_sum_intervals]
      change (∑ i ∈ Finset.Icc (0 + 1) 5,
        (-5 : ℝ) * (D.transPowerNat (p'.transAt i).1 (p'.transAt i).2 : ℝ)) =
        -∑ i ∈ Finset.Icc 1 5, f i
      rw [zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      ring
    linarith
  obtain ⟨σMin, pMin, hredMin, hMin_eq⟩ :=
    exists_energyReduced_eq_lbTEC (I := I) ⟨σ, p₅, hred₀⟩
  have hneg : lbTEC I < 0 := by
    have hle := hcost_le σMin pMin hredMin
    linarith
  have hrcpsp_pos : 0 < lbRCPSP I := lbRCPSP_pos_of_nonempty ⟨σ, hfull.1⟩
  refine ⟨I, σ, p₅, ⟨1, (mem_horizonSet).mpr ⟨le_rfl, by decide⟩, by norm_num [I]⟩,
    hfull, hneg, hrcpsp_pos, fun ε hε ↦ ⟨lbTECNorm_pos hε, lbTECNorm_eq_neg_of_neg hneg⟩⟩

/-! ### 2. Section 5.1.1 Master ILP-SPACES formulation and equivalence -/

section MasterILP

variable {Task Res : Type*}

/-- Repaired predecessor time-window pruning finset `{1, ..., min(h, d)}` for
`\eqref{eq:benders_startAndEndLimitations2}` when `MD(j', j) = d`. -/
def masterPredTimeFinset (I : RCPSPTOUInstance Task Res) (d : ℕ) : Finset ℕ :=
  Finset.Icc 1 (min I.horizon d)

lemma masterPredTimeFinset_def (I : RCPSPTOUInstance Task Res) (d : ℕ) :
    masterPredTimeFinset I d = Finset.Icc 1 (min I.horizon d) := rfl

lemma masterPredTimeFinset_subset (I : RCPSPTOUInstance Task Res) (d : ℕ) :
    masterPredTimeFinset I d ⊆ Finset.Icc 1 I.horizon := by
  intro i hi
  rw [masterPredTimeFinset_def, Finset.mem_Icc] at hi
  exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans (min_le_left _ _)⟩

lemma not_mem_masterPredTimeFinset_iff {I : RCPSPTOUInstance Task Res} {d i : ℕ}
    (hi : i ∈ Finset.Icc 1 I.horizon) :
    i ∉ masterPredTimeFinset I d ↔ d ≤ i - 1 := by
  rw [masterPredTimeFinset_def, Finset.mem_Icc]
  have hi_icc := Finset.mem_Icc.mp hi
  omega

/-- Repaired successor time-window pruning finset `{max(1, h + 2 - (d + p_{j'})), ..., h}` for
`\eqref{eq:benders_startAndEndLimitations2}` when `MD(j, j') = d`. -/
def masterSuccTimeFinset (I : RCPSPTOUInstance Task Res) (j' : Task) (d : ℕ) : Finset ℕ :=
  Finset.Icc (max 1 (I.horizon + 2 - (d + I.procTime j'))) I.horizon

lemma masterSuccTimeFinset_def (I : RCPSPTOUInstance Task Res) (j' : Task) (d : ℕ) :
    masterSuccTimeFinset I j' d =
      Finset.Icc (max 1 (I.horizon + 2 - (d + I.procTime j'))) I.horizon := rfl

lemma masterSuccTimeFinset_subset (I : RCPSPTOUInstance Task Res) (j' : Task) (d : ℕ) :
    masterSuccTimeFinset I j' d ⊆ Finset.Icc 1 I.horizon := by
  intro i hi
  rw [masterSuccTimeFinset_def, Finset.mem_Icc] at hi
  exact Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hi.1, hi.2⟩

lemma not_mem_masterSuccTimeFinset_iff {I : RCPSPTOUInstance Task Res} {j' : Task} {d i : ℕ}
    (hi : i ∈ Finset.Icc 1 I.horizon) :
    i ∉ masterSuccTimeFinset I j' d ↔ (i - 1) + d + I.procTime j' ≤ I.horizon := by
  rw [masterSuccTimeFinset_def, Finset.mem_Icc]
  have hi_icc := Finset.mem_Icc.mp hi
  omega

section FintypeMaster

variable [Fintype Task]

/-- Feasibility predicate for the Section 5.1.1 LBBD Master ILP-SPACES problem over energy-task
start variables `x : Task → ℕ → ℝ` (`j ∈ energyTasksFinset I`, `i ∈ Finset.Icc 1 I.horizon`) and
SPACES transition variables `z : ℕ → ℕ → ℝ` (`1 ≤ l < m ≤ I.horizon + 1`):
1. binary integrality on `x` and `z`, plus finite SPACES segment cost for active `z_{lm} = 1`;
2. unique start time (`\eqref{eq:benders_all_jobs_done}`);
3. Proposition 1 `minDist` precedence delays (`\eqref{eq:benders_precedences}`);
4. unitary `R₀` capacity (`\eqref{eq:benders_capacities}` with `I.req j I.energyRes ≤ 1` sum);
5. warm-up / shut-down windows (`\eqref{eq:benders_startAndEndLimitations}`);
6. repaired predecessor/successor `minDist` pruning (`\eqref{eq:benders_startAndEndLimitations2}`);
7. SPACES machine-state horizon tiling (`\eqref{eq:ilp_machine_states}`). -/
def IsLBBDMasterFeasible (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      IsBinary (z l m)) ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
    (∀ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
    (∀ u ∈ energyTasksFinset I, ∀ v ∈ energyTasksFinset I, ∀ d : ℕ,
      minDist (precRel I) I.procTime u v = (d : WithTop ℕ) →
        ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x v t -
          ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x u t ≥ (d : ℝ)) ∧
    (∀ i ∈ Finset.Icc 1 I.horizon,
      ∑ j ∈ energyTasksFinset I, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
        (I.req j I.energyRes : ℝ) * x j i' ≤ (I.cap I.energyRes : ℝ)) ∧
    (∀ j ∈ energyTasksFinset I,
      ∑ i ∈ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j, x j i = 0) ∧
    (∀ j ∈ energyTasksFinset I, ∀ j' : Task, ∀ d : ℕ,
      minDist (precRel I) I.procTime j' j = (d : WithTop ℕ) →
        ∑ i ∈ masterPredTimeFinset I d, x j i = 0) ∧
    (∀ j ∈ energyTasksFinset I, ∀ j' : Task, ∀ d : ℕ,
      minDist (precRel I) I.procTime j j' = (d : WithTop ℕ) →
        ∑ i ∈ masterSuccTimeFinset I j' d, x j i = 0) ∧
    ∀ i ∈ Finset.Icc 1 I.horizon,
      (∑ j ∈ energyTasksFinset I,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
        ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1

lemma isLBBDMasterFeasible_def (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    IsLBBDMasterFeasible I x z =
      ((∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
        (∀ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
        (∀ u ∈ energyTasksFinset I, ∀ v ∈ energyTasksFinset I, ∀ d : ℕ,
          minDist (precRel I) I.procTime u v = (d : WithTop ℕ) →
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x v t -
              ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x u t ≥ (d : ℝ)) ∧
        (∀ i ∈ Finset.Icc 1 I.horizon,
          ∑ j ∈ energyTasksFinset I, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
            (I.req j I.energyRes : ℝ) * x j i' ≤ (I.cap I.energyRes : ℝ)) ∧
        (∀ j ∈ energyTasksFinset I,
          ∑ i ∈ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j, x j i = 0) ∧
        (∀ j ∈ energyTasksFinset I, ∀ j' : Task, ∀ d : ℕ,
          minDist (precRel I) I.procTime j' j = (d : WithTop ℕ) →
            ∑ i ∈ masterPredTimeFinset I d, x j i = 0) ∧
        (∀ j ∈ energyTasksFinset I, ∀ j' : Task, ∀ d : ℕ,
          minDist (precRel I) I.procTime j j' = (d : WithTop ℕ) →
            ∑ i ∈ masterSuccTimeFinset I j' d, x j i = 0) ∧
        ∀ i ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset I,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
            ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1) := rfl

@[simp, grind =]
lemma isLBBDMasterFeasible_iff {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} :
    IsLBBDMasterFeasible I x z ↔
      (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
        (∀ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
        (∀ u ∈ energyTasksFinset I, ∀ v ∈ energyTasksFinset I, ∀ d : ℕ,
          minDist (precRel I) I.procTime u v = (d : WithTop ℕ) →
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x v t -
              ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x u t ≥ (d : ℝ)) ∧
        (∀ i ∈ Finset.Icc 1 I.horizon,
          ∑ j ∈ energyTasksFinset I, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
            (I.req j I.energyRes : ℝ) * x j i' ≤ (I.cap I.energyRes : ℝ)) ∧
        (∀ j ∈ energyTasksFinset I,
          ∑ i ∈ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j, x j i = 0) ∧
        (∀ j ∈ energyTasksFinset I, ∀ j' : Task, ∀ d : ℕ,
          minDist (precRel I) I.procTime j' j = (d : WithTop ℕ) →
            ∑ i ∈ masterPredTimeFinset I d, x j i = 0) ∧
        (∀ j ∈ energyTasksFinset I, ∀ j' : Task, ∀ d : ℕ,
          minDist (precRel I) I.procTime j j' = (d : WithTop ℕ) →
            ∑ i ∈ masterSuccTimeFinset I j' d, x j i = 0) ∧
        ∀ i ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset I,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
            ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1 := Iff.rfl

/-- Total energy cost objective of the Section 5.1.1 Master ILP. -/
noncomputable def lbbdMasterTEC (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) : ℝ :=
  spacesTilingTEC I x z

lemma lbbdMasterTEC_def (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    lbbdMasterTEC I x z = spacesTilingTEC I x z := rfl

/-- Section 5.2 LBBD Master ILP feasibility with epigraph makespan variable `q : ℝ` and
repaired Proposition 3 makespan lower-bound cuts (`\eqref{eq:benders-minimal-makespan}`). -/
def IsLBBDMasterOptFeasible (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (q : ℝ) : Prop :=
  IsLBBDMasterFeasible I x z ∧
    0 ≤ q ∧
    ∀ j ∈ energyTasksFinset I, ∀ s : Task, ∀ d : ℕ,
      minDist (precRel I) I.procTime j s = (d : WithTop ℕ) →
        (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t) - 1 + (d : ℝ) + (I.procTime s : ℝ) ≤ q

lemma isLBBDMasterOptFeasible_def (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (q : ℝ) :
    IsLBBDMasterOptFeasible I x z q =
      (IsLBBDMasterFeasible I x z ∧ 0 ≤ q ∧
        ∀ j ∈ energyTasksFinset I, ∀ s : Task, ∀ d : ℕ,
          minDist (precRel I) I.procTime j s = (d : WithTop ℕ) →
            (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t) - 1 + (d : ℝ) +
              (I.procTime s : ℝ) ≤ q) := rfl

@[simp, grind =]
lemma isLBBDMasterOptFeasible_iff {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} {q : ℝ} :
    IsLBBDMasterOptFeasible I x z q ↔
      IsLBBDMasterFeasible I x z ∧ 0 ≤ q ∧
        ∀ j ∈ energyTasksFinset I, ∀ s : Task, ∀ d : ℕ,
          minDist (precRel I) I.procTime j s = (d : WithTop ℕ) →
            (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t) - 1 + (d : ℝ) +
              (I.procTime s : ℝ) ≤ q := Iff.rfl

/-- Normalized combined objective of the Section 5.2 LBBD Master ILP with makespan epigraph `q`. -/
noncomputable def lbbdMasterObj (I : RCPSPTOUInstance Task Res) (α lbTEC lbRCPSP : ℝ)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (q : ℝ) : ℝ :=
  α * (1 / lbTEC) * lbbdMasterTEC I x z + (1 - α) * (1 / lbRCPSP) * q

lemma lbbdMasterObj_def (I : RCPSPTOUInstance Task Res) (α lbTEC lbRCPSP : ℝ)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (q : ℝ) :
    lbbdMasterObj I α lbTEC lbRCPSP x z q =
      α * (1 / lbTEC) * lbbdMasterTEC I x z + (1 - α) * (1 / lbRCPSP) * q := rfl

/-- Every Section 5.1.1 Master ILP solution `(x, z)` yields a valid SPACES tiling. -/
theorem isSpacesTiling_of_isLBBDMasterFeasible {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z) :
    IsSpacesTiling I x z := by
  refine ⟨hm.1, hm.2.2.2.1, fun j hj i hi hx1 ↦ ?_, hm.2.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2.2⟩
  have hzero := hm.2.2.2.2.2.2.1 j hj
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i' hi' ↦ ?_] at hzero
  · have hnot : i ∉ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j := fun hmem ↦ by
      have := hzero i hmem; linarith
    rw [Finset.mem_union, not_or] at hnot
    exact ⟨two_le_of_not_mem_ilpStartTimeFinset hi hnot.1,
      add_procTime_le_of_not_mem_ilpEndTimeFinset hi hnot.2⟩
  · have hsub : ilpStartTimeFinset I ∪ ilpEndTimeFinset I j ⊆ Finset.Icc 1 I.horizon :=
      Finset.union_subset (ilpStartTimeFinset_subset I) (ilpEndTimeFinset_subset I j)
    exact (hm.1 j hj i' (hsub hi')).nonneg

/-- Soundness of the Section 5.1.1 Master ILP relative to energy-only reduced feasibility:
every `IsLBBDMasterFeasible I x z` (`0 < I.horizon`, `T(proc, proc) = 1`) synthesizes an
energy-reduced feasible `(σJ, p)` matching `x j (σJ j + 1) = 1` on `energyTasksFinset I` and
preserving exact TEC `p.energyCost I.energyCost = lbbdMasterTEC I x z`. -/
theorem isEnergyReducedFeasible_of_isLBBDMasterFeasible (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z) :
    ∃ (σJ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsEnergyReducedFeasible I σJ p ∧
        (∀ j ∈ energyTasksFinset I, x j (σJ j + 1) = 1) ∧
        p.energyCost I.energyCost = lbbdMasterTEC I x z := by
  classical
  have htil := isSpacesTiling_of_isLBBDMasterFeasible hm
  obtain ⟨s₁, p, hs₁_spec, hp_start, hp_end, hp_proc, hp_cost⟩ :=
    exists_statePath_of_isSpacesTiling I hpos hproc htil
  have hs₁_uniq : ∀ j ∈ energyTasksFinset I, ∀ s' ∈ Finset.Icc 1 I.horizon,
      x j s' = 1 → s' = s₁ j := fun j hj s' hs' hx1 ↦ by
    obtain ⟨u, _, hu_uniq⟩ := exists_unique_binary_one_Icc (hm.1 j hj) (hm.2.2.2.1 j hj)
    exact (hu_uniq s' ⟨hs', hx1⟩).trans (hu_uniq (s₁ j) (hs₁_spec j hj)).symm
  have hx_zero : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      i ≠ s₁ j → x j i = 0 := fun j hj i hi hne ↦
    (hm.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ hne (hs₁_uniq j hj i hi h1)
  have hx_eval : ∀ j ∈ energyTasksFinset I, ∀ f : ℕ → ℝ,
      ∑ i ∈ Finset.Icc 1 I.horizon, f i * x j i = f (s₁ j) := fun j hj f ↦ by
    rw [Finset.sum_eq_single (s₁ j)]
    · rw [(hs₁_spec j hj).2, mul_one]
    · intro i hi hne; rw [hx_zero j hj i hi hne, mul_zero]
    · intro hnot; exact absurd (hs₁_spec j hj).1 hnot
  let σJ : Task → ℕ := fun j ↦ if hj : j ∈ energyTasksFinset I then s₁ j - 1 else 0
  have hσJ_succ : ∀ j ∈ energyTasksFinset I, σJ j + 1 = s₁ j := fun j hj ↦ by
    have h1 := (Finset.mem_Icc.mp (hs₁_spec j hj).1).1
    simp only [σJ, hj, ↓reduceDIte]; omega
  refine ⟨σJ, p, ⟨?_, ?_, ?_, ?_, ?_, hp_start, hp_end, ?_⟩, fun j hj ↦ ?_, ?_⟩
  · intro j hj
    have hjF := (mem_energyTasksFinset I).mpr hj
    have hbd := htil.2.2.1 j hjF (s₁ j) (hs₁_spec j hjF).1 (hs₁_spec j hjF).2
    have hseq := hσJ_succ j hjF
    omega
  · intro u hu v hv d hmd
    have huF := (mem_energyTasksFinset I).mpr hu
    have hvF := (mem_energyTasksFinset I).mpr hv
    have hpr := hm.2.2.2.2.1 u huF v hvF d hmd
    rw [hx_eval v hvF (fun t ↦ (t : ℝ)), hx_eval u huF (fun t ↦ (t : ℝ))] at hpr
    have hnat : s₁ u + d ≤ s₁ v := by
      exact_mod_cast (by linarith : (s₁ u : ℝ) + (d : ℝ) ≤ (s₁ v : ℝ))
    have hsu := hσJ_succ u huF
    have hsv := hσJ_succ v hvF
    omega
  · intro j' j hj d hmd
    have hjF := (mem_energyTasksFinset I).mpr hj
    have hzero := hm.2.2.2.2.2.2.2.1 j hjF j' d hmd
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      (hm.1 j hjF i (masterPredTimeFinset_subset I d hi)).nonneg] at hzero
    have hnot : s₁ j ∉ masterPredTimeFinset I d := fun hmem ↦ by
      have h1 := (hs₁_spec j hjF).2
      linarith [hzero (s₁ j) hmem]
    have hle := (not_mem_masterPredTimeFinset_iff (hs₁_spec j hjF).1).mp hnot
    have hsj := hσJ_succ j hjF
    omega
  · intro j hj j' d hmd
    have hjF := (mem_energyTasksFinset I).mpr hj
    have hzero := hm.2.2.2.2.2.2.2.2.1 j hjF j' d hmd
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      (hm.1 j hjF i (masterSuccTimeFinset_subset I j' d hi)).nonneg] at hzero
    have hnot : s₁ j ∉ masterSuccTimeFinset I j' d := fun hmem ↦ by
      have h1 := (hs₁_spec j hjF).2
      linarith [hzero (s₁ j) hmem]
    have hle := (not_mem_masterSuccTimeFinset_iff (j' := j') (hs₁_spec j hjF).1).mp hnot
    have hsj := hσJ_succ j hjF
    omega
  · intro i hi
    have hi' : i ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ((mem_horizonSet).mp hi)
    have hcap := hm.2.2.2.2.2.1 i hi'
    have hrow : ∀ j ∈ energyTasksFinset I,
        ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
          (I.req j I.energyRes : ℝ) * x j i' =
          if σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j then (I.req j I.energyRes : ℝ) else 0 := by
      intro j hj
      have hwin_iff : s₁ j ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i ↔
          σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j := by
        have hp := I.procTime_pos j
        have hsj := hσJ_succ j hj
        simp only [Finset.mem_Icc, max_le_iff]; omega
      split_ifs with hmem
      · have hwin := hwin_iff.mpr hmem
        rw [Finset.sum_eq_single (s₁ j)]
        · rw [(hs₁_spec j hj).2, mul_one]
        · intro i' hi'' hne
          have hmm := Finset.mem_Icc.mp hi''
          have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
            Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hmm.1,
              hmm.2.trans (Finset.mem_Icc.mp hi').2⟩
          rw [hx_zero j hj i' hi'H hne, mul_zero]
        · intro hnot; exact absurd hwin hnot
      · have hwin : s₁ j ∉ Finset.Icc (max 1 (i + 1 - I.procTime j)) i := fun hm' ↦
          hmem (hwin_iff.mp hm')
        refine Finset.sum_eq_zero fun i' hi'' ↦ ?_
        have hmm := Finset.mem_Icc.mp hi''
        have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
          Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hmm.1,
            hmm.2.trans (Finset.mem_Icc.mp hi').2⟩
        have hne : i' ≠ s₁ j := fun heq ↦ hwin (heq ▸ hi'')
        rw [hx_zero j hj i' hi'H hne, mul_zero]
    have hsum_eq :
        (∑ j ∈ energyTasksFinset I,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
              (I.req j I.energyRes : ℝ) * x j i') =
          ((∑ j ∈ (energyTasksFinset I).filter
              (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j),
            I.req j I.energyRes : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, Nat.cast_sum]
    rw [hsum_eq] at hcap
    exact_mod_cast hcap
  · intro j hj i hi
    have hjF := (mem_energyTasksFinset I).mpr hj
    have hseq : s₁ j - 1 = σJ j := by rw [← hσJ_succ j hjF]; omega
    exact hp_proc j hjF i (by rwa [hseq])
  · rw [hσJ_succ j hj]; exact (hs₁_spec j hj).2
  · rw [lbbdMasterTEC_def]; exact hp_cost

/-- Any feasible Master ILP solution `(x, z)` (`0 < I.horizon`, `T(proc, proc) = 1`) has
`lbTEC I ≤ lbbdMasterTEC I x z`. -/
theorem lbTEC_le_lbbdMasterTEC_of_isLBBDMasterFeasible {I : RCPSPTOUInstance Task Res}
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z) :
    lbTEC I ≤ lbbdMasterTEC I x z := by
  obtain ⟨σJ, p, hred, _, hcost⟩ := isEnergyReducedFeasible_of_isLBBDMasterFeasible I hpos hproc hm
  rw [← hcost]
  exact lbTEC_le_energyCost_of_energyReduced hred

private lemma master_transTime_off_proc_ne_top {D : TransitionDiagram}
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    s₁ = .off → s₂ ≠ .off → D.transTime .off .proc ≠ ⊤ := by
  induction p with
  | nil => intro hs₁ hs₂; exact absurd hs₁ hs₂
  | @cons s' _ s'' p' d hd ih =>
    intro hs₁ hs₂
    by_cases hs' : s' = .off
    · subst hs'
      have hne : D.transTime .off s'' ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
      exact (h_out s'' hne).elim (fun h ↦ absurd h hs₂) (fun h ↦ h ▸ hne)
    · exact ih hs₁ hs'

private lemma master_warmUp_shutDown_ne_top {D : TransitionDiagram}
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    s₁ = .off → s₂ = .off → ∀ {i : ℕ}, p.isProcInterval i →
      D.transTime .off .proc ≠ ⊤ ∧ D.transTime .proc .off ≠ ⊤ := by
  induction p with
  | nil =>
    intro _ _ i hi
    rw [StatePath.isProcInterval_iff] at hi
    exact absurd hi.1 (by omega)
  | @cons s' t' _ p' d hd ih =>
    intro hs₁ hs₂ i hi
    subst hs₂
    rw [StatePath.isProcInterval_iff] at hi
    by_cases hit' : i ≤ t'
    · have htr : p'.transAt i = (.proc, .proc) := by
        simpa [StatePath.transAt_cons_of_le p' hd hit'] using hi.2.2
      by_cases hs' : s' = .off
      · exact ih hs₁ hs' ⟨hi.1, hit', htr⟩
      · have hne : D.transTime s' .off ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
        exact ⟨master_transTime_off_proc_ne_top h_out p' hs₁ hs',
          (h_in s' hne).elim (fun h ↦ absurd h hs') (fun h ↦ h ▸ hne)⟩
    · have htr := StatePath.transAt_cons_of_mem p' hd (by omega) hi.2.1
      rw [hi.2.2] at htr
      have hc := (Prod.ext_iff.mp htr).2
      cases hc

/-- Completeness of the Section 5.1.1 Master ILP relative to energy-only reduced feasibility:
under `T(proc, proc) = 1` and single-entry/exit `.off ↔ .proc`, any `IsEnergyReducedFeasible I σJ p`
induces a feasible Master ILP pair `(x, z)` matching `x j (σJ j + 1) = 1` on `energyTasksFinset I`
and achieving `lbbdMasterTEC I x z ≤ p.energyCost I.energyCost`. -/
theorem isLBBDMasterFeasible_of_isEnergyReducedFeasible (I : RCPSPTOUInstance Task Res)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σJ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hred : IsEnergyReducedFeasible I σJ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterFeasible I x z ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σJ j + 1) ∧
        lbbdMasterTEC I x z ≤ p.energyCost I.energyCost := by
  classical
  let σExt : Task → ℕ := fun j ↦ if j ∈ energyTasks I then σJ j else 0
  let I' : RCPSPTOUInstance Task Res := {
    horizon := I.horizon
    energyCost := I.energyCost
    energyRes := I.energyRes
    cap := fun k ↦ if k = I.energyRes then 1 else 0
    energyRes_cap := by simp only [↓reduceIte]
    procTime := fun j ↦ if j ∈ energyTasks I then I.procTime j else 1
    procTime_pos := fun j ↦ by
      by_cases hj : j ∈ energyTasks I
      · simp only [hj, ↓reduceIte]; exact I.procTime_pos j
      · simp only [hj, ↓reduceIte]; exact Nat.zero_lt_one
    req := fun j k ↦ if k = I.energyRes then I.req j I.energyRes else 0
    prec := ∅
    diagram := I.diagram
  }
  have heq_set : energyTasks I' = energyTasks I := by
    ext j
    simp only [mem_energyTasks_iff, I', ↓reduceIte]
  have heq_E : energyTasksFinset I' = energyTasksFinset I := by
    ext j
    simp only [mem_energyTasksFinset, I', ↓reduceIte]
  have hpos : 0 < I.horizon := by
    have hs := hred.2.2.2.2.2.1
    rw [StatePath.startsOff_iff] at hs
    exact hs.1
  have hfull' : IsFullFeasible I' σExt p := by
    refine ⟨⟨fun j ↦ ?_, (fun _ _ h ↦ nomatch h), fun k i hi ↦ ?_⟩, hred.2.2.2.2.2.1,
      hred.2.2.2.2.2.2.1, fun j hj i hi' ↦ ?_⟩
    · by_cases hj : j ∈ energyTasks I
      · dsimp only [σExt, I']
        simp only [hj, ↓reduceIte]
        exact hred.1 j hj
      · dsimp only [σExt, I']
        simp only [hj, ↓reduceIte]
        omega
    · by_cases hk : k = I.energyRes
      · subst hk
        have hcap_eq : I'.cap I.energyRes = I.cap I.energyRes := by
          dsimp only [I']
          rw [I.energyRes_cap]
          simp only [↓reduceIte]
        rw [hcap_eq]
        have hsum_eq :
            ∑ j ∈ activeTasksAt I' σExt i, I'.req j I.energyRes =
              ∑ j ∈ (energyTasksFinset I).filter
                  (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j),
                I.req j I.energyRes := by
          have heq_act :
              (activeTasksAt I' σExt i).filter (fun j ↦ j ∈ energyTasks I) =
                (energyTasksFinset I).filter
                  (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j) := by
            ext j
            simp only [Finset.mem_filter, mem_activeTasksAt, mem_energyTasksFinset]
            constructor
            · rintro ⟨⟨h1, h2⟩, hj⟩
              dsimp only [σExt, I'] at h1 h2
              simp only [hj, ↓reduceIte] at h1 h2
              exact ⟨(mem_energyTasks_iff I).mp hj, h1, h2⟩
            · rintro ⟨hj, h1, h2⟩
              have hj' : j ∈ energyTasks I := (mem_energyTasks_iff I).mpr hj
              refine ⟨⟨?_, ?_⟩, hj'⟩ <;> dsimp only [σExt, I'] <;>
                simp only [hj', ↓reduceIte] <;> assumption
          rw [← Finset.sum_filter_add_sum_filter_not (activeTasksAt I' σExt i)
            (fun j ↦ j ∈ energyTasks I)]
          have h0 : ∑ j ∈ (activeTasksAt I' σExt i).filter (fun j ↦ j ∉ energyTasks I),
              I'.req j I.energyRes = 0 := Finset.sum_eq_zero fun j hj ↦ by
            have hnot := (Finset.mem_filter.mp hj).2
            rw [mem_energyTasks_iff] at hnot
            dsimp only [I']
            simp only [↓reduceIte]
            omega
          rw [h0, add_zero, heq_act]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [I']
          simp only [↓reduceIte]
        rw [hsum_eq]
        exact hred.2.2.2.2.1 i hi
      · have h0 : ∑ j ∈ activeTasksAt I' σExt i, I'.req j k = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            dsimp only [I']
            simp only [hk, ↓reduceIte]
        rw [h0]
        exact Nat.zero_le _
    · rw [heq_set] at hj
      dsimp only [σExt, I'] at hi'
      simp only [hj, ↓reduceIte] at hi'
      exact hred.2.2.2.2.2.2.2 j hj i hi'
  obtain ⟨x, z, htil', hx', htec'⟩ := exists_spacesTiling_of_isFullFeasible I' hproc hfull'
  have hx_iff : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      x j i = 1 ↔ i = σJ j + 1 := fun j hj i hi ↦ by
    have hj' : j ∈ energyTasksFinset I' := heq_E ▸ hj
    have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
    have heq := hx' j hj' i hi
    dsimp only [σExt] at heq
    simp only [hj_set, ↓reduceIte] at heq
    exact heq
  have htil : IsSpacesTiling I x z := by
    refine ⟨?_, ?_, ?_, htil'.2.2.2.1, ?_, ?_⟩
    · intro j hj i hi
      exact htil'.1 j (heq_E ▸ hj) i hi
    · intro j hj
      exact htil'.2.1 j (heq_E ▸ hj)
    · intro j hj i hi hx1
      have hj' : j ∈ energyTasksFinset I' := heq_E ▸ hj
      have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
      have hb := htil'.2.2.1 j hj' i hi hx1
      dsimp only [I'] at hb
      simp only [hj_set, ↓reduceIte] at hb
      exact hb
    · intro l hl m hm hz1
      exact htil'.2.2.2.2.1 l hl m hm hz1
    · intro i hi
      have hcov := htil'.2.2.2.2.2 i hi
      have hsum_eq :
          (∑ j ∈ energyTasksFinset I,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') =
            ∑ j ∈ energyTasksFinset I',
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I'.procTime j)) i, x j i' := by
        rw [heq_E]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
        have hp_eq : I'.procTime j = I.procTime j := by
          dsimp only [I']; simp only [hj_set, ↓reduceIte]
        rw [hp_eq]
      rw [hsum_eq]
      exact hcov
  have hx_mem : ∀ j ∈ energyTasksFinset I, σJ j + 1 ∈ Finset.Icc 1 I.horizon := fun j hj ↦ by
    have hp := I.procTime_pos j
    have hh := hred.1 j ((mem_energyTasksFinset I).mp hj)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_zero : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      i ≠ σJ j + 1 → x j i = 0 := fun j hj i hi hne ↦
    (htil.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ hne ((hx_iff j hj i hi).mp h1)
  have hx_eval : ∀ j ∈ energyTasksFinset I, ∀ f : ℕ → ℝ,
      ∑ i ∈ Finset.Icc 1 I.horizon, f i * x j i = f (σJ j + 1) := fun j hj f ↦ by
    rw [Finset.sum_eq_single (σJ j + 1)]
    · rw [(hx_iff j hj (σJ j + 1) (hx_mem j hj)).mpr rfl, mul_one]
    · intro i hi hne; rw [hx_zero j hj i hi hne, mul_zero]
    · intro hnot; exact absurd (hx_mem j hj) hnot
  refine ⟨x, z, ⟨htil.1, htil.2.2.2.1, htil.2.2.2.2.1, htil.2.1, ?_, ?_, ?_, ?_, ?_,
    htil.2.2.2.2.2⟩, hx_iff, ?_⟩
  · intro u hu v hv d hmd
    rw [hx_eval v hv (fun t ↦ (t : ℝ)), hx_eval u hu (fun t ↦ (t : ℝ))]
    have hpr :=
      hred.2.1 u ((mem_energyTasksFinset I).mp hu) v ((mem_energyTasksFinset I).mp hv) d hmd
    have hpr_real : ((σJ u + 1 : ℕ) : ℝ) + (d : ℝ) ≤ ((σJ v + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (σJ u + 1) + d ≤ σJ v + 1)
    linarith
  · intro i hi
    have hiH : i ∈ horizonSet I.horizon := (mem_horizonSet).mpr (Finset.mem_Icc.mp hi)
    have hcap := hred.2.2.2.2.1 i hiH
    have hrow : ∀ j ∈ energyTasksFinset I,
        ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
          (I.req j I.energyRes : ℝ) * x j i' =
          if σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j then (I.req j I.energyRes : ℝ) else 0 := by
      intro j hj
      have hwin_iff : σJ j + 1 ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i ↔
          σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j := by
        have hp := I.procTime_pos j
        simp only [Finset.mem_Icc, max_le_iff]; omega
      split_ifs with hmem
      · have hwin := hwin_iff.mpr hmem
        rw [Finset.sum_eq_single (σJ j + 1)]
        · rw [(hx_iff j hj (σJ j + 1) (hx_mem j hj)).mpr rfl, mul_one]
        · intro i' hi'' hne
          have hmm := Finset.mem_Icc.mp hi''
          have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
            Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hmm.1,
              hmm.2.trans (Finset.mem_Icc.mp hi).2⟩
          rw [hx_zero j hj i' hi'H hne, mul_zero]
        · intro hnot; exact absurd hwin hnot
      · have hwin : σJ j + 1 ∉ Finset.Icc (max 1 (i + 1 - I.procTime j)) i := fun hm' ↦
          hmem (hwin_iff.mp hm')
        refine Finset.sum_eq_zero fun i' hi'' ↦ ?_
        have hmm := Finset.mem_Icc.mp hi''
        have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
          Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hmm.1,
            hmm.2.trans (Finset.mem_Icc.mp hi).2⟩
        have hne : i' ≠ σJ j + 1 := fun heq ↦ hwin (heq ▸ hi'')
        rw [hx_zero j hj i' hi'H hne, mul_zero]
    have hsum_eq :
        (∑ j ∈ energyTasksFinset I,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
              (I.req j I.energyRes : ℝ) * x j i') =
          ((∑ j ∈ (energyTasksFinset I).filter
              (fun j ↦ σJ j + 1 ≤ i ∧ i ≤ σJ j + I.procTime j),
            I.req j I.energyRes : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, Nat.cast_sum]
    rw [hsum_eq]
    exact_mod_cast hcap
  · intro j hj
    have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
    have hj_set' : j ∈ energyTasks I' := heq_set ▸ hj_set
    have hp := I.procTime_pos j
    have hproc_i := hfull'.2.2.2 j hj_set' (σExt j + 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by dsimp only [σExt, I']; simp only [hj_set, ↓reduceIte]; omega⟩)
    obtain ⟨hne_up, hne_down⟩ :=
      master_warmUp_shutDown_ne_top h_out h_in p rfl rfl hproc_i
    obtain ⟨T_up, h_up⟩ := Option.ne_none_iff_exists'.mp hne_up
    obtain ⟨T_down, h_down⟩ := Option.ne_none_iff_exists'.mp hne_down
    have hstart := start_ge_warmup_of_isFullFeasible hfull' h_out h_up hj_set'
    have hend := completion_add_shutdown_le_horizon_of_isFullFeasible hfull' h_in h_down hj_set'
    dsimp only [σExt, I'] at hstart hend
    simp only [hj_set, ↓reduceIte] at hstart hend
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiH : i ∈ Finset.Icc 1 I.horizon :=
      Finset.union_subset (ilpStartTimeFinset_subset I) (ilpEndTimeFinset_subset I j) hi
    have hne : i ≠ σJ j + 1 := by
      rintro rfl
      rcases Finset.mem_union.mp hi with hs | he
      · exact (not_mem_ilpStartTimeFinset_iff_of_coe h_up (hx_mem j hj)).mpr (by omega) hs
      · exact (not_mem_ilpEndTimeFinset_iff_of_coe (j := j) h_down (hx_mem j hj)).mpr (by omega) he
    exact hx_zero j hj i hiH hne
  · intro j hj j' d hmd
    have hle := hred.2.2.1 j' j ((mem_energyTasksFinset I).mp hj) d hmd
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiH := masterPredTimeFinset_subset I d hi
    have hne : i ≠ σJ j + 1 := by
      rintro rfl
      exact (not_mem_masterPredTimeFinset_iff (hx_mem j hj)).mpr (by omega) hi
    exact hx_zero j hj i hiH hne
  · intro j hj j' d hmd
    have hle := hred.2.2.2.1 j ((mem_energyTasksFinset I).mp hj) j' d hmd
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiH := masterSuccTimeFinset_subset I j' d hi
    have hne : i ≠ σJ j + 1 := by
      rintro rfl
      exact (not_mem_masterSuccTimeFinset_iff (j' := j') (hx_mem j hj)).mpr (by omega) hi
    exact hx_zero j hj i hiH hne
  · have htec_eq : spacesTilingTEC I x z = spacesTilingTEC I' x z := by
      rw [spacesTilingTEC_def, spacesTilingTEC_def, heq_E]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
      have hjob : jobEnergyCost I j (i - 1) = jobEnergyCost I' j (i - 1) := by
        rw [jobEnergyCost_def, jobEnergyCost_def]
        dsimp only [I']
        simp only [hj_set, ↓reduceIte]
      rw [hjob]
    rw [lbbdMasterTEC_def, htec_eq]
    exact htec'

/-- Completeness of the Section 5.1.1 Master ILP relative to full feasibility: under acyclic
precedences, `T(proc, proc) = 1`, and `.off ↔ .proc` diagram conditions, every `IsFullFeasible`
pair `(σ, p)` induces a feasible Master ILP solution `(x, z)` matching `x j (σ j + 1) = 1` on
`energyTasksFinset I` with `lbbdMasterTEC I x z ≤ p.energyCost I.energyCost`. -/
theorem isLBBDMasterFeasible_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    (hacy : IsAcyclicPrec (precRel I)) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterFeasible I x z ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σ j + 1) ∧
        lbbdMasterTEC I x z ≤ p.energyCost I.energyCost :=
  isLBBDMasterFeasible_of_isEnergyReducedFeasible I hproc h_out h_in
    (isEnergyReducedFeasible_of_isFullFeasible hacy hfull)

/-- Completeness of the Section 5.2 epigraph Master ILP (`IsLBBDMasterOptFeasible`): any fully
feasible pair `(σ, p)` induces `(x, z)` and epigraph `q = makespan I σ` satisfying Proposition 3's
repaired makespan lower-bound cuts and `lbbdMasterObj ≤ combinedObj`. -/
theorem isLBBDMasterOptFeasible_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    (hacy : IsAcyclicPrec (precRel I)) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterOptFeasible I x z (makespan I σ : ℝ) ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σ j + 1) ∧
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
  refine ⟨x, z, ⟨hm, Nat.cast_nonneg _, fun j hj s d hmd ↦ ?_⟩, hx, ?_⟩
  · rw [hx_eval j hj]
    have hnat := prop_benders_minimal_makespan hacy hprec hmk hmd
    have hreal : ((σ j + 1 : ℕ) : ℝ) - 1 + (d : ℝ) + (I.procTime s : ℝ) ≤ (makespan I σ : ℝ) := by
      have hsub : ((σ j + 1 : ℕ) : ℝ) - 1 = (σ j : ℝ) := by push_cast; ring
      rw [hsub]
      exact_mod_cast hnat
    exact hreal
  · rw [lbbdMasterObj_def]
    exact combinedObj_mono hα0 hα1 htec_pos hrcpsp_pos htec le_rfl

/-- Validity of the `maxMinDist` makespan lower-bound cut (`\eqref{eq:benders-minimal-makespan-2}`)
for any fully feasible schedule `(σ, p)` and matching master solution `(x, z)` on
`energyTasksFinset I`. -/
theorem cor_benders_minimal_makespan_maxMinDist_of_isFullFeasible
    {I : RCPSPTOUInstance Task Res} (hacy : IsAcyclicPrec (precRel I))
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsFullFeasible I σ p)
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z)
    (hx : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σ j + 1)
    {j : Task} (hj : j ∈ energyTasksFinset I) :
    (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t) +
      (maxMinDist (precRel I) I.procTime j : ℝ) ≤ (makespan I σ : ℝ) := by
  have hx_mem : σ j + 1 ∈ Finset.Icc 1 I.horizon := by
    have hp := I.procTime_pos j
    have hh := hfull.1.within_horizon j
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_eval : ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t = (σ j + 1 : ℝ) := by
    rw [Finset.sum_eq_single (σ j + 1)]
    · rw [(hx j hj (σ j + 1) hx_mem).mpr rfl, mul_one]
      push_cast
      rfl
    · intro i hi hne
      have h0 := (hm.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ hne ((hx j hj i hi).mp h1)
      rw [h0, mul_zero]
    · intro hnot
      exact absurd hx_mem hnot
  have hprec : SatisfiesPrec (precRel I) I.procTime σ := fun u v huv ↦ hfull.1.prec_le huv
  have hmk : ∀ k : Task, σ k + I.procTime k ≤ makespan I σ := fun k ↦ by
    rw [← completionTime_def]
    exact completionTime_le_makespan I σ k
  exact cor_benders_minimal_makespan_maxMinDist_binary hacy I.procTime_pos hprec hmk hx_eval

/-- Completeness of the epigraph Master ILP augmented with both valid inequalities: the global
makespan lower bound (`\eqref{eq:makespan_lb_global}`) and the `maxMinDist` makespan cut
(`\eqref{eq:benders-minimal-makespan-2}`). -/
theorem isLBBDMasterOptFeasible_with_valid_ineqs_of_isFullFeasible
    (I : RCPSPTOUInstance Task Res) {α lbTECVal lbRCPSPVal : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTECVal) (hrcpsp_pos : 0 < lbRCPSPVal)
    (hacy : IsAcyclicPrec (precRel I)) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterOptFeasible I x z (makespan I σ : ℝ) ∧
        (lbRCPSP I : ℝ) ≤ (makespan I σ : ℝ) ∧
        (∀ j ∈ energyTasksFinset I,
          (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t) +
            (maxMinDist (precRel I) I.procTime j : ℝ) ≤ (makespan I σ : ℝ)) ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
          x j i = 1 ↔ i = σ j + 1) ∧
        lbbdMasterObj I α lbTECVal lbRCPSPVal x z (makespan I σ : ℝ) ≤
          combinedObj α lbTECVal lbRCPSPVal (p.energyCost I.energyCost) (makespan I σ) := by
  obtain ⟨x, z, hopt, hx, hobj⟩ :=
    isLBBDMasterOptFeasible_of_isFullFeasible I hα0 hα1 htec_pos hrcpsp_pos hacy hproc h_out
      h_in hfull
  refine ⟨x, z, hopt, ?_, fun j hj ↦ ?_, hx, hobj⟩
  · exact_mod_cast lbRCPSP_le_makespan_of_isFullFeasible hfull
  · exact cor_benders_minimal_makespan_maxMinDist_of_isFullFeasible hacy hfull hopt.1 hx hj

/-- Specialization of `isLBBDMasterOptFeasible_with_valid_ineqs_of_isFullFeasible` to the
positive-normalized denominators `lbTECNorm I ε` and `(lbRCPSP I : ℝ)` on nonempty task sets. -/
theorem isLBBDMasterOptFeasible_with_valid_ineqs_norm_of_isFullFeasible [Nonempty Task]
    (I : RCPSPTOUInstance Task Res) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 < ε)
    (hacy : IsAcyclicPrec (precRel I)) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfull : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterOptFeasible I x z (makespan I σ : ℝ) ∧
        (lbRCPSP I : ℝ) ≤ (makespan I σ : ℝ) ∧
        (∀ j ∈ energyTasksFinset I,
          (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t) +
            (maxMinDist (precRel I) I.procTime j : ℝ) ≤ (makespan I σ : ℝ)) ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
          x j i = 1 ↔ i = σ j + 1) ∧
        lbbdMasterObj I α (lbTECNorm I ε) (lbRCPSP I : ℝ) x z (makespan I σ : ℝ) ≤
          combinedObj α (lbTECNorm I ε) (lbRCPSP I : ℝ) (p.energyCost I.energyCost)
            (makespan I σ) :=
  isLBBDMasterOptFeasible_with_valid_ineqs_of_isFullFeasible I hα0 hα1 (lbTECNorm_pos hε)
    (Nat.cast_pos.mpr (lbRCPSP_pos_of_nonempty ⟨σ, hfull.1⟩)) hacy hproc h_out h_in hfull

/-- Lifting a feasible Master ILP solution `(x, z)` together with a compatible RCPSP-feasible
schedule `σ` agreeing on `energyTasksFinset I` (`∀ j ∈ energyTasksFinset I, x j (σ j + 1) = 1`)
to a fully feasible solution `(σ, p)` with exact TEC `p.energyCost I.energyCost = lbbdMasterTEC`. -/
theorem isFullFeasible_of_isLBBDMasterFeasible_and_rcpsp {I : RCPSPTOUInstance Task Res}
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (hm : IsLBBDMasterFeasible I x z)
    {σ : Task → ℕ} (hrcpsp : IsRCPSPFeasible I σ)
    (hagree : ∀ j ∈ energyTasksFinset I, x j (σ j + 1) = 1) :
    ∃ p : StatePath I.diagram .off 0 .off I.horizon,
      IsFullFeasible I σ p ∧ p.energyCost I.energyCost = lbbdMasterTEC I x z := by
  obtain ⟨σJ, p, hred, hxJ, hcost⟩ :=
    isEnergyReducedFeasible_of_isLBBDMasterFeasible I hpos hproc hm
  have hσ_eq : ∀ j ∈ energyTasks I, σ j = σJ j := fun j hj ↦ by
    have hjF := (mem_energyTasksFinset I).mpr hj
    have hp := I.procTime_pos j
    have hm1 : σ j + 1 ∈ Finset.Icc 1 I.horizon := by
      have hh := hrcpsp.within_horizon j
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm2 : σJ j + 1 ∈ Finset.Icc 1 I.horizon := by
      have hh := hred.1 j hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨s₀, _, huniq⟩ := exists_unique_binary_one_Icc (hm.1 j hjF) (hm.2.2.2.1 j hjF)
    have heq1 : σ j + 1 = s₀ := huniq (σ j + 1) ⟨hm1, hagree j hjF⟩
    have heq2 : σJ j + 1 = s₀ := huniq (σJ j + 1) ⟨hm2, hxJ j hjF⟩
    omega
  refine ⟨p, ⟨hrcpsp, hred.2.2.2.2.2.1, hred.2.2.2.2.2.2.1, fun j hj i hi ↦ ?_⟩, hcost⟩
  rw [hσ_eq j hj] at hi
  exact hred.2.2.2.2.2.2.2 j hj i hi

end FintypeMaster

end MasterILP

end Papers.arxiv_2601_06542
