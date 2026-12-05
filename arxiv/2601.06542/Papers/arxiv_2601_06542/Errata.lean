module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.FJSPMonolithic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancy Counterexamples and Repaired Witnesses

Compiling counterexamples on genuine instances satisfying all standing assumptions of Corentin
Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project Scheduling
with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition Approach*,
`arXiv:2601.06542v2`) documenting discrepancies in the compiled TeX statements, paired with
verified repaired formalizations, positive verification of the `arXiv:2601.06542v2` figures, and
cross-reference to the parallel Section 5.2 disproofs in `CriticalPathCut.lean`:

1. `erratum_ilp_obj_makespan_offset` (`main_arxiv.tex:486, 490`, `\eqref{eq:ilp_obj}` and
   `\eqref{eq:ilp_precedences_2}`): in `arXiv:2601.06542v2`, `\eqref{eq:ilp_precedences_2}` uses
   RHS `p_j - 1` (keeping horizon-finishing tasks feasible for `t ∈ 1..h`), while
   `\eqref{eq:ilp_obj}` writes `(∑ t x_{n+1,t}) + 1`, overestimating makespan by `+1` on every
   feasible solution.
2. `erratum_master_pred_succ_and_pruning` (`main_arxiv.tex:769, 781`, `Pred`/`Succ` swap and
   `\eqref{eq:benders_startAndEndLimitations2}`): prose swaps `predecessor`/`successor`, and
   `\eqref{eq:benders_startAndEndLimitations2}` (with RHS `= 0`) unites over `\overline{J}`
   (admitting `MD = ⊤`), starts at `t = 0`, and omits `- p_{j'}` in the successor window bound.
3. `erratum_subproblem_cp_capacity` (`main_arxiv.tex:802`, `\eqref{eq:cp-capacity}`): sums
   cumulative resource demands over `J` instead of `T`, admitting `R₁`-violating non-energy
   overlaps.
4. `erratum_benders_minimal_makespan` (`main_arxiv.tex:921`, Proposition 3,
   `\eqref{eq:benders-minimal-makespan-1}`): omits `- 1` shift from 1-indexed starts, excluding
   `exampleInstance`'s optimal makespan `12` (whereas Corollary 1 in `arXiv:2601.06542v2`,
   `\eqref{eq:benders-minimal-makespan-2}` at `main_arxiv.tex:942`, is valid).
5. `erratum_fjsp_appendix_g` (`Online_supplement.tex:553, 556`, Appendix G,
   `\eqref{eq:fjsp_precedences}` and `\eqref{eq:fjsp_machine_states}`): missing `t` factor in
   precedence sum and `t + 1` upper bound double-counting tasks and transitions (while
   `\eqref{eq:fjsp_all_operations_scheduled}` at `Online_supplement.tex:552` sums over
   `k ∈ \mathcal{M}_j` in `arXiv:2601.06542v2`).
6. `erratum_cp_cspace_indexing` (`main_arxiv.tex:642`): `c^{space}_l[i] = c^*(i, i+l)` indexed
   over `i ∈ 1..(h - l + 1)` omits `i = 0` (used by Figure 5's `\zeta_{3,1}`) and overshoots `h` at
   `i = h - l + 1`.
7. `erratum_fjsp_cmax_shift` (`Online_supplement.tex:551, 557`, Appendix G,
   `\eqref{eq:fjsp_cmax}`): `\eqref{eq:fjsp_eliminate_impossible_times}` (`line 555`) uses
   `StartTime ∪ EndTime_j` in `arXiv:2601.06542v2`, while `\eqref{eq:fjsp_cmax}` shifts
   `C_{\max}` by `+1` via `t + p_j^k` for 1-indexed `t`.
8. `erratum_zero_indexed_fixation_cp_and_fjsp` (`main_arxiv.tex:805, 1481, 1534`):
   `\eqref{eq:cp-fixed-ee}` (`StartOf(\xi_j) = t`), Section 7.1 (`main_arxiv.tex:1481`), and
   Section 7.2 (`t_j = t`, `main_arxiv.tex:1534`) equate 0-indexed starts to 1-indexed `\hat{x}`.
9. `erratum_ilp_machine_states_free_index` (`main_arxiv.tex:492`, `\eqref{eq:ilp_machine_states}`):
   in `arXiv:2601.06542v2`, `\eqref{eq:ilp_machine_states}` writes `x_{jt'}` under outer quantifier
   `\forall t \in \mathcal{I}`, inner lower limit `t - p_j + 1`, and outer `z` sum `\sum_{l=1}^t`
   alongside unbound `i` in `^i` and `m = i + 1` (contrast the Master ILP at `main_arxiv.tex:782`,
   which uses `t` consistently); no specialization `i := i₀` works across `t ∈ 1..16` on
   `exampleInstance`.

Positive `arXiv:2601.06542v2` figure verification:
- `fig4_and_fig5_v2_verified` (`images_sources/project_schedule_050.tex:123` via
  `main_arxiv.tex:552`, Figure 4; `main_arxiv.tex:627`, Figure 5): verifies that in
  `arXiv:2601.06542v2`, Figure 4's interval-11 TEC bar is `3` (total `172`) and Figure 5 labels
  its first transition interval `[0, 3]` as `\zeta_{3,1}`.

Parallel Section 5.2 v2 disproofs (`CriticalPathCut.lean`, parallel leaf module):
- `CriticalPathCut.refuted_prop_criticalPathOptCut` and
  `CriticalPathCut.erratum_criticalPathOptCut_indexing` (`main_arxiv.tex:881, 887–911`,
  Proposition 2 / `\eqref{eq:optimality_cuts}`).

## Main declarations

- `Papers.arxiv_2601_06542.erratum_ilp_obj_makespan_offset`
- `Papers.arxiv_2601_06542.erratum_master_pred_succ_and_pruning`
- `Papers.arxiv_2601_06542.erratum_subproblem_cp_capacity`
- `Papers.arxiv_2601_06542.erratum_benders_minimal_makespan`
- `Papers.arxiv_2601_06542.erratum_fjsp_appendix_g`
- `Papers.arxiv_2601_06542.fig4_and_fig5_v2_verified`
- `Papers.arxiv_2601_06542.erratum_cp_cspace_indexing`
- `Papers.arxiv_2601_06542.erratum_fjsp_cmax_shift`
- `Papers.arxiv_2601_06542.erratum_zero_indexed_fixation_cp_and_fjsp`
- `Papers.arxiv_2601_06542.erratum_ilp_machine_states_free_index`

## Source correspondence

Corresponds exclusively to compiled statements in `main_arxiv.tex`,
`Online_supplement.tex`, and `\input`ed figure
`images_sources/project_schedule_050.tex` (`arXiv:2601.06542v2`).

## Source formalization notes

Documents and verifies the compiled-source discrepancies (items 1–9 above, complementing the
parallel Section 5.2 Proposition 2 / `\eqref{eq:optimality_cuts}` disproofs in
`CriticalPathCut.lean`) and the `arXiv:2601.06542v2` figure verifications.
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary)

private lemma diagram_out_off_proc (s' : MachineState)
    (hne : exampleDiagram.transTime .off s' ≠ ⊤) : s' = .off ∨ s' = .proc := by
  cases s' with
  | proc => exact Or.inr rfl
  | idle => exact absurd (rfl : exampleDiagram.transTime .off .idle = ⊤) hne
  | off => exact Or.inl rfl

private lemma diagram_in_off_proc (s : MachineState)
    (hne : exampleDiagram.transTime s .off ≠ ⊤) : s = .off ∨ s = .proc := by
  cases s with
  | proc => exact Or.inr rfl
  | idle => exact absurd (rfl : exampleDiagram.transTime .idle .off = ⊤) hne
  | off => exact Or.inl rfl

private def exampleWarm4 : StatePath exampleDiagram .off 0 .proc 4 :=
  (((StatePath.nil (D := exampleDiagram) .off 0).cons (s₃ := .off) 1
    exampleDiagram_transTime.1).cons (s₃ := .proc) 2 exampleDiagram_transTime.2.1).cons
      (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1

private def examplePath6 : StatePath exampleDiagram .off 0 .off 6 :=
  (exampleWarm4.cons (s₃ := .off) 1 exampleDiagram_transTime.2.2.2.2.2).cons
    (s₃ := .off) 1 exampleDiagram_transTime.1

private def examplePath7 : StatePath exampleDiagram .off 0 .off 7 :=
  ((exampleWarm4.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1).cons
    (s₃ := .off) 1 exampleDiagram_transTime.2.2.2.2.2).cons
      (s₃ := .off) 1 exampleDiagram_transTime.1

private def examplePath8 : StatePath exampleDiagram .off 0 .off 8 :=
  examplePath7.cons (s₃ := .off) 1 exampleDiagram_transTime.1

private abbrev fjspErrataInst : FJSPInstance (Fin 2) (Fin 2) := {
  horizon := 8, energyMach := 0,
  eligible := fun i ↦ if i = 0 then {0} else {0, 1},
  eligible_nonempty := fun i ↦ by fin_cases i <;> decide,
  procTime := fun i k ↦ if i = 0 then 2 else if k = 0 then 3 else 2,
  procTime_pos := fun i k _ ↦ by fin_cases i <;> fin_cases k <;> decide,
  prec := {(0, 1)}, energyOps := {0}
}

private lemma fjspErrata_fullFeasible :
    IsFJSPFullFeasible fjspErrataInst exampleDiagram ![0, 1] ![3, 5] examplePath8 := by
  have hSched : IsFJSPScheduleFeasible fjspErrataInst ![0, 1] ![3, 5] := by
    rw [isFJSPScheduleFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
      fun u v huv ↦ ?_, fun i j hij hSame ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hSched, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun j hj ↦ ?_⟩
  have hj0 : j = 0 := hj; subst hj0
  refine ⟨rfl, fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi; obtain ⟨hi1, hi2⟩ : 4 ≤ i ∧ i ≤ 5 := hi
  rw [StatePath.isProcInterval_iff]; interval_cases i <;> exact ⟨by decide, by decide, by decide⟩

private lemma fjspErrata_eligEnergy :
    ∀ j ∈ fjspErrataInst.energyOps, fjspErrataInst.eligible j = {fjspErrataInst.energyMach} :=
  fun j hj ↦ by have hj0 : j = 0 := hj; subst hj0; rfl

private lemma isAcyclicPrec_fjspMaster_singleton {Op Mach : Type*} [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {D : TransitionDiagram} {c : ℕ → ℝ} (a₀ b₀ : Op)
    (hPrec : I.prec = {(a₀, b₀)}) (hne : a₀ ≠ b₀) :
    IsAcyclicPrec (precRel (fjspMasterInstance I D c)) := by
  intro u ⟨path⟩
  have hEdge : ∀ {a b : Op},
      PrecPath (precRel (fjspMasterInstance I D c)) a b → a = a₀ ∧ b = b₀ := fun pt ↦ by
    induction pt with
    | @single a b h =>
      rw [precRel_fjspMasterInstance, hPrec] at h
      exact Prod.mk.inj h
    | @cons x y z h _ ih =>
      rw [precRel_fjspMasterInstance, hPrec] at h
      exact absurd ((Prod.mk.inj h).2.symm.trans ih.1) hne.symm
  obtain ⟨rfl, rfl⟩ := hEdge path
  exact hne rfl

private lemma minDist_eq_proc_of_no_mid {Task : Type*}
    {prec : Task → Task → Prop} (p : Task → ℕ)
    {u v : Task} (hp : prec u v) (hnomid : ∀ pt : PrecPath prec u v, pt.intermediates = []) :
    minDist prec p u v = (p u : WithTop ℕ) := by
  have hmax0 : maxIntermediateTime prec p u v = 0 := by
    rw [maxIntermediateTime_def]
    refine le_antisymm ?_ (Nat.zero_le _)
    refine csSup_le ⟨_, ⟨PrecPath.single hp, rfl⟩⟩ ?_
    rintro _ ⟨pt, rfl⟩
    dsimp only
    rw [PrecPath.intermediateTime_eq_sum_map, hnomid pt]
    simp only [List.map_nil, List.sum_nil, le_refl]
  exact minDist_eq_coe_iff.mpr ⟨IsAncestor.of_prec hp, by rw [hmax0, add_zero]⟩

private def exampleRankMap (j : Fin 8) : ℕ :=
  match j with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 4 | 6 => 1 | 7 => 5

private lemma exampleRank_edge {a b : Fin 8} (h : precRel exampleInstance a b) :
    exampleRankMap a < exampleRankMap b := by
  rw [precRel_iff] at h
  change (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 6) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 5) ∨
    (a = 6 ∧ b = 3) ∨ (a = 5 ∧ b = 7) at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma exampleRank_lt {u v : Fin 8} (path : PrecPath (precRel exampleInstance) u v) :
    exampleRankMap u < exampleRankMap v := by
  induction path with
  | @single a b h => exact exampleRank_edge h
  | @cons a b c h _ ih => exact (exampleRank_edge h).trans ih

/-- **Erratum 1 (`main_arxiv.tex:486, 490`, `\eqref{eq:ilp_obj}` and
`\eqref{eq:ilp_precedences_2}`)**: in `arXiv:2601.06542v2`, `\eqref{eq:ilp_precedences_2}` uses
RHS `p_j - 1` (`∑ t x_{(n+1)t} - ∑ t x_{jt} ≥ p_j - 1`), keeping horizon-finishing tasks feasible
over `t ∈ {1, ..., h}`, while `\eqref{eq:ilp_obj}` writes `(∑_{t=1}^h t x_{n+1, t}) + 1`.
Because 1-indexed `t_j = σ_j + 1` gives `t_{n+1} ≥ t_j + p_j - 1 = σ_j + p_j = C_j`, the literal
objective term `(∑ t x_{n+1, t}) + 1` evaluates to `≥ C_{\max} + 1 > C_{\max}`, overestimating
makespan by `+1` on every feasible solution (`h = 8`, `p = ![2, 3]`, `σ = ![3, 5]`,
`makespan = 8`, literal makespan term `≥ 9`). -/
theorem erratum_ilp_obj_makespan_offset :
    ∃ (I : RCPSPTOUInstance (Fin 2) (Fin 1)) (σ : Fin 2 → ℕ)
      (p : StatePath I.diagram .off 0 .off I.horizon)
      (x : Fin 2 → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      (energyTasksFinset I).Nonempty ∧
      IsFullFeasible I σ p ∧ IsMonolithicILPFeasible I x xEnd z ∧
      monolithicILPCmax I xEnd = (makespan I σ : ℝ) ∧
      (∃ xEndV2 : ℕ → ℝ,
        (∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (xEndV2 t)) ∧
        (∑ t ∈ Finset.Icc 1 I.horizon, xEndV2 t = 1) ∧
        (∀ j : Fin 2,
          ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * xEndV2 t -
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t ≥ (I.procTime j : ℝ) - 1) ∧
        (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * xEndV2 t) + 1 = (makespan I σ : ℝ) + 1) ∧
      (∀ xEndV2 : ℕ → ℝ,
        (∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (xEndV2 t)) →
        (∑ t ∈ Finset.Icc 1 I.horizon, xEndV2 t = 1) →
        (∀ j : Fin 2,
          ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * xEndV2 t -
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t ≥ (I.procTime j : ℝ) - 1) →
        (makespan I σ : ℝ) < (∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * xEndV2 t) + 1) := by
  let I : RCPSPTOUInstance (Fin 2) (Fin 1) := {
    horizon := 8, energyCost := exampleCosts, energyRes := 0, cap := fun _ ↦ 1,
    energyRes_cap := rfl, procTime := ![2, 3], procTime_pos := fun j ↦ by fin_cases j <;> decide,
    req := fun j _ ↦ if j = 0 then 1 else 0, prec := {(0, 1)}, diagram := exampleDiagram
  }
  let σ : Fin 2 → ℕ := ![3, 5]
  let p : StatePath exampleDiagram .off 0 .off 8 := examplePath8
  have hrcpsp : IsRCPSPFeasible I σ := by
    refine ⟨fun j ↦ by fin_cases j <;> decide, fun u v huv ↦ ?_, fun k i hi ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · fin_cases k
      rw [mem_horizonSet] at hi
      change 1 ≤ i ∧ i ≤ 8 at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> decide
  have hfull : IsFullFeasible I σ p := by
    refine ⟨hrcpsp, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun j hj i hi ↦ ?_⟩
    fin_cases j
    · rw [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ : 4 ≤ i ∧ i ≤ 5 := hi
      rw [StatePath.isProcInterval_iff]
      interval_cases i <;> exact ⟨by decide, by decide, by decide⟩
    · rw [mem_energyTasks_iff] at hj; exact absurd hj (by decide)
  obtain ⟨x, xEnd, z, hmono, hx, _, _, hcmax⟩ :=
    isMonolithicILPFeasible_of_isFullFeasible I (by decide) diagram_out_off_proc
      diagram_in_off_proc hfull
  have hmk : makespan I σ = 8 := by decide
  have hEvalX : ∀ j : Fin 2,
      ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t = ((σ j + 1 : ℕ) : ℝ) := fun j ↦ by
    have hm : σ j + 1 ∈ Finset.Icc 1 I.horizon := by fin_cases j <;> decide
    have hx1 : x j (σ j + 1) = 1 := (hx j (σ j + 1) hm).mpr rfl
    rw [Finset.sum_eq_single (σ j + 1)]
    · rw [hx1, mul_one]
    · intro t ht hne
      have hx0 : x j t = 0 := (hmono.1 j t ht).eq_zero_of_ne_one fun h1 ↦
        hne ((hx j t ht).mp h1)
      rw [hx0, mul_zero]
    · intro hnot; exact absurd hm hnot
  let xEndV2 : ℕ → ℝ := fun t ↦ if t = 8 then 1 else 0
  have hEvalV2 : ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * xEndV2 t = 8 := by
    rw [Finset.sum_eq_single 8]
    · simp [xEndV2]
    · intro t _ hne; simp [xEndV2, hne]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by decide, by decide⟩) hnot
  refine ⟨I, σ, p, x, xEnd, z, ⟨0, (mem_energyTasksFinset I).mpr (by decide)⟩,
    hfull, hmono, hcmax, ⟨xEndV2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t _; dsimp only [xEndV2]
    split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
  · rw [Finset.sum_eq_single 8]
    · simp [xEndV2]
    · intro t _ hne; simp [xEndV2, hne]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by decide, by decide⟩) hnot
  · intro j
    rw [hEvalV2, hEvalX j]
    fin_cases j <;> norm_num [I, σ]
  · rw [hEvalV2, hmk]; norm_num
  · intro xEndV2' _ _ hge
    have hge1 := hge 1
    rw [hEvalX 1] at hge1
    have hσ1 : ((σ 1 + 1 : ℕ) : ℝ) = 6 := by norm_num [σ]
    have hp1 : (I.procTime 1 : ℝ) = 3 := by norm_num [I]
    rw [hσ1, hp1] at hge1
    rw [hmk]
    push_cast
    linarith

/-- **Erratum 2 (`main_arxiv.tex:769, 781`, `Pred`/`Succ` prose swap and
`\eqref{eq:benders_startAndEndLimitations2}`)**:
1. Prose at `main_arxiv.tex:769` states `j` is predecessor of `i` when `MD(i, j) < ∞`, whereas
   `MD(0, 1) = (2 : WithTop ℕ) < ⊤` means `0` precedes `1` (`MD(1, 0) = ⊤`).
2. In `arXiv:2601.06542v2`, `\eqref{eq:benders_startAndEndLimitations2}` (`main_arxiv.tex:781`)
   has RHS `= 0`, yet still unions with `\overline{\mathcal{J}}` (`minDist 2 6 = ⊤` for
   unrelated non-energy task `j₃` vs energy task `j₇`).
3. Its successor bound `h - MD(j, j') + 1` omits `- p_{j'}`, failing to prune infeasible 1-indexed
   start `10` (`σ₀ = 9`) on `0 ≺ 1` with `p₀ = 2, p₁ = 2, h = 12` (whereas `masterSuccTimeFinset`
   correctly includes `10`). -/
theorem erratum_master_pred_succ_and_pruning :
    (minDist (precRel exampleInstance) exampleInstance.procTime 0 1 = (2 : WithTop ℕ) ∧
      minDist (precRel exampleInstance) exampleInstance.procTime 1 0 = ⊤) ∧
    (∃ (x : Fin 8 → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterFeasible exampleInstance x z ∧
      (2 : Fin 8) ∈ nonEnergyTasks exampleInstance ∧
      (6 : Fin 8) ∈ energyTasksFinset exampleInstance ∧
      minDist (precRel exampleInstance) exampleInstance.procTime 2 6 = ⊤) ∧
    (∃ (I₁₂ : RCPSPTOUInstance (Fin 2) (Fin 1)),
      I₁₂.horizon = 12 ∧ I₁₂.procTime 0 = 2 ∧ I₁₂.procTime 1 = 2 ∧
      (0 : Fin 2) ∈ energyTasks I₁₂ ∧
      (1 : Fin 2) ∈ nonEnergyTasks I₁₂ ∧
      (∃ (σ : Fin 2 → ℕ) (p : StatePath I₁₂.diagram .off 0 .off I₁₂.horizon),
        IsFullFeasible I₁₂ σ p) ∧
      minDist (precRel I₁₂) I₁₂.procTime 0 1 = (2 : WithTop ℕ) ∧
      (10 : ℕ) ∈ masterSuccTimeFinset I₁₂ 1 2 ∧
      (10 : ℕ) ∉ Finset.Icc (I₁₂.horizon - 2 + 1) I₁₂.horizon ∧
      ∀ (σ : Fin 2 → ℕ) (p : StatePath I₁₂.diagram .off 0 .off I₁₂.horizon),
        IsFullFeasible I₁₂ σ p → σ 0 ≠ 9) := by
  have h01 : minDist (precRel exampleInstance) exampleInstance.procTime 0 1 = (2 : WithTop ℕ) := by
    have hp : precRel exampleInstance 0 1 := by
      rw [precRel_iff]; exact Or.inl ⟨rfl, rfl⟩
    refine minDist_eq_proc_of_no_mid _ hp fun pt ↦ ?_
    cases pt with
    | single _ => rfl
    | @cons _ w _ h rest =>
      have h1 := exampleRank_edge h
      have h2 := exampleRank_lt rest
      have hr0 : exampleRankMap 0 = 0 := rfl
      have hr1 : exampleRankMap 1 = 1 := rfl
      omega
  have h10 : minDist (precRel exampleInstance) exampleInstance.procTime 1 0 = ⊤ := by
    rw [minDist_eq_top_iff]; rintro ⟨path⟩
    exact absurd (exampleRank_lt path) (by decide)
  obtain ⟨x, z, hm, _, _, _, _, _⟩ := example_lbbd_witness
  have h2non : (2 : Fin 8) ∈ nonEnergyTasks exampleInstance := by
    rw [mem_nonEnergyTasks_iff]; decide
  have h6en : (6 : Fin 8) ∈ energyTasksFinset exampleInstance := by
    rw [mem_energyTasksFinset]; decide
  have h26 : minDist (precRel exampleInstance) exampleInstance.procTime 2 6 = ⊤ := by
    rw [minDist_eq_top_iff]; rintro ⟨path⟩
    have h2out : ∀ {y : Fin 8}, precRel exampleInstance 2 y → y = 3 := by
      intro y h
      rw [precRel_iff] at h
      change (2 = 0 ∧ y = 1) ∨ (2 = 0 ∧ y = 6) ∨ (2 = 1 ∧ y = 2) ∨ (2 = 1 ∧ y = 4) ∨
        (2 = 2 ∧ y = 3) ∨ (2 = 3 ∧ y = 5) ∨ (2 = 4 ∧ y = 5) ∨ (2 = 6 ∧ y = 5) ∨
        (2 = 6 ∧ y = 3) ∨ (2 = 5 ∧ y = 7) at h
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ |
        ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      all_goals first | exact rfl | exact absurd h0 (by decide)
    have hne : ∀ {a b : Fin 8}, PrecPath (precRel exampleInstance) a b → a = 2 → b ≠ 6 := by
      intro a b pt ha
      cases pt with
      | @single x y h =>
        subst ha
        have hy := h2out h
        subst hy
        decide
      | @cons x y z h pt' =>
        subst ha
        have hy := h2out h
        subst hy
        intro hz
        subst hz
        exact absurd (exampleRank_lt pt') (by decide)
    exact hne path rfl rfl
  let I₁₂ : RCPSPTOUInstance (Fin 2) (Fin 1) := {
    horizon := 12, energyCost := exampleCosts, energyRes := 0, cap := fun _ ↦ 1,
    energyRes_cap := rfl, procTime := fun _ ↦ 2, procTime_pos := fun _ ↦ by decide,
    req := fun j _ ↦ if j = 0 then 1 else 0, prec := {(0, 1)}, diagram := exampleDiagram
  }
  have h12_acy : IsAcyclicPrec (precRel I₁₂) := by
    intro u ⟨path⟩
    have hlt : ∀ {a b : Fin 2}, PrecPath (precRel I₁₂) a b → a < b := by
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
  have h12_md : minDist (precRel I₁₂) I₁₂.procTime 0 1 = (2 : WithTop ℕ) := by
    have hp : precRel I₁₂ 0 1 := by rw [precRel_iff]; rfl
    refine minDist_eq_proc_of_no_mid I₁₂.procTime hp fun pt ↦ ?_
    cases pt with
    | single _ => rfl
    | @cons _ w _ h rest =>
      rw [precRel_iff] at h
      change (0, w) = (0, 1) at h
      have hw : w = 1 := (Prod.mk.inj h).2
      subst hw
      exact False.elim (h12_acy 1 ⟨rest⟩)
  let σ₁₂ : Fin 2 → ℕ := ![3, 5]
  let p₁₂ : StatePath exampleDiagram .off 0 .off 12 :=
    (((examplePath8.cons (s₃ := .off) 1 exampleDiagram_transTime.1).cons
      (s₃ := .off) 1 exampleDiagram_transTime.1).cons
        (s₃ := .off) 1 exampleDiagram_transTime.1).cons
          (s₃ := .off) 1 exampleDiagram_transTime.1
  have h12_rcpsp : IsRCPSPFeasible I₁₂ σ₁₂ := by
    refine ⟨fun j ↦ by fin_cases j <;> decide, fun u v huv ↦ ?_, fun k i _ ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · fin_cases k; exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (by decide)
  have h12_full : IsFullFeasible I₁₂ σ₁₂ p₁₂ := by
    refine ⟨h12_rcpsp, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun j hj i hi ↦ ?_⟩
    fin_cases j
    · rw [Finset.mem_Icc] at hi; obtain ⟨hi1, hi2⟩ : 4 ≤ i ∧ i ≤ 5 := hi
      rw [StatePath.isProcInterval_iff]; interval_cases i <;> exact ⟨by decide, by decide,
        by decide⟩
    · exact absurd ((mem_energyTasks_iff I₁₂).mp hj) (by decide)
  refine ⟨⟨h01, h10⟩, ⟨x, z, hm, h2non, h6en, h26⟩, I₁₂, rfl, rfl, rfl,
    (mem_energyTasks_iff I₁₂).mpr (by decide), (mem_nonEnergyTasks_iff I₁₂).mpr (by decide),
    ⟨σ₁₂, p₁₂, h12_full⟩, h12_md, ?_, ?_, ?_⟩
  · rw [masterSuccTimeFinset_def]; decide
  · change (10 : ℕ) ∉ Finset.Icc (12 - 2 + 1) 12; decide
  · intro σ _ hfull h9
    have hpr : σ 0 + I₁₂.procTime 0 ≤ σ 1 := hfull.1.prec_le rfl
    have hh := hfull.1.within_horizon 1
    have hp0 : I₁₂.procTime 0 = 2 := rfl
    have hp1 : I₁₂.procTime 1 = 2 := rfl
    have hh12 : I₁₂.horizon = 12 := rfl
    omega

/-- **Erratum 3 (`main_arxiv.tex:802`, `\eqref{eq:cp-capacity}`)**: the literal printed CP
subproblem capacity sums only over energy-intensive tasks `j ∈ \mathcal{J}` rather than all tasks
`j ∈ \mathcal{T}`. On a 3-task, 2-resource instance (`j₀ ∈ \mathcal{J}`, `j₁, j₂ ∉ \mathcal{J}`),
overlapping `j₁` and `j₂` violates `R₁` capacity `4 > 2` (failing repaired
`IsLBBDSubproblemFeasible` and `IsRCPSPFeasible`) yet satisfies every literal printed subproblem
constraint. -/
theorem erratum_subproblem_cp_capacity :
    ∃ (I : RCPSPTOUInstance (Fin 3) (Fin 2)) (x : Fin 3 → ℕ → ℝ) (σ : Fin 3 → ℕ),
      (energyTasksFinset I).Nonempty ∧
      (∃ z : ℕ → ℕ → ℝ, IsLBBDMasterFeasible I x z) ∧
      (∀ k : Fin 2, ∀ i ∈ horizonSet I.horizon,
        ∑ j ∈ (activeTasksAt I σ i).filter (fun j ↦ j ∈ energyTasksFinset I),
          I.req j k ≤ I.cap k) ∧
      (∀ u v : Fin 3, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
      (∀ j ∈ nonEnergyTasks I, σ j + I.procTime j ≤ I.horizon) ∧
      (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 → σ j + 1 = i) ∧
      ¬ IsLBBDSubproblemFeasible I x σ ∧
      ¬ IsRCPSPFeasible I σ := by
  let I : RCPSPTOUInstance (Fin 3) (Fin 2) := {
    horizon := 7, energyCost := exampleCosts, energyRes := 0, cap := ![1, 2],
    energyRes_cap := rfl, procTime := ![1, 2, 2], procTime_pos := fun j ↦ by fin_cases j <;> decide,
    req := fun j k ↦ if j = 0 then (if k = 0 then 1 else 0) else (if k = 0 then 0 else 2),
    prec := ∅, diagram := exampleDiagram
  }
  let x : Fin 3 → ℕ → ℝ := fun j i ↦ if j = 0 ∧ i = 4 then 1 else 0
  let σ : Fin 3 → ℕ := ![3, 0, 0]
  let p₇ : StatePath exampleDiagram .off 0 .off 7 :=
    examplePath6.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  have hnoPrec : ∀ a b : Fin 3, minDist (precRel I) I.procTime a b = ⊤ := fun a b ↦
    (minDist_eq_top_iff _ _ _ _).mpr fun ⟨pt⟩ ↦ by
      cases pt with | single h => exact h | cons h _ => exact h
  have hred : IsEnergyReducedFeasible I σ p₇ := by
    refine ⟨fun j _ ↦ ?_,
      fun _ _ _ _ _ hmd ↦ absurd ((hnoPrec _ _).symm.trans hmd) WithTop.top_ne_coe,
      fun _ _ _ _ hmd ↦ absurd ((hnoPrec _ _).symm.trans hmd) WithTop.top_ne_coe,
      fun _ _ _ _ hmd ↦ absurd ((hnoPrec _ _).symm.trans hmd) WithTop.top_ne_coe,
      fun _ _ ↦ (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (by decide),
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun j hj i hi ↦ ?_⟩
    · fin_cases j <;> decide
    · fin_cases j
      · have hi4 : i = 4 := by
          rw [Finset.mem_Icc] at hi; change 3 + 1 ≤ i ∧ i ≤ 3 + 1 at hi; omega
        subst hi4; rw [StatePath.isProcInterval_iff]; exact ⟨by decide, by decide, by decide⟩
      · exact absurd ((mem_energyTasks_iff I).mp hj) (by decide)
      · exact absurd ((mem_energyTasks_iff I).mp hj) (by decide)
  obtain ⟨x', z, hm', hagree', _⟩ := isLBBDMasterFeasible_of_isEnergyReducedFeasible I
    (by decide) diagram_out_off_proc diagram_in_off_proc hred
  have hm : IsLBBDMasterFeasible I x z := (isLBBDMasterFeasible_congr_on_energy fun j hj i hi ↦ by
    have hj0 : j = 0 := by
      rw [mem_energyTasksFinset] at hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)
    subst hj0
    by_cases hi4 : i = 4
    · subst hi4; simp [x, (hagree' 0 hj 4 hi).mpr rfl]
    · have hx0 : x' 0 i = 0 :=
        (hm'.1 0 hj i hi).eq_zero_of_ne_one fun h1 ↦ hi4 ((hagree' 0 hj i hi).mp h1)
      simp [x, hi4, hx0]).mp hm'
  refine ⟨I, x, σ, ⟨0, (mem_energyTasksFinset I).mpr (by decide)⟩, ⟨z, hm⟩,
    ?_, fun _ _ h ↦ False.elim h, ?_, ?_, ?_, ?_⟩
  · intro k i hi
    rw [mem_horizonSet] at hi
    change 1 ≤ i ∧ i ≤ 7 at hi
    obtain ⟨hi1, hi2⟩ := hi
    fin_cases k <;> interval_cases i <;> decide
  · intro j hj
    rw [mem_nonEnergyTasks_iff] at hj
    fin_cases j
    · exact absurd hj (by decide)
    · decide
    · decide
  · intro j hj i _ hx1
    rw [mem_energyTasksFinset] at hj
    fin_cases j
    · dsimp only [x] at hx1
      split_ifs at hx1 with h
      · exact h.2.symm
      · norm_num at hx1
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · intro hsub
    have hcap : ∑ j ∈ activeTasksAt I σ 1, I.req j 1 ≤ I.cap 1 :=
      hsub.1 1 1 (mem_horizonSet.mpr ⟨by decide, by decide⟩)
    exact absurd hcap (by decide)
  · intro hrcpsp
    have hcap : ∑ j ∈ activeTasksAt I σ 1, I.req j 1 ≤ I.cap 1 :=
      hrcpsp.cap_le 1 (mem_horizonSet.mpr ⟨by decide, by decide⟩)
    exact absurd hcap (by decide)

/-- **Erratum 4 (`main_arxiv.tex:921`, Proposition 3, `\eqref{eq:benders-minimal-makespan-1}`)**:
Proposition 3's cut `∑ t x_{jt} + MD(j, s) + p_s ≤ q` omits the `- 1` conversion from 1-indexed
starts `x_{jt}`. On `exampleInstance`, `(x, z)` from `example_lbbd_witness` with optimal makespan
`q = 12` satisfies repaired `IsLBBDMasterOptFeasible exampleInstance x z 12`, yet fails the
literal printed cut for `j = 5` (`j₆`) and `s = 7` (`j₈`) (`9 + 2 + 2 = 13 > 12`). Note that v2's
Corollary 1 (`\eqref{eq:benders-minimal-makespan-2}` at `main_arxiv.tex:942`) is valid because
`MD^*(j)` omits `+ p_s` (and `p_s ≥ 1` absorbs the `+1` index offset). -/
theorem erratum_benders_minimal_makespan :
    ∃ (x : Fin 8 → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterOptFeasible exampleInstance x z 12 ∧
      makespan exampleInstance exampleSchedule = 12 ∧
      minDist (precRel exampleInstance) exampleInstance.procTime 5 7 = (2 : WithTop ℕ) ∧
      ¬ ((∑ t ∈ Finset.Icc 1 exampleInstance.horizon, (t : ℝ) * x 5 t) +
          (2 : ℝ) + (exampleInstance.procTime 7 : ℝ) ≤ 12) := by
  obtain ⟨x, z, hm, hm_opt, hsub, _, _, _⟩ := example_lbbd_witness
  have hmd : minDist (precRel exampleInstance) exampleInstance.procTime 5 7 = (2 : WithTop ℕ) := by
    have hp : precRel exampleInstance 5 7 := by
      rw [precRel_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, rfl⟩))))))))
    refine minDist_eq_proc_of_no_mid _ hp fun pt ↦ ?_
    cases pt with
    | single _ => rfl
    | @cons _ w _ h rest =>
      have h1 := exampleRank_edge h
      have h2 := exampleRank_lt rest
      have hr5 : exampleRankMap 5 = 4 := rfl
      have hr7 : exampleRankMap 7 = 5 := rfl
      omega
  have h5F : (5 : Fin 8) ∈ energyTasksFinset exampleInstance := by
    rw [mem_energyTasksFinset]; decide
  have hmem9 : (9 : ℕ) ∈ Finset.Icc 1 exampleInstance.horizon :=
    Finset.mem_Icc.mpr ⟨by decide, by decide⟩
  have hx5 : x 5 9 = 1 := by
    obtain ⟨s₀, ⟨hs₀_mem, hx0⟩, _⟩ := exists_unique_binary_one_Icc (hm.1 5 h5F) (hm.2.2.2.1 5 h5F)
    have h9 : exampleSchedule 5 + 1 = 9 := rfl
    have heq : exampleSchedule 5 + 1 = s₀ := hsub.2.2.2 5 h5F s₀ hs₀_mem hx0
    rw [h9] at heq
    exact heq ▸ hx0
  have heval5 : ∑ t ∈ Finset.Icc 1 exampleInstance.horizon, (t : ℝ) * x 5 t = 9 := by
    rw [Finset.sum_eq_single 9]
    · rw [hx5, mul_one]; norm_num
    · intro t ht hne
      have hx0 : x 5 t = 0 := (hm.1 5 h5F t ht).eq_zero_of_ne_one fun h1 ↦ by
        obtain ⟨u, _, hu⟩ := exists_unique_binary_one_Icc (hm.1 5 h5F) (hm.2.2.2.1 5 h5F)
        exact hne ((hu t ⟨ht, h1⟩).trans (hu 9 ⟨hmem9, hx5⟩).symm)
      rw [hx0, mul_zero]
    · intro hnot; exact absurd hmem9 hnot
  refine ⟨x, z, hm_opt, makespan_example, hmd, ?_⟩
  rw [heval5]
  have hp7 : (exampleInstance.procTime 7 : ℝ) = 2 := by
    have hp : exampleInstance.procTime 7 = 2 := rfl
    rw [hp]; norm_num
  rw [hp7]
  norm_num

/-- **Erratum 5 (`Online_supplement.tex:553, 556`, Appendix G monolithic FJSP MILP)**: in
`arXiv:2601.06542v2`, `\eqref{eq:fjsp_all_operations_scheduled}` (`Online_supplement.tex:552`)
sums over `k ∈ \mathcal{M}_j`, while two discrepancies remain:
1. `\eqref{eq:fjsp_precedences}` (`Online_supplement.tex:553`) omits factor `t` in the first sum,
   rendering a valid 2-operation chain unsatisfiable
   (`exists_fjsp_unweighted_precedence_counterexample`).
2. `\eqref{eq:fjsp_machine_states}` (`Online_supplement.tex:556`) uses upper bound `t + 1` in both
   sums; on a concrete 2-operation, 2-machine FJSP-TOU solution `(xMono, zClean)` (satisfying
   repaired `IsFJSPTimeIndexedMonolithicFeasible` with binary `zClean` everywhere), at `t = 3`
   both `xMono 0 0 4 = 1` and the interval-3 covering transitions give LHS `≥ 2 ≠ 1`. -/
theorem erratum_fjsp_appendix_g :
    (∃ (I : FJSPInstance (Fin 2) (Fin 1)) (mach : Fin 2 → Fin 1) (start : Fin 2 → ℕ),
      IsFJSPScheduleFeasible I mach start ∧
      (∃ (x : Fin 2 → Fin 1 → ℕ → ℝ) (cmax : ℝ),
        IsFJSPTimeIndexedFeasible I x cmax ∧ cmax ≤ (I.horizon : ℝ) + 1) ∧
      ¬ ∃ x : Fin 2 → Fin 1 → ℕ → ℝ,
        (∀ j : Fin 2, ∀ k ∈ I.eligible j, ∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (x j k t)) ∧
        (∀ j : Fin 2, ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, x j k t = 1) ∧
        ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 0,
            ((t : ℝ) + (I.procTime 0 k : ℝ)) * x 0 k t ≤
          ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 1, x 1 k t) ∧
    (∃ (I : FJSPInstance (Fin 2) (Fin 2)) (xMono : Fin 2 → Fin 2 → ℕ → ℝ)
      (zMono : ℕ → ℕ → ℝ),
      4 ≤ I.horizon ∧
      I.energyOps.Nonempty ∧
      (∀ j ∈ I.energyOps, I.eligible j = {I.energyMach}) ∧
      (∀ j : Fin 2, ∀ k ∈ I.eligible j, ∀ t ∈ Finset.Icc 1 I.horizon,
        IsBinary (xMono j k t)) ∧
      (∃ (mach : Fin 2 → Fin 2) (start : Fin 2 → ℕ)
        (p : StatePath exampleDiagram .off 0 .off I.horizon),
        IsFJSPFullFeasible I exampleDiagram mach start p) ∧
      IsFJSPTimeIndexedMonolithicFeasible I exampleDiagram exampleCosts xMono zMono 8 ∧
      (∀ l m : ℕ, IsBinary (zMono l m)) ∧
      (∑ j ∈ energyTasksFinset (fjspMasterInstance I exampleDiagram exampleCosts),
          ∑ t' ∈ Finset.Icc (max 1 (3 - I.procTime j I.energyMach + 1)) 4,
            xMono j I.energyMach t') +
        ∑ l ∈ Finset.Icc 1 4, ∑ m ∈ Finset.Icc 4 (I.horizon + 1), zMono l m ≠ 1) := by
  refine ⟨exists_fjsp_unweighted_precedence_counterexample, ?_⟩
  let I := fjspErrataInst
  let mach : Fin 2 → Fin 2 := ![0, 1]
  let start : Fin 2 → ℕ := ![3, 5]
  let p : StatePath exampleDiagram .off 0 .off 8 := examplePath8
  have hfull := fjspErrata_fullFeasible
  have hEligEnergy := fjspErrata_eligEnergy
  have hacy : IsAcyclicPrec (precRel (fjspMasterInstance I exampleDiagram exampleCosts)) :=
    isAcyclicPrec_fjspMaster_singleton 0 1 rfl (by decide)
  obtain ⟨zMono, hMonoRaw, _, _⟩ :=
    timeIndexedMonolithic_of_isFJSPFullFeasible I exampleDiagram exampleCosts
      hacy (by decide) diagram_out_off_proc diagram_in_off_proc hEligEnergy hfull
  have hMake : fjspMakespan I mach start = 7 := by rw [fjspMakespan_apply]; decide
  let xMono : Fin 2 → Fin 2 → ℕ → ℝ := fun j k t ↦ if k = mach j ∧ t = start j + 1 then 1 else 0
  have hMono : IsFJSPTimeIndexedMonolithicFeasible I exampleDiagram exampleCosts
      xMono zMono 8 := by
    rwa [hMake, show ((7 : ℕ) : ℝ) + 1 = 8 by norm_num] at hMonoRaw
  let zClean : ℕ → ℕ → ℝ := fun l m ↦ if 1 ≤ l ∧ l ≤ I.horizon ∧ l + 1 ≤ m ∧ m ≤ I.horizon + 1
    then zMono l m else 0
  have hzClean_bin : ∀ l m : ℕ, IsBinary (zClean l m) := fun l m ↦ by
    dsimp only [zClean]
    split_ifs with h
    · exact hMono.2.1 l (Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩) m (Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩)
    · exact Optimization.isBinary_zero
  have hzClean_eq : ∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      zClean l m = zMono l m := fun l hl m hm ↦ by
    have hl' := Finset.mem_Icc.mp hl
    have hm' := Finset.mem_Icc.mp hm
    dsimp only [zClean]
    simp only [hl'.1, hl'.2, hm'.1, hm'.2, and_self, ↓reduceIte]
  have hMonoClean : IsFJSPTimeIndexedMonolithicFeasible I exampleDiagram exampleCosts
      xMono zClean 8 := by
    refine ⟨hMono.1, fun l _ m _ ↦ hzClean_bin l m, fun l hl m hm hz1 ↦ ?_, hMono.2.2.2.1, ?_⟩
    · rw [hzClean_eq l hl m hm] at hz1
      exact hMono.2.2.1 l hl m hm hz1
    · intro t ht
      have hcov := hMono.2.2.2.2 t ht
      have ht' := Finset.mem_Icc.mp ht
      have hcongr :
          (∑ l ∈ Finset.Icc 1 t, ∑ m ∈ Finset.Icc (t + 1) (I.horizon + 1), zClean l m) =
            ∑ l ∈ Finset.Icc 1 t, ∑ m ∈ Finset.Icc (t + 1) (I.horizon + 1), zMono l m := by
        refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦ ?_
        have hl' := Finset.mem_Icc.mp hl
        have hm' := Finset.mem_Icc.mp hm
        exact hzClean_eq l (Finset.mem_Icc.mpr ⟨hl'.1, hl'.2.trans ht'.2⟩) m
          (Finset.mem_Icc.mpr ⟨by omega, hm'.2⟩)
      rw [hcongr]
      exact hcov
  refine ⟨I, xMono, zClean, by decide, Set.singleton_nonempty 0, hEligEnergy, hMonoClean.1.1,
    ⟨mach, start, p, hfull⟩, hMonoClean, hzClean_bin, ?_⟩
  let M := fjspMasterInstance I exampleDiagram exampleCosts
  have hE : energyTasksFinset M = {0} := by
    ext j
    rw [mem_energyTasksFinset_fjspMasterInstance]
    fin_cases j <;> simp [I]
  have hcov3 := hMonoClean.2.2.2.2 3 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  have hzero3 : (∑ j ∈ energyTasksFinset M,
      ∑ t' ∈ Finset.Icc (max 1 (3 + 1 - I.procTime j I.energyMach)) 3,
        xMono j I.energyMach t') = 0 := by
    rw [hE, Finset.sum_singleton]
    refine Finset.sum_eq_zero fun t' ht' ↦ ?_
    have ht3 := (Finset.mem_Icc.mp ht').2
    dsimp only [xMono, mach, start]
    have hne : t' ≠ 4 := by omega
    simp [hne]
  have hz3_eq : ∑ l ∈ Finset.Icc 1 3, ∑ m ∈ Finset.Icc 4 (I.horizon + 1), zClean l m = 1 := by
    have hcov3' : (∑ j ∈ energyTasksFinset M,
        ∑ t' ∈ Finset.Icc (max 1 (3 + 1 - I.procTime j I.energyMach)) 3,
          xMono j I.energyMach t') +
        ∑ l ∈ Finset.Icc 1 3, ∑ m ∈ Finset.Icc (3 + 1) (I.horizon + 1), zClean l m = 1 := hcov3
    rw [hzero3, zero_add] at hcov3'
    exact hcov3'
  have hx_ge1 : (1 : ℝ) ≤ ∑ j ∈ energyTasksFinset M,
      ∑ t' ∈ Finset.Icc (max 1 (3 - I.procTime j I.energyMach + 1)) 4,
        xMono j I.energyMach t' := by
    rw [hE, Finset.sum_singleton]
    have hp0 : I.procTime 0 I.energyMach = 2 := rfl
    rw [hp0]
    have hmem4 : 4 ∈ Finset.Icc (max 1 (3 - 2 + 1)) 4 := Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩
    have h4eq : xMono 0 I.energyMach 4 = 1 := by dsimp only [xMono, I, mach, start]; simp
    have hsingle : xMono 0 I.energyMach 4 ≤
        ∑ t' ∈ Finset.Icc (max 1 (3 - 2 + 1)) 4, xMono 0 I.energyMach t' :=
      Finset.single_le_sum (fun t' _ ↦ by dsimp only [xMono]; split_ifs <;> norm_num) hmem4
    linarith
  have hz_ge1 :
      (1 : ℝ) ≤ ∑ l ∈ Finset.Icc 1 4, ∑ m ∈ Finset.Icc 4 (I.horizon + 1), zClean l m := by
    have hsub : Finset.Icc 1 3 ⊆ Finset.Icc 1 4 := Finset.Icc_subset_Icc_right (by decide)
    have hle : ∑ l ∈ Finset.Icc 1 3, ∑ m ∈ Finset.Icc 4 (I.horizon + 1), zClean l m ≤
        ∑ l ∈ Finset.Icc 1 4, ∑ m ∈ Finset.Icc 4 (I.horizon + 1), zClean l m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦
        Finset.sum_nonneg fun m _ ↦ (hzClean_bin l m).nonneg
    linarith
  linarith

/-- **Figures 4 & 5 positive verification (`images_sources/project_schedule_050.tex:123` via
`main_arxiv.tex:552`; `main_arxiv.tex:627`)**: verifies both illustrative figures in
`arXiv:2601.06542v2`:
1. In Figure 4, interval 11 executes `proc → off` (`P(proc, off) = 1`) at price `c_{11} = 3`, and
   the TikZ TEC bar at `images_sources/project_schedule_050.tex:123` prints `3`, so the printed bar
   list sums to `172 = TEC` matching `energyCost_example` and the Figure 4 caption.
2. In Figure 5, `cpMaxTransLen exampleInstance = 11`, the valid CP witness satisfies
   `IsMonolithicCPFeasible exampleInstance exampleSchedule exampleCPIntervals` with
   `exampleCPIntervals 3 1 = .present 0`, matching the label `\zeta_{3,1}` on the first transition
   interval `[0, 3]` at `main_arxiv.tex:627`. -/
theorem fig4_and_fig5_v2_verified :
    exampleStatePath.transAt 11 = (.proc, .off) ∧
    exampleCosts 11 * (exampleDiagram.transPowerNat .proc .off : ℝ) = 3 ∧
    ([0, 5, 10, 4, 24, 64, 28, 6, 8, 20, 3] : List ℝ).sum =
      exampleStatePath.energyCost exampleInstance.energyCost ∧
    exampleStatePath.energyCost exampleInstance.energyCost = 172 ∧
    cpMaxTransLen exampleInstance = 11 ∧
    IsMonolithicCPFeasible exampleInstance exampleSchedule exampleCPIntervals ∧
    exampleCPIntervals 3 1 = .present 0 := by
  refine ⟨by decide, ?_, ?_, energyCost_example,
    example_monolithic_cp_witness.1, example_monolithic_cp_witness.2.1, rfl⟩
  · have hc11 : exampleCosts 11 = 3 := rfl
    have hpow : exampleDiagram.transPowerNat .proc .off = 1 := rfl
    rw [hc11, hpow]; norm_num
  · rw [energyCost_example]; norm_num

private lemma exampleDiagram_seg03_energyCost_ge :
    ∀ (t₂ : ℕ) (q : StatePath exampleDiagram .off 0 .proc t₂),
      t₂ = 3 → q.startsOff → 15 ≤ q.energyCost exampleCosts
  | _, @StatePath.cons _ _ _ s₁ t₁ _ q₁ d₁ hd₁, ht₂, hstart => by
    have hle₁ := q₁.le_end
    have hd₁_pos := exampleDiagram.transTime_pos s₁ .proc d₁ hd₁
    cases s₁ with
    | off =>
      have hd₁_eq : d₁ = 2 := WithTop.coe_inj.mp (hd₁.symm.trans exampleDiagram_transTime.2.1)
      have ht₁_eq : t₁ = 1 := by omega
      match t₁, q₁ with
      | _, .nil _ _ => omega
      | _, @StatePath.cons _ _ _ s₀ t₀ _ q₀ d₀ hd₀ =>
        have hle₀ := q₀.le_end
        have hd₀_pos := exampleDiagram.transTime_pos s₀ .off d₀ hd₀
        have ht₀_eq : t₀ = 0 := by omega
        have hd₀_eq : d₀ = 1 := by omega
        have hs₀_eq : .off = s₀ := q₀.eq_start_of_le (by omega)
        subst hs₀_eq
        have hq₀0 : q₀.energyCost exampleCosts = 0 := by
          rw [StatePath.energyCost_eq_sum_intervals, Finset.Icc_eq_empty_of_lt (by omega),
            Finset.sum_empty]
        have htp_oo : exampleDiagram.transPowerNat .off .off = 0 := rfl
        have htp_op : exampleDiagram.transPowerNat .off .proc = 5 := rfl
        have hc2 : exampleCosts 2 = 1 := rfl
        have hc3 : exampleCosts 3 = 2 := rfl
        have hI1 : Finset.Icc (t₀ + 1) (t₀ + d₀) = {1} := by rw [ht₀_eq, hd₀_eq]; decide
        have hI2 : Finset.Icc (t₀ + d₀ + 1) (t₀ + d₀ + d₁) = {2, 3} := by
          rw [ht₀_eq, hd₀_eq, hd₁_eq]; decide
        repeat rw [StatePath.energyCost_cons]
        rw [hq₀0, htp_oo, htp_op, hI1, hI2, Finset.sum_singleton, Finset.sum_pair (by decide),
          hc2, hc3]
        norm_num
    | proc =>
      have hd₁_eq : d₁ = 1 := WithTop.coe_inj.mp (hd₁.symm.trans exampleDiagram_transTime.2.2.1)
      have ht₁_eq : t₁ = 2 := by omega
      have htr1 : q₁.transAt 1 = (.off, .off) := by
        have h := hstart.2
        rwa [StatePath.transAt_cons_of_le q₁ hd₁ (by omega)] at h
      match t₁, q₁ with
      | _, @StatePath.cons _ _ _ s₀ t₀ _ q₀ d₀ hd₀ =>
        have hle₀ := q₀.le_end
        have hd₀_pos := exampleDiagram.transTime_pos s₀ .proc d₀ hd₀
        by_cases ht₀ : t₀ = 0
        · have htr1' := StatePath.transAt_cons_of_mem (i := 1) q₀ hd₀ (by omega) (by omega)
          rw [htr1] at htr1'
          cases (Prod.ext_iff.mp htr1').2
        · have ht₀1 : t₀ = 1 := by omega
          have hd₀_eq : d₀ = 1 := by omega
          match s₀, t₀, q₀ with
          | _, _, .nil _ _ => omega
          | s'', _, @StatePath.cons _ _ _ s' t' _ q' d' hd' =>
            have hle' := q'.le_end
            have hd'_pos := exampleDiagram.transTime_pos s' s'' d' hd'
            have htr1' := StatePath.transAt_cons_of_mem (i := 1) q' hd' (by omega) (by omega)
            rw [StatePath.transAt_cons_of_le (q'.cons d' hd') hd₀ (by omega), htr1'] at htr1
            have hs'' : s'' = .off := (Prod.ext_iff.mp htr1).2
            subst hs''
            subst hd₀_eq
            have hcontra : ((1 : ℕ) : WithTop ℕ) = ((2 : ℕ) : WithTop ℕ) :=
              hd₀.symm.trans exampleDiagram_transTime.2.1
            cases hcontra
    | idle =>
      have hd₁_eq : d₁ = 1 :=
        WithTop.coe_inj.mp (hd₁.symm.trans exampleDiagram_transTime.2.2.2.2.1)
      have ht₁_eq : t₁ = 2 := by omega
      have htr1 : q₁.transAt 1 = (.off, .off) := by
        have h := hstart.2
        rwa [StatePath.transAt_cons_of_le q₁ hd₁ (by omega)] at h
      match t₁, q₁ with
      | _, @StatePath.cons _ _ _ s₀ t₀ _ q₀ d₀ hd₀ =>
        have hle₀ := q₀.le_end
        have hd₀_pos := exampleDiagram.transTime_pos s₀ .idle d₀ hd₀
        by_cases ht₀ : t₀ = 0
        · have htr1' := StatePath.transAt_cons_of_mem (i := 1) q₀ hd₀ (by omega) (by omega)
          rw [htr1] at htr1'
          cases (Prod.ext_iff.mp htr1').2
        · have ht₀1 : t₀ = 1 := by omega
          match s₀, t₀, q₀ with
          | _, _, .nil _ _ => omega
          | s'', _, @StatePath.cons _ _ _ s' t' _ q' d' hd' =>
            have hle' := q'.le_end
            have hd'_pos := exampleDiagram.transTime_pos s' s'' d' hd'
            have htr1' := StatePath.transAt_cons_of_mem (i := 1) q' hd' (by omega) (by omega)
            rw [StatePath.transAt_cons_of_le (q'.cons d' hd') hd₀ (by omega), htr1'] at htr1
            have hs'' : s'' = .off := (Prod.ext_iff.mp htr1).2
            subst hs''
            have htop : exampleDiagram.transTime .off .idle = ⊤ := rfl
            exact absurd hd₀ (by rw [htop]; exact WithTop.top_ne_coe)

/-- **Erratum 6 (`main_arxiv.tex:642`, Section 4 `c^{space}_l[i]` indexing)**: the printed
definition `c^{space}_l[i] = c^*(i, i + l)` for `i ∈ {1, ..., h - l + 1}` omits `i = 0` (used by
`\zeta_{3,1}` starting at `0` in Figure 5 and `\eqref{eq:freecp-startof}`, with optimal cost
`spacesSegCostReal exampleInstance 0 3 = 15` whereas `(1, 4)` starts in `.proc` rather than `.off`)
and exceeds horizon `h` at the upper endpoint `i = h - l + 1` (`11 + 6 = 17 > 16`). -/
theorem erratum_cp_cspace_indexing :
    IsMonolithicCPFeasible exampleInstance exampleSchedule exampleCPIntervals ∧
    exampleCPIntervals 3 1 = .present 0 ∧
    0 ∉ Finset.Icc 1 (exampleInstance.horizon - 3 + 1) ∧
    exampleCPIntervals 6 1 = .present 10 ∧
    10 + 6 ≤ exampleInstance.horizon ∧
    exampleInstance.horizon < (exampleInstance.horizon - 6 + 1) + 6 ∧
    spacesStateAt exampleInstance.horizon 1 = .proc ∧
    spacesSegCostReal exampleInstance 0 3 = 15 := by
  have hcp := example_monolithic_cp_witness.2.1
  let p0 : StatePath exampleDiagram .off 0 .off 1 :=
    (StatePath.nil (D := exampleDiagram) .off 0).cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let seg03 : StatePath exampleDiagram .off 0 .proc 3 :=
    p0.cons (s₃ := .proc) 2 exampleDiagram_transTime.2.1
  have h0_off : spacesStateAt exampleInstance.horizon 0 = .off := rfl
  have h3_proc : spacesStateAt exampleInstance.horizon 3 = .proc := by
    rw [spacesStateAt_def]; decide
  let seg03c : StatePath exampleDiagram (spacesStateAt exampleInstance.horizon 0) 0
      (spacesStateAt exampleInstance.horizon 3) 3 :=
    statePathCast h0_off.symm h3_proc.symm seg03
  have hadm03 : SpacesSegAdmissible exampleDiagram exampleInstance.horizon 0 3 seg03c := by
    refine ⟨fun _ ↦ ?_, fun h3 ↦ by have hh : exampleInstance.horizon = 16 := rfl; omega⟩
    rw [statePathCast_startsOff, StatePath.startsOff_iff]
    exact ⟨by decide, by decide⟩
  have hle15 : spacesSegCostReal exampleInstance 0 3 ≤ 15 := by
    have h := (spacesSegCostReal_le_energyCost exampleInstance seg03c hadm03).trans_eq
      (statePathCast_energyCost _ _ _ _)
    have hcost03 : seg03.energyCost exampleInstance.energyCost = 15 := by
      have hc : exampleInstance.energyCost = exampleCosts := rfl
      have htp_oo : exampleDiagram.transPowerNat .off .off = 0 := rfl
      have htp_op : exampleDiagram.transPowerNat .off .proc = 5 := rfl
      have hc2 : exampleCosts 2 = 1 := rfl
      have hc3 : exampleCosts 3 = 2 := rfl
      have hI1 : Finset.Icc (0 + 1) (0 + 1) = {1} := by decide
      have hI2 : Finset.Icc (0 + 1 + 1) (0 + 1 + 2) = {2, 3} := by decide
      rw [hc]
      dsimp only [seg03, p0]
      repeat rw [StatePath.energyCost_cons]
      rw [StatePath.energyCost_nil, htp_oo, htp_op, hI1, hI2,
        Finset.sum_singleton, Finset.sum_pair (by decide), hc2, hc3]
      norm_num
    exact h.trans_eq hcost03
  obtain ⟨_, q, hq_adm, hq_cost, _⟩ := exists_spacesSeg_eq_cost exampleInstance ⟨seg03c, hadm03⟩
  have hstart : q.startsOff := hq_adm.1 rfl
  have h15_le : 15 ≤ spacesSegCostReal exampleInstance 0 3 := by
    rw [← hq_cost]
    let qc : StatePath exampleDiagram .off 0 .proc 3 := statePathCast h0_off h3_proc q
    have hq_eq : q.energyCost exampleInstance.energyCost = qc.energyCost exampleCosts :=
      (statePathCast_energyCost exampleCosts h0_off h3_proc q).symm
    have hqc_start : qc.startsOff := (statePathCast_startsOff h0_off h3_proc q).mpr hstart
    rw [hq_eq]
    exact exampleDiagram_seg03_energyCost_ge 3 qc rfl hqc_start
  refine ⟨hcp, rfl, by decide, rfl, by decide, ?_, ?_, le_antisymm hle15 h15_le⟩
  · have hh : exampleInstance.horizon = 16 := rfl
    rw [hh]; decide
  · rw [spacesStateAt_def]; decide

/-- **Erratum 7 (`Online_supplement.tex:551, 557`, Appendix G, `\eqref{eq:fjsp_cmax}`)**: in
`arXiv:2601.06542v2`, `\eqref{eq:fjsp_eliminate_impossible_times}` (`Online_supplement.tex:555`)
uses `StartTime ∪ EndTime_j`, while `\eqref{eq:fjsp_cmax}` (`Online_supplement.tex:557`) writes
`(t + p_j^k) x_{jt}^k ≤ C_{\max}` with 1-indexed `t = start j + 1`, forcing
`C_{\max} ≥ fjspMakespan + 1` (`8 > 7` on the 2-operation, 2-machine witness, excluding
`cmax = fjspMakespan`). -/
theorem erratum_fjsp_cmax_shift :
    ∃ (I : FJSPInstance (Fin 2) (Fin 2)) (mach : Fin 2 → Fin 2) (start : Fin 2 → ℕ)
      (p : StatePath exampleDiagram .off 0 .off I.horizon)
      (x : Fin 2 → Fin 2 → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      I.energyOps.Nonempty ∧
      (∀ j ∈ I.energyOps, I.eligible j = {I.energyMach}) ∧
      (∃ k : Fin 2, 1 < (I.eligible k).card) ∧
      IsFJSPFullFeasible I exampleDiagram mach start p ∧
      IsFJSPTimeIndexedMonolithicFeasible I exampleDiagram exampleCosts x z
        ((fjspMakespan I mach start : ℝ) + 1) ∧
      ∃ j : Fin 2, (fjspMakespan I mach start : ℝ) <
        ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j,
          ((t : ℝ) + (I.procTime j k : ℝ)) * x j k t := by
  let I := fjspErrataInst
  let mach : Fin 2 → Fin 2 := ![0, 1]
  let start : Fin 2 → ℕ := ![3, 5]
  let p : StatePath exampleDiagram .off 0 .off 8 := examplePath8
  have hFull := fjspErrata_fullFeasible
  have hElig := fjspErrata_eligEnergy
  have hacy : IsAcyclicPrec (precRel (fjspMasterInstance I exampleDiagram exampleCosts)) :=
    isAcyclicPrec_fjspMaster_singleton 0 1 rfl (by decide)
  obtain ⟨z, hMonoRaw, _, _⟩ := timeIndexedMonolithic_of_isFJSPFullFeasible I exampleDiagram
    exampleCosts hacy (by decide) diagram_out_off_proc diagram_in_off_proc hElig hFull
  have hMake : fjspMakespan I mach start = 7 := by rw [fjspMakespan_apply]; decide
  let x : Fin 2 → Fin 2 → ℕ → ℝ := fun j k t ↦ if k = mach j ∧ t = start j + 1 then 1 else 0
  refine ⟨I, mach, start, p, x, z, Set.singleton_nonempty 0, hElig, ⟨1, by decide⟩,
    hFull, hMonoRaw, 1, ?_⟩
  have hsum1 : ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 1,
      ((t : ℝ) + (I.procTime 1 k : ℝ)) * x 1 k t = 8 := by
    rw [Finset.sum_eq_single 6]
    · have hEl : I.eligible 1 = {0, 1} := rfl
      rw [hEl, Finset.sum_pair (by decide)]
      have hp10 : (I.procTime 1 0 : ℝ) = 3 := by
        have : I.procTime 1 0 = 3 := rfl; rw [this]; norm_num
      have hp11 : (I.procTime 1 1 : ℝ) = 2 := by
        have : I.procTime 1 1 = 2 := rfl; rw [this]; norm_num
      have hx10 : x 1 0 6 = 0 := by dsimp only [x, mach, start]; simp
      have hx11 : x 1 1 6 = 1 := by dsimp only [x, mach, start]; simp
      rw [hx10, hx11, hp11]; norm_num
    · intro t _ hne
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne' : ¬ (k = mach 1 ∧ t = start 1 + 1) := fun ⟨_, ht⟩ ↦
        hne (ht.trans (show start 1 + 1 = 6 from rfl))
      have hx0 : x 1 k t = 0 := by dsimp only [x]; simp [hne']
      rw [hx0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by decide, by decide⟩) hnot
  rw [hMake, hsum1]
  norm_num

/-- **Erratum 8 (`main_arxiv.tex:805, 1481, 1534`, 0-indexed start fixation to 1-indexed
`\hat{x}_{jt}`)**:
1. Section 5.1.2 `\eqref{eq:cp-fixed-ee}` (`main_arxiv.tex:805`; identically Section 7.1 at
   `main_arxiv.tex:1481`) fixes `\textsc{StartOf}(\xi_j) = t` for `1`-indexed `\hat{x}_{jt} = 1`
   instead of `σ_j + 1 = t`. On a feasible 2-task RCPSP-TOU instance (`horizon = 6`, `p = ![1, 2]`,
   `0 ≺ 1`, `exampleDiagram`), Master `(x, z)` fixes `x 0 4 = 1` and repaired
   `IsLBBDSubproblemFeasible` succeeds at `σ = ![3, 4]`, yet no `σ'` satisfies RCPSP bounds
   together with `σ' j = i` when `x j i = 1`.
2. Section 7.2 (`main_arxiv.tex:1534`) similarly writes `t_j = t` for 0-indexed disjunctive start
   `t_j` and 1-indexed `\hat{x}_{jt} = 1`, rendering the analogous 2-operation FJSP subproblem
   infeasible under `cmax ≤ I.horizon`. -/
theorem erratum_zero_indexed_fixation_cp_and_fjsp :
    (∃ (I : RCPSPTOUInstance (Fin 2) (Fin 1)) (σ : Fin 2 → ℕ)
      (p : StatePath I.diagram .off 0 .off I.horizon)
      (x : Fin 2 → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      (energyTasksFinset I).Nonempty ∧
      IsFullFeasible I σ p ∧ IsLBBDMasterFeasible I x z ∧
      IsLBBDSubproblemFeasible I x σ ∧
      ¬ ∃ σ' : Fin 2 → ℕ,
        (∀ j : Fin 2, σ' j + I.procTime j ≤ I.horizon) ∧
        (∀ u v : Fin 2, (u, v) ∈ I.prec → σ' u + I.procTime u ≤ σ' v) ∧
        ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 → σ' j = i) ∧
    (∃ (I : FJSPInstance (Fin 2) (Fin 1)) (mach : Fin 2 → Fin 1) (start : Fin 2 → ℕ)
      (p : StatePath exampleDiagram .off 0 .off I.horizon)
      (x : Fin 2 → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      I.energyOps.Nonempty ∧
      (∀ j ∈ I.energyOps, I.eligible j = {I.energyMach}) ∧
      IsFJSPFullFeasible I exampleDiagram mach start p ∧
      IsLBBDMasterFeasible (fjspMasterInstance I exampleDiagram exampleCosts) x z ∧
      IsFJSPLBBDSubFeasible I x mach start ∧
      ¬ ∃ (α : Fin 2 → Fin 1 → ℝ) (β : Fin 2 → Fin 2 → ℝ) (t : Fin 2 → ℝ) (cmax : ℝ),
        (∀ i : Fin 2, ∀ k ∈ I.eligible i, IsBinary (α i k)) ∧
        (∀ i : Fin 2, ∑ k ∈ I.eligible i, α i k = 1) ∧
        (∀ i j : Fin 2, IsBinary (β i j)) ∧
        (∀ i : Fin 2, 0 ≤ t i) ∧
        0 ≤ cmax ∧
        (∀ u v : Fin 2, (u, v) ∈ I.prec →
          t u + ∑ k ∈ I.eligible u, (I.procTime u k : ℝ) * α u k ≤ t v) ∧
        (∀ i j : Fin 2, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
          t j + (I.procTime j k : ℝ) -
            (I.horizon : ℝ) * (2 - α i k - α j k + β i j) ≤ t i) ∧
        (∀ i j : Fin 2, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
          t i + (I.procTime i k : ℝ) -
            (I.horizon : ℝ) * (3 - α i k - α j k - β i j) ≤ t j) ∧
        (∀ i : Fin 2, t i + ∑ k ∈ I.eligible i, (I.procTime i k : ℝ) * α i k ≤ cmax) ∧
        cmax ≤ (I.horizon : ℝ) ∧
        ∀ j ∈ I.energyOps, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 → t j = (i : ℝ)) := by
  refine ⟨?_, ?_⟩
  · let I : RCPSPTOUInstance (Fin 2) (Fin 1) := {
      horizon := 6, energyCost := exampleCosts, energyRes := 0, cap := fun _ ↦ 1,
      energyRes_cap := rfl, procTime := ![1, 2], procTime_pos := fun j ↦ by fin_cases j <;> decide,
      req := fun j _ ↦ if j = 0 then 1 else 0, prec := {(0, 1)}, diagram := exampleDiagram
    }
    let σ : Fin 2 → ℕ := ![3, 4]
    let p : StatePath exampleDiagram .off 0 .off 6 := examplePath6
    have hrcpsp : IsRCPSPFeasible I σ := by
      refine ⟨fun j ↦ by fin_cases j <;> decide, fun u v huv ↦ ?_, fun k i hi ↦ ?_⟩
      · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
      · fin_cases k
        rw [mem_horizonSet] at hi
        change 1 ≤ i ∧ i ≤ 6 at hi
        obtain ⟨hi1, hi2⟩ := hi
        interval_cases i <;> decide
    have hfull : IsFullFeasible I σ p := by
      refine ⟨hrcpsp, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun j hj i hi ↦ ?_⟩
      fin_cases j
      · rw [Finset.mem_Icc] at hi
        have hi4 : i = 4 := by change 3 + 1 ≤ i ∧ i ≤ 3 + 1 at hi; omega
        subst hi4; rw [StatePath.isProcInterval_iff]; exact ⟨by decide, by decide, by decide⟩
      · rw [mem_energyTasks_iff] at hj; exact absurd hj (by decide)
    have hacy : IsAcyclicPrec (precRel I) := by
      intro u ⟨path⟩
      have hlt : ∀ {a b : Fin 2}, PrecPath (precRel I) a b → a < b := fun pt ↦ by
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
    obtain ⟨x, z, hm, hx, _⟩ := isLBBDMasterFeasible_of_isFullFeasible I hacy (by decide)
      diagram_out_off_proc diagram_in_off_proc hfull
    have hsub : IsLBBDSubproblemFeasible I x σ :=
      isLBBDSubproblemFeasible_of_isRCPSPFeasible hfull.1 hx
    have h0E : (0 : Fin 2) ∈ energyTasksFinset I := by rw [mem_energyTasksFinset]; decide
    refine ⟨I, σ, p, x, z, ⟨0, h0E⟩, hfull, hm, hsub, ?_⟩
    rintro ⟨σ', hhor, hpr, hlit⟩
    have hmem4 : (4 : ℕ) ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ⟨by decide, by decide⟩
    have hx4 : x 0 4 = 1 := by
      obtain ⟨s₀, ⟨hs₀_mem, hx0⟩, _⟩ := exists_unique_binary_one_Icc (hm.1 0 h0E) (hm.2.2.2.1 0 h0E)
      have heq : σ 0 + 1 = s₀ := hsub.2.2.2 0 h0E s₀ hs₀_mem hx0
      have h4 : σ 0 + 1 = 4 := rfl
      rw [h4] at heq
      exact heq ▸ hx0
    have hσ0 : σ' 0 = 4 := hlit 0 h0E 4 hmem4 hx4
    have h01 := hpr 0 1 rfl
    have hh1 := hhor 1
    have hp0 : I.procTime 0 = 1 := rfl
    have hp1 : I.procTime 1 = 2 := rfl
    have hh6 : I.horizon = 6 := rfl
    omega
  · let I : FJSPInstance (Fin 2) (Fin 1) := {
      horizon := 6, energyMach := 0,
      eligible := fun _ ↦ {0},
      eligible_nonempty := fun _ ↦ ⟨0, Finset.mem_singleton_self _⟩,
      procTime := fun i _ ↦ if i = 0 then 1 else 2,
      procTime_pos := fun i _ _ ↦ by fin_cases i <;> decide,
      prec := {(0, 1)}, energyOps := {0}
    }
    let M := fjspMasterInstance I exampleDiagram exampleCosts
    let mach : Fin 2 → Fin 1 := fun _ ↦ 0
    let start : Fin 2 → ℕ := ![3, 4]
    let p : StatePath exampleDiagram .off 0 .off 6 := examplePath6
    have hSched : IsFJSPScheduleFeasible I mach start := by
      rw [isFJSPScheduleFeasible_iff]
      refine ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
        fun u v huv ↦ ?_, fun i j hij _ ↦ ?_⟩
      · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
        · exact absurd rfl hij
    have hFull : IsFJSPFullFeasible I exampleDiagram mach start p := by
      refine ⟨hSched, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := hj
      subst hj0
      refine ⟨rfl, fun i hi ↦ ?_⟩
      rw [Finset.mem_Icc] at hi
      have hi4 : i = 4 := by change 3 + 1 ≤ i ∧ i ≤ 3 + 1 at hi; omega
      subst hi4; rw [StatePath.isProcInterval_iff]; exact ⟨by decide, by decide, by decide⟩
    have hacy : IsAcyclicPrec (precRel M) :=
      isAcyclicPrec_fjspMaster_singleton 0 1 rfl (by decide)
    have hred := isEnergyReducedFeasible_of_isFJSPFullFeasible exampleCosts hacy (fun _ _ ↦ rfl)
      hFull
    obtain ⟨x, z, hm, hagree, _⟩ := isLBBDMasterFeasible_of_isEnergyReducedFeasible M (by decide)
      diagram_out_off_proc diagram_in_off_proc hred
    have hSub : IsFJSPLBBDSubFeasible I x mach start := by
      refine ⟨hSched, fun j hj ↦ ⟨rfl, fun i hi hx1 ↦ ?_⟩⟩
      have hj0 : j = 0 := hj
      subst hj0
      have h0F : (0 : Fin 2) ∈ energyTasksFinset M :=
        (mem_energyTasksFinset_fjspMasterInstance I exampleDiagram exampleCosts).mpr (by decide)
      exact ((hagree 0 h0F i hi).mp hx1).symm
    refine ⟨I, mach, start, p, x, z, Set.singleton_nonempty 0, (fun _ _ ↦ rfl),
      hFull, hm, hSub, ?_⟩
    rintro ⟨α, β, t, cmax, _, hα_sum, _, _, _, hpr, _, _, hmk, hcmax, hlit⟩
    have h0F : (0 : Fin 2) ∈ energyTasksFinset M :=
      (mem_energyTasksFinset_fjspMasterInstance I exampleDiagram exampleCosts).mpr (by decide)
    have hmem4 : (4 : ℕ) ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ⟨by decide, by decide⟩
    have hx4 : x 0 4 = 1 := (hagree 0 h0F 4 hmem4).mpr rfl
    have ht0 : t 0 = 4 := hlit 0 (by decide) 4 hmem4 hx4
    have hprec : t 0 + ∑ k ∈ I.eligible 0, (I.procTime 0 k : ℝ) * α 0 k ≤ t 1 :=
      hpr 0 1 rfl
    have hsum0 : ∑ k ∈ I.eligible 0, (I.procTime 0 k : ℝ) * α 0 k = 1 := by
      have hEl : I.eligible 0 = {0} := rfl
      have h1 : ∑ k ∈ I.eligible 0, α 0 k = 1 := hα_sum 0
      rw [hEl, Finset.sum_singleton] at h1 ⊢
      have hp0 : (I.procTime 0 0 : ℝ) = 1 := by
        have : I.procTime 0 0 = 1 := rfl; rw [this]; norm_num
      rw [hp0, one_mul, h1]
    have hmk1 : t 1 + ∑ k ∈ I.eligible 1, (I.procTime 1 k : ℝ) * α 1 k ≤ cmax :=
      hmk 1
    have hsum1 : ∑ k ∈ I.eligible 1, (I.procTime 1 k : ℝ) * α 1 k = 2 := by
      have hEl : I.eligible 1 = {0} := rfl
      have h1 : ∑ k ∈ I.eligible 1, α 1 k = 1 := hα_sum 1
      rw [hEl, Finset.sum_singleton] at h1 ⊢
      have hp1 : (I.procTime 1 0 : ℝ) = 2 := by
        have : I.procTime 1 0 = 2 := rfl; rw [this]; norm_num
      rw [hp1, h1, mul_one]
    have hh6 : (I.horizon : ℝ) = 6 := by
      have : I.horizon = 6 := rfl; rw [this]; norm_num
    linarith

private lemma energyTasksFinset_exampleInstance :
    energyTasksFinset exampleInstance = ({1, 5, 6} : Finset (Fin 8)) := by
  ext j
  rw [mem_energyTasksFinset]
  fin_cases j <;> decide

private lemma exists_z_gap_of_example_ilp {x : Fin 8 → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hm : IsMonolithicILPFeasible exampleInstance x xEnd z)
    (hbz : ∀ l m : ℕ, IsBinary (z l m))
    (hx : ∀ j : Fin 8, x j (exampleSchedule j + 1) = 1)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 exampleInstance.horizon)
    (hmiss : ∀ j ∈ ({1, 5, 6} : Finset (Fin 8)),
      exampleSchedule j + 1 ∉ Finset.Icc (max 1 (i + 1 - exampleInstance.procTime j)) i) :
    ∃ l ∈ Finset.Icc 1 i, ∃ m ∈ Finset.Icc (i + 1) (exampleInstance.horizon + 1), z l m = 1 := by
  have hx_zero : ∀ j : Fin 8, ∀ t' ∈ Finset.Icc 1 exampleInstance.horizon,
      t' ≠ exampleSchedule j + 1 → x j t' = 0 := by
    intro j t' ht' hne
    have hmem : exampleSchedule j + 1 ∈ Finset.Icc 1 exampleInstance.horizon := by
      fin_cases j <;> decide
    obtain ⟨u, _, hu⟩ := exists_unique_binary_one_Icc (hm.1 j) (hm.2.2.2.2.1 j)
    exact (hm.1 j t' ht').eq_zero_of_ne_one fun h1 ↦
      hne ((hu t' ⟨ht', h1⟩).trans (hu (exampleSchedule j + 1) ⟨hmem, hx j⟩).symm)
  have hx0 : ∑ j ∈ energyTasksFinset exampleInstance,
      ∑ t' ∈ Finset.Icc (max 1 (i + 1 - exampleInstance.procTime j)) i, x j t' = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
    rw [energyTasksFinset_exampleInstance] at hj
    have ht'_m := Finset.mem_Icc.mp ht'
    have hi_m := Finset.mem_Icc.mp hi
    have ht'H : t' ∈ Finset.Icc 1 exampleInstance.horizon :=
      Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans ht'_m.1, ht'_m.2.trans hi_m.2⟩
    exact hx_zero j t' ht'H fun heq ↦ hmiss j hj (heq ▸ ht')
  have hcov := hm.2.2.2.2.2.2.2.2.1 i hi
  rw [hx0, zero_add] at hcov
  by_contra hnone
  push Not at hnone
  have hz0 : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (exampleInstance.horizon + 1),
      z l m = 0 :=
    Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm' ↦
      (hbz l m).eq_zero_of_ne_one (hnone l hl m hm')
  linarith

/-- **Erratum 9 (`main_arxiv.tex:492`, Section 3 `\eqref{eq:ilp_machine_states}`)**: in
`arXiv:2601.06542v2`, `\eqref{eq:ilp_machine_states}` writes summand `x_{jt'}` under outer
quantifier `\forall t \in \mathcal{I}`, inner lower limit `t - p_j + 1`, and outer `z` sum
`\sum_{l=1}^t`, alongside unbound free index `i` in the upper limit `^i` and lower limit
`m = i + 1` (whereas the Master ILP copy at `main_arxiv.tex:782` writes `t` throughout). On
`exampleInstance` (`horizon = 16`, `energyTasksFinset = {1, 5, 6}`), there exists a feasible
optimal Section 3 monolithic ILP solution `(x, xEnd, z)` matching `exampleSchedule` with global
binary extensions, and for every such `(x, xEnd, z)` and every specialization `i₀ : ℕ` of the
free index `i`, some `t ∈ Finset.Icc 1 exampleInstance.horizon` violates the literal printed
`\eqref{eq:ilp_machine_states}` equality (`t = 16` gives LHS `≥ 2` for `i₀ ≤ 8`, and `t = 1`
gives LHS `≥ 3` for `9 ≤ i₀`). -/
theorem erratum_ilp_machine_states_free_index :
    (∃ (x : Fin 8 → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsMonolithicILPFeasible exampleInstance x xEnd z ∧
      (∀ j : Fin 8, ∀ t : ℕ, IsBinary (x j t)) ∧
      (∀ l m : ℕ, IsBinary (z l m)) ∧
      (∀ j : Fin 8, x j (exampleSchedule j + 1) = 1) ∧
      monolithicILPTEC exampleInstance x z ≤ 172 ∧
      monolithicILPCmax exampleInstance xEnd = 12) ∧
    (∀ (x : Fin 8 → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsMonolithicILPFeasible exampleInstance x xEnd z →
      (∀ j : Fin 8, ∀ t : ℕ, IsBinary (x j t)) →
      (∀ l m : ℕ, IsBinary (z l m)) →
      (∀ j : Fin 8, x j (exampleSchedule j + 1) = 1) →
      ∀ i₀ : ℕ, ∃ t ∈ Finset.Icc 1 exampleInstance.horizon,
        (∑ j ∈ energyTasksFinset exampleInstance,
            ∑ t' ∈ Finset.Icc (max 1 (t + 1 - exampleInstance.procTime j)) i₀, x j t') +
          ∑ l ∈ Finset.Icc 1 t,
            ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l m ≠ 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, xEnd, z₀, hm₀, hx₀, htec₀, hcmax₀⟩ := example_monolithic_ilp_witness
    let x : Fin 8 → ℕ → ℝ := fun j t ↦
      if t ∈ Finset.Icc 1 exampleInstance.horizon then x₀ j t else 0
    let z : ℕ → ℕ → ℝ := fun l m ↦
      if l ∈ Finset.Icc 1 exampleInstance.horizon ∧
          m ∈ Finset.Icc (l + 1) (exampleInstance.horizon + 1) then z₀ l m else 0
    have hx_eq : ∀ j : Fin 8, ∀ t ∈ Finset.Icc 1 exampleInstance.horizon, x j t = x₀ j t := by
      intro j t ht; dsimp only [x]; simp only [ht, ↓reduceIte]
    have hz_eq : ∀ l ∈ Finset.Icc 1 exampleInstance.horizon,
        ∀ m ∈ Finset.Icc (l + 1) (exampleInstance.horizon + 1), z l m = z₀ l m := by
      intro l hl m hm; dsimp only [z]; simp only [hl, hm, and_self, ↓reduceIte]
    have hbx : ∀ j : Fin 8, ∀ t : ℕ, IsBinary (x j t) := fun j t ↦ by
      dsimp only [x]
      split_ifs with h
      · exact hm₀.1 j t h
      · exact Optimization.isBinary_zero
    have hbz : ∀ l m : ℕ, IsBinary (z l m) := fun l m ↦ by
      dsimp only [z]
      split_ifs with h
      · exact hm₀.2.2.1 l h.1 m h.2
      · exact Optimization.isBinary_zero
    have hm : IsMonolithicILPFeasible exampleInstance x xEnd z := by
      refine ⟨fun j i hi ↦ by rw [hx_eq j i hi]; exact hm₀.1 j i hi, hm₀.2.1,
        fun l hl m hm' ↦ by rw [hz_eq l hl m hm']; exact hm₀.2.2.1 l hl m hm',
        fun l hl m hm' hz1 ↦ by
          rw [hz_eq l hl m hm'] at hz1; exact hm₀.2.2.2.1 l hl m hm' hz1,
        fun j ↦ by
          rw [Finset.sum_congr rfl fun i hi ↦ hx_eq j i hi]
          exact hm₀.2.2.2.2.1 j,
        hm₀.2.2.2.2.2.1,
        fun k i hi ↦ ?_, fun u v huv ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
      · have hcongr : (∑ j : Fin 8,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - exampleInstance.procTime j)) i,
              (exampleInstance.req j k : ℝ) * x j i') =
            ∑ j : Fin 8, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - exampleInstance.procTime j)) i,
              (exampleInstance.req j k : ℝ) * x₀ j i' := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i' hi' ↦ ?_
          have hm1 := Finset.mem_Icc.mp hi'
          have hi_m := Finset.mem_Icc.mp hi
          have hi'H : i' ∈ Finset.Icc 1 exampleInstance.horizon :=
            Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm1.1, hm1.2.trans hi_m.2⟩
          rw [hx_eq j i' hi'H]
        rw [hcongr]
        exact hm₀.2.2.2.2.2.2.1 k i hi
      · have hcongrV : (∑ t ∈ Finset.Icc 1 exampleInstance.horizon, ↑t * x v t) =
            ∑ t ∈ Finset.Icc 1 exampleInstance.horizon, ↑t * x₀ v t :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq v t ht]
        have hcongrU : (∑ t ∈ Finset.Icc 1 exampleInstance.horizon, ↑t * x u t) =
            ∑ t ∈ Finset.Icc 1 exampleInstance.horizon, ↑t * x₀ u t :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq u t ht]
        rw [hcongrV, hcongrU]
        exact hm₀.2.2.2.2.2.2.2.1 u v huv
      · have hxC : (∑ j ∈ energyTasksFinset exampleInstance,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - exampleInstance.procTime j)) i, x j i') =
            ∑ j ∈ energyTasksFinset exampleInstance,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - exampleInstance.procTime j)) i, x₀ j i' := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i' hi' ↦ ?_
          have hm1 := Finset.mem_Icc.mp hi'
          have hi_m := Finset.mem_Icc.mp hi
          exact hx_eq j i' (Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm1.1, hm1.2.trans hi_m.2⟩)
        have hzC : (∑ l ∈ Finset.Icc 1 i,
            ∑ m ∈ Finset.Icc (i + 1) (exampleInstance.horizon + 1), z l m) =
            ∑ l ∈ Finset.Icc 1 i,
              ∑ m ∈ Finset.Icc (i + 1) (exampleInstance.horizon + 1), z₀ l m := by
          refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm' ↦ ?_
          have hl_m := Finset.mem_Icc.mp hl
          have hi_m := Finset.mem_Icc.mp hi
          have hm_m := Finset.mem_Icc.mp hm'
          exact hz_eq l (Finset.mem_Icc.mpr ⟨hl_m.1, hl_m.2.trans hi_m.2⟩) m
            (Finset.mem_Icc.mpr ⟨by omega, hm_m.2⟩)
        rw [hxC, hzC]
        exact hm₀.2.2.2.2.2.2.2.2.1 i hi
      · have hcongr : ∑ i ∈ ilpStartTimeFinset exampleInstance ∪ ilpEndTimeFinset exampleInstance j,
            x j i =
            ∑ i ∈ ilpStartTimeFinset exampleInstance ∪ ilpEndTimeFinset exampleInstance j,
              x₀ j i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact hx_eq j i (Finset.union_subset (ilpStartTimeFinset_subset exampleInstance)
            (ilpEndTimeFinset_subset exampleInstance j) hi)
        rw [hcongr]
        exact hm₀.2.2.2.2.2.2.2.2.2.1 j hj
      · have hcongr : (∑ t ∈ Finset.Icc 1 exampleInstance.horizon, ↑t * x j t) =
            ∑ t ∈ Finset.Icc 1 exampleInstance.horizon, ↑t * x₀ j t :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq j t ht]
        rw [hcongr]
        exact hm₀.2.2.2.2.2.2.2.2.2.2 j
    have htec : monolithicILPTEC exampleInstance x z ≤ 172 := by
      rw [monolithicILPTEC_def, spacesTilingTEC_def]
      have hxC : (∑ j ∈ energyTasksFinset exampleInstance,
          ∑ i ∈ Finset.Icc 1 exampleInstance.horizon,
            jobEnergyCost exampleInstance j (i - 1) * x j i) =
          ∑ j ∈ energyTasksFinset exampleInstance,
            ∑ i ∈ Finset.Icc 1 exampleInstance.horizon,
              jobEnergyCost exampleInstance j (i - 1) * x₀ j i :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ by rw [hx_eq j i hi]
      have hzC : (∑ l ∈ Finset.Icc 1 exampleInstance.horizon,
          ∑ m ∈ Finset.Icc (l + 1) (exampleInstance.horizon + 1),
            spacesSegCostReal exampleInstance (l - 1) (m - 1) * z l m) =
          ∑ l ∈ Finset.Icc 1 exampleInstance.horizon,
            ∑ m ∈ Finset.Icc (l + 1) (exampleInstance.horizon + 1),
              spacesSegCostReal exampleInstance (l - 1) (m - 1) * z₀ l m :=
        Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm' ↦ by rw [hz_eq l hl m hm']
      rw [hxC, hzC]
      exact htec₀
    refine ⟨x, xEnd, z, hm, hbx, hbz, fun j ↦ ?_, htec, hcmax₀⟩
    have hmem : exampleSchedule j + 1 ∈ Finset.Icc 1 exampleInstance.horizon := by
      fin_cases j <;> decide
    rw [hx_eq j _ hmem]
    exact hx₀ j
  · intro x xEnd z hm hbx hbz hx i₀
    by_cases hi₀ : i₀ ≤ 8
    · have hi8 : (8 : ℕ) ∈ Finset.Icc 1 exampleInstance.horizon :=
        Finset.mem_Icc.mpr ⟨by decide, by decide⟩
      have hmiss8 : ∀ j ∈ ({1, 5, 6} : Finset (Fin 8)),
          exampleSchedule j + 1 ∉
            Finset.Icc (max 1 (8 + 1 - exampleInstance.procTime j)) 8 := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · decide
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · decide
          · rw [Finset.mem_singleton.mp hj]; decide
      obtain ⟨l₁, hl₁, m₁, hm₁, hz₁⟩ := exists_z_gap_of_example_ilp hm hbz hx hi8 hmiss8
      have hi11 : (11 : ℕ) ∈ Finset.Icc 1 exampleInstance.horizon :=
        Finset.mem_Icc.mpr ⟨by decide, by decide⟩
      have hmiss11 : ∀ j ∈ ({1, 5, 6} : Finset (Fin 8)),
          exampleSchedule j + 1 ∉
            Finset.Icc (max 1 (11 + 1 - exampleInstance.procTime j)) 11 := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · decide
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · decide
          · rw [Finset.mem_singleton.mp hj]; decide
      obtain ⟨l₂, hl₂, m₂, hm₂, hz₂⟩ := exists_z_gap_of_example_ilp hm hbz hx hi11 hmiss11
      have hne_pair : (l₁, m₁) ≠ (l₂, m₂) := by
        intro heq
        obtain ⟨hl_eq, hm_eq⟩ := Prod.mk.inj heq
        have hi9 : (9 : ℕ) ∈ Finset.Icc 1 exampleInstance.horizon :=
          Finset.mem_Icc.mpr ⟨by decide, by decide⟩
        have hcov9 := hm.2.2.2.2.2.2.2.2.1 9 hi9
        have hx9 : (1 : ℝ) ≤ ∑ j ∈ energyTasksFinset exampleInstance,
            ∑ t' ∈ Finset.Icc (max 1 (9 + 1 - exampleInstance.procTime j)) 9, x j t' := by
          have h5E : (5 : Fin 8) ∈ energyTasksFinset exampleInstance := by
            rw [energyTasksFinset_exampleInstance]; decide
          have h9mem : 9 ∈ Finset.Icc (max 1 (9 + 1 - exampleInstance.procTime 5)) 9 := by
            decide
          have hx59 : x 5 9 = 1 := hx 5
          have hle_inner : x 5 9 ≤
              ∑ t' ∈ Finset.Icc (max 1 (9 + 1 - exampleInstance.procTime 5)) 9, x 5 t' :=
            Finset.single_le_sum (fun t' _ ↦ (hbx 5 t').nonneg) h9mem
          have hle_outer :
              (∑ t' ∈ Finset.Icc (max 1 (9 + 1 - exampleInstance.procTime 5)) 9, x 5 t') ≤
              ∑ j ∈ energyTasksFinset exampleInstance,
                ∑ t' ∈ Finset.Icc (max 1 (9 + 1 - exampleInstance.procTime j)) 9, x j t' :=
            Finset.single_le_sum
              (f := fun j ↦
                ∑ t' ∈ Finset.Icc (max 1 (9 + 1 - exampleInstance.procTime j)) 9, x j t')
              (fun j _ ↦ Finset.sum_nonneg fun t' _ ↦ (hbx j t').nonneg) h5E
          linarith
        have hz9 : (1 : ℝ) ≤ ∑ l ∈ Finset.Icc 1 9,
            ∑ m ∈ Finset.Icc (9 + 1) (exampleInstance.horizon + 1), z l m := by
          have hl1_9 : l₁ ∈ Finset.Icc 1 9 :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl₁).1,
              (Finset.mem_Icc.mp hl₁).2.trans (by decide)⟩
          have hm1_9 : m₁ ∈ Finset.Icc (9 + 1) (exampleInstance.horizon + 1) := by
            rw [hm_eq]
            have hm2_m := Finset.mem_Icc.mp hm₂
            exact Finset.mem_Icc.mpr ⟨by omega, hm2_m.2⟩
          have hle_inner : z l₁ m₁ ≤
              ∑ m ∈ Finset.Icc (9 + 1) (exampleInstance.horizon + 1), z l₁ m :=
            Finset.single_le_sum (fun m _ ↦ (hbz l₁ m).nonneg) hm1_9
          have hle_outer :
              (∑ m ∈ Finset.Icc (9 + 1) (exampleInstance.horizon + 1), z l₁ m) ≤
              ∑ l ∈ Finset.Icc 1 9,
                ∑ m ∈ Finset.Icc (9 + 1) (exampleInstance.horizon + 1), z l m :=
            Finset.single_le_sum
              (fun l _ ↦ Finset.sum_nonneg fun m _ ↦ (hbz l m).nonneg) hl1_9
          linarith
        linarith
      refine ⟨16, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
      have hx16 : ∑ j ∈ energyTasksFinset exampleInstance,
          ∑ t' ∈ Finset.Icc (max 1 (16 + 1 - exampleInstance.procTime j)) i₀, x j t' = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [energyTasksFinset_exampleInstance] at hj
        have hp_le : exampleInstance.procTime j ≤ 2 := by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · decide
          · rcases Finset.mem_insert.mp hj with rfl | hj
            · decide
            · rw [Finset.mem_singleton.mp hj]; decide
        rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      have hl₁_16 : l₁ ∈ Finset.Icc 1 16 :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl₁).1, (Finset.mem_Icc.mp hl₁).2.trans (by decide)⟩
      have hl₂_16 : l₂ ∈ Finset.Icc 1 16 :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl₂).1, (Finset.mem_Icc.mp hl₂).2.trans (by decide)⟩
      have hm₁_16 : m₁ ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1) := by
        have hm1_m := Finset.mem_Icc.mp hm₁
        exact Finset.mem_Icc.mpr ⟨by omega, hm1_m.2⟩
      have hm₂_16 : m₂ ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1) := by
        have hm2_m := Finset.mem_Icc.mp hm₂
        exact Finset.mem_Icc.mpr ⟨by omega, hm2_m.2⟩
      have hz16 : (2 : ℝ) ≤ ∑ l ∈ Finset.Icc 1 16,
          ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l m := by
        by_cases hl_eq : l₁ = l₂
        · have hm_ne : m₁ ≠ m₂ := fun hm_eq ↦ hne_pair (Prod.ext hl_eq hm_eq)
          have hsub : ({m₁, m₂} : Finset ℕ) ⊆
              Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1) := by
            intro m hm'
            rcases Finset.mem_insert.mp hm' with rfl | hm''
            · exact hm₁_16
            · exact Finset.mem_singleton.mp hm'' ▸ hm₂_16
          have hle_inner : (2 : ℝ) ≤
              ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l₁ m := by
            have hz₂' : z l₁ m₂ = 1 := by rw [hl_eq]; exact hz₂
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun m _ _ ↦ (hbz l₁ m).nonneg
            rw [Finset.sum_pair hm_ne, hz₁, hz₂'] at hle
            linarith
          have hle_outer :
              (∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l₁ m) ≤
              ∑ l ∈ Finset.Icc 1 16,
                ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l m :=
            Finset.single_le_sum
              (fun l _ ↦ Finset.sum_nonneg fun m _ ↦ (hbz l m).nonneg) hl₁_16
          exact hle_inner.trans hle_outer
        · have hsub : ({l₁, l₂} : Finset ℕ) ⊆ Finset.Icc 1 16 := by
            intro l hl'
            rcases Finset.mem_insert.mp hl' with rfl | hl''
            · exact hl₁_16
            · exact Finset.mem_singleton.mp hl'' ▸ hl₂_16
          have hle1 : (1 : ℝ) ≤
              ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l₁ m := by
            have := Finset.single_le_sum (fun m _ ↦ (hbz l₁ m).nonneg) hm₁_16
            linarith
          have hle2 : (1 : ℝ) ≤
              ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l₂ m := by
            have := Finset.single_le_sum (fun m _ ↦ (hbz l₂ m).nonneg) hm₂_16
            linarith
          have hle_outer := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun l ↦ ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l m)
            hsub fun l _ _ ↦ Finset.sum_nonneg fun m _ ↦ (hbz l m).nonneg
          rw [Finset.sum_pair hl_eq] at hle_outer
          linarith
      rw [hx16, zero_add]
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) hz16)
    · have hi₀_ge : 9 ≤ i₀ := by omega
      refine ⟨1, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
      have hterm : ∀ j ∈ ({1, 5, 6} : Finset (Fin 8)),
          (1 : ℝ) ≤
            ∑ t' ∈ Finset.Icc (max 1 (1 + 1 - exampleInstance.procTime j)) i₀, x j t' := by
        intro j hj
        have hmem_s : exampleSchedule j + 1 ∈
            Finset.Icc (max 1 (1 + 1 - exampleInstance.procTime j)) i₀ := by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · rw [Finset.mem_Icc]
            exact ⟨by decide, by have : exampleSchedule 1 + 1 = 4 := rfl; omega⟩
          · rcases Finset.mem_insert.mp hj with rfl | hj
            · rw [Finset.mem_Icc]
              exact ⟨by decide, by have : exampleSchedule 5 + 1 = 9 := rfl; omega⟩
            · rw [Finset.mem_singleton.mp hj, Finset.mem_Icc]
              exact ⟨by decide, by have : exampleSchedule 6 + 1 = 5 := rfl; omega⟩
        have hle := Finset.single_le_sum (fun t' _ ↦ (hbx j t').nonneg) hmem_s
        linarith [hx j]
      have hx_ge3 : (3 : ℝ) ≤ ∑ j ∈ energyTasksFinset exampleInstance,
          ∑ t' ∈ Finset.Icc (max 1 (1 + 1 - exampleInstance.procTime j)) i₀, x j t' := by
        rw [energyTasksFinset_exampleInstance, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have h1 := hterm 1 (by decide)
        have h5 := hterm 5 (by decide)
        have h6 := hterm 6 (by decide)
        linarith
      have hz_nonneg : (0 : ℝ) ≤ ∑ l ∈ Finset.Icc 1 1,
          ∑ m ∈ Finset.Icc (i₀ + 1) (exampleInstance.horizon + 1), z l m :=
        Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun m _ ↦ (hbz l m).nonneg
      linarith

end Papers.arxiv_2601_06542
