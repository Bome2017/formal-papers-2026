module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.LBBDGeneralizations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix G Monolithic Time-Indexed FJSP MILP with Machine States & TOU

Formalization of the Appendix G time-indexed monolithic Flexible Job Shop MILP with
SPACES machine-state tiling and time-of-use (TOU) energy tariffs of Corentin Juvigny, Antonín Novák,
Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project Scheduling with Time-of-Use Energy
Tariffs and Machine States: A Logic-based Benders Decomposition Approach*, Appendix G,
`Online_supplement.tex`, `arXiv:2601.06542v2`):

1. **Monolithic Time-Indexed FJSP-TOU Model**:
   - `Papers.arxiv_2601_06542.IsFJSPTimeIndexedMonolithicFeasible`: combines the repaired
     time-indexed FJSP constraints (`IsFJSPTimeIndexedFeasible`) with binary SPACES transitions `z`,
     forbidden warm-up / shut-down windows `\eqref{eq:fjsp_eliminate_impossible_times}`, and the
     repaired machine-state horizon tiling `\eqref{eq:fjsp_machine_states}` (upper bound `t` rather
     than `t + 1`).
   - `Papers.arxiv_2601_06542.fjspTimeIndexedMonolithicTEC`: TEC incurred on `I.energyMach`.
2. **Exact Equivalence & Flexible Routing Witness**:
   - `Papers.arxiv_2601_06542.isFJSPFullFeasible_of_timeIndexedMonolithic`,
     `Papers.arxiv_2601_06542.timeIndexedMonolithic_of_isFJSPFullFeasible`, and
     `Papers.arxiv_2601_06542.isFJSPFullFeasible_iff_timeIndexedMonolithic`.
   - `Papers.arxiv_2601_06542.exists_fjsp_tou_witness_fin2`: concrete 2-operation, 2-machine
     flexible-routing witness simultaneously inhabiting `IsFJSPFullFeasible`,
     `IsFJSPTimeIndexedMonolithicFeasible`, `IsLBBDMasterFeasible`, `IsFJSPLBBDSubFeasible`, and
     `IsFJSPDisjunctiveFeasible`.

## Main declarations

- `Papers.arxiv_2601_06542.IsFJSPTimeIndexedMonolithicFeasible`
- `Papers.arxiv_2601_06542.fjspTimeIndexedMonolithicTEC`
- `Papers.arxiv_2601_06542.isFJSPFullFeasible_of_timeIndexedMonolithic`
- `Papers.arxiv_2601_06542.timeIndexedMonolithic_of_isFJSPFullFeasible`
- `Papers.arxiv_2601_06542.isFJSPFullFeasible_iff_timeIndexedMonolithic`
- `Papers.arxiv_2601_06542.exists_fjsp_tou_witness_fin2`

## Source correspondence

Corresponds to `Online_supplement.tex`, Appendix G
(`\label{app:FJSP_monolithic_ilp}`, lines 543–561, `\eqref{eq:fjsp_obj}`–`\eqref{eq:fjsp_cmax}`).

## Source formalization notes

In Appendix G (`Online_supplement.tex:551–557`, `arXiv:2601.06542v2`):
- `\eqref{eq:fjsp_obj}` (line 551) prints only `\min C_{\max}`, omitting the TOU/machine-state
  TEC objective on machine `k_0`; the equivalence theorems track `fjspTimeIndexedMonolithicTEC`
  alongside `cmax`.
- `\eqref{eq:fjsp_all_operations_scheduled}` (line 552) and
  `\eqref{eq:fjsp_eliminate_impossible_times}` (line 555) were corrected in `v2` to
  `k ∈ \mathcal{M}_j` and `EndTime_j`.
- `\eqref{eq:fjsp_precedences}` (line 553) still omits factor `t` in the first sum
  (`erratum_fjsp_appendix_g`).
- `\eqref{eq:fjsp_machine_states}` (line 556) still uses upper bound `t + 1` instead of `t` in both
  summations (`erratum_fjsp_appendix_g`).
- `\eqref{eq:fjsp_cmax}` (line 557) still writes 1-indexed `(t + p_j^k) x_{jt}^k ≤ C_{\max}` with
  `t = start j + 1`, shifting `C_{\max}` by `+1` relative to `fjspMakespan`
  (`fjspMakespan + 1 ≤ cmax ≤ h + 1`; `erratum_fjsp_cmax_shift`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary)

/-! ### Appendix G — Monolithic Time-Indexed FJSP MILP with Machine States & TOU -/

section AppendixGFJSP

variable {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]

/-- Feasibility predicate for the Appendix G monolithic time-indexed FJSP MILP with machine-state
tiling and TOU tariffs (repaired `\eqref{eq:fjsp_all_operations_scheduled}`–`\eqref{eq:fjsp_cmax}`):
1. `(x, cmax)` satisfies `IsFJSPTimeIndexedFeasible I x cmax` (with repaired factor `t` in
   `\eqref{eq:fjsp_precedences}`);
2. `z l m` is binary on `1 ≤ l < m ≤ I.horizon + 1` with finite SPACES cost whenever `z l m = 1`;
3. forbidden warm-up / shut-down intervals `\eqref{eq:fjsp_eliminate_impossible_times}` for
   `j ∈ energyTasksFinset (fjspMasterInstance I D c)` on machine `I.energyMach`;
4. repaired machine-state horizon tiling `\eqref{eq:fjsp_machine_states}` with upper bound `t`
   rather than `t + 1`. -/
def IsFJSPTimeIndexedMonolithicFeasible (I : FJSPInstance Op Mach) (D : TransitionDiagram)
    (c : ℕ → ℝ) (x : Op → Mach → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (cmax : ℝ) : Prop :=
  let M := fjspMasterInstance I D c
  IsFJSPTimeIndexedFeasible I x cmax ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1), IsBinary (z l m)) ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      z l m = 1 → spacesSegCost M (l - 1) (m - 1) ≠ ⊤) ∧
    (∀ j ∈ energyTasksFinset M,
      ∑ i ∈ ilpStartTimeFinset M ∪ ilpEndTimeFinset M j, x j I.energyMach i = 0) ∧
    ∀ t ∈ Finset.Icc 1 I.horizon,
      (∑ j ∈ energyTasksFinset M,
          ∑ t' ∈ Finset.Icc (max 1 (t + 1 - I.procTime j I.energyMach)) t, x j I.energyMach t') +
        ∑ l ∈ Finset.Icc 1 t, ∑ m ∈ Finset.Icc (t + 1) (I.horizon + 1), z l m = 1

lemma isFJSPTimeIndexedMonolithicFeasible_def (I : FJSPInstance Op Mach) (D : TransitionDiagram)
    (c : ℕ → ℝ) (x : Op → Mach → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (cmax : ℝ) :
    IsFJSPTimeIndexedMonolithicFeasible I D c x z cmax =
      (let M := fjspMasterInstance I D c
      IsFJSPTimeIndexedFeasible I x cmax ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost M (l - 1) (m - 1) ≠ ⊤) ∧
        (∀ j ∈ energyTasksFinset M,
          ∑ i ∈ ilpStartTimeFinset M ∪ ilpEndTimeFinset M j, x j I.energyMach i = 0) ∧
        ∀ t ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset M,
              ∑ t' ∈ Finset.Icc (max 1 (t + 1 - I.procTime j I.energyMach)) t,
                x j I.energyMach t') +
            ∑ l ∈ Finset.Icc 1 t, ∑ m ∈ Finset.Icc (t + 1) (I.horizon + 1), z l m = 1) := rfl

@[simp, grind =]
lemma isFJSPTimeIndexedMonolithicFeasible_iff {I : FJSPInstance Op Mach} {D : TransitionDiagram}
    {c : ℕ → ℝ} {x : Op → Mach → ℕ → ℝ} {z : ℕ → ℕ → ℝ} {cmax : ℝ} :
    IsFJSPTimeIndexedMonolithicFeasible I D c x z cmax ↔
      let M := fjspMasterInstance I D c
      IsFJSPTimeIndexedFeasible I x cmax ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost M (l - 1) (m - 1) ≠ ⊤) ∧
        (∀ j ∈ energyTasksFinset M,
          ∑ i ∈ ilpStartTimeFinset M ∪ ilpEndTimeFinset M j, x j I.energyMach i = 0) ∧
        ∀ t ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset M,
              ∑ t' ∈ Finset.Icc (max 1 (t + 1 - I.procTime j I.energyMach)) t,
                x j I.energyMach t') +
            ∑ l ∈ Finset.Icc 1 t, ∑ m ∈ Finset.Icc (t + 1) (I.horizon + 1), z l m = 1 :=
  Iff.rfl

/-- Total energy cost on `I.energyMach` for the Appendix G monolithic FJSP MILP. -/
noncomputable def fjspTimeIndexedMonolithicTEC (I : FJSPInstance Op Mach) (D : TransitionDiagram)
    (c : ℕ → ℝ) (x : Op → Mach → ℕ → ℝ) (z : ℕ → ℕ → ℝ) : ℝ :=
  spacesTilingTEC (fjspMasterInstance I D c) (fun j i ↦ x j I.energyMach i) z

lemma fjspTimeIndexedMonolithicTEC_def (I : FJSPInstance Op Mach) (D : TransitionDiagram)
    (c : ℕ → ℝ) (x : Op → Mach → ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    fjspTimeIndexedMonolithicTEC I D c x z =
      spacesTilingTEC (fjspMasterInstance I D c) (fun j i ↦ x j I.energyMach i) z := rfl

/-- **Appendix G Soundness**: every feasible solution `(x, z, cmax)` of
`IsFJSPTimeIndexedMonolithicFeasible` with `cmax ≤ (I.horizon : ℝ) + 1`, positive horizon, and
`D.transTime .proc .proc = 1` (with `I.eligible j = {I.energyMach}` on `I.energyOps`) induces
`(mach, start, p)` satisfying `IsFJSPFullFeasible I D mach start p`, exact TEC equality, and
`(fjspMakespan I mach start : ℝ) + 1 ≤ cmax` when `Op` is nonempty. -/
theorem isFJSPFullFeasible_of_timeIndexedMonolithic (I : FJSPInstance Op Mach)
    (D : TransitionDiagram) (c : ℕ → ℝ)
    (hpos : 0 < I.horizon) (hproc : D.transTime .proc .proc = (1 : ℕ))
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {x : Op → Mach → ℕ → ℝ} {z : ℕ → ℕ → ℝ} {cmax : ℝ}
    (hmono : IsFJSPTimeIndexedMonolithicFeasible I D c x z cmax)
    (hcmax : cmax ≤ (I.horizon : ℝ) + 1) :
    ∃ (mach : Op → Mach) (start : Op → ℕ) (p : StatePath D .off 0 .off I.horizon),
      IsFJSPFullFeasible I D mach start p ∧
        p.energyCost c = fjspTimeIndexedMonolithicTEC I D c x z ∧
        ((Finset.univ : Finset Op).Nonempty → (fjspMakespan I mach start : ℝ) + 1 ≤ cmax) := by
  classical
  let M := fjspMasterInstance I D c
  have hMH : M.horizon = I.horizon := rfl
  obtain ⟨mach, start, hsched, hx_one, hmk⟩ := schedule_of_fjspTimeIndexed hmono.1 hcmax
  have hmachE : ∀ j ∈ I.energyOps, mach j = I.energyMach := fun j hj ↦ by
    have hel := hsched.1 j
    rw [hEligEnergy j hj, Finset.mem_singleton] at hel
    exact hel
  let xM : Op → ℕ → ℝ := fun j i ↦ x j I.energyMach i
  have hxM_bin : ∀ j ∈ energyTasksFinset M, ∀ i ∈ Finset.Icc 1 M.horizon, IsBinary (xM j i) := by
    intro j hj i hi
    have hjO : j ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp hj
    have hel : I.energyMach ∈ I.eligible j := by
      rw [hEligEnergy j hjO]; exact Finset.mem_singleton_self _
    exact hmono.1.1 j I.energyMach hel i hi
  have hxM_sum : ∀ j ∈ energyTasksFinset M, ∑ i ∈ Finset.Icc 1 M.horizon, xM j i = 1 := by
    intro j hj
    have hjO : j ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp hj
    have hsum := hmono.1.2.1 j
    have hel : I.eligible j = {I.energyMach} := hEligEnergy j hjO
    simp only [hel, Finset.sum_singleton] at hsum
    exact hsum
  have hxM_bnd : ∀ j ∈ energyTasksFinset M, ∀ i ∈ Finset.Icc 1 M.horizon,
      xM j i = 1 → 2 ≤ i ∧ i + M.procTime j ≤ M.horizon := by
    intro j hj i hi hx1
    have hzero := hmono.2.2.2.1 j hj
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i' hi' ↦ ?_] at hzero
    · have hnot : i ∉ ilpStartTimeFinset M ∪ ilpEndTimeFinset M j := fun hmem ↦ by
        have := hzero i hmem
        linarith
      rw [Finset.mem_union, not_or] at hnot
      exact ⟨two_le_of_not_mem_ilpStartTimeFinset hi hnot.1,
        add_procTime_le_of_not_mem_ilpEndTimeFinset hi hnot.2⟩
    · have hsub : ilpStartTimeFinset M ∪ ilpEndTimeFinset M j ⊆ Finset.Icc 1 M.horizon :=
        Finset.union_subset (ilpStartTimeFinset_subset M) (ilpEndTimeFinset_subset M j)
      exact (hxM_bin j hj i' (hsub hi')).nonneg
  have hcov : ∀ t ∈ Finset.Icc 1 M.horizon,
      (∑ j ∈ energyTasksFinset M, ∑ t' ∈ Finset.Icc (max 1 (t + 1 - M.procTime j)) t, xM j t') +
        ∑ l ∈ Finset.Icc 1 t, ∑ m ∈ Finset.Icc (t + 1) (M.horizon + 1), z l m = 1 := by
    intro t ht
    have hst := hmono.2.2.2.2 t ht
    have hcongr : (∑ j ∈ energyTasksFinset M,
        ∑ t' ∈ Finset.Icc (max 1 (t + 1 - M.procTime j)) t, xM j t') =
        ∑ j ∈ energyTasksFinset M,
          ∑ t' ∈ Finset.Icc (max 1 (t + 1 - I.procTime j I.energyMach)) t,
            x j I.energyMach t' := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjO : j ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp hj
      have hpEq : M.procTime j = I.procTime j I.energyMach :=
        fjspMinProcTime_eq_of_singleton (hEligEnergy j hjO)
      rw [hpEq]
    rw [hcongr]
    exact hst
  have htil : IsSpacesTiling M xM z :=
    ⟨hxM_bin, hxM_sum, hxM_bnd, hmono.2.1, hmono.2.2.1, hcov⟩
  obtain ⟨s₁, p, hs₁_spec, hp_start, hp_end, hp_proc, hp_cost⟩ :=
    exists_statePath_of_isSpacesTiling M hpos hproc htil
  have hs₁_eq : ∀ j ∈ I.energyOps, s₁ j = start j + 1 := fun j hj ↦ by
    have hjF : j ∈ energyTasksFinset M := (mem_energyTasksFinset_fjspMasterInstance I D c).mpr hj
    obtain ⟨u, _, hu_uniq⟩ := exists_unique_binary_one_Icc (hxM_bin j hjF) (hxM_sum j hjF)
    have hmem : start j + 1 ∈ Finset.Icc 1 M.horizon := by
      have hp := I.procTime_pos j (mach j) (hsched.1 j)
      have hh := hsched.2.1 j
      rw [hMH]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hx1 : xM j (start j + 1) = 1 := by
      dsimp only [xM]
      rw [← hmachE j hj]
      exact hx_one j
    exact (hu_uniq (s₁ j) (hs₁_spec j hjF)).trans (hu_uniq (start j + 1) ⟨hmem, hx1⟩).symm
  refine ⟨mach, start, p, ⟨hsched, hp_start, hp_end, fun j hj ↦ ⟨hmachE j hj, fun i hi ↦ ?_⟩⟩,
    hp_cost, hmk⟩
  have hjF : j ∈ energyTasksFinset M := (mem_energyTasksFinset_fjspMasterInstance I D c).mpr hj
  have hseq : s₁ j - 1 = start j := by rw [hs₁_eq j hj]; omega
  have hpEq : M.procTime j = I.procTime j I.energyMach :=
    fjspMinProcTime_eq_of_singleton (hEligEnergy j hj)
  have hi' : i ∈ Finset.Icc (s₁ j - 1 + 1) (s₁ j - 1 + M.procTime j) := by
    rw [hseq, hpEq]; exact hi
  exact hp_proc j hjF i hi'

/-- **Appendix G Completeness**: every `IsFJSPFullFeasible` triple `(mach, start, p)` (under
acyclic precedences, `T(proc, proc) = 1`, `.off ↔ .proc` diagram conditions, and
`I.eligible j = {I.energyMach}` on `I.energyOps`) yields a feasible Appendix G time-indexed
monolithic MILP solution `(x, z, cmax)` with `cmax = (fjspMakespan I mach start : ℝ) + 1 ≤ h + 1`
and `fjspTimeIndexedMonolithicTEC I D c x z ≤ p.energyCost c`. -/
theorem timeIndexedMonolithic_of_isFJSPFullFeasible (I : FJSPInstance Op Mach)
    (D : TransitionDiagram) (c : ℕ → ℝ)
    (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {mach : Op → Mach} {start : Op → ℕ} {p : StatePath D .off 0 .off I.horizon}
    (hfull : IsFJSPFullFeasible I D mach start p) :
    let x : Op → Mach → ℕ → ℝ := fun j k t ↦ if k = mach j ∧ t = start j + 1 then 1 else 0
    let cmax : ℝ := (fjspMakespan I mach start : ℝ) + 1
    ∃ z : ℕ → ℕ → ℝ,
      IsFJSPTimeIndexedMonolithicFeasible I D c x z cmax ∧
        cmax ≤ (I.horizon : ℝ) + 1 ∧
        fjspTimeIndexedMonolithicTEC I D c x z ≤ p.energyCost c := by
  classical
  let M := fjspMasterInstance I D c
  obtain ⟨hTI, hcmax⟩ := fjspTimeIndexed_of_schedule hfull.1
  have hred := isEnergyReducedFeasible_of_isFJSPFullFeasible c hacy hEligEnergy hfull
  obtain ⟨x₀, z, hm, hx₀, htec⟩ :=
    isLBBDMasterFeasible_of_isEnergyReducedFeasible M hproc h_out h_in hred
  intro x cmax
  have hxEq : ∀ j ∈ energyTasksFinset M, ∀ i ∈ Finset.Icc 1 M.horizon,
      x₀ j i = x j I.energyMach i := by
    intro j hj i hi
    have hjO : j ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp hj
    have hmach : mach j = I.energyMach := (hfull.2.2.2 j hjO).1
    by_cases heq : i = start j + 1
    · have hx01 : x₀ j i = 1 := (hx₀ j hj i hi).mpr heq
      have hx1 : x j I.energyMach i = 1 := by
        dsimp only [x]; simp only [hmach, heq, and_self, ↓reduceIte]
      exact hx01.trans hx1.symm
    · have hx00 : x₀ j i = 0 :=
        (hm.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ heq ((hx₀ j hj i hi).mp h1)
      have hx0' : x j I.energyMach i = 0 := by
        dsimp only [x]; simp only [heq, and_false, ↓reduceIte]
      exact hx00.trans hx0'.symm
  refine ⟨z, ⟨hTI, hm.2.1, hm.2.2.1, fun j hj ↦ ?_, fun t ht ↦ ?_⟩, hcmax, ?_⟩
  · have hzero := hm.2.2.2.2.2.2.1 j hj
    have hsub := Finset.union_subset (ilpStartTimeFinset_subset M) (ilpEndTimeFinset_subset M j)
    rw [Finset.sum_congr rfl fun i hi ↦ hxEq j hj i (hsub hi)] at hzero
    exact hzero
  · have hcov := hm.2.2.2.2.2.2.2.2.2 t ht
    have hwinSub : ∀ j : Op,
        Finset.Icc (max 1 (t + 1 - M.procTime j)) t ⊆ Finset.Icc 1 M.horizon := fun j ↦
      Finset.Icc_subset_Icc (le_max_left _ _) (Finset.mem_Icc.mp ht).2
    have hsum_eq :
        (∑ j ∈ energyTasksFinset M,
            ∑ t' ∈ Finset.Icc (max 1 (t + 1 - M.procTime j)) t, x₀ j t') =
          ∑ j ∈ energyTasksFinset M,
            ∑ t' ∈ Finset.Icc (max 1 (t + 1 - I.procTime j I.energyMach)) t,
              x j I.energyMach t' := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjO : j ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp hj
      have hpEq : M.procTime j = I.procTime j I.energyMach :=
        fjspMinProcTime_eq_of_singleton (hEligEnergy j hjO)
      rw [hpEq]
      refine Finset.sum_congr rfl fun t' ht' ↦ ?_
      rw [← hpEq] at ht'
      exact hxEq j hj t' (hwinSub j ht')
    rw [hsum_eq] at hcov
    exact hcov
  · rw [fjspTimeIndexedMonolithicTEC_def, ← lbbdMasterTEC_def,
      lbbdMasterTEC_congr_on_energy (x₁ := fun j i ↦ x j I.energyMach i) (x₂ := x₀)
        fun j hj i hi ↦ (hxEq j hj i hi).symm]
    exact htec

/-- **Appendix G Equivalence Theorem**: under acyclic precedences, positive horizon,
`T(proc, proc) = 1`, single-entry/exit `.off ↔ .proc`, and `I.eligible j = {I.energyMach}` on
`I.energyOps`, `IsFJSPFullFeasible` is equivalent to `IsFJSPTimeIndexedMonolithicFeasible` with
`cmax ≤ (I.horizon : ℝ) + 1`. -/
theorem isFJSPFullFeasible_iff_timeIndexedMonolithic (I : FJSPInstance Op Mach)
    (D : TransitionDiagram) (c : ℕ → ℝ)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach}) :
    (∃ (mach : Op → Mach) (start : Op → ℕ) (p : StatePath D .off 0 .off I.horizon),
        IsFJSPFullFeasible I D mach start p) ↔
      ∃ (x : Op → Mach → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (cmax : ℝ),
        IsFJSPTimeIndexedMonolithicFeasible I D c x z cmax ∧ cmax ≤ (I.horizon : ℝ) + 1 := by
  constructor
  · rintro ⟨mach, start, p, hfull⟩
    obtain ⟨z, hmono, hcmax, _⟩ :=
      timeIndexedMonolithic_of_isFJSPFullFeasible I D c hacy hproc h_out h_in hEligEnergy hfull
    exact ⟨_, z, _, hmono, hcmax⟩
  · rintro ⟨x, z, cmax, hmono, hcmax⟩
    obtain ⟨mach, start, p, hfull, _, _⟩ :=
      isFJSPFullFeasible_of_timeIndexedMonolithic I D c hpos hproc hEligEnergy hmono hcmax
    exact ⟨mach, start, p, hfull⟩

/-- Concrete non-vacuity witness for Section 7.2 FJSP LBBD and Appendix G monolithic MILP on
`Op = Fin 2`, `Mach = Fin 2`, `horizon = 8`, `exampleDiagram`, with genuine flexible routing
(`eligible 0 = {0}`, `eligible 1 = {0, 1}`, precedence `0 ≺ 1`): simultaneously inhabits
`IsFJSPFullFeasible`, `IsFJSPTimeIndexedMonolithicFeasible`, `IsLBBDMasterFeasible`,
`IsFJSPLBBDSubFeasible`, and `IsFJSPDisjunctiveFeasible`. -/
theorem exists_fjsp_tou_witness_fin2 :
    ∃ (I : FJSPInstance (Fin 2) (Fin 2)) (mach : Fin 2 → Fin 2) (start : Fin 2 → ℕ)
      (p : StatePath exampleDiagram .off 0 .off I.horizon)
      (xMono : Fin 2 → Fin 2 → ℕ → ℝ) (zMono : ℕ → ℕ → ℝ)
      (xMast : Fin 2 → ℕ → ℝ) (zMast : ℕ → ℕ → ℝ)
      (α : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ) (t : Fin 2 → ℝ),
      I.energyOps.Nonempty ∧
      (∀ j ∈ I.energyOps, I.eligible j = {I.energyMach}) ∧
      1 < (I.eligible 1).card ∧
      IsFJSPFullFeasible I exampleDiagram mach start p ∧
      IsFJSPTimeIndexedMonolithicFeasible I exampleDiagram exampleCosts xMono zMono 8 ∧
      IsLBBDMasterFeasible (fjspMasterInstance I exampleDiagram exampleCosts) xMast zMast ∧
      IsFJSPLBBDSubFeasible I xMast mach start ∧
      IsFJSPDisjunctiveFeasible I 8 α β t 7 start := by
  let I : FJSPInstance (Fin 2) (Fin 2) := {
    horizon := 8, energyMach := 0,
    eligible := fun i ↦ if i = 0 then {0} else {0, 1},
    eligible_nonempty := fun i ↦ by fin_cases i <;> decide,
    procTime := fun i k ↦ if i = 0 then 2 else if k = 0 then 3 else 2,
    procTime_pos := fun i k _ ↦ by fin_cases i <;> fin_cases k <;> decide,
    prec := {(0, 1)}, energyOps := {0}
  }
  let mach : Fin 2 → Fin 2 := ![0, 1]
  let start : Fin 2 → ℕ := ![3, 5]
  let p0 := StatePath.nil (D := exampleDiagram) .off 0
  let p1 := p0.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p2 := p1.cons (s₃ := .proc) 2 exampleDiagram_transTime.2.1
  let p3 := p2.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p4 := p3.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p5 := p4.cons (s₃ := .off) 1 exampleDiagram_transTime.2.2.2.2.2
  let p6 := p5.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p : StatePath exampleDiagram .off 0 .off 8 :=
    p6.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  have hSched : IsFJSPScheduleFeasible I mach start := by
    rw [isFJSPScheduleFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
      fun u v huv ↦ ?_, fun i j hij hSame ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · fin_cases i <;> fin_cases j <;> simp_all [mach]
  have hp_start : p.startsOff := by rw [StatePath.startsOff_iff]; exact ⟨by decide, by decide⟩
  have hp_end : p.endsOff := by rw [StatePath.endsOff_iff]; exact ⟨by decide, by decide⟩
  have hfull : IsFJSPFullFeasible I exampleDiagram mach start p := by
    refine ⟨hSched, hp_start, hp_end, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := hj
    subst hj0
    refine ⟨rfl, fun i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    obtain ⟨hi1, hi2⟩ : 4 ≤ i ∧ i ≤ 5 := hi
    rw [StatePath.isProcInterval_iff]
    interval_cases i <;> exact ⟨by decide, by decide, by decide⟩
  have hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach} := fun j hj ↦ by
    have hj0 : j = 0 := hj; subst hj0; rfl
  have hacy : IsAcyclicPrec (precRel (fjspMasterInstance I exampleDiagram exampleCosts)) := by
    intro u ⟨path⟩
    have hlt : ∀ {a b : Fin 2},
        PrecPath (precRel (fjspMasterInstance I exampleDiagram exampleCosts)) a b → a < b := by
      intro a b pt
      induction pt with
      | @single a b h =>
        rw [precRel_fjspMasterInstance] at h
        change (a, b) = (0, 1) at h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide
      | @cons x y z h _ ih =>
        rw [precRel_fjspMasterInstance] at h
        change (x, y) = (0, 1) at h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_trans (by decide) ih
    exact lt_irrefl u (hlt path)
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
  obtain ⟨zMono, hMonoRaw, _, _⟩ :=
    timeIndexedMonolithic_of_isFJSPFullFeasible I exampleDiagram exampleCosts
      hacy (by decide) h_out h_in hEligEnergy hfull
  have hMake : fjspMakespan I mach start = 7 := by rw [fjspMakespan_apply]; decide
  have hMono : IsFJSPTimeIndexedMonolithicFeasible I exampleDiagram exampleCosts
      (fun j k t ↦ if k = mach j ∧ t = start j + 1 then 1 else 0) zMono 8 := by
    rwa [hMake, show ((7 : ℕ) : ℝ) + 1 = 8 by norm_num] at hMonoRaw
  have hred := isEnergyReducedFeasible_of_isFJSPFullFeasible exampleCosts hacy hEligEnergy hfull
  obtain ⟨xMast, zMast, hmMast, hagreeMast, _⟩ :=
    isLBBDMasterFeasible_of_isEnergyReducedFeasible
      (fjspMasterInstance I exampleDiagram exampleCosts) (by decide) h_out h_in hred
  have hsub : IsFJSPLBBDSubFeasible I xMast mach start := by
    refine ⟨hSched, fun j hj ↦ ⟨(hfull.2.2.2 j hj).1, fun i hi hx1 ↦ ?_⟩⟩
    have hjF : j ∈ energyTasksFinset (fjspMasterInstance I exampleDiagram exampleCosts) :=
      (mem_energyTasksFinset_fjspMasterInstance _ _ _).mpr hj
    exact ((hagreeMast j hjF i hi).mp hx1).symm
  have hEligHoriz : ∀ i : Fin 2, ∀ k ∈ I.eligible i, start i + I.procTime i k ≤ I.horizon :=
    fun i k _ ↦ by fin_cases i <;> fin_cases k <;> decide
  have hDisjRaw := fjspDisjunctive_of_schedule_horizon hSched hEligHoriz (fun _ _ ↦ rfl)
    (M := 8) (by norm_num [I])
  have hDisj : IsFJSPDisjunctiveFeasible I 8
      (fun i k ↦ if k = mach i then 1 else 0)
      (fun i j ↦ if start i ≤ start j then 1 else 0)
      (fun i ↦ (start i : ℝ)) 7 start := by
    have h7 : (fjspMakespan I mach start : ℝ) = 7 := by rw [hMake]; norm_num
    rwa [h7] at hDisjRaw
  exact ⟨I, mach, start, p, _, zMono, xMast, zMast, _, _, _, Set.singleton_nonempty 0,
    hEligEnergy, by decide, hfull, hMono, hmMast, hsub, hDisj⟩

end AppendixGFJSP

end Papers.arxiv_2601_06542
