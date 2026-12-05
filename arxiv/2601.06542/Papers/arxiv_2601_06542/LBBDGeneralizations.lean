module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.LBBDBlocking

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.2 LBBD Generalization: Flexible Job Shop (`FJSP`) with Machine States & TOU

Formalization of the Section 7.2 Logic-Based Benders Decomposition (LBBD) model for the Flexible
Job Shop Scheduling Problem with time-of-use (TOU) energy tariffs and machine states
(`FJm, 1TOU | prec, states | TEC, C_{max}`) from Corentin Juvigny, Antonín Novák, Jan Mandík, and
Zdeněk Hanzálek (*Resource-constrained Project Scheduling with Time-of-Use Energy Tariffs and
Machine States: A Logic-based Benders Decomposition Approach*, Section 7.2, `arXiv:2601.06542v2`):

1. **Master RCPSP projection**:
   `Papers.arxiv_2601_06542.fjspMinProcTime` (`min_{k ∈ M_j} p_j^k`) and
   `Papers.arxiv_2601_06542.fjspMasterInstance` projecting `FJSPInstance` onto unitary machine
   `I.energyMach`, preserving precedences and `I.energyOps`.
2. **Full feasibility, fixed-start subproblem & disjunctive Big-$M$ bridge**:
   `Papers.arxiv_2601_06542.IsFJSPFullFeasible`,
   `Papers.arxiv_2601_06542.IsFJSPLBBDSubFeasible`,
   `Papers.arxiv_2601_06542.fjspSubFeasStartSet`,
   `Papers.arxiv_2601_06542.fjspSubOptCmax`,
   `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_fjsp`,
   `Papers.arxiv_2601_06542.isFJSPFullFeasible_of_master_and_sub`,
   `Papers.arxiv_2601_06542.exists_master_and_fjspSub_of_isFJSPFullFeasible`,
   `Papers.arxiv_2601_06542.isFJSPFullFeasible_iff_master_and_sub`,
   `Papers.arxiv_2601_06542.exists_isFJSPFullFeasible_iff_master_and_sub`,
   `Papers.arxiv_2601_06542.fjspDisjunctive_of_master_and_schedule`,
   `Papers.arxiv_2601_06542.isFJSPFullFeasible_of_master_and_disjunctive`,
   `Papers.arxiv_2601_06542.exists_master_and_disjunctive_of_isFJSPFullFeasible`, and
   `Papers.arxiv_2601_06542.isFJSPFullFeasible_iff_master_and_disjunctive`.
3. **Finite convergence, global optimality & tight-horizon flexible-routing witness**:
   `Papers.arxiv_2601_06542.isEnergyReducedFeasible_of_isFJSPFullFeasible`,
   `Papers.arxiv_2601_06542.lbbd_fjsp_finite_optimal`, and
   `Papers.arxiv_2601_06542.exists_fjsp_lbbd_tight_witness_fin2`.

## Main declarations

- `Papers.arxiv_2601_06542.fjspMinProcTime`
- `Papers.arxiv_2601_06542.fjspMasterInstance`
- `Papers.arxiv_2601_06542.IsFJSPFullFeasible`
- `Papers.arxiv_2601_06542.IsFJSPLBBDSubFeasible`
- `Papers.arxiv_2601_06542.fjspSubFeasStartSet`
- `Papers.arxiv_2601_06542.fjspSubOptCmax`
- `Papers.arxiv_2601_06542.isBendersCut_lbbdOptCut_fjsp`
- `Papers.arxiv_2601_06542.isFJSPFullFeasible_of_master_and_sub`
- `Papers.arxiv_2601_06542.exists_master_and_fjspSub_of_isFJSPFullFeasible`
- `Papers.arxiv_2601_06542.isFJSPFullFeasible_iff_master_and_sub`
- `Papers.arxiv_2601_06542.exists_isFJSPFullFeasible_iff_master_and_sub`
- `Papers.arxiv_2601_06542.fjspDisjunctive_of_master_and_schedule`
- `Papers.arxiv_2601_06542.isFJSPFullFeasible_of_master_and_disjunctive`
- `Papers.arxiv_2601_06542.exists_master_and_disjunctive_of_isFJSPFullFeasible`
- `Papers.arxiv_2601_06542.isFJSPFullFeasible_iff_master_and_disjunctive`
- `Papers.arxiv_2601_06542.lbbd_fjsp_finite_optimal`
- `Papers.arxiv_2601_06542.exists_fjsp_lbbd_tight_witness_fin2`

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 7.2
(`\label{subsection:fjsp}`, lines 1520–1539, `arXiv:2601.06542v2`). (For Section 7.1 Blocking RCPSP
see `Papers.arxiv_2601_06542.LBBDBlocking`, and for Appendix G Time-Indexed Monolithic FJSP see
`Papers.arxiv_2601_06542.FJSPMonolithic`.)

## Source formalization notes

In Section 7.2 (`main_arxiv.tex`), line 1530 writes `p^m_{pr(i)}`
instead of `p^k_{pr(i)}` inside `\sum_{k ∈ \mathcal{M}_{pr(i)}}`, and line 1534 writes `t_j = t`
equating 0-indexed continuous starts `t_j` directly to 1-indexed `\hat{x}_{jt} = 1`
(`t ∈ {1, ..., h}`). `IsFJSPLBBDSubFeasible` and `fjspDisjunctive_of_master_and_schedule` enforce
the aligned 0/1-indexed relation `start j + 1 = i` / `s₁ - 1`, and the disjunctive completeness
and equivalence theorems use the always-satisfiable Dauzère-Pérès Big-$M$ bounds
(`(start i : ℝ) + (I.procTime i k : ℝ) ≤ M_big` and
`(I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ M_big`, witnessed on a tight-horizon flexible-routing
instance in `exists_fjsp_lbbd_tight_witness_fin2`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary IsBendersCut)

/-! ### Section 7.2 — Flexible Job Shop (`FJSP`) with Machine States & TOU LBBD -/

section FJSPGeneralization

variable {Op Mach : Type*}

/-- Minimum eligible processing duration `min_{k ∈ M_j} p_j^k` of an FJSP operation `j`. -/
def fjspMinProcTime (I : FJSPInstance Op Mach) (j : Op) : ℕ :=
  (I.eligible j).inf' (I.eligible_nonempty j) (I.procTime j)

lemma fjspMinProcTime_def (I : FJSPInstance Op Mach) (j : Op) :
    fjspMinProcTime I j = (I.eligible j).inf' (I.eligible_nonempty j) (I.procTime j) := rfl

lemma fjspMinProcTime_pos (I : FJSPInstance Op Mach) (j : Op) : 0 < fjspMinProcTime I j := by
  rw [fjspMinProcTime_def, Finset.lt_inf'_iff]
  exact fun k hk ↦ I.procTime_pos j k hk

lemma fjspMinProcTime_le (I : FJSPInstance Op Mach) {j : Op} {k : Mach} (hk : k ∈ I.eligible j) :
    fjspMinProcTime I j ≤ I.procTime j k := by
  rw [fjspMinProcTime_def]
  exact Finset.inf'_le (I.procTime j) hk

lemma fjspMinProcTime_eq_of_singleton {I : FJSPInstance Op Mach} {j : Op} {k : Mach}
    (hs : I.eligible j = {k}) :
    fjspMinProcTime I j = I.procTime j k := by
  simp [fjspMinProcTime_def, hs]

/-- Canonical `RCPSPTOUInstance Op Mach` master projection for an FJSP-TOU instance `(I, D, c)`:
models energy-intensive operations `I.energyOps` on unitary machine `I.energyMach`, uses
`fjspMinProcTime I` for operation durations (matching `I.procTime j I.energyMach` on
`energyOps` whenever `I.eligible j = {I.energyMach}` and validly underestimating flexible
durations on non-energy operations for `minDist`), and preserves `I.prec`. -/
noncomputable def fjspMasterInstance [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ) :
    RCPSPTOUInstance Op Mach where
  horizon := I.horizon
  energyCost := c
  energyRes := I.energyMach
  cap := fun k ↦ if k = I.energyMach then 1 else 0
  energyRes_cap := by simp only [↓reduceIte]
  procTime := fjspMinProcTime I
  procTime_pos := fjspMinProcTime_pos I
  req := fun j k ↦ by
    classical
    exact if k = I.energyMach ∧ j ∈ I.energyOps then 1 else 0
  prec := I.prec
  diagram := D

@[simp, grind =]
lemma energyTasks_fjspMasterInstance [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ) :
    energyTasks (fjspMasterInstance I D c) = I.energyOps := by
  classical
  ext j
  simp only [mem_energyTasks_iff, fjspMasterInstance, true_and]
  split_ifs with h <;> simp [h]

lemma energyTasksFinset_fjspMasterInstance [Fintype Op] [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ) :
    (energyTasksFinset (fjspMasterInstance I D c) : Set Op) = I.energyOps := by
  rw [coe_energyTasksFinset, energyTasks_fjspMasterInstance]

lemma mem_energyTasksFinset_fjspMasterInstance [Fintype Op] [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ) {j : Op} :
    j ∈ energyTasksFinset (fjspMasterInstance I D c) ↔ j ∈ I.energyOps := by
  rw [mem_energyTasksFinset]
  change j ∈ energyTasks (fjspMasterInstance I D c) ↔ j ∈ I.energyOps
  rw [energyTasks_fjspMasterInstance]

lemma precRel_fjspMasterInstance [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ) (u v : Op) :
    precRel (fjspMasterInstance I D c) u v ↔ (u, v) ∈ I.prec := Iff.rfl

/-- Full schedule-routing-and-trajectory feasibility for the Section 7.2 / Appendix G
Flexible Job Shop with Machine States and TOU problem `(I, D)`:
1. `(mach, start)` satisfies `IsFJSPScheduleFeasible I mach start`;
2. `p` starts and ends in `.off`;
3. every energy-intensive operation `j ∈ I.energyOps` runs on `I.energyMach` while `p` is in state
   `(.proc, .proc)` across `Finset.Icc (start j + 1) (start j + I.procTime j I.energyMach)`. -/
def IsFJSPFullFeasible (I : FJSPInstance Op Mach) (D : TransitionDiagram)
    (mach : Op → Mach) (start : Op → ℕ) (p : StatePath D .off 0 .off I.horizon) : Prop :=
  IsFJSPScheduleFeasible I mach start ∧
    p.startsOff ∧ p.endsOff ∧
    ∀ j ∈ I.energyOps, mach j = I.energyMach ∧
      ∀ i ∈ Finset.Icc (start j + 1) (start j + I.procTime j I.energyMach), p.isProcInterval i

lemma isFJSPFullFeasible_def (I : FJSPInstance Op Mach) (D : TransitionDiagram)
    (mach : Op → Mach) (start : Op → ℕ) (p : StatePath D .off 0 .off I.horizon) :
    IsFJSPFullFeasible I D mach start p =
      (IsFJSPScheduleFeasible I mach start ∧ p.startsOff ∧ p.endsOff ∧
        ∀ j ∈ I.energyOps, mach j = I.energyMach ∧
          ∀ i ∈ Finset.Icc (start j + 1) (start j + I.procTime j I.energyMach),
            p.isProcInterval i) := rfl

@[simp, grind =]
lemma isFJSPFullFeasible_iff {I : FJSPInstance Op Mach} {D : TransitionDiagram}
    {mach : Op → Mach} {start : Op → ℕ} {p : StatePath D .off 0 .off I.horizon} :
    IsFJSPFullFeasible I D mach start p ↔
      IsFJSPScheduleFeasible I mach start ∧ p.startsOff ∧ p.endsOff ∧
        ∀ j ∈ I.energyOps, mach j = I.energyMach ∧
          ∀ i ∈ Finset.Icc (start j + 1) (start j + I.procTime j I.energyMach),
            p.isProcInterval i := Iff.rfl

/-- Section 7.2 FJSP subproblem feasibility with fixed 1-indexed master start indicators
`xhat : Op → ℕ → ℝ` for operations in `I.energyOps`. -/
def IsFJSPLBBDSubFeasible (I : FJSPInstance Op Mach)
    (xhat : Op → ℕ → ℝ) (mach : Op → Mach) (start : Op → ℕ) : Prop :=
  IsFJSPScheduleFeasible I mach start ∧
    ∀ j ∈ I.energyOps, mach j = I.energyMach ∧
      ∀ i ∈ Finset.Icc 1 I.horizon, xhat j i = 1 → start j + 1 = i

lemma isFJSPLBBDSubFeasible_def (I : FJSPInstance Op Mach)
    (xhat : Op → ℕ → ℝ) (mach : Op → Mach) (start : Op → ℕ) :
    IsFJSPLBBDSubFeasible I xhat mach start =
      (IsFJSPScheduleFeasible I mach start ∧
        ∀ j ∈ I.energyOps, mach j = I.energyMach ∧
          ∀ i ∈ Finset.Icc 1 I.horizon, xhat j i = 1 → start j + 1 = i) := rfl

@[simp, grind =]
lemma isFJSPLBBDSubFeasible_iff {I : FJSPInstance Op Mach}
    {xhat : Op → ℕ → ℝ} {mach : Op → Mach} {start : Op → ℕ} :
    IsFJSPLBBDSubFeasible I xhat mach start ↔
      IsFJSPScheduleFeasible I mach start ∧
        ∀ j ∈ I.energyOps, mach j = I.energyMach ∧
          ∀ i ∈ Finset.Icc 1 I.horizon, xhat j i = 1 → start j + 1 = i := Iff.rfl

section FJSPFiniteOp

variable [Fintype Op] [DecidableEq Mach]

/-- Subproblem-feasible master start assignments `W_feas` for Section 7.2 FJSP LBBD. -/
def fjspSubFeasStartSet (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ) :
    Set ({j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ) :=
  {s₁ ∈ lbbdMasterStartSet (fjspMasterInstance I D c) |
    ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start}

lemma fjspSubFeasStartSet_def (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ) :
    fjspSubFeasStartSet I D c =
      {s₁ ∈ lbbdMasterStartSet (fjspMasterInstance I D c) |
        ∃ (mach : Op → Mach) (start : Op → ℕ),
          IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start} :=
  rfl

/-- Optimal subproblem makespan `sInf` (`ℕ`) for fixed master start map `s₁`. -/
noncomputable def fjspSubOptCmax (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (s₁ : {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (mach : Op → Mach) (start : Op → ℕ),
    IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start ∧
      fjspMakespan I mach start = m}

lemma fjspSubOptCmax_def (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (s₁ : {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ) :
    fjspSubOptCmax I D c s₁ =
      sInf {m : ℕ | ∃ (mach : Op → Mach) (start : Op → ℕ),
        IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start ∧
          fjspMakespan I mach start = m} := rfl

theorem fjspSubOptCmax_le_makespan {I : FJSPInstance Op Mach} {D : TransitionDiagram} {c : ℕ → ℝ}
    {s₁ : {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ}
    {mach : Op → Mach} {start : Op → ℕ}
    (hsub : IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start) :
    fjspSubOptCmax I D c s₁ ≤ fjspMakespan I mach start := by
  rw [fjspSubOptCmax_def]
  exact Nat.sInf_le ⟨mach, start, hsub, rfl⟩

theorem exists_fjsp_subproblem_eq_optCmax {I : FJSPInstance Op Mach}
    {D : TransitionDiagram} {c : ℕ → ℝ}
    {s₁ : {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ}
    (hex : ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start) :
    ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start ∧
        fjspMakespan I mach start = fjspSubOptCmax I D c s₁ := by
  obtain ⟨m₀, s₀, h₀⟩ := hex
  have hne : {m : ℕ | ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start ∧
        fjspMakespan I mach start = m}.Nonempty :=
    ⟨fjspMakespan I m₀ s₀, m₀, s₀, h₀, rfl⟩
  exact Nat.sInf_mem hne

theorem fjspSubOptCmax_le_horizon {I : FJSPInstance Op Mach} {D : TransitionDiagram} {c : ℕ → ℝ}
    {s₁ : {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ}
    (hex : ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start) :
    fjspSubOptCmax I D c s₁ ≤ I.horizon := by
  obtain ⟨mach, start, hsub⟩ := hex
  exact (fjspSubOptCmax_le_makespan hsub).trans (fjspMakespan_le I mach start hsub.1.2.1)

/-- **Big-$M$ optimality cut validity on FJSP (`M = h + 1`)**: for any reference
`sHat ∈ fjspSubFeasStartSet I D c`, `lbbdOptCut` with `M = (I.horizon : ℝ) + 1` is a valid
`Optimization.IsBendersCut` over the one-hot encodings of `fjspSubFeasStartSet I D c`. -/
theorem isBendersCut_lbbdOptCut_fjsp (I : FJSPInstance Op Mach)
    (D : TransitionDiagram) (c : ℕ → ℝ)
    {sHat : {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ}
    (hsHat : sHat ∈ fjspSubFeasStartSet I D c) :
    let M := fjspMasterInstance I D c
    let P : Set ({j : Op // j ∈ energyTasksFinset M} → ℕ → ℝ) :=
      {x | ∃ s₁ ∈ fjspSubFeasStartSet I D c,
        ∀ e : {j : Op // j ∈ energyTasksFinset M}, ∀ i ∈ Finset.Icc 1 I.horizon,
          x e i = oneHotOfStart s₁ e i}
    let v : ({j : Op // j ∈ energyTasksFinset M} → ℕ → ℝ) → ℝ := by
      classical
      exact fun x ↦
        if hx : ∃ s₁ ∈ fjspSubFeasStartSet I D c,
            ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i then
          (fjspSubOptCmax I D c hx.choose : ℝ)
        else 0
    IsBendersCut P v (lbbdOptCut I.horizon (oneHotOfStart sHat)
      (v (oneHotOfStart sHat)) ((I.horizon : ℝ) + 1)) := by
  classical
  intro M P v
  have hP : P ⊆ {x | IsOneHotAssignment I.horizon x} := by
    rintro x ⟨s₁, hs₁, hEq⟩
    rw [Set.mem_ofPred_eq, isOneHotAssignment_iff]
    refine ⟨fun e i hi ↦ ?_, fun e ↦ ?_⟩
    · rw [hEq e i hi]; exact isBinary_oneHotOfStart s₁ e i
    · rw [Finset.sum_congr rfl fun i hi ↦ hEq e i hi]
      exact (isOneHotAssignment_oneHotOfStart.mpr hs₁.1.1).2 e
  have hHat : IsOneHotAssignment I.horizon (oneHotOfStart sHat) :=
    isOneHotAssignment_oneHotOfStart.mpr hsHat.1.1
  have hv_eq : ∀ {x : {j : Op // j ∈ energyTasksFinset M} → ℕ → ℝ}
      {s₁ : {j : Op // j ∈ energyTasksFinset M} → ℕ}
      (hs₁ : s₁ ∈ fjspSubFeasStartSet I D c)
      (hx : ∀ e, ∀ i ∈ Finset.Icc 1 I.horizon, x e i = oneHotOfStart s₁ e i),
      v x = (fjspSubOptCmax I D c s₁ : ℝ) := by
    intro x s₁ hs₁ hx
    have hex : ∃ s₂ ∈ fjspSubFeasStartSet I D c,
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
  have hLeH : v (oneHotOfStart sHat) ≤ (I.horizon : ℝ) := by
    rw [hv_eq hsHat (fun _ _ _ ↦ rfl)]
    exact_mod_cast fjspSubOptCmax_le_horizon hsHat.2
  exact isBendersCut_lbbdOptCut_horizon_succ hP hHat hCongr hNonneg hLeH

/-- Soundness of Section 7.2 FJSP master+subproblem decomposition: reconstructs a full
feasible triple `(mach, start, p)` preserving exact Master TEC. -/
theorem isFJSPFullFeasible_of_master_and_sub {I : FJSPInstance Op Mach}
    {D : TransitionDiagram} {c : ℕ → ℝ} (hpos : 0 < I.horizon)
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {x : Op → ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hm : IsLBBDMasterFeasible (fjspMasterInstance I D c) x z)
    {mach : Op → Mach} {start : Op → ℕ} (hsub : IsFJSPLBBDSubFeasible I x mach start) :
    ∃ p : StatePath D .off 0 .off I.horizon,
      IsFJSPFullFeasible I D mach start p ∧
        p.energyCost c = lbbdMasterTEC (fjspMasterInstance I D c) x z := by
  let M := fjspMasterInstance I D c
  obtain ⟨σJ, p, hred, hxJ, hcost⟩ :=
    isEnergyReducedFeasible_of_isLBBDMasterFeasible M hpos hproc hm
  have hσ_eq : ∀ j ∈ I.energyOps, start j = σJ j := fun j hj ↦ by
    have hjF : j ∈ energyTasksFinset M := (mem_energyTasksFinset_fjspMasterInstance I D c).mpr hj
    obtain ⟨s₁, ⟨hs₁_mem, hx1⟩, _⟩ :=
      exists_unique_binary_one_Icc (hm.1 j hjF) (hm.2.2.2.1 j hjF)
    have h1 := (hsub.2 j hj).2 s₁ hs₁_mem hx1
    have h2 : σJ j + 1 = s₁ := by
      have hm_eq := hxJ j hjF
      have hp := M.procTime_pos j
      have hh' : σJ j + M.procTime j ≤ (fjspMasterInstance I D c).horizon :=
        hred.1 j ((energyTasks_fjspMasterInstance I D c).symm ▸ hj)
      obtain ⟨u, _, hu_uniq⟩ := exists_unique_binary_one_Icc (hm.1 j hjF) (hm.2.2.2.1 j hjF)
      exact (hu_uniq (σJ j + 1) ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm_eq⟩).trans
        (hu_uniq s₁ ⟨hs₁_mem, hx1⟩).symm
    omega
  refine ⟨p, ⟨hsub.1, hred.2.2.2.2.2.1, hred.2.2.2.2.2.2.1, fun j hj ↦ ?_⟩, hcost⟩
  refine ⟨(hsub.2 j hj).1, fun i hi ↦ ?_⟩
  have hprocEq : M.procTime j = I.procTime j I.energyMach :=
    fjspMinProcTime_eq_of_singleton (hEligEnergy j hj)
  have hjE : j ∈ energyTasks M := (energyTasks_fjspMasterInstance I D c).symm ▸ hj
  rw [hσ_eq j hj, ← hprocEq] at hi
  exact hred.2.2.2.2.2.2.2 j hjE i hi

/-- Bridge from Section 7.2 LBBD master+subproblem solutions to the Dauzère-Pérès disjunctive
Big-$M$ MILP (`IsFJSPDisjunctiveFeasible`): any master start vector `s₁`, compatible subproblem
schedule `(mach, start)`, and Big-$M$ constant `0 ≤ M_big` bounding
`(start i : ℝ) + (I.procTime i k : ℝ) ≤ M_big` across all `i : Op` and `k ∈ I.eligible i` yields
a feasible disjunctive MILP solution. -/
theorem fjspDisjunctive_of_master_and_schedule {I : FJSPInstance Op Mach}
    {D : TransitionDiagram} {c : ℕ → ℝ}
    {s₁ : {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ}
    (hs₁ : ∀ e, s₁ e ∈ Finset.Icc 1 I.horizon)
    {mach : Op → Mach} {start : Op → ℕ}
    (hsub : IsFJSPLBBDSubFeasible I (masterLiftOneHot (fjspMasterInstance I D c) s₁) mach start)
    {M_big : ℝ} (hMNonneg : 0 ≤ M_big)
    (hM : ∀ i : Op, ∀ k ∈ I.eligible i, (start i : ℝ) + (I.procTime i k : ℝ) ≤ M_big) :
    let fixedStart : Op → ℕ := by
      classical
      exact fun j ↦
        if hj : j ∈ energyTasksFinset (fjspMasterInstance I D c) then s₁ ⟨j, hj⟩ - 1 else 0
    let α : Op → Mach → ℝ := fun i k ↦ if k = mach i then 1 else 0
    let β : Op → Op → ℝ := fun i j ↦ if start i ≤ start j then 1 else 0
    let t : Op → ℝ := fun i ↦ (start i : ℝ)
    let cmax : ℝ := (fjspMakespan I mach start : ℝ)
    IsFJSPDisjunctiveFeasible I M_big α β t cmax fixedStart := by
  classical
  intro fixedStart
  refine fjspDisjunctive_of_schedule hsub.1 (fun j hj ↦ ?_) hMNonneg hM
  have hjF : j ∈ energyTasksFinset (fjspMasterInstance I D c) :=
    (mem_energyTasksFinset_fjspMasterInstance I D c).mpr hj
  have hmem := hs₁ ⟨j, hjF⟩
  have h1 : (1 : ℕ) ≤ s₁ ⟨j, hjF⟩ := (Finset.mem_Icc.mp hmem).1
  have hx1 : masterLiftOneHot (fjspMasterInstance I D c) s₁ j (s₁ ⟨j, hjF⟩) = 1 := by
    rw [masterLiftOneHot_apply _ s₁ hjF (s₁ ⟨j, hjF⟩)]
    simp only [↓reduceIte]
  have hEq := (hsub.2 j hj).2 (s₁ ⟨j, hjF⟩) hmem hx1
  dsimp only [fixedStart]
  simp only [hjF, ↓reduceDIte]
  omega

/-- Every `IsFJSPFullFeasible` triple `(mach, start, p)` reduces to `IsEnergyReducedFeasible` on
`fjspMasterInstance I D c`. -/
lemma isEnergyReducedFeasible_of_isFJSPFullFeasible {I : FJSPInstance Op Mach}
    {D : TransitionDiagram} (c : ℕ → ℝ)
    (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {mach : Op → Mach} {start : Op → ℕ} {p : StatePath D .off 0 .off I.horizon}
    (hfull : IsFJSPFullFeasible I D mach start p) :
    IsEnergyReducedFeasible (fjspMasterInstance I D c) start p := by
  classical
  let M := fjspMasterInstance I D c
  have hWithin : ∀ j : Op, start j + M.procTime j ≤ M.horizon := fun j ↦
    (Nat.add_le_add_left (fjspMinProcTime_le I (hfull.1.1 j)) _).trans (hfull.1.2.1 j)
  have hPrec : SatisfiesPrec (precRel M) M.procTime start := fun u v huv ↦ by
    have h1 := hfull.1.2.2.1 u v huv
    have h2 : M.procTime u ≤ I.procTime u (mach u) := fjspMinProcTime_le I (hfull.1.1 u)
    omega
  refine ⟨fun j _ ↦ hWithin j,
    fun u _ v _ d hmd ↦ benders_precedence_valid hacy hPrec hmd,
    fun j' j _ d hmd ↦ start_ge_minDist_of_pred hacy hPrec hmd,
    fun j _ j' d hmd ↦ completion_le_horizon_sub_minDist_of_succ hacy hPrec hWithin hmd,
    fun i hi ↦ ?_, hfull.2.1, hfull.2.2.1, fun j hj i hi' ↦ ?_⟩
  · have hcap_eq : M.cap M.energyRes = 1 := M.energyRes_cap
    rw [hcap_eq]
    let S := (energyTasksFinset M).filter
      (fun j ↦ start j + 1 ≤ i ∧ i ≤ start j + M.procTime j)
    have hcard_le : S.card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      by_contra hab
      obtain ⟨haE, ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbE, hb1, hb2⟩ := Finset.mem_filter.mp hb
      have haO : a ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp haE
      have hbO : b ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp hbE
      have haM : mach a = I.energyMach := (hfull.2.2.2 a haO).1
      have hbM : mach b = I.energyMach := (hfull.2.2.2 b hbO).1
      have hpa : M.procTime a = I.procTime a (mach a) := by
        rw [haM]; exact fjspMinProcTime_eq_of_singleton (hEligEnergy a haO)
      have hpb : M.procTime b = I.procTime b (mach b) := by
        rw [hbM]; exact fjspMinProcTime_eq_of_singleton (hEligEnergy b hbO)
      rcases hfull.1.2.2.2 a b hab (haM.trans hbM.symm) with hAB | hBA
      · rw [← hpa] at hAB
        omega
      · rw [← hpb] at hBA
        omega
    have hsum_eq : ∑ j ∈ S, M.req j M.energyRes = S.card := by
      trans ∑ _ ∈ S, 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjO : j ∈ I.energyOps :=
          (mem_energyTasksFinset_fjspMasterInstance I D c).mp (Finset.mem_filter.mp hj).1
        dsimp only [M, fjspMasterInstance]
        simp only [hjO, and_self, ↓reduceIte]
      · simp
    exact hsum_eq.symm ▸ hcard_le
  · have hjO : j ∈ I.energyOps := (energyTasks_fjspMasterInstance I D c) ▸ hj
    have hpEq : M.procTime j = I.procTime j I.energyMach :=
      fjspMinProcTime_eq_of_singleton (hEligEnergy j hjO)
    rw [hpEq] at hi'
    exact (hfull.2.2.2 j hjO).2 i hi'

/-- Completeness of Section 7.2 FJSP master+subproblem decomposition: every full feasible triple
`(mach, start, p)` (with singleton energy-machine eligibility `I.eligible j = {I.energyMach}` on
`I.energyOps`) lifts to a Master ILP solution `(x, z)` and a compatible subproblem solution
`(mach, start)` without increasing Master TEC. -/
theorem exists_master_and_fjspSub_of_isFJSPFullFeasible
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {mach : Op → Mach} {start : Op → ℕ} {p : StatePath D .off 0 .off I.horizon}
    (hfull : IsFJSPFullFeasible I D mach start p) :
    ∃ (x : Op → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsLBBDMasterFeasible (fjspMasterInstance I D c) x z ∧
        IsFJSPLBBDSubFeasible I x mach start ∧
        lbbdMasterTEC (fjspMasterInstance I D c) x z ≤ p.energyCost c := by
  let M := fjspMasterInstance I D c
  have hred := isEnergyReducedFeasible_of_isFJSPFullFeasible c hacy hEligEnergy hfull
  obtain ⟨x, z, hm, hagree, htec⟩ :=
    isLBBDMasterFeasible_of_isEnergyReducedFeasible M hproc h_out h_in hred
  have hsub : IsFJSPLBBDSubFeasible I x mach start := by
    refine ⟨hfull.1, fun j hj ↦ ⟨(hfull.2.2.2 j hj).1, fun i hi hx1 ↦ ?_⟩⟩
    have hjF : j ∈ energyTasksFinset M := (mem_energyTasksFinset_fjspMasterInstance I D c).mpr hj
    exact ((hagree j hjF i hi).mp hx1).symm
  exact ⟨x, z, hm, hsub, htec⟩

/-- Exact per-schedule two-way equivalence between full schedule-trajectory feasibility for
Section 7.2 FJSP and the Master–Subproblem LBBD decomposition. -/
theorem isFJSPFullFeasible_iff_master_and_sub
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    (mach : Op → Mach) (start : Op → ℕ) :
    (∃ p : StatePath D .off 0 .off I.horizon, IsFJSPFullFeasible I D mach start p) ↔
      (∃ (x : Op → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
        IsLBBDMasterFeasible (fjspMasterInstance I D c) x z ∧
          IsFJSPLBBDSubFeasible I x mach start) := by
  constructor
  · rintro ⟨p, hfull⟩
    obtain ⟨x, z, hm, hsub, _⟩ :=
      exists_master_and_fjspSub_of_isFJSPFullFeasible
        I D c hacy hproc h_out h_in hEligEnergy hfull
    exact ⟨x, z, hm, hsub⟩
  · rintro ⟨x, z, hm, hsub⟩
    obtain ⟨p, hfull, _⟩ :=
      isFJSPFullFeasible_of_master_and_sub hpos hproc hEligEnergy hm hsub
    exact ⟨p, hfull⟩

/-- Exact global existential equivalence between full schedule-trajectory feasibility for
Section 7.2 FJSP and existence of a compatible Master–Subproblem LBBD solution pair. -/
theorem exists_isFJSPFullFeasible_iff_master_and_sub
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach}) :
    (∃ (mach : Op → Mach) (start : Op → ℕ) (p : StatePath D .off 0 .off I.horizon),
        IsFJSPFullFeasible I D mach start p) ↔
      (∃ (mach : Op → Mach) (start : Op → ℕ) (x : Op → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
        IsLBBDMasterFeasible (fjspMasterInstance I D c) x z ∧
          IsFJSPLBBDSubFeasible I x mach start) :=
  exists_congr fun mach ↦ exists_congr fun start ↦
    isFJSPFullFeasible_iff_master_and_sub
      I D c hpos hacy hproc h_out h_in hEligEnergy mach start

/-- Soundness combining the Section 7.2 Master ILP and Dauzère-Pérès disjunctive Big-$M$ MILP:
any compatible master solution `(x, z)` and disjunctive MILP solution `(α, β, t, cmax)` with
`cmax ≤ (I.horizon : ℝ)` reconstruct a full feasible triple `(mach, start, p)` preserving exact
Master TEC and bounding `fjspMakespan ≤ cmax`. -/
theorem isFJSPFullFeasible_of_master_and_disjunctive {I : FJSPInstance Op Mach}
    {D : TransitionDiagram} {c : ℕ → ℝ} (hpos : 0 < I.horizon)
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {x : Op → ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hm : IsLBBDMasterFeasible (fjspMasterInstance I D c) x z)
    {M_big : ℝ} {α : Op → Mach → ℝ} {β : Op → Op → ℝ} {t : Op → ℝ} {cmax : ℝ}
    {fixedStart : Op → ℕ}
    (hFixed : ∀ j ∈ I.energyOps, ∀ i ∈ Finset.Icc 1 I.horizon,
      x j i = 1 → fixedStart j + 1 = i)
    (hDisj : IsFJSPDisjunctiveFeasible I M_big α β t cmax fixedStart)
    (hcmax : cmax ≤ (I.horizon : ℝ)) :
    ∃ (mach : Op → Mach) (start : Op → ℕ) (p : StatePath D .off 0 .off I.horizon),
      IsFJSPFullFeasible I D mach start p ∧
        p.energyCost c = lbbdMasterTEC (fjspMasterInstance I D c) x z ∧
        (fjspMakespan I mach start : ℝ) ≤ cmax := by
  obtain ⟨mach, start, hSched, _, _, hStartEq, hmk⟩ := schedule_of_fjspDisjunctive hDisj hcmax
  have hsub : IsFJSPLBBDSubFeasible I x mach start := by
    refine ⟨hSched, fun j hj ↦ ⟨?_, fun i hi hx1 ↦ ?_⟩⟩
    · have hel := hSched.1 j
      rw [hEligEnergy j hj, Finset.mem_singleton] at hel
      exact hel
    · rw [hStartEq j hj]
      exact hFixed j hj i hi hx1
  obtain ⟨p, hfull, hcost⟩ := isFJSPFullFeasible_of_master_and_sub hpos hproc hEligEnergy hm hsub
  exact ⟨mach, start, p, hfull, hcost, hmk⟩

/-- Completeness of the Section 7.2 Master + disjunctive Big-$M$ MILP decomposition: every full
feasible triple `(mach, start, p)` lifts to a Master ILP solution `(x, z)` and a compatible
disjunctive MILP solution `(fixedStart, α, β, t)` with `cmax = fjspMakespan I mach start` for any
Big-$M$ constant `0 ≤ M_big` bounding `(start i : ℝ) + (I.procTime i k : ℝ) ≤ M_big` across all
`i : Op` and `k ∈ I.eligible i`, without increasing Master TEC. -/
theorem exists_master_and_disjunctive_of_isFJSPFullFeasible
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {mach : Op → Mach} {start : Op → ℕ} {p : StatePath D .off 0 .off I.horizon}
    (hfull : IsFJSPFullFeasible I D mach start p)
    {M_big : ℝ} (hMNonneg : 0 ≤ M_big)
    (hM : ∀ i : Op, ∀ k ∈ I.eligible i, (start i : ℝ) + (I.procTime i k : ℝ) ≤ M_big) :
    ∃ (x : Op → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (fixedStart : Op → ℕ)
      (α : Op → Mach → ℝ) (β : Op → Op → ℝ) (t : Op → ℝ),
      IsLBBDMasterFeasible (fjspMasterInstance I D c) x z ∧
        (∀ j ∈ I.energyOps, ∀ i ∈ Finset.Icc 1 I.horizon,
          x j i = 1 → fixedStart j + 1 = i) ∧
        IsFJSPDisjunctiveFeasible I M_big α β t (fjspMakespan I mach start : ℝ) fixedStart ∧
        lbbdMasterTEC (fjspMasterInstance I D c) x z ≤ p.energyCost c := by
  obtain ⟨x, z, hm, hsub, htec⟩ :=
    exists_master_and_fjspSub_of_isFJSPFullFeasible
      I D c hacy hproc h_out h_in hEligEnergy hfull
  have hDisj := fjspDisjunctive_of_schedule hfull.1 (fun _ _ ↦ rfl) hMNonneg hM
  exact ⟨x, z, start, _, _, _, hm, fun j hj ↦ (hsub.2 j hj).2, hDisj, htec⟩

/-- Exact global two-way equivalence between full schedule-trajectory feasibility for Section 7.2
FJSP and simultaneous feasibility of the Master ILP and Dauzère-Pérès disjunctive Big-$M$ MILP
within `cmax ≤ (I.horizon : ℝ)`, under the always-satisfiable Dauzère-Pérès Big-$M$ bound
`0 ≤ M_big` and `(I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ M_big` for all `i : Op` and
`k ∈ I.eligible i`. -/
theorem isFJSPFullFeasible_iff_master_and_disjunctive
    (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {M_big : ℝ} (hMNonneg : 0 ≤ M_big)
    (hM : ∀ i : Op, ∀ k ∈ I.eligible i, (I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ M_big) :
    (∃ (mach : Op → Mach) (start : Op → ℕ) (p : StatePath D .off 0 .off I.horizon),
        IsFJSPFullFeasible I D mach start p) ↔
      ∃ (x : Op → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (fixedStart : Op → ℕ)
        (α : Op → Mach → ℝ) (β : Op → Op → ℝ) (t : Op → ℝ) (cmax : ℝ),
        IsLBBDMasterFeasible (fjspMasterInstance I D c) x z ∧
          (∀ j ∈ I.energyOps, ∀ i ∈ Finset.Icc 1 I.horizon,
            x j i = 1 → fixedStart j + 1 = i) ∧
          IsFJSPDisjunctiveFeasible I M_big α β t cmax fixedStart ∧
          cmax ≤ (I.horizon : ℝ) := by
  constructor
  · rintro ⟨mach, start, p, hfull⟩
    have hMBound : ∀ i : Op, ∀ k ∈ I.eligible i,
        (start i : ℝ) + (I.procTime i k : ℝ) ≤ M_big := fun i k hk ↦ by
      have hStartHoriz : (start i : ℝ) ≤ (I.horizon : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) (hfull.1.2.1 i)
      exact (add_le_add hStartHoriz le_rfl).trans (hM i k hk)
    obtain ⟨x, z, fixedStart, α, β, t, hm, hFixed, hDisj, _⟩ :=
      exists_master_and_disjunctive_of_isFJSPFullFeasible
        I D c hacy hproc h_out h_in hEligEnergy hfull hMNonneg hMBound
    have hcmax : (fjspMakespan I mach start : ℝ) ≤ (I.horizon : ℝ) := by
      exact_mod_cast fjspMakespan_le I mach start hfull.1.2.1
    exact ⟨x, z, fixedStart, α, β, t, (fjspMakespan I mach start : ℝ), hm, hFixed, hDisj, hcmax⟩
  · rintro ⟨x, z, fixedStart, α, β, t, cmax, hm, hFixed, hDisj, hcmax⟩
    obtain ⟨mach, start, p, hfull, _, _⟩ :=
      isFJSPFullFeasible_of_master_and_disjunctive hpos hproc hEligEnergy hm hFixed hDisj hcmax
    exact ⟨mach, start, p, hfull⟩

/-- **Finite convergence & global optimality of Section 7.2 FJSP LBBD**:
under acyclic precedences, singleton eligibility `{I.energyMach}` on `I.energyOps`, `0 < I.horizon`,
and `T(proc, proc) = 1` with `.off ↔ .proc` diagram conditions, any LBBD iterate sequence using
`M = h + 1` terminates in
`≤ I.horizon ^ (energyTasksFinset (fjspMasterInstance I D c)).card` steps at a globally
`IsFJSPFullFeasible` solution `(mach*, start*, p*)` minimizing the normalized TEC + makespan
objective. -/
theorem lbbd_fjsp_finite_optimal (I : FJSPInstance Op Mach) (D : TransitionDiagram) (c : ℕ → ℝ)
    (hpos : 0 < I.horizon) (hacy : IsAcyclicPrec (precRel (fjspMasterInstance I D c)))
    (hproc : D.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (hEligEnergy : ∀ j ∈ I.energyOps, I.eligible j = {I.energyMach})
    {α lbTEC lbCmax : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (htec_pos : 0 < lbTEC) (hcmax_pos : 0 < lbCmax)
    {s : ℕ → {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)} → ℕ} {q : ℕ → ℝ}
    (hIterMem : ∀ t, s t ∈ lbbdMasterStartSet (fjspMasterInstance I D c))
    (hMasterMin : ∀ t, ∀ s' ∈ fjspSubFeasStartSet I D c,
      α * (1 / lbTEC) * lbbdMinMasterTEC (fjspMasterInstance I D c) (s t) +
          (1 - α) * (1 / lbCmax) * q t ≤
        α * (1 / lbTEC) * lbbdMinMasterTEC (fjspMasterInstance I D c) s' +
          (1 - α) * (1 / lbCmax) * (fjspSubOptCmax I D c s' : ℝ))
    (hFeasCut : ∀ t, s t ∉ fjspSubFeasStartSet I D c → ∀ u, t < u →
      (∃ Inf : Finset {j : Op // j ∈ energyTasksFinset (fjspMasterInstance I D c)},
        Inf.Nonempty ∧ SatisfiesFeasCut (s t) Inf (oneHotOfStart (s u))) ∨
      SatisfiesNoGoodCut I.horizon (oneHotOfStart (s t)) (oneHotOfStart (s u)))
    (hOptCut : ∀ t, s t ∈ fjspSubFeasStartSet I D c →
      q t < (fjspSubOptCmax I D c (s t) : ℝ) → ∀ u, t < u →
      SatisfiesOptCut I.horizon (oneHotOfStart (s t)) (fjspSubOptCmax I D c (s t) : ℝ)
        ((I.horizon : ℝ) + 1) (oneHotOfStart (s u)) (q u)) :
    let M := fjspMasterInstance I D c
    (lbbdMasterStartSet M).ncard ≤ I.horizon ^ (energyTasksFinset M).card ∧
      ∃ T ≤ (lbbdMasterStartSet M).ncard,
        s T ∈ fjspSubFeasStartSet I D c ∧ (fjspSubOptCmax I D c (s T) : ℝ) ≤ q T ∧
        ∃ (machStar : Op → Mach) (startStar : Op → ℕ)
          (pStar : StatePath D .off 0 .off I.horizon),
          IsFJSPFullFeasible I D machStar startStar pStar ∧
          ∀ (mach' : Op → Mach) (start' : Op → ℕ)
            (p' : StatePath D .off 0 .off I.horizon),
            IsFJSPFullFeasible I D mach' start' p' →
              combinedObj α lbTEC lbCmax (pStar.energyCost c)
                  (fjspMakespan I machStar startStar) ≤
                combinedObj α lbTEC lbCmax (p'.energyCost c) (fjspMakespan I mach' start') := by
  classical
  intro M
  have hwSub : 0 ≤ (1 - α) * (1 / lbCmax) :=
    mul_nonneg (sub_nonneg.mpr hα1) (one_div_nonneg.mpr hcmax_pos.le)
  have hconv := lbbd_finite_convergence_optimal
    (hMasterValid := lbbdMasterStartSet_subset M) (w_sub := (1 - α) * (1 / lbCmax))
    (M := (I.horizon : ℝ) + 1) (f_master := fun s' ↦ α * (1 / lbTEC) * lbbdMinMasterTEC M s')
    (objSub := fun s' ↦ (fjspSubOptCmax I D c s' : ℝ))
    hwSub hIterMem hMasterMin hFeasCut hOptCut
  have hcard : Fintype.card {j : Op // j ∈ energyTasksFinset M} = (energyTasksFinset M).card :=
    Fintype.card_coe (energyTasksFinset M)
  obtain ⟨T, hTle, hTfeas, hTq, hTmin⟩ := hconv.2.2.2.2.1
  obtain ⟨zStar, hmStar, htecStar⟩ := exists_master_tec_eq_min hTfeas.1
  obtain ⟨machStar, startStar, hsubStar, hcmaxStar⟩ := exists_fjsp_subproblem_eq_optCmax hTfeas.2
  obtain ⟨pStar, hfullStar, hpStar_cost⟩ :=
    isFJSPFullFeasible_of_master_and_sub hpos hproc hEligEnergy hmStar hsubStar
  refine ⟨hcard ▸ hconv.2.2.2.1, T, hTle, hTfeas, hTq, machStar, startStar, pStar, hfullStar,
    fun mach' start' p' hfull' ↦ ?_⟩
  let s' : {j : Op // j ∈ energyTasksFinset M} → ℕ := fun e ↦ start' e.1 + 1
  obtain ⟨x', z', hm', hsub', htec'⟩ :=
    exists_master_and_fjspSub_of_isFJSPFullFeasible
      I D c hacy hproc h_out h_in hEligEnergy hfull'
  have hs'_mem : ∀ e : {j : Op // j ∈ energyTasksFinset M}, s' e ∈ Finset.Icc 1 I.horizon := by
    intro e
    dsimp only [s']
    have hp := I.procTime_pos e.1 (mach' e.1) (hfull'.1.1 e.1)
    have hh := hfull'.1.2.1 e.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hxEq : ∀ j ∈ energyTasksFinset M, ∀ i ∈ Finset.Icc 1 I.horizon,
      x' j i = masterLiftOneHot M s' j i := by
    intro j hj i hi
    obtain ⟨u, ⟨hu_mem, hu1⟩, _⟩ := exists_unique_binary_one_Icc (hm'.1 j hj) (hm'.2.2.2.1 j hj)
    have hjO : j ∈ I.energyOps := (mem_energyTasksFinset_fjspMasterInstance I D c).mp hj
    have hu_eq : start' j + 1 = u := (hsub'.2 j hjO).2 u hu_mem hu1
    rw [masterLiftOneHot_apply M s' hj i]
    dsimp only [s']
    split_ifs with heq
    · rw [heq, hu_eq]; exact hu1
    · exact (hm'.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ heq ((hsub'.2 j hjO).2 i hi h1).symm
  have hmLift : IsLBBDMasterFeasible M (masterLiftOneHot M s') z' :=
    (isLBBDMasterFeasible_congr_on_energy hxEq).mp hm'
  have hsubLift : IsFJSPLBBDSubFeasible I (masterLiftOneHot M s') mach' start' := by
    refine ⟨hsub'.1, fun j hj ↦ ⟨(hsub'.2 j hj).1, fun i hi hx1 ↦ ?_⟩⟩
    have hjF : j ∈ energyTasksFinset M := (mem_energyTasksFinset_fjspMasterInstance I D c).mpr hj
    rw [← hxEq j hjF i hi] at hx1
    exact (hsub'.2 j hj).2 i hi hx1
  have hs'_in : s' ∈ fjspSubFeasStartSet I D c :=
    ⟨⟨hs'_mem, ⟨z', hmLift⟩⟩, ⟨mach', start', hsubLift⟩⟩
  have hmin_le : lbbdMinMasterTEC M s' ≤ p'.energyCost c := by
    have hinf := lbbdMinMasterTEC_le_of_isLBBDMasterFeasible hmLift
    rw [← lbbdMasterTEC_congr_on_energy hxEq] at hinf
    exact hinf.trans htec'
  have hcmax_le : fjspSubOptCmax I D c s' ≤ fjspMakespan I mach' start' :=
    fjspSubOptCmax_le_makespan hsubLift
  have hopt := hTmin hs'_in
  change α * (1 / lbTEC) * lbbdMinMasterTEC M (s T) +
      (1 - α) * (1 / lbCmax) * (fjspSubOptCmax I D c (s T) : ℝ) ≤
    α * (1 / lbTEC) * lbbdMinMasterTEC M s' +
      (1 - α) * (1 / lbCmax) * (fjspSubOptCmax I D c s' : ℝ) at hopt
  have hLHS : combinedObj α lbTEC lbCmax (pStar.energyCost c) (fjspMakespan I machStar startStar) =
      α * (1 / lbTEC) * lbbdMinMasterTEC M (s T) +
        (1 - α) * (1 / lbCmax) * (fjspSubOptCmax I D c (s T) : ℝ) := by
    rw [combinedObj_def, hpStar_cost, htecStar, hcmaxStar]
  have hRHS : α * (1 / lbTEC) * lbbdMinMasterTEC M s' +
      (1 - α) * (1 / lbCmax) * (fjspSubOptCmax I D c s' : ℝ) ≤
      combinedObj α lbTEC lbCmax (p'.energyCost c) (fjspMakespan I mach' start') := by
    rw [combinedObj_def]
    have hw1 : 0 ≤ α * (1 / lbTEC) := mul_nonneg hα0 (one_div_nonneg.mpr htec_pos.le)
    exact add_le_add (mul_le_mul_of_nonneg_left hmin_le hw1)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcmax_le) hwSub)
  exact hLHS ▸ hopt.trans hRHS

end FJSPFiniteOp

/-- Concrete tight-horizon flexible-routing non-vacuity witness for Section 7.2 FJSP LBBD on
`Op = Fin 2`, `Mach = Fin 2`, `horizon = 8`, `exampleDiagram`, `mach = ![0, 1]`, and
`start = ![3, 6]`: fast machine `1` (`p 1 1 = 2`) finishes tightly at `6 + 2 = 8 = I.horizon`,
whereas slow machine `0` (`p 1 0 = 3`) yields `6 + 3 = 9 > 8`, explicitly falsifying a uniform
`≤ I.horizon` completion bound across all eligible machines, while `M_big = 11 = 8 + 3` witnesses
`IsFJSPFullFeasible`, `IsLBBDMasterFeasible`, `IsFJSPLBBDSubFeasible`, and
`IsFJSPDisjunctiveFeasible`. -/
theorem exists_fjsp_lbbd_tight_witness_fin2 :
    ∃ (I : FJSPInstance (Fin 2) (Fin 2)) (mach : Fin 2 → Fin 2) (start : Fin 2 → ℕ)
      (p : StatePath exampleDiagram .off 0 .off I.horizon)
      (x : Fin 2 → ℕ → ℝ) (z : ℕ → ℕ → ℝ)
      (α : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ) (t : Fin 2 → ℝ),
      I.horizon = 8 ∧
      1 < (I.eligible 1).card ∧
      (0 : Fin 2) ∈ I.eligible 1 ∧
      I.horizon < start 1 + I.procTime 1 0 ∧
      (¬ ∀ (m : Fin 2 → Fin 2) (s : Fin 2 → ℕ),
        IsFJSPScheduleFeasible I m s →
        ∀ i : Fin 2, ∀ k ∈ I.eligible i, s i + I.procTime i k ≤ I.horizon) ∧
      fjspMakespan I mach start = 8 ∧
      (∀ i : Fin 2, ∀ k ∈ I.eligible i, (I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ 11) ∧
      IsFJSPFullFeasible I exampleDiagram mach start p ∧
      IsLBBDMasterFeasible (fjspMasterInstance I exampleDiagram exampleCosts) x z ∧
      IsFJSPLBBDSubFeasible I x mach start ∧
      IsFJSPDisjunctiveFeasible I 11 α β t 8 start := by
  let I : FJSPInstance (Fin 2) (Fin 2) := {
    horizon := 8, energyMach := 0,
    eligible := fun i ↦ if i = 0 then {0} else {0, 1},
    eligible_nonempty := fun i ↦ by fin_cases i <;> decide,
    procTime := fun i k ↦ if i = 0 then 2 else if k = 0 then 3 else 2,
    procTime_pos := fun i k _ ↦ by fin_cases i <;> fin_cases k <;> decide,
    prec := {(0, 1)}, energyOps := {0}
  }
  let mach : Fin 2 → Fin 2 := ![0, 1]
  let start : Fin 2 → ℕ := ![3, 6]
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
  have hSlowMem : (0 : Fin 2) ∈ I.eligible 1 := by decide
  have hSlowGt : I.horizon < start 1 + I.procTime 1 0 := by decide
  have hNotEligHoriz : ¬ ∀ (m : Fin 2 → Fin 2) (s : Fin 2 → ℕ),
      IsFJSPScheduleFeasible I m s →
      ∀ i : Fin 2, ∀ k ∈ I.eligible i, s i + I.procTime i k ≤ I.horizon := fun hAll ↦ by
    have hBad := hAll mach start hSched 1 0 hSlowMem
    omega
  have hMake : fjspMakespan I mach start = 8 := by rw [fjspMakespan_apply]; decide
  have hMBound : ∀ i : Fin 2, ∀ k ∈ I.eligible i,
      (I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ 11 := fun i k hk ↦ by
    fin_cases i <;> fin_cases k <;> simp [I] at hk <;> norm_num [I]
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
  have hred := isEnergyReducedFeasible_of_isFJSPFullFeasible exampleCosts hacy hEligEnergy hfull
  obtain ⟨x, z, hm, hagree, _⟩ :=
    isLBBDMasterFeasible_of_isEnergyReducedFeasible
      (fjspMasterInstance I exampleDiagram exampleCosts) (by decide) h_out h_in hred
  have hsub : IsFJSPLBBDSubFeasible I x mach start := by
    refine ⟨hSched, fun j hj ↦ ⟨(hfull.2.2.2 j hj).1, fun i hi hx1 ↦ ?_⟩⟩
    have hjF : j ∈ energyTasksFinset (fjspMasterInstance I exampleDiagram exampleCosts) :=
      (mem_energyTasksFinset_fjspMasterInstance _ _ _).mpr hj
    exact ((hagree j hjF i hi).mp hx1).symm
  have hDisjRaw := fjspDisjunctive_of_schedule hSched (fun _ _ ↦ rfl) (M := (11 : ℝ))
    (by norm_num) fun i k hk ↦ by
      have hStartLe : (start i : ℝ) ≤ (I.horizon : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) (hSched.2.1 i)
      exact (add_le_add hStartLe le_rfl).trans (hMBound i k hk)
  have hDisj : IsFJSPDisjunctiveFeasible I 11
      (fun i k ↦ if k = mach i then 1 else 0)
      (fun i j ↦ if start i ≤ start j then 1 else 0)
      (fun i ↦ (start i : ℝ)) 8 start := by
    have h8 : (fjspMakespan I mach start : ℝ) = 8 := by rw [hMake]; norm_num
    rwa [h8] at hDisjRaw
  exact ⟨I, mach, start, p, x, z, _, _, _, rfl, by decide, hSlowMem, hSlowGt, hNotEligHoriz,
    hMake, hMBound, hfull, hm, hsub, hDisj⟩

end FJSPGeneralization

end Papers.arxiv_2601_06542
