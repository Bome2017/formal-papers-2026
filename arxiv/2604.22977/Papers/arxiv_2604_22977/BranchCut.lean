module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Dolatkhah, Hossein Hashemi Doulabi,
   Walter Rei, Michel Gendreau, "A Reinforcement-learning-based Column Generation Algorithm for
   Integrated Operating Room Planning and Scheduling", arXiv:2604.22977 (v1),
   https://arxiv.org/abs/2604.22977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2604_22977.Formulations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch-and-Cut / Logic-Based Benders Formulation (`BCMIORPS`)

Formalizes the Branch-and-Cut / logic-based Benders model (`BCMIORPS`): master planning problem and
`MIORPS` relaxation projection, daily sequencing subproblems and optimal recourse value, and
logic-based Benders feasibility and optimality cuts instantiated on `Optimization.IsBendersCut`.

## Main declarations
- `Papers.arxiv_2604_22977.IsBCMIORPSMasterFeasible`
- `Papers.arxiv_2604_22977.MIORPSSchedule.toBCMIORPSMaster`
- `Papers.arxiv_2604_22977.IsBCMIORPSSubproblemFeasible`
- `Papers.arxiv_2604_22977.IsBCMIORPSSubproblemRoomFeasible`
- `Papers.arxiv_2604_22977.bcmiopsSubproblemValue`
- `Papers.arxiv_2604_22977.exists_literalSubproblem_multiRoom_infeasible`
- `Papers.arxiv_2604_22977.exists_literalSubproblem_uncoupled_overtime`
- `Papers.arxiv_2604_22977.isBendersCut_bcmiopsSubproblemValue`
- `Papers.arxiv_2604_22977.exists_literalBendersCut_incumbent_failure`

## Source correspondence
- `main.tex` (`arXiv:2604.22977v1`), Appendix C (`\label{AppendixC}`,
  Table `\ref{tab_9}`, Eqs. `\ref{Eq_8}`–`\ref{Eq_26}`).

## Formalization Notes
Two statement discrepancies in Appendix C (`arXiv:2604.22977v1`, `main.tex` lines 1831–1880):
1. **Multi-room summation in Benders cuts (`arXiv:2604.22977v1`, Eqs. `\ref{Eq_25}`–`\ref{Eq_26}`,
   `main.tex` lines 1857–1880)**: Summing over `k ∈ K_d` makes Part B equal `|\hat{I}_d|(|K_d| - 1)`
   at an incumbent (`sum_literalPartB_at_incumbent`, `exists_literalBendersCut_incumbent_failure`),
   repaired by `satisfiesDayNoGoodCut`, `satisfiesDayBendersOptCut`, `satisfiesNoGoodCut`,
   `satisfiesBendersOptCut`, and `isBendersCut_bcmiopsSubproblemValue`.
2. **Room scoping and overtime coupling (`arXiv:2604.22977v1`, Eqs. `\ref{Eq_16}`–`\ref{Eq_24}`,
   `main.tex` lines 1831–1844)**: `\ref{Eq_18}`–`\ref{Eq_19}` quantify across rooms
   (`exists_literalSubproblem_multiRoom_infeasible`) and `o_{dk}` lacks a completion-time lower
   bound (`exists_literalSubproblem_uncoupled_overtime`), repaired in
   `IsBCMIORPSSubproblemRoomFeasible` and `bcmiopsSubproblemValue`.
-/
@[expose] public section
namespace Papers.arxiv_2604_22977
open Optimization (IsBendersCut IsBinary)
/-! ### 1. `BCMIORPS` master problem and relaxation projection -/
section MasterAndSubproblem
variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]
/-- Objective function of the `BCMIORPS` master problem. -/
def bcmiopsMasterObjective (P : IORPSProblem ι σ δ ρ) (y : δ → ρ → ℝ) (z : ι → ℝ) (α : δ → ℝ) : ℝ :=
  (∑ i ∈ P.elective, P.postponeCost * z i) +
    (∑ d ∈ P.days, ∑ k ∈ P.availRooms d, P.orOpenCost * y d k) + (∑ d ∈ P.days, α d)
@[simp, grind =] lemma bcmiopsMasterObjective_def (P : IORPSProblem ι σ δ ρ) (y : δ → ρ → ℝ)
    (z : ι → ℝ) (α : δ → ℝ) : bcmiopsMasterObjective P y z α = (∑ i ∈ P.elective,
      P.postponeCost * z i) + (∑ d ∈ P.days, ∑ k ∈ P.availRooms d, P.orOpenCost * y d k) +
        (∑ d ∈ P.days, α d) := rfl
/-- Feasibility predicate for the `BCMIORPS` master planning problem. -/
structure IsBCMIORPSMasterFeasible (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ρ → ℝ)
    (y : δ → ρ → ℝ) (z : ι → ℝ) (o : δ → ρ → ℝ) (α : δ → ℝ) : Prop where
  /-- Surgery-day-room assignment indicators `x_{idk}` are binary on feasible triples. -/
  binX : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
    ∀ k ∈ P.availRooms d, IsBinary (x i d k)
  /-- Operating room opening indicators `y_{dk}` are binary. -/
  binY : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, IsBinary (y d k)
  /-- Elective postponement indicators `z_i` are binary. -/
  binZ : ∀ i ∈ P.elective, IsBinary (z i)
  /-- Planned room overtime variables `o_{dk}` are nonnegative. -/
  nonnegO : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, 0 ≤ o d k
  /-- Auxiliary daily overtime cost bounds `α_d` are nonnegative. -/
  nonnegAlpha : ∀ d ∈ P.days, 0 ≤ α d
  /-- Every mandatory surgery is assigned to exactly one room on some day up to its due date. -/
  mandatoryAssign : ∀ i ∈ P.mandatory,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d, x i d k) = 1
  /-- Every elective surgery is either assigned once up to its due date or postponed. -/
  electiveAssign : ∀ i ∈ P.elective,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d, x i d k) + z i = 1
  /-- Total duration assigned to room `k` on day `d` fits within normal shift plus overtime. -/
  roomTimeCapacity : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d,
    (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i, (P.duration i : ℝ) * x i d k) ≤
      (P.normalSlots.card : ℝ) * y d k + o d k
  /-- Total duration of surgeon `l` on day `d` across rooms respects daily availability. -/
  surgeonAvailBound : ∀ l ∈ P.surgeons, ∀ d ∈ P.days, (∑ i ∈ P.surgeonSurgeries l with
    d ≤ P.dueDate i, ∑ k ∈ P.availRooms d, (P.duration i : ℝ) * x i d k) ≤ (P.surgeonAvail l d : ℝ)
  /-- Auxiliary variable `α_d` upper-bounds planned overtime cost across rooms on day `d`. -/
  overtimeCostBound : ∀ d ∈ P.days, (∑ k ∈ P.availRooms d, P.overtimeRate * o d k) ≤ α d
  /-- Planned overtime in room `k` on day `d` vanishes unless opened and respects overtime slots. -/
  overtimeMaxBound : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, o d k ≤ (P.overtimeSlots.card : ℝ) * y d k
/-- Bundled feasible solution to the `BCMIORPS` master problem. -/
structure BCMIORPSMasterSolution (P : IORPSProblem ι σ δ ρ) where
  /-- Surgery-day-room assignment indicator `x_{idk}`. -/
  x : ι → δ → ρ → ℝ
  /-- Operating room opening indicator `y_{dk}`. -/
  y : δ → ρ → ℝ
  /-- Elective surgery postponement indicator `z_i`. -/
  z : ι → ℝ
  /-- Planned overtime slot usage `o_{dk}` in room `k` on day `d`. -/
  o : δ → ρ → ℝ
  /-- Auxiliary daily overtime cost variable `α_d`. -/
  α : δ → ℝ
  /-- Proof that `(x, y, z, o, α)` satisfies all `BCMIORPS` master constraints. -/
  feasible : IsBCMIORPSMasterFeasible P x y z o α
/-- Objective value of a bundled `BCMIORPSMasterSolution`. -/
def BCMIORPSMasterSolution.objective {P : IORPSProblem ι σ δ ρ}
    (m : BCMIORPSMasterSolution P) : ℝ := bcmiopsMasterObjective P m.y m.z m.α
lemma BCMIORPSMasterSolution.objective_def {P : IORPSProblem ι σ δ ρ}
    (m : BCMIORPSMasterSolution P) : m.objective = bcmiopsMasterObjective P m.y m.z m.α := rfl
private lemma activeSet_card_eq_sum {P : IORPSProblem ι σ δ ρ} {x : ι → δ → ρ → ℕ → ℝ}
    {y : δ → ρ → ℝ} {z : ι → ℝ} (h : IsMIORPSFeasible P x y z) {d : δ} (hd : d ∈ P.days)
    {k : ρ} (hk : k ∈ P.availRooms d) {T : Finset ℕ} (hT : T ⊆ P.allSlots)
    [DecidablePred fun t ↦ ∃ i ∈ P.allSurgeries, d ≤ P.dueDate i ∧
      ∃ t' ∈ P.startSlots i, x i d k t' = 1 ∧ IsActiveSlot (P.duration i) t t'] :
    (((T.filter fun t ↦ ∃ i ∈ P.allSurgeries, d ≤ P.dueDate i ∧
      ∃ t' ∈ P.startSlots i, x i d k t' = 1 ∧ IsActiveSlot (P.duration i) t t').card : ℕ) : ℝ) =
      ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i, ∑ t' ∈ P.startSlots i,
        x i d k t' * ((T.filter (IsActiveSlot (P.duration i) · t')).card : ℝ) := by
  let S := T.filter fun t ↦ ∃ i ∈ P.allSurgeries, d ≤ P.dueDate i ∧
    ∃ t' ∈ P.startSlots i, x i d k t' = 1 ∧ IsActiveSlot (P.duration i) t t'
  have hSlot : ∀ t ∈ T, (if t ∈ S then (1 : ℝ) else 0) = ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d k t' := fun t ht ↦ by
    split_ifs with htS
    · rcases (Finset.mem_filter.mp htS).2 with ⟨i₀, hi₀, hdd₀, t₀', ht₀', hx1, hAct₀⟩
      have h0 : ∀ i ∈ P.allSurgeries.filter (d ≤ P.dueDate ·),
          0 ≤ ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d k t' :=
        fun i hi ↦ Finset.sum_nonneg fun t' ht' ↦ (h.binX i (Finset.mem_filter.mp hi).1 d hd
          (Finset.mem_filter.mp hi).2 k hk t' (Finset.mem_filter.mp ht').1).nonneg
      exact le_antisymm ((hx1 ▸ Finset.single_le_sum (fun t' ht' ↦ (h.binX i₀ hi₀ d hd hdd₀ k hk t'
        (Finset.mem_filter.mp ht').1).nonneg) (Finset.mem_filter.mpr ⟨ht₀', hAct₀⟩)).trans
          (Finset.single_le_sum h0 (Finset.mem_filter.mpr ⟨hi₀, hdd₀⟩)))
            (h.roomCapacity d hd k hk t (hT ht))
    · symm; refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
      rw [Finset.mem_filter] at hi ht'; exact (h.binX i hi.1 d hd hi.2 k hk t' ht'.1).resolve_right
        fun h1 ↦ htS (Finset.mem_filter.mpr ⟨ht, i, hi.1, hi.2, t', ht'.1, h1, ht'.2⟩)
  rw [show (S.card : ℝ) = ∑ t ∈ T, if t ∈ S then (1 : ℝ) else 0 by simp [S],
    Finset.sum_congr rfl hSlot, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
private lemma overtimeSlots_active_card_le (N dur t' : ℕ) {ovt : Finset ℕ}
    (hPos : ∀ u ∈ ovt, 0 < u) (hDisj : Disjoint (Finset.Icc 1 N) ovt) (hdur : 0 < dur)
    (ht' : 0 < t') : (ovt.filter (IsActiveSlot dur · t')).card ≤ overtimeUnits N dur t' := by
  refine (Finset.card_le_card (t := Finset.Icc (max t' (N + 1)) (t' + dur - 1)) fun u hu ↦ ?_).trans
    (by rw [Nat.card_Icc, overtimeUnits_def]; split_ifs <;> omega)
  rw [Finset.mem_filter, isActiveSlot_iff_mem_Icc ht' hdur] at hu
  have huNot := Finset.disjoint_right.mp hDisj hu.1; rw [Finset.mem_Icc, not_and, not_le] at huNot
  exact Finset.mem_Icc.mpr ⟨max_le hu.2.1 (huNot (hPos u hu.1)), hu.2.2⟩
/-- Projecting a feasible `MIORPSSchedule` onto `BCMIORPS` master variables. -/
noncomputable def MIORPSSchedule.toBCMIORPSMaster {P : IORPSProblem ι σ δ ρ} (s : MIORPSSchedule P)
    (hFinish : ∀ i ∈ P.allSurgeries, ∀ t ∈ P.startSlots i,
      Finset.Icc t (t + P.duration i - 1) ⊆ P.allSlots) : BCMIORPSMasterSolution P :=
  let activeSet (d : δ) (k : ρ) : Finset ℕ := P.allSlots.filter fun t ↦ ∃ i ∈ P.allSurgeries,
    d ≤ P.dueDate i ∧ ∃ t' ∈ P.startSlots i, s.x i d k t' = 1 ∧ IsActiveSlot (P.duration i) t t'
  let oVal (d : δ) (k : ρ) : ℝ := ((activeSet d k ∩ P.overtimeSlots).card : ℝ)
  { x := fun i d k ↦ ∑ t ∈ P.startSlots i, s.x i d k t, y := s.y, z := s.z, o := oVal
    α := fun d ↦ max 0 (∑ k ∈ P.availRooms d, P.overtimeRate * oVal d k)
    feasible := by
      classical
      have hEmp : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, s.y d k = 0 → activeSet d k = ∅ :=
        fun d hd k hk hy0 ↦ Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
          rcases (Finset.mem_filter.mp ht).2 with ⟨i, hi, hdd, t', ht', hx1, _⟩
          linarith [(s.feasible.roomOpened i hi d hd hdd k hk t' ht').trans_eq hy0]
      refine ⟨fun i hi d hd hdd k hk ↦ ?_, s.feasible.binY, s.feasible.binZ,
        fun _ _ _ _ ↦ Nat.cast_nonneg _, fun _ _ ↦ le_max_left _ _, fun i hi ↦ by
          simpa [Finset.sum_comm (s := P.availRooms _)] using s.feasible.mandatoryAssign i hi,
        fun i hi ↦ by
          simpa [Finset.sum_comm (s := P.availRooms _)] using s.feasible.electiveAssign i hi,
        fun d hd k hk ↦ ?_,
        fun l hl d hd ↦ by simpa only [Finset.mul_sum] using s.feasible.surgeonAvailBound l hl d hd,
        fun _ _ ↦ le_max_right _ _, fun d hd k hk ↦ ?_⟩
      · by_cases hzero : ∀ t ∈ P.startSlots i, s.x i d k t = 0
        · exact Or.inl (Finset.sum_eq_zero hzero)
        · push Not at hzero; obtain ⟨t₀, ht₀, hne⟩ := hzero
          have h0 : ∀ d' ∈ P.days.filter (· ≤ P.dueDate i), ∀ k' ∈ P.availRooms d',
              ∀ t ∈ P.startSlots i, 0 ≤ s.x i d' k' t := fun d' hd' k' hk' t ht ↦
            (s.feasible.binX i hi d' (Finset.mem_filter.mp hd').1 (Finset.mem_filter.mp hd').2
              k' hk' t ht).nonneg
          have hhd : d ∈ P.days.filter (· ≤ P.dueDate i) := Finset.mem_filter.mpr ⟨hd, hdd⟩
          have hDay := (Finset.single_le_sum (fun k' hk' ↦ Finset.sum_nonneg (h0 d hhd k' hk'))
            hk).trans (Finset.single_le_sum (fun d' hd' ↦ Finset.sum_nonneg fun k' hk' ↦
              Finset.sum_nonneg (h0 d' hd' k' hk')) hhd)
          have hLe : (∑ t ∈ P.startSlots i, s.x i d k t) ≤ 1 := (P.mem_allSurgeries.mp hi).elim
            (fun hi1 ↦ hDay.trans_eq (s.feasible.mandatoryAssign i hi1))
            (fun hi2 ↦ by linarith [hDay, s.feasible.electiveAssign i hi2,
              (s.feasible.binZ i hi2).nonneg])
          exact Or.inr (le_antisymm hLe ((s.feasible.binX i hi d hd hdd k hk t₀ ht₀).resolve_left
            hne ▸ Finset.single_le_sum (h0 d hhd k hk) ht₀))
      · have hCard : ((activeSet d k).card : ℝ) = ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
            (P.duration i : ℝ) * ∑ t' ∈ P.startSlots i, s.x i d k t' := by
          dsimp only [activeSet]; rw [activeSet_card_eq_sum s.feasible hd hk Finset.Subset.rfl]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiAll := (Finset.mem_filter.mp hi).1; have hdurPos := P.duration_pos i hiAll
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' ht' ↦ ?_
          rw [show P.allSlots.filter (IsActiveSlot (P.duration i) · t') =
              Finset.Icc t' (t' + P.duration i - 1) by
            ext t; rw [Finset.mem_filter, isActiveSlot_iff_mem_Icc
              (P.allSlots_pos t' (P.startSlots_subset i hiAll ht')) hdurPos, ← Finset.mem_Icc]
            exact and_iff_right_of_imp (hFinish i hiAll t' ht' ·), Nat.card_Icc,
            show t' + P.duration i - 1 + 1 - t' = P.duration i by omega, mul_comm]
        rw [← hCard]; dsimp [oVal]; rcases s.feasible.binY d hd k hk with hy0 | hy1
        · simp [hy0, hEmp d hd k hk hy0]
        · rw [hy1, mul_one]; exact_mod_cast (Finset.card_le_card
            (t := P.normalSlots ∪ (activeSet d k ∩ P.overtimeSlots)) fun t ht ↦
              Finset.mem_union.mpr ((P.mem_allSlots.mp (Finset.mem_filter.mp ht).1).imp_right
                fun ho ↦ Finset.mem_inter.mpr ⟨ht, ho⟩)).trans (Finset.card_union_le _ _)
      · dsimp [oVal]; rcases s.feasible.binY d hd k hk with hy0 | hy1
        · simp [hy0, hEmp d hd k hk hy0]
        · rw [hy1, mul_one]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right }
/-- Under contiguous 1-based normal slots disjoint from overtime slots and nonnegative overtime
rate, the projected `BCMIORPS` master objective lower-bounds the `MIORPS` objective. -/
theorem bcmiopsMasterObjective_toBCMIORPSMaster {P : IORPSProblem ι σ δ ρ} (s : MIORPSSchedule P)
    (hNormal : ∀ t ∈ P.normalSlots, t ≤ P.normalSlots.card)
    (hDisj : Disjoint P.normalSlots P.overtimeSlots)
    (hFinish : ∀ i ∈ P.allSurgeries, ∀ t ∈ P.startSlots i,
      Finset.Icc t (t + P.duration i - 1) ⊆ P.allSlots) (hOvt : 0 ≤ P.overtimeRate) :
    (s.toBCMIORPSMaster hFinish).objective ≤ s.objective := by
  classical
  rw [BCMIORPSMasterSolution.objective_def, bcmiopsMasterObjective_def,
    MIORPSSchedule.objective_def, miorpsObjective_def]
  have hDisjIcc : Disjoint (Finset.Icc 1 P.normalSlots.card) P.overtimeSlots :=
    (Finset.eq_of_subset_of_card_le (fun t ht ↦ Finset.mem_Icc.mpr
      ⟨P.allSlots_pos t (P.mem_allSlots.mpr (Or.inl ht)), hNormal t ht⟩)
      (by rw [Nat.card_Icc]; omega)) ▸ hDisj
  have hSwap : (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
      ∑ k ∈ P.availRooms d, ∑ t ∈ P.startSlots i, P.surgeryCost i t * s.x i d k t) =
      ∑ d ∈ P.days, ∑ k ∈ P.availRooms d, ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
        ∑ t' ∈ P.startSlots i, P.overtimeRate *
          ((overtimeUnits P.normalSlots.card (P.duration i) t' : ℕ) : ℝ) * s.x i d k t' := by
    simp only [IORPSProblem.surgeryCost_def, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [← Finset.sum_filter, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
  refine add_le_add le_rfl (hSwap ▸ Finset.sum_le_sum fun d hd ↦ ?_)
  have hNonneg : 0 ≤ ∑ k ∈ P.availRooms d, P.overtimeRate * (s.toBCMIORPSMaster hFinish).o d k :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg hOvt
      ((s.toBCMIORPSMaster hFinish).feasible.nonnegO d hd k hk)
  dsimp only [MIORPSSchedule.toBCMIORPSMaster] at hNonneg ⊢
  rw [max_eq_right hNonneg]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hInter : @Finset.filter ℕ (fun t ↦ ∃ i ∈ P.allSurgeries, d ≤ P.dueDate i ∧
      ∃ t' ∈ P.startSlots i, s.x i d k t' = 1 ∧ IsActiveSlot (P.duration i) t t') _ P.allSlots ∩
      P.overtimeSlots = P.overtimeSlots.filter fun t ↦ ∃ i ∈ P.allSurgeries, d ≤ P.dueDate i ∧
        ∃ t' ∈ P.startSlots i, s.x i d k t' = 1 ∧ IsActiveSlot (P.duration i) t t' := by
    ext t; simp only [Finset.mem_inter, Finset.mem_filter, IORPSProblem.mem_allSlots]; tauto
  rw [hInter, activeSet_card_eq_sum s.feasible hd hk (T := P.overtimeSlots)
    Finset.subset_union_right, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t' ht' ↦ ?_
  have hiAll := (Finset.mem_filter.mp hi).1; have hdd := (Finset.mem_filter.mp hi).2
  rw [← mul_assoc, mul_right_comm P.overtimeRate _ (s.x i d k t')]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (overtimeSlots_active_card_le
    P.normalSlots.card (P.duration i) t'
    (fun u hu ↦ P.allSlots_pos u (P.mem_allSlots.mpr (Or.inr hu))) hDisjIcc
    (P.duration_pos i hiAll) (P.allSlots_pos t' (P.startSlots_subset i hiAll ht'))))
    (mul_nonneg hOvt (s.feasible.binX i hiAll d hd hdd k hk t' ht').nonneg)
/-! ### 2. Daily sequencing subproblems, recourse value, and subproblem counterexamples -/
/-- Surgeries assigned by master allocation `x` to some available room on day `d` up to due date. -/
noncomputable def dayAssignedOf (P : IORPSProblem ι σ δ ρ) (d : δ) (x : ι → δ → ρ → ℝ) : Finset ι :=
  P.allSurgeries.filter (fun i ↦ d ≤ P.dueDate i ∧ ∃ k ∈ P.availRooms d, x i d k = 1)
@[simp, grind =] lemma mem_dayAssignedOf {P : IORPSProblem ι σ δ ρ} {d : δ} {x : ι → δ → ρ → ℝ}
    {i : ι} : i ∈ dayAssignedOf P d x ↔
      i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ ∃ k ∈ P.availRooms d, x i d k = 1 := by
  simp [dayAssignedOf]
/-- Surgeries assigned by master allocation `x` to room `k` on day `d` up to due date. -/
noncomputable def roomAssignedOf (P : IORPSProblem ι σ δ ρ) (d : δ) (x : ι → δ → ρ → ℝ)
    (k : ρ) : Finset ι :=
  P.allSurgeries.filter (fun i ↦ d ≤ P.dueDate i ∧ x i d k = 1)
@[simp, grind =] lemma mem_roomAssignedOf {P : IORPSProblem ι σ δ ρ} {d : δ} {x : ι → δ → ρ → ℝ}
    {k : ρ} {i : ι} : i ∈ roomAssignedOf P d x k ↔
      i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ x i d k = 1 := by simp [roomAssignedOf]
section Subproblem
variable [PartialOrder ι]
/-- Literal feasibility predicate for the `BCMIORPS` day-`d` scheduling subproblem. -/
structure IsBCMIORPSSubproblemFeasible (P : IORPSProblem ι σ δ ρ) (d : δ) (assigned : Finset ι)
    (M β : ℝ) (xSub c : ι → ℝ) (ySeq : ι → ι → ℝ) (o : ρ → ℝ) : Prop where
  /-- Subproblem postponement indicators `x_i` are binary on surgeries assigned to day `d`. -/
  binX : ∀ i ∈ assigned, IsBinary (xSub i)
  /-- Pairwise sequencing indicators `y_{ii'}` are binary for ordered pairs in `assigned`. -/
  binY : ∀ i ∈ assigned, ∀ i' ∈ assigned, i' < i → IsBinary (ySeq i i')
  /-- Surgery completion times `c_i` are nonnegative. -/
  nonnegC : ∀ i ∈ assigned, 0 ≤ c i
  /-- Room overtime variables `o_{dk}` are nonnegative. -/
  nonnegO : ∀ k ∈ P.availRooms d, 0 ≤ o k
  /-- Auxiliary subproblem objective variable `β_d` is nonnegative. -/
  nonnegBeta : 0 ≤ β
  /-- Auxiliary variable `β_d` upper-bounds daily overtime cost plus postponement cost. -/
  objBound : (∑ k ∈ P.availRooms d, P.overtimeRate * o k) +
    (∑ i ∈ P.elective ∩ assigned, P.postponeCost * xSub i) ≤ β
  /-- Every non-postponed surgery completes no earlier than its duration `t_i`. -/
  completionLower : ∀ i ∈ assigned, (P.duration i : ℝ) * (1 - xSub i) ≤ c i
  /-- Literal forward disjunctive sequencing constraint quantified over all `i, i' ∈ assigned`. -/
  roomDisjunctive1 : ∀ k ∈ P.availRooms d, ∀ i ∈ assigned, ∀ i' ∈ assigned, i' < i →
    c i' + (P.duration i : ℝ) - M * (1 - ySeq i i' + xSub i + xSub i') ≤ c i
  /-- Literal backward disjunctive sequencing constraint quantified over all `i, i' ∈ assigned`. -/
  roomDisjunctive2 : ∀ k ∈ P.availRooms d, ∀ i ∈ assigned, ∀ i' ∈ assigned, i' < i →
    c i + (P.duration i' : ℝ) - M * (ySeq i i' + xSub i + xSub i') ≤ c i'
  /-- Forward disjunctive sequencing constraint for surgeries sharing surgeon `l`. -/
  surgeonDisjunctive1 : ∀ l ∈ P.surgeons, ∀ i ∈ assigned ∩ P.surgeonSurgeries l,
    ∀ i' ∈ assigned ∩ P.surgeonSurgeries l, i' < i →
    c i' + (P.duration i : ℝ) - M * (1 - ySeq i i' + xSub i + xSub i') ≤ c i
  /-- Backward disjunctive sequencing constraint for surgeries sharing surgeon `l`. -/
  surgeonDisjunctive2 : ∀ l ∈ P.surgeons, ∀ i ∈ assigned ∩ P.surgeonSurgeries l,
    ∀ i' ∈ assigned ∩ P.surgeonSurgeries l, i' < i →
    c i + (P.duration i' : ℝ) - M * (ySeq i i' + xSub i + xSub i') ≤ c i'
  /-- Mandatory surgeries assigned to day `d` cannot be postponed in the subproblem. -/
  mandatoryFixed : ∀ i ∈ P.mandatory ∩ assigned, xSub i = 0
  /-- Completion times do not exceed the total daily slot horizon `|T|`. -/
  completionUpper : ∀ i ∈ assigned, c i ≤ (P.allSlots.card : ℝ)
  /-- Room overtime variables do not exceed the overtime slot capacity `|T₂|`. -/
  overtimeUpper : ∀ k ∈ P.availRooms d, o k ≤ (P.overtimeSlots.card : ℝ)
/-- Two scheduled surgeries sharing a surgeon in a feasible `BCMIORPS` subproblem do not overlap. -/
theorem bcmiopsSubproblem_surgeon_nonoverlap {P : IORPSProblem ι σ δ ρ} {d : δ}
    {assigned : Finset ι} {M β : ℝ} {xSub c : ι → ℝ} {ySeq : ι → ι → ℝ} {o : ρ → ℝ}
    (hS : IsBCMIORPSSubproblemFeasible P d assigned M β xSub c ySeq o) {l : σ} (hl : l ∈ P.surgeons)
    {i i' : ι} (hi : i ∈ assigned ∩ P.surgeonSurgeries l)
    (hi' : i' ∈ assigned ∩ P.surgeonSurgeries l) (hlt : i' < i) (hxi : xSub i = 0)
    (hxi' : xSub i' = 0) : c i' + (P.duration i : ℝ) ≤ c i ∨ c i + (P.duration i' : ℝ) ≤ c i' :=
  (hS.binY i (Finset.mem_inter.mp hi).1 i' (Finset.mem_inter.mp hi').1 hlt).elim
    (fun hy ↦ Or.inr <| by
      have h := hS.surgeonDisjunctive2 l hl i hi i' hi' hlt; rw [hy, hxi, hxi'] at h; linarith)
    (fun hy ↦ Or.inl <| by
      have h := hS.surgeonDisjunctive1 l hl i hi i' hi' hlt; rw [hy, hxi, hxi'] at h; linarith)
/-- Repaired room-scoped and overtime-coupled feasibility predicate for day `d`. -/
structure IsBCMIORPSSubproblemRoomFeasible (P : IORPSProblem ι σ δ ρ) (d : δ) (assigned : Finset ι)
    (roomAssigned : ρ → Finset ι) (M β : ℝ) (xSub c : ι → ℝ) (ySeq : ι → ι → ℝ)
    (o : ρ → ℝ) : Prop where
  /-- Surgeries assigned to each available room `k` belong to the day's assigned set. -/
  roomAssigned_subset : ∀ k ∈ P.availRooms d, roomAssigned k ⊆ assigned
  /-- Subproblem postponement indicators `x_i` are binary on surgeries assigned to day `d`. -/
  binX : ∀ i ∈ assigned, IsBinary (xSub i)
  /-- Pairwise sequencing indicators `y_{ii'}` are binary for ordered pairs in `assigned`. -/
  binY : ∀ i ∈ assigned, ∀ i' ∈ assigned, i' < i → IsBinary (ySeq i i')
  /-- Surgery completion times `c_i` are nonnegative. -/
  nonnegC : ∀ i ∈ assigned, 0 ≤ c i
  /-- Room overtime variables `o_{dk}` are nonnegative. -/
  nonnegO : ∀ k ∈ P.availRooms d, 0 ≤ o k
  /-- Auxiliary subproblem objective variable `β_d` is nonnegative. -/
  nonnegBeta : 0 ≤ β
  /-- Auxiliary variable `β_d` upper-bounds daily overtime cost plus postponement cost. -/
  objBound : (∑ k ∈ P.availRooms d, P.overtimeRate * o k) +
    (∑ i ∈ P.elective ∩ assigned, P.postponeCost * xSub i) ≤ β
  /-- Every non-postponed surgery completes no earlier than its duration `t_i`. -/
  completionLower : ∀ i ∈ assigned, (P.duration i : ℝ) * (1 - xSub i) ≤ c i
  /-- Forward disjunctive sequencing constraint scoped to surgeries in room `k`. -/
  roomDisjunctive1 : ∀ k ∈ P.availRooms d, ∀ i ∈ roomAssigned k, ∀ i' ∈ roomAssigned k, i' < i →
    c i' + (P.duration i : ℝ) - M * (1 - ySeq i i' + xSub i + xSub i') ≤ c i
  /-- Backward disjunctive sequencing constraint scoped to surgeries in room `k`. -/
  roomDisjunctive2 : ∀ k ∈ P.availRooms d, ∀ i ∈ roomAssigned k, ∀ i' ∈ roomAssigned k, i' < i →
    c i + (P.duration i' : ℝ) - M * (ySeq i i' + xSub i + xSub i') ≤ c i'
  /-- Forward disjunctive sequencing constraint for surgeries sharing surgeon `l`. -/
  surgeonDisjunctive1 : ∀ l ∈ P.surgeons, ∀ i ∈ assigned ∩ P.surgeonSurgeries l,
    ∀ i' ∈ assigned ∩ P.surgeonSurgeries l, i' < i →
    c i' + (P.duration i : ℝ) - M * (1 - ySeq i i' + xSub i + xSub i') ≤ c i
  /-- Backward disjunctive sequencing constraint for surgeries sharing surgeon `l`. -/
  surgeonDisjunctive2 : ∀ l ∈ P.surgeons, ∀ i ∈ assigned ∩ P.surgeonSurgeries l,
    ∀ i' ∈ assigned ∩ P.surgeonSurgeries l, i' < i →
    c i + (P.duration i' : ℝ) - M * (ySeq i i' + xSub i + xSub i') ≤ c i'
  /-- Mandatory surgeries assigned to day `d` cannot be postponed in the subproblem. -/
  mandatoryFixed : ∀ i ∈ P.mandatory ∩ assigned, xSub i = 0
  /-- Completion times do not exceed the total daily slot horizon `|T|`. -/
  completionUpper : ∀ i ∈ assigned, c i ≤ (P.allSlots.card : ℝ)
  /-- Room overtime variables do not exceed the overtime slot capacity `|T₂|`. -/
  overtimeUpper : ∀ k ∈ P.availRooms d, o k ≤ (P.overtimeSlots.card : ℝ)
  /-- Coupling constraint lower-bounding overtime `o k` by completion excess past `|T₁|`. -/
  overtimeLink : ∀ k ∈ P.availRooms d, ∀ i ∈ roomAssigned k,
    c i - (P.normalSlots.card : ℝ) ≤ o k + M * xSub i
/-- Scheduled surgeries assigned to the same room `k` in a room-scoped subproblem do not overlap. -/
theorem bcmiopsSubproblemRoom_nonoverlap {P : IORPSProblem ι σ δ ρ} {d : δ} {assigned : Finset ι}
    {roomAssigned : ρ → Finset ι} {M β : ℝ} {xSub c : ι → ℝ} {ySeq : ι → ι → ℝ} {o : ρ → ℝ}
    (hS : IsBCMIORPSSubproblemRoomFeasible P d assigned roomAssigned M β xSub c ySeq o)
    {k : ρ} (hk : k ∈ P.availRooms d) {i i' : ι} (hi : i ∈ roomAssigned k)
    (hi' : i' ∈ roomAssigned k) (hlt : i' < i) (hxi : xSub i = 0) (hxi' : xSub i' = 0) :
    c i' + (P.duration i : ℝ) ≤ c i ∨ c i + (P.duration i' : ℝ) ≤ c i' :=
  (hS.binY i (hS.roomAssigned_subset k hk hi) i' (hS.roomAssigned_subset k hk hi') hlt).elim
    (fun hy ↦ Or.inr <| by
      have h := hS.roomDisjunctive2 k hk i hi i' hi' hlt; rw [hy, hxi, hxi'] at h; linarith)
    (fun hy ↦ Or.inl <| by
      have h := hS.roomDisjunctive1 k hk i hi i' hi' hlt; rw [hy, hxi, hxi'] at h; linarith)
/-- Every scheduled surgery `i` in room `k` forces `max 0 (c i - |T₁|) ≤ o k`. -/
theorem bcmiopsSubproblemRoom_overtime_lower {P : IORPSProblem ι σ δ ρ} {d : δ}
    {assigned : Finset ι} {roomAssigned : ρ → Finset ι} {M β : ℝ} {xSub c : ι → ℝ}
    {ySeq : ι → ι → ℝ} {o : ρ → ℝ}
    (hSub : IsBCMIORPSSubproblemRoomFeasible P d assigned roomAssigned M β xSub c ySeq o) {k : ρ}
    (hk : k ∈ P.availRooms d) {i : ι} (hi : i ∈ roomAssigned k) (hxi : xSub i = 0) :
    max 0 (c i - (P.normalSlots.card : ℝ)) ≤ o k :=
  max_le (hSub.nonnegO k hk) (by simpa [hxi] using hSub.overtimeLink k hk i hi)
/-- Optimal recourse value `β_d` of the room-scoped day-`d` `BCMIORPS` sequencing subproblem. -/
noncomputable def bcmiopsSubproblemValue (P : IORPSProblem ι σ δ ρ) (d : δ) (M : ℝ)
    (x : ι → δ → ρ → ℝ) : ℝ := sInf {β : ℝ | ∃ xSub c ySeq o,
      IsBCMIORPSSubproblemRoomFeasible P d (dayAssignedOf P d x) (roomAssignedOf P d x) M β
        xSub c ySeq o}
lemma bcmiopsSubproblemValue_def (P : IORPSProblem ι σ δ ρ) (d : δ) (M : ℝ) (x : ι → δ → ρ → ℝ) :
    bcmiopsSubproblemValue P d M x = sInf {β : ℝ | ∃ xSub c ySeq o,
      IsBCMIORPSSubproblemRoomFeasible P d (dayAssignedOf P d x) (roomAssignedOf P d x) M β
        xSub c ySeq o} := rfl
/-- The daily subproblem recourse value `bcmiopsSubproblemValue` is unconditionally nonnegative. -/
theorem bcmiopsSubproblemValue_nonneg (P : IORPSProblem ι σ δ ρ) (d : δ) (M : ℝ)
    (x : ι → δ → ρ → ℝ) : 0 ≤ bcmiopsSubproblemValue P d M x :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hSub⟩ ↦ hSub.nonnegBeta
/-- Any feasible room-scoped day-`d` subproblem solution upper-bounds `bcmiopsSubproblemValue`. -/
theorem bcmiopsSubproblemValue_le_of_roomFeasible {P : IORPSProblem ι σ δ ρ} {d : δ} {M β : ℝ}
    {x : ι → δ → ρ → ℝ} {xSub c : ι → ℝ} {ySeq : ι → ι → ℝ} {o : ρ → ℝ}
    (hSub : IsBCMIORPSSubproblemRoomFeasible P d (dayAssignedOf P d x) (roomAssignedOf P d x)
      M β xSub c ySeq o) : bcmiopsSubproblemValue P d M x ≤ β :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h.nonnegBeta⟩ ⟨xSub, c, ySeq, o, hSub⟩
end Subproblem
end MasterAndSubproblem
section SubproblemCounterexample
private lemma lt_singleton_elim {α : Type*} [Preorder α] {q : Prop} {a x y : α}
    (hx : x ∈ ({a} : Finset α)) (hy : y ∈ ({a} : Finset α)) (h : y < x) : q :=
  (lt_irrefl a (by rwa [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at h)).elim
private def multiRoomInst : IORPSProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2) where
  mandatory := {0, 1}; elective := ∅; disjoint_mandatory_elective := Finset.disjoint_empty_right _
  surgeons := {0, 1}; surgeonSurgeries l := {l}; surgeonSurgeries_subset := by decide
  days := {0}; rooms := {0, 1}; availRooms _ := {0, 1}; availRooms_subset _ _ := Finset.Subset.rfl
  normalSlots := {1, 2}; overtimeSlots := ∅; startSlots _ := {1}; startSlots_subset := by decide
  duration _ := 2; duration_pos _ _ := Nat.succ_pos 1; allSlots_pos := by decide
  dueDate _ := 0; surgeonAvail _ _ := 2; postponeCost := 200; orOpenCost := 500; overtimeRate := 100
private def multiRoomSchedule : MIORPSSchedule multiRoomInst where
  x i d k t := if d = 0 ∧ k = i ∧ t = 1 then 1 else 0; y _ _ := 1; z _ := 0
  feasible := by
    let P := multiRoomInst; let hs := @Finset.sum_singleton ℕ ℝ _
    have hPair : (0 : Fin 2) ≠ 1 := by decide
    have hDays : ∀ i : Fin 2, P.days.filter (· ≤ P.dueDate i) = {0} := by decide
    have hSurg : ∀ l, (P.surgeonSurgeries l).filter ((0 : Fin 1) ≤ P.dueDate ·) = {l} := by decide
    refine ⟨fun _ _ _ _ _ _ _ _ _ ↦ by
        split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero],
      fun _ _ _ _ ↦ Optimization.isBinary_one, fun i hi ↦ (Finset.notMem_empty i hi).elim,
      fun i _ ↦ by rw [hDays i, Finset.sum_singleton]; dsimp only [P, multiRoomInst]; rw [
        Finset.sum_pair hPair, hs, hs]; fin_cases i <;> norm_num,
      fun i hi ↦ (Finset.notMem_empty i hi).elim,
      fun d _ k _ _ _ ↦ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ by split_ifs <;> norm_num).trans (by
          rw [Subsingleton.elim d 0,
            (by decide : P.allSurgeries.filter ((0 : Fin 1) ≤ P.dueDate ·) = {0, 1})]
          dsimp only [P, multiRoomInst]; rw [Finset.sum_pair hPair, hs, hs]
          fin_cases k <;> norm_num),
      fun l _ d _ _ _ ↦ (by
        rw [Subsingleton.elim d 0, hSurg l, Finset.sum_singleton]; dsimp only [P, multiRoomInst]
        exact (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ by split_ifs <;> norm_num).trans
            (by rw [Finset.sum_pair hPair, hs, hs]; fin_cases l <;> norm_num)),
      fun l _ d _ ↦ by rw [Subsingleton.elim d 0, hSurg l, Finset.sum_singleton]; dsimp only [P,
        multiRoomInst]; fin_cases l <;> norm_num [Finset.sum_pair hPair],
      fun _ _ _ _ _ _ _ _ _ ↦ by split_ifs <;> norm_num⟩
/-- Multi-room counterexample for the literal `BCMIORPS` subproblem: on a two-room, one-day,
two-mandatory-surgery `IORPSProblem` with `T = {1, 2}` and durations `2`, zero-overtime `MIORPS`
and room-scoped subproblem schedules exist while `IsBCMIORPSSubproblemFeasible` is uninhabited. -/
theorem exists_literalSubproblem_multiRoom_infeasible :
    ∃ (P : IORPSProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2)) (s : MIORPSSchedule P)
      (hFinish : ∀ i ∈ P.allSurgeries, ∀ t ∈ P.startSlots i,
        Finset.Icc t (t + P.duration i - 1) ⊆ P.allSlots),
      P.days = {0} ∧ (P.availRooms 0).card = 2 ∧ P.mandatory.card = 2 ∧ P.allSlots = {1, 2} ∧
      (∀ i ∈ P.mandatory, P.duration i = 2) ∧ 0 < P.postponeCost ∧ 0 < P.orOpenCost ∧
      0 < P.overtimeRate ∧ (∀ k ∈ P.availRooms 0, (s.toBCMIORPSMaster hFinish).o 0 k = 0) ∧
      (s.toBCMIORPSMaster hFinish).α 0 = 0 ∧
      IsBCMIORPSSubproblemRoomFeasible P 0 P.mandatory (fun k ↦ {k}) 2 0 (fun _ ↦ 0) (fun _ ↦ 2)
        (fun _ _ ↦ 0) (fun _ ↦ 0) ∧ ∀ (M β : ℝ) (xSub c : Fin 2 → ℝ) (ySeq : Fin 2 → Fin 2 → ℝ)
          (o : Fin 2 → ℝ), ¬ IsBCMIORPSSubproblemFeasible P 0 P.mandatory M β xSub c ySeq o := by
  let P := multiRoomInst
  have hFinish : ∀ i ∈ P.allSurgeries, ∀ t ∈ P.startSlots i,
      Finset.Icc t (t + P.duration i - 1) ⊆ P.allSlots := by decide
  have hcard : P.allSlots.card = 2 := by decide
  refine ⟨P, multiRoomSchedule, hFinish, rfl, by decide, by decide, by decide, fun _ _ ↦ rfl,
    by norm_num [P, multiRoomInst], by norm_num [P, multiRoomInst], by norm_num [P, multiRoomInst],
    fun _ _ ↦ by simp [MIORPSSchedule.toBCMIORPSMaster, P, multiRoomInst],
    by simp [MIORPSSchedule.toBCMIORPSMaster, P, multiRoomInst],
    ⟨fun k _ ↦ by fin_cases k <;> decide, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ _ _ _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl, le_rfl,
      by simp [P, multiRoomInst], fun _ _ ↦ by norm_num [P, multiRoomInst],
      fun _ _ _ hi _ hi' ↦ lt_singleton_elim hi hi', fun _ _ _ hi _ hi' ↦ lt_singleton_elim hi hi',
      fun _ _ _ hi _ hi' ↦ lt_singleton_elim (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hi').2,
      fun _ _ _ hi _ hi' ↦ lt_singleton_elim (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hi').2,
      fun _ _ ↦ rfl, fun _ _ ↦ by rw [hcard]; norm_num, fun _ _ ↦ by simp [P, multiRoomInst],
      fun _ _ _ _ ↦ by rw [(by decide : P.normalSlots.card = 2)]; norm_num⟩,
    fun M β xSub c ySeq o hSub ↦ ?_⟩
  have hx : ∀ i : Fin 2, xSub i = 0 := fun i ↦ hSub.mandatoryFixed i (by fin_cases i <;> decide)
  have hc : ∀ i : Fin 2, c i = 2 := fun i ↦ le_antisymm
    (by simpa [hcard] using hSub.completionUpper i (by fin_cases i <;> decide)) (by
      have h := hSub.completionLower i (by fin_cases i <;> decide)
      dsimp only [P, multiRoomInst] at h; rw [hx i] at h; norm_num at h; exact h)
  rcases hSub.binY 1 (by decide) 0 (by decide) (by decide) with hy | hy
  · have h := hSub.roomDisjunctive2 0 (by decide) 1 (by decide) 0 (by decide) (by decide)
    dsimp only [P, multiRoomInst] at h; rw [hy, hx 1, hx 0, hc 0, hc 1] at h; norm_num at h
  · have h := hSub.roomDisjunctive1 0 (by decide) 1 (by decide) 0 (by decide) (by decide)
    dsimp only [P, multiRoomInst] at h; rw [hy, hx 1, hx 0, hc 0, hc 1] at h; norm_num at h
private def overtimeInst : IORPSProblem (Fin 1) (Fin 1) (Fin 1) (Fin 2) where
  mandatory := {0}; elective := ∅; disjoint_mandatory_elective := Finset.disjoint_empty_right _
  surgeons := {0}; surgeonSurgeries _ := {0}; surgeonSurgeries_subset := by decide
  days := {0}; rooms := {0, 1}; availRooms _ := {0, 1}; availRooms_subset _ _ := Finset.Subset.rfl
  normalSlots := {1, 2}; overtimeSlots := {3}; startSlots _ := {1}; startSlots_subset := by decide
  duration _ := 3; duration_pos _ _ := Nat.succ_pos 2; allSlots_pos := by decide
  dueDate _ := 0; surgeonAvail _ _ := 3; postponeCost := 200; orOpenCost := 500; overtimeRate := 100
/-- Uncoupled-overtime witness for the literal `BCMIORPS` subproblem: on a two-room `IORPSProblem`
with `T₁ = {1, 2}`, `T₂ = {3}`, horizon-fitting `startSlots`, and one mandatory surgery of duration
`3 > |T₁|`, `IsBCMIORPSSubproblemFeasible` holds at `o = 0, β = 0`, whereas
`IsBCMIORPSSubproblemRoomFeasible` attains `o 0 = 1, β = 100` and forces `1 ≤ o 0 ∧ c^{Ovt} ≤ β`. -/
theorem exists_literalSubproblem_uncoupled_overtime :
    ∃ P : IORPSProblem (Fin 1) (Fin 1) (Fin 1) (Fin 2),
      P.startSlots 0 = P.allSlots.filter (fun t ↦ t + P.duration 0 - 1 ≤ P.allSlots.card) ∧
      (P.availRooms 0).card = 2 ∧ 0 < P.overtimeRate ∧ P.normalSlots.card = 2 ∧ P.duration 0 = 3 ∧
      IsBCMIORPSSubproblemFeasible P 0 P.mandatory 3 0 (fun _ ↦ 0) (fun _ ↦ 3) (fun _ _ ↦ 0)
        (fun _ ↦ 0) ∧ IsBCMIORPSSubproblemRoomFeasible P 0 P.mandatory
          (fun k ↦ if k = 0 then {0} else ∅) 3 100 (fun _ ↦ 0) (fun _ ↦ 3) (fun _ _ ↦ 0)
            (fun k ↦ if k = 0 then 1 else 0) ∧ ∀ (M β : ℝ) (xSub c : Fin 1 → ℝ)
              (ySeq : Fin 1 → Fin 1 → ℝ) (o : Fin 2 → ℝ), IsBCMIORPSSubproblemRoomFeasible P 0
                P.mandatory (fun k ↦ if k = 0 then {0} else ∅) M β xSub c ySeq o →
                  1 ≤ o 0 ∧ P.overtimeRate ≤ β := by
  let P := overtimeInst; have hPair : (0 : Fin 2) ≠ 1 := by decide
  have hAll : P.allSlots.card = 3 := by decide
  have hNorm : P.normalSlots.card = 2 := by decide
  have hOvt : P.overtimeSlots.card = 1 := by decide
  have hNoLt {q : Prop} (i i' : Fin 1) (h : i' < i) : q :=
    (lt_irrefl i (Subsingleton.elim i' i ▸ h)).elim
  refine ⟨P, by rw [hAll]; ext t; simp only [P, overtimeInst, IORPSProblem.allSlots_def,
      Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega,
    by decide, by norm_num [P, overtimeInst], hNorm, rfl,
    ⟨fun _ _ ↦ Optimization.isBinary_zero, fun i _ i' _ ↦ hNoLt i i', fun _ _ ↦ by norm_num,
      fun _ _ ↦ le_rfl, le_rfl, by simp [P, overtimeInst], fun _ _ ↦ by norm_num [P, overtimeInst],
      fun _ _ i _ i' _ ↦ hNoLt i i', fun _ _ i _ i' _ ↦ hNoLt i i', fun _ _ i _ i' _ ↦ hNoLt i i',
      fun _ _ i _ i' _ ↦ hNoLt i i', fun _ _ ↦ rfl, fun _ _ ↦ by rw [hAll]; norm_num,
      fun _ _ ↦ by rw [hOvt]; norm_num⟩,
    ⟨fun _ _ ↦ by split_ifs <;> simp [P, overtimeInst], fun _ _ ↦ Optimization.isBinary_zero,
      fun i _ i' _ ↦ hNoLt i i', fun _ _ ↦ by norm_num, fun _ _ ↦ by split_ifs <;> norm_num,
      by norm_num, by dsimp only [P, overtimeInst]; norm_num [Finset.sum_pair hPair],
      fun _ _ ↦ by norm_num [P, overtimeInst], fun _ _ i _ i' _ ↦ hNoLt i i',
      fun _ _ i _ i' _ ↦ hNoLt i i', fun _ _ i _ i' _ ↦ hNoLt i i', fun _ _ i _ i' _ ↦ hNoLt i i',
      fun _ _ ↦ rfl, fun _ _ ↦ by rw [hAll]; norm_num,
      fun _ _ ↦ by rw [hOvt]; split_ifs <;> norm_num,
      fun _ _ _ hi ↦ by rw [hNorm]; split_ifs at hi ⊢ <;> [norm_num; simp at hi]⟩,
    fun M β xSub c ySeq o hSub ↦ ?_⟩
  have hx0 : xSub 0 = 0 := hSub.mandatoryFixed 0 (by decide)
  have hc0 := hSub.completionLower 0 (by decide); dsimp only [P, overtimeInst] at hc0
  rw [hx0] at hc0; norm_num at hc0
  have h := bcmiopsSubproblemRoom_overtime_lower hSub (k := 0) (by decide) (i := 0) (by decide) hx0
  rw [hNorm] at h; norm_num at h; have hObj := hSub.objBound; dsimp only [P, overtimeInst] at hObj ⊢
  rw [Finset.sum_pair hPair] at hObj; simp only [Finset.empty_inter, Finset.sum_empty] at hObj
  exact ⟨by linarith [le_max_right 0 (c 0 - 2)],
    by linarith [le_max_right 0 (c 0 - 2), hSub.nonnegO 1 (by decide)]⟩
end SubproblemCounterexample
/-! ### 3. Literal room-summed Benders cuts, incumbent failure, and repaired cuts -/
section Cuts
variable {ι δ ρ : Type*}
/-- Literal room-summed no-good feasibility cut over `rooms_d` and `assigned_d`. -/
def satisfiesLiteralNoGoodCut (rooms_d : Finset ρ) (assigned_d : Finset ι) (d : δ)
    (x : ι → δ → ρ → ℝ) : Prop := 1 ≤ ∑ k ∈ rooms_d, ∑ i ∈ assigned_d, (1 - x i d k)
@[simp, grind =] lemma satisfiesLiteralNoGoodCut_iff (rooms_d : Finset ρ) (assigned_d : Finset ι)
    (d : δ) (x : ι → δ → ρ → ℝ) : satisfiesLiteralNoGoodCut rooms_d assigned_d d x ↔
      1 ≤ ∑ k ∈ rooms_d, ∑ i ∈ assigned_d, (1 - x i d k) := Iff.rfl
/-- Literal room-summed Benders optimality cut for day `d`. -/
def satisfiesLiteralBendersOptCut (rooms_d : Finset ρ) (unassigned_d assigned_d : Finset ι) (d : δ)
    (βBar : ℝ) (x : ι → δ → ρ → ℝ) (α_d : ℝ) : Prop :=
  βBar - βBar * ((∑ k ∈ rooms_d, ∑ i ∈ unassigned_d, x i d k) +
    ∑ k ∈ rooms_d, ∑ i ∈ assigned_d, (1 - x i d k)) ≤ α_d
@[simp, grind =] lemma satisfiesLiteralBendersOptCut_iff (rooms_d : Finset ρ)
    (unassigned_d assigned_d : Finset ι) (d : δ) (βBar : ℝ) (x : ι → δ → ρ → ℝ) (α_d : ℝ) :
    satisfiesLiteralBendersOptCut rooms_d unassigned_d assigned_d d βBar x α_d ↔ βBar - βBar *
      ((∑ k ∈ rooms_d, ∑ i ∈ unassigned_d, x i d k) +
        ∑ k ∈ rooms_d, ∑ i ∈ assigned_d, (1 - x i d k)) ≤ α_d := Iff.rfl
/-- Under `∑_{k ∈ rooms_d} x_{idk} = 1`, literal Part B equals `|assigned_d| * (|rooms_d| - 1)`. -/
theorem sum_literalPartB_at_incumbent {rooms_d : Finset ρ} {assigned_d : Finset ι} {d : δ}
    {x : ι → δ → ρ → ℝ} (hInc : ∀ i ∈ assigned_d, (∑ k ∈ rooms_d, x i d k) = 1) :
    (∑ k ∈ rooms_d, ∑ i ∈ assigned_d, (1 - x i d k)) =
      (assigned_d.card : ℝ) * ((rooms_d.card : ℝ) - 1) := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hInc i hi],
    Finset.sum_const, nsmul_eq_mul]
/-- Repaired day-aggregated no-good feasibility cut using `1 - ∑_{k ∈ rooms_d} x_{idk}`. -/
def satisfiesDayNoGoodCut (rooms_d : Finset ρ) (assigned_d : Finset ι) (d : δ)
    (x : ι → δ → ρ → ℝ) : Prop := 1 ≤ ∑ i ∈ assigned_d, (1 - ∑ k ∈ rooms_d, x i d k)
@[simp, grind =] lemma satisfiesDayNoGoodCut_iff (rooms_d : Finset ρ) (assigned_d : Finset ι)
    (d : δ) (x : ι → δ → ρ → ℝ) : satisfiesDayNoGoodCut rooms_d assigned_d d x ↔
      1 ≤ ∑ i ∈ assigned_d, (1 - ∑ k ∈ rooms_d, x i d k) := Iff.rfl
/-- At an incumbent day assignment, `satisfiesDayNoGoodCut` strictly excludes `x`. -/
theorem not_satisfiesDayNoGoodCut_at_incumbent {rooms_d : Finset ρ} {assigned_d : Finset ι} {d : δ}
    {x : ι → δ → ρ → ℝ} (hInc : ∀ i ∈ assigned_d, (∑ k ∈ rooms_d, x i d k) = 1) :
    ¬ satisfiesDayNoGoodCut rooms_d assigned_d d x := by
  rw [satisfiesDayNoGoodCut_iff, Finset.sum_eq_zero fun i hi ↦ by simp [hInc i hi]]; norm_num
/-- Repaired day-aggregated Benders optimality cut for day `d`. -/
def satisfiesDayBendersOptCut (rooms_d : Finset ρ) (unassigned_d assigned_d : Finset ι) (d : δ)
    (βBar : ℝ) (x : ι → δ → ρ → ℝ) (α_d : ℝ) : Prop :=
  βBar - βBar * ((∑ k ∈ rooms_d, ∑ i ∈ unassigned_d, x i d k) +
    ∑ i ∈ assigned_d, (1 - ∑ k ∈ rooms_d, x i d k)) ≤ α_d
@[simp, grind =] lemma satisfiesDayBendersOptCut_iff (rooms_d : Finset ρ)
    (unassigned_d assigned_d : Finset ι) (d : δ) (βBar : ℝ) (x : ι → δ → ρ → ℝ) (α_d : ℝ) :
    satisfiesDayBendersOptCut rooms_d unassigned_d assigned_d d βBar x α_d ↔ βBar - βBar *
      ((∑ k ∈ rooms_d, ∑ i ∈ unassigned_d, x i d k) +
        ∑ i ∈ assigned_d, (1 - ∑ k ∈ rooms_d, x i d k)) ≤ α_d := Iff.rfl
/-- At an incumbent day assignment, Part B vanishes and the cut reduces to `βBar ≤ α_d`. -/
theorem satisfiesDayBendersOptCut_at_incumbent {rooms_d : Finset ρ}
    {unassigned_d assigned_d : Finset ι} {d : δ} {βBar : ℝ} {x : ι → δ → ρ → ℝ} {α_d : ℝ}
    (hIn : ∀ i ∈ assigned_d, (∑ k ∈ rooms_d, x i d k) = 1)
    (hOut : ∀ i ∈ unassigned_d, ∀ k ∈ rooms_d, x i d k = 0) :
    (∑ i ∈ assigned_d, (1 - ∑ k ∈ rooms_d, x i d k)) = 0 ∧
      (satisfiesDayBendersOptCut rooms_d unassigned_d assigned_d d βBar x α_d ↔ βBar ≤ α_d) :=
  have hB := Finset.sum_eq_zero (s := assigned_d) fun i hi ↦ sub_eq_zero.mpr (hIn i hi).symm
  ⟨hB, by rw [satisfiesDayBendersOptCut_iff, Finset.sum_eq_zero fun k hk ↦
    Finset.sum_eq_zero fun i hi ↦ hOut i hi k hk, hB, add_zero, mul_zero, sub_zero]⟩
/-- Repaired pair-indexed binary no-good feasibility cut over assigned surgery-room pairs `S`. -/
def satisfiesNoGoodCut (S : Finset (ι × ρ)) (d : δ) (x : ι → δ → ρ → ℝ) : Prop :=
  1 ≤ ∑ p ∈ S, (1 - x p.1 d p.2)
@[simp, grind =] lemma satisfiesNoGoodCut_iff (S : Finset (ι × ρ)) (d : δ) (x : ι → δ → ρ → ℝ) :
    satisfiesNoGoodCut S d x ↔ 1 ≤ ∑ p ∈ S, (1 - x p.1 d p.2) := Iff.rfl
/-- For binary `x`, `satisfiesNoGoodCut S d x` holds iff at least one pair in `S` is not `1`. -/
theorem satisfiesNoGoodCut_iff_ne {S : Finset (ι × ρ)} {d : δ} {x : ι → δ → ρ → ℝ}
    (hx : ∀ p ∈ S, IsBinary (x p.1 d p.2)) :
    satisfiesNoGoodCut S d x ↔ ∃ p ∈ S, x p.1 d p.2 ≠ 1 := by
  rw [satisfiesNoGoodCut_iff]; refine ⟨fun hSum ↦ ?_, fun ⟨p₀, hp₀, hne⟩ ↦ ?_⟩
  · by_contra! h; linarith [Finset.sum_eq_zero (s := S) fun p hp ↦ sub_eq_zero.mpr (h p hp).symm]
  · linarith [(hx p₀ hp₀).resolve_right hne,
      Finset.single_le_sum (fun p hp ↦ sub_nonneg.mpr (hx p hp).le_one) hp₀]
section PairCuts
variable [DecidableEq ι] [DecidableEq ρ]
/-- Repaired pair-indexed Benders optimality cut for day `d` over universe `U` and `S`. -/
def satisfiesBendersOptCut (U S : Finset (ι × ρ)) (d : δ) (βBar : ℝ) (x : ι → δ → ρ → ℝ)
    (α_d : ℝ) : Prop :=
  βBar - βBar * ((∑ p ∈ U with p ∉ S, x p.1 d p.2) + ∑ p ∈ S, (1 - x p.1 d p.2)) ≤ α_d
@[simp, grind =] lemma satisfiesBendersOptCut_iff (U S : Finset (ι × ρ)) (d : δ) (βBar : ℝ)
    (x : ι → δ → ρ → ℝ) (α_d : ℝ) : satisfiesBendersOptCut U S d βBar x α_d ↔ βBar - βBar *
      ((∑ p ∈ U with p ∉ S, x p.1 d p.2) + ∑ p ∈ S, (1 - x p.1 d p.2)) ≤ α_d := Iff.rfl
/-- When `x` matches `S` on `U`, `satisfiesBendersOptCut` reduces to `βBar ≤ α_d`. -/
theorem satisfiesBendersOptCut_at_incumbent {U S : Finset (ι × ρ)} {d : δ} {βBar : ℝ}
    {x : ι → δ → ρ → ℝ} {α_d : ℝ} (hIn : ∀ p ∈ S, x p.1 d p.2 = 1)
    (hOut : ∀ p ∈ U, p ∉ S → x p.1 d p.2 = 0) :
    satisfiesBendersOptCut U S d βBar x α_d ↔ βBar ≤ α_d := by
  rw [satisfiesBendersOptCut_iff,
    Finset.sum_eq_zero fun p hp ↦ hOut p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2,
    Finset.sum_eq_zero fun p hp ↦ sub_eq_zero.mpr (hIn p hp).symm, add_zero, mul_zero, sub_zero]
/-- Away from `S`, when `0 ≤ βBar`, `0 ≤ α_d`, and binary `x` differs from `S`, the cut holds. -/
theorem satisfiesBendersOptCut_off_incumbent {U S : Finset (ι × ρ)} {d : δ} {βBar : ℝ}
    {x : ι → δ → ρ → ℝ} {α_d : ℝ} (hβ : 0 ≤ βBar) (hα : 0 ≤ α_d)
    (hx : ∀ p ∈ U ∪ S, IsBinary (x p.1 d p.2))
    (hDiff : (∃ p ∈ S, x p.1 d p.2 ≠ 1) ∨ (∃ p ∈ U, p ∉ S ∧ x p.1 d p.2 ≠ 0)) :
    satisfiesBendersOptCut U S d βBar x α_d := by
  have h0 : ∀ p ∈ U.filter (· ∉ S), 0 ≤ x p.1 d p.2 := fun p hp ↦
    (hx p (Finset.mem_union_left S (Finset.mem_filter.mp hp).1)).nonneg
  have h1 : ∀ p ∈ S, 0 ≤ 1 - x p.1 d p.2 := fun p hp ↦
    sub_nonneg.mpr (hx p (Finset.mem_union_right U hp)).le_one
  refine (satisfiesBendersOptCut_iff ..).mpr (le_trans (sub_nonpos_of_le
    (le_mul_of_one_le_right hβ ?_)) hα)
  rcases hDiff with ⟨p₀, hp₀, hne⟩ | ⟨p₀, hp₀U, hp₀NotS, hne⟩
  · linarith [Finset.sum_nonneg h0, Finset.single_le_sum h1 hp₀,
      (hx p₀ (Finset.mem_union_right U hp₀)).resolve_right hne]
  · linarith [Finset.sum_nonneg h1, Finset.single_le_sum h0 (Finset.mem_filter.mpr ⟨hp₀U, hp₀NotS⟩),
      (hx p₀ (Finset.mem_union_left S hp₀U)).resolve_left hne]
/-- For binary `x`, the optimality cut RHS equals `βBar - m * βBar` for Hamming distance `m`. -/
theorem bendersOptCut_rhs_eq_neg_nat_mul (U S : Finset (ι × ρ)) (d : δ) (βBar : ℝ)
    {x : ι → δ → ρ → ℝ} (hx : ∀ p ∈ U ∪ S, IsBinary (x p.1 d p.2)) :
    let m := (U.filter (fun p ↦ p ∉ S ∧ x p.1 d p.2 = 1)).card +
      (S.filter (fun p ↦ x p.1 d p.2 = 0)).card
    βBar - βBar * ((∑ p ∈ U with p ∉ S, x p.1 d p.2) + ∑ p ∈ S, (1 - x p.1 d p.2)) =
      βBar - (m : ℝ) * βBar := by
  classical
  rw [Finset.sum_congr rfl (g := fun p ↦ if x p.1 d p.2 = 1 then (1 : ℝ) else 0) fun p hp ↦
      (hx p (Finset.mem_union_left S (Finset.mem_filter.mp hp).1)).elim (by simp [·]) (by simp [·]),
    Finset.sum_congr rfl (g := fun p ↦ if x p.1 d p.2 = 0 then (1 : ℝ) else 0) fun p hp ↦
      (hx p (Finset.mem_union_right U hp)).elim (by simp [·]) (by simp [·]),
    Finset.sum_boole, Finset.sum_boole, Finset.filter_filter]; push_cast; ring
private theorem isBendersCut_bendersOptCut (U S : Finset (ι × ρ)) (d : δ) (βBar : ℝ) (hβ : 0 ≤ βBar)
    (v : (ι → δ → ρ → ℝ) → ℝ) (hv0 : ∀ x, (∀ p ∈ U ∪ S, IsBinary (x p.1 d p.2)) → 0 ≤ v x)
    (hvI : ∀ x, (∀ p ∈ S, x p.1 d p.2 = 1) → (∀ p ∈ U, p ∉ S → x p.1 d p.2 = 0) → βBar ≤ v x) :
    IsBendersCut {x : ι → δ → ρ → ℝ | ∀ p ∈ U ∪ S, IsBinary (x p.1 d p.2)} v (fun x ↦ βBar -
      βBar * ((∑ p ∈ U with p ∉ S, x p.1 d p.2) + ∑ p ∈ S, (1 - x p.1 d p.2))) := by
  rw [Optimization.isBendersCut_iff]; intro x hx; change satisfiesBendersOptCut U S d βBar x (v x)
  by_cases hM : (∀ p ∈ S, x p.1 d p.2 = 1) ∧ (∀ p ∈ U, p ∉ S → x p.1 d p.2 = 0)
  · exact (satisfiesBendersOptCut_at_incumbent hM.1 hM.2).mpr (hvI x hM.1 hM.2)
  · rw [not_and_or] at hM; push Not at hM
    exact satisfiesBendersOptCut_off_incumbent hβ (hv0 x hx) hx hM
end PairCuts
end Cuts
section RecourseBendersCut
variable {ι σ δ ρ : Type*} [DecidableEq ι] [PartialOrder ι] [LinearOrder δ]
private lemma isBCMIORPSSubproblemRoomFeasible_imp {P : IORPSProblem ι σ δ ρ} {d : δ}
    {a₁ a₂ : Finset ι} {r₁ r₂ : ρ → Finset ι} {M β : ℝ} {xSub c : ι → ℝ} {ySeq : ι → ι → ℝ}
    {o : ρ → ℝ} (ha : a₁ = a₂) (hr : ∀ k ∈ P.availRooms d, r₁ k = r₂ k)
    (h : IsBCMIORPSSubproblemRoomFeasible P d a₁ r₁ M β xSub c ySeq o) :
    IsBCMIORPSSubproblemRoomFeasible P d a₂ r₂ M β xSub c ySeq o := by
  subst ha; exact ⟨fun k hk ↦ hr k hk ▸ h.roomAssigned_subset k hk, h.binX, h.binY, h.nonnegC,
    h.nonnegO, h.nonnegBeta, h.objBound, h.completionLower,
    fun k hk ↦ hr k hk ▸ h.roomDisjunctive1 k hk, fun k hk ↦ hr k hk ▸ h.roomDisjunctive2 k hk,
    h.surgeonDisjunctive1, h.surgeonDisjunctive2, h.mandatoryFixed, h.completionUpper,
    h.overtimeUpper, fun k hk ↦ hr k hk ▸ h.overtimeLink k hk⟩
/-- The pair-indexed Benders optimality cut at `bcmiopsSubproblemValue P d M xBar` is a valid
`Optimization.IsBendersCut` for `bcmiopsSubproblemValue P d M` and is tight at `xBar`. -/
theorem isBendersCut_bcmiopsSubproblemValue [DecidableEq ρ] (P : IORPSProblem ι σ δ ρ) (d : δ)
    (M : ℝ) (xBar : ι → δ → ρ → ℝ) (hxBar : ∀ p ∈ (P.allSurgeries.filter (d ≤ P.dueDate ·)) ×ˢ
      P.availRooms d, IsBinary (xBar p.1 d p.2)) :
    let U := (P.allSurgeries.filter (d ≤ P.dueDate ·)) ×ˢ P.availRooms d
    let S := U.filter (fun p ↦ xBar p.1 d p.2 = 1)
    let cut : (ι → δ → ρ → ℝ) → ℝ := fun x ↦ bcmiopsSubproblemValue P d M xBar *
      (1 - ((∑ p ∈ U with p ∉ S, x p.1 d p.2) + (∑ p ∈ S, (1 - x p.1 d p.2))))
    IsBendersCut {x : ι → δ → ρ → ℝ | ∀ p ∈ U, IsBinary (x p.1 d p.2)}
      (bcmiopsSubproblemValue P d M) cut ∧ cut xBar = bcmiopsSubproblemValue P d M xBar := by
  intro U S cut; have hUS : U ∪ S = U := Finset.union_eq_left.mpr (Finset.filter_subset _ _)
  refine ⟨?_, ?_⟩
  · rw [show cut = fun x ↦ bcmiopsSubproblemValue P d M xBar - bcmiopsSubproblemValue P d M xBar *
        ((∑ p ∈ U with p ∉ S, x p.1 d p.2) + ∑ p ∈ S, (1 - x p.1 d p.2)) by ext; dsimp [cut]; ring,
      show {x : ι → δ → ρ → ℝ | ∀ p ∈ U, IsBinary (x p.1 d p.2)} =
        {x : ι → δ → ρ → ℝ | ∀ p ∈ U ∪ S, IsBinary (x p.1 d p.2)} by simp_rw [hUS]]
    refine isBendersCut_bendersOptCut U S d (bcmiopsSubproblemValue P d M xBar)
      (bcmiopsSubproblemValue_nonneg P d M xBar) (bcmiopsSubproblemValue P d M)
      (fun x _ ↦ bcmiopsSubproblemValue_nonneg P d M x) fun x hIn hOut ↦ ?_
    have hEq1 : ∀ i ∈ P.allSurgeries, d ≤ P.dueDate i → ∀ k ∈ P.availRooms d,
        (x i d k = 1 ↔ xBar i d k = 1) := fun i hi hdd k hk ↦
      have hpU : (i, k) ∈ U := Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi, hdd⟩, hk⟩
      ⟨fun hx1 ↦ by
          by_contra hne; linarith [hOut (i, k) hpU fun hpS ↦ hne (Finset.mem_filter.mp hpS).2],
        fun hxB1 ↦ hIn (i, k) (Finset.mem_filter.mpr ⟨hpU, hxB1⟩)⟩
    have hDay : dayAssignedOf P d x = dayAssignedOf P d xBar := Finset.ext fun i ↦ by
      simp only [mem_dayAssignedOf, and_congr_right_iff]
      exact fun hi hdd ↦ exists_congr fun k ↦ and_congr_right (hEq1 i hi hdd k ·)
    have hRoom : ∀ k ∈ P.availRooms d, roomAssignedOf P d x k = roomAssignedOf P d xBar k :=
      fun k hk ↦ Finset.ext fun i ↦ by
        simp only [mem_roomAssignedOf, and_congr_right_iff]; exact (hEq1 i · · k hk)
    exact (congrArg sInf (Set.ext fun β ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
      exists_congr fun _ ↦ exists_congr fun _ ↦ ⟨isBCMIORPSSubproblemRoomFeasible_imp hDay hRoom,
        isBCMIORPSSubproblemRoomFeasible_imp hDay.symm fun k hk ↦ (hRoom k hk).symm⟩)).ge
  · dsimp only [cut]
    have hOut0 : (∑ p ∈ U with p ∉ S, xBar p.1 d p.2) = 0 := Finset.sum_eq_zero fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpU, hpNotS⟩
      exact (hxBar p hpU).resolve_right fun h1 ↦ hpNotS (Finset.mem_filter.mpr ⟨hpU, h1⟩)
    rw [hOut0, Finset.sum_eq_zero fun p hp ↦ sub_eq_zero.mpr (Finset.mem_filter.mp hp).2.symm]; ring
end RecourseBendersCut
section LiteralCounterexample
private def cutInst : IORPSProblem (Fin 2) (Fin 1) (Fin 1) (Fin 2) where
  mandatory := {0}; elective := {1}; disjoint_mandatory_elective := by decide
  surgeons := {0}; surgeonSurgeries _ := {0, 1}; surgeonSurgeries_subset := by decide
  days := {0}; rooms := {0, 1}; availRooms _ := {0, 1}; availRooms_subset _ _ := Finset.Subset.rfl
  normalSlots := {1, 2, 3}; overtimeSlots := {4}; startSlots _ := {1, 2, 3}
  duration _ := 2; duration_pos _ _ := Nat.succ_pos 1; startSlots_subset := by decide
  dueDate _ := 0; surgeonAvail _ _ := 4; allSlots_pos := by decide
  postponeCost := 500; orOpenCost := 200; overtimeRate := 100
private def cutMaster : BCMIORPSMasterSolution cutInst where
  x i d k := if d = 0 ∧ k = i then 1 else 0; y _ _ := 1; z _ := 0; o _ _ := 0; α _ := 0
  feasible := by
    let P := cutInst; have hPair : (0 : Fin 2) ≠ 1 := by decide
    have hDays : ∀ i : Fin 2, P.days.filter (· ≤ P.dueDate i) = {0} := by decide
    refine ⟨fun _ _ _ _ _ _ _ ↦ by
        split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero],
      fun _ _ _ _ ↦ Optimization.isBinary_one, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i hi ↦ by rw [Finset.mem_singleton.mp hi, hDays 0, Finset.sum_singleton]; norm_num [P,
        cutInst, Finset.sum_pair hPair],
      fun i hi ↦ by rw [Finset.mem_singleton.mp hi, hDays 1, Finset.sum_singleton]; norm_num [P,
        cutInst, Finset.sum_pair hPair],
      fun d _ k _ ↦ by
        rw [Subsingleton.elim d 0, (by decide : P.allSurgeries.filter ((0 : Fin 1) ≤ P.dueDate ·) =
          {0, 1}), (by decide : P.normalSlots.card = 3)]
        dsimp only [P, cutInst]; fin_cases k <;> norm_num [Finset.sum_pair hPair],
      fun l _ d _ ↦ by
        rw [Subsingleton.elim d 0, Subsingleton.elim l 0,
          (by decide : (P.surgeonSurgeries 0).filter ((0 : Fin 1) ≤ P.dueDate ·) = {0, 1})]
        norm_num [P, cutInst, Finset.sum_pair hPair],
      fun _ _ ↦ by simp, fun _ _ _ _ ↦ by positivity⟩
/-- Multi-room counterexample for literal Benders cuts: on a two-room, two-surgery `IORPSProblem`
and feasible `m : BCMIORPSMasterSolution P` with `m.α 0 = 0 < 100 = βBar`, both literal cuts hold
at `(m.x, m.α 0)`, whereas both repaired day-aggregated cuts reject `(m.x, m.α 0)`. -/
theorem exists_literalBendersCut_incumbent_failure :
    ∃ (P : IORPSProblem (Fin 2) (Fin 1) (Fin 1) (Fin 2)) (m : BCMIORPSMasterSolution P)
      (assigned_d : Finset (Fin 2)), (0 : Fin 1) ∈ P.days ∧ (P.availRooms 0).card = 2 ∧
      0 < P.postponeCost ∧ 0 < P.orOpenCost ∧ 0 < P.overtimeRate ∧ assigned_d.Nonempty ∧
      assigned_d ⊆ P.allSurgeries ∧ (∀ i ∈ assigned_d, (∑ k ∈ P.availRooms 0, m.x i 0 k) = 1) ∧
      m.α 0 = 0 ∧ m.α 0 < (100 : ℝ) ∧ satisfiesLiteralNoGoodCut (P.availRooms 0) assigned_d 0 m.x ∧
      satisfiesLiteralBendersOptCut (P.availRooms 0) (P.allSurgeries \ assigned_d) assigned_d 0
        100 m.x (m.α 0) ∧ ¬ satisfiesDayNoGoodCut (P.availRooms 0) assigned_d 0 m.x ∧
      ¬ satisfiesDayBendersOptCut (P.availRooms 0) (P.allSurgeries \ assigned_d) assigned_d 0
        100 m.x (m.α 0) := by
  let P := cutInst; let m := cutMaster; let assigned_d : Finset (Fin 2) := {0, 1}
  have hAllEq : P.allSurgeries \ assigned_d = ∅ := by decide
  have hCards : (P.availRooms 0).card = 2 ∧ assigned_d.card = 2 := by decide
  have hInc : ∀ i ∈ assigned_d, (∑ k ∈ P.availRooms 0, m.x i 0 k) = 1 := fun i _ ↦ by
    dsimp only [P, cutInst, m, cutMaster]
    fin_cases i <;> norm_num [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hPartB := sum_literalPartB_at_incumbent (d := (0 : Fin 1)) hInc
  refine ⟨P, m, assigned_d, by decide, hCards.1, by norm_num [P, cutInst], by norm_num [P, cutInst],
    by norm_num [P, cutInst], ⟨0, by decide⟩, by decide, hInc, rfl, by norm_num [m, cutMaster],
    by rw [satisfiesLiteralNoGoodCut_iff, hPartB, hCards.2, hCards.1]; norm_num,
    by rw [satisfiesLiteralBendersOptCut_iff, hAllEq, hPartB, hCards.2, hCards.1]
       change (100 : ℝ) - _ ≤ 0; simp only [Finset.sum_empty]; norm_num,
    not_satisfiesDayNoGoodCut_at_incumbent hInc,
    by rw [(satisfiesDayBendersOptCut_at_incumbent hInc fun i hi ↦
         (Finset.notMem_empty i (hAllEq ▸ hi)).elim).2]; change ¬ ((100 : ℝ) ≤ 0); norm_num⟩
end LiteralCounterexample
end Papers.arxiv_2604_22977
