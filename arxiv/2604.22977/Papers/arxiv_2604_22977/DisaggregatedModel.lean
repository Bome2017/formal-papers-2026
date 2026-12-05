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

public import Papers.arxiv_2604_22977.Reformulation
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disaggregated APMIORPS Formulation and Backward-Pass Room Assignment

Formalizes the auxiliary disaggregated model (`APMIORPS`) and constructive backward-pass room
assignment establishing equivalence between `MIORPS` and `PMIORPS`:
1. **Room-capacitated `APMIORPS` (`IsAPMIORPSFeasible`, `APMIORPSSchedule`)**: Active-slot balance,
   room continuity, per-room capacity, and room-opening coupling over `K_d`, equivalent to `PMIORPS`
   and `MIORPS` in feasibility and achievable objective sets.
2. **Literal printed equations (`IsLiteralAPMIORPSFeasible`)**: Printed equations over `K` without
   per-room capacity, plus a room-collision witness on `twoRoomHospitalProblem`.
3. **Constructive backward room pass (`backwardRoomPass`, `PMIORPSSchedule.toMIORPSScheduleAlg1`)**:
   Lifts `PMIORPSSchedule` to `MIORPSSchedule` directly from daily OR capacity without
   interval-graph coloring, and certifies an idle-target-room swap instance.

## Main declarations
- `Papers.arxiv_2604_22977.apmiorpsObjective`, `Papers.arxiv_2604_22977.IsAPMIORPSFeasible`,
  `Papers.arxiv_2604_22977.APMIORPSSchedule`,
  `Papers.arxiv_2604_22977.exists_apmiorps_iff_exists_miorps`,
  `Papers.arxiv_2604_22977.apmiorpsObjectiveSet_eq_miorpsObjectiveSet`
- `Papers.arxiv_2604_22977.IsLiteralAPMIORPSFeasible`,
  `Papers.arxiv_2604_22977.exists_literalAPMIORPS_iff_isPMIORPSFeasible`,
  `Papers.arxiv_2604_22977.exists_literalAPMIORPS_room_collision`
- `Papers.arxiv_2604_22977.IsSlotwiseRoomAssign`, `Papers.arxiv_2604_22977.backwardRoomPass`,
  `Papers.arxiv_2604_22977.backwardRoomPass_spec`,
  `Papers.arxiv_2604_22977.PMIORPSSchedule.toMIORPSScheduleAlg1`,
  `Papers.arxiv_2604_22977.exists_slotwiseRoomAssign_idle_target_room`

## Source correspondence
- `main.tex` (`arXiv:2604.22977v1`): Appendix A (`\label{AppendixA}`,
  Theorem `\ref{Tr_1}`), Eqs. `\ref{Eq_AA0}`–`\ref{Eq_AA3}`, Step 1, Step 2, and `\ref{Alg_1}`.

## Formalization Notes
- **Per-room capacity and room-opening coupling (`\ref{Eq_AA0}`–`\ref{Eq_AA3}`,
  `arXiv:2604.22977v1`)**: Printed `\ref{Eq_AA1}`–`\ref{Eq_AA3}` sum `x'_{idkt}` over `k ∈ K`
  without per-room capacity or `K_d` coupling, allowing concurrent surgeries `0 ≠ 1` on
  `twoRoomHospitalProblem` to share room `0` at slot `1` (`exists_literalAPMIORPS_room_collision`,
  violating `\ref{Eq_4}`); repaired in `IsAPMIORPSFeasible`.
- **Unoccupied target room in Algorithm `\ref{Alg_1}` (`arXiv:2604.22977v1`)**: Line 8 writes
  `i* := arg{a ∈ I : x'_{adk(t-t')} = 1}`, whereas target room `k` can be idle at slot `t - t'`
  (`exists_slotwiseRoomAssign_idle_target_room`); repaired via `Equiv.swap` (`reassignSurgeryRoom`).
-/

@[expose] public section
namespace Papers.arxiv_2604_22977
open Optimization (IsBinary)

/-! ### Room-capacitated and literal disaggregated APMIORPS formulations -/

section DisaggregatedAPMIORPS
variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Objective function of the disaggregated APMIORPS formulation on `(x, y, z)`. -/
def apmiorpsObjective (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) : ℝ :=
  pmiorpsObjective P x y z
lemma apmiorpsObjective_def (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) :
    apmiorpsObjective P x y z = pmiorpsObjective P x y z := rfl

/-- Feasibility predicate for the room-capacitated disaggregated APMIORPS formulation over `K_d`. -/
structure IsAPMIORPSFeasible (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ)
    (x' : ι → δ → ρ → ℕ → ℝ) (y : δ → ℤ) (yRoom : δ → ρ → ℝ) (z : ι → ℝ) : Prop where
  /-- Core three-index PMIORPS feasibility constraints on `(x, y, z)`. -/
  toPMIORPS : IsPMIORPSFeasible P x y z
  /-- Disaggregated surgery-day-room-slot occupancy indicators `x'_{idkt}` are binary. -/
  binX' : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.availRooms d,
    ∀ t ∈ P.allSlots, IsBinary (x' i d k t)
  /-- Daily room-opening indicators `y_{dk}` are binary on `K_d`. -/
  binYRoom : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, IsBinary (yRoom d k)
  /-- Opened operating rooms on day `d` sum to the aggregate room count `y_d`. -/
  roomOpenCount : ∀ d ∈ P.days, (∑ k ∈ P.availRooms d, yRoom d k) = (y d : ℝ)
  /-- Whenever surgery `i` is ongoing at slot `t` on day `d`, it occupies one available room. -/
  activeAssign : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ t ∈ P.allSlots,
    (∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') =
      ∑ k ∈ P.availRooms d, x' i d k t
  /-- Room continuity across consecutive slots when `t ≥ 2` and `P.duration i < t`. -/
  roomContPos : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.availRooms d,
    ∀ t ∈ P.allSlots, 2 ≤ t → P.duration i < t → x' i d k (t - 1) -
      (if t - P.duration i ∈ P.startSlots i then x i d (t - P.duration i) else 0) ≤ x' i d k t
  /-- Room continuity across consecutive slots when `t ≥ 2` and `t ≤ P.duration i`. -/
  roomContNonpos : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.availRooms d,
    ∀ t ∈ P.allSlots, 2 ≤ t → t ≤ P.duration i → x' i d k (t - 1) ≤ x' i d k t
  /-- At most one ongoing surgery occupies room `k ∈ K_d` during any slot `t ∈ T`. -/
  roomCapacity : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i, x' i d k t) ≤ 1
  /-- Surgery `i` can occupy room `k ∈ K_d` at slot `t` only if room `k` is opened on day `d`. -/
  roomOpened : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.availRooms d,
    ∀ t ∈ P.allSlots, x' i d k t ≤ yRoom d k

/-- Bundled feasible schedule for the room-capacitated disaggregated APMIORPS formulation. -/
structure APMIORPSSchedule (P : IORPSProblem ι σ δ ρ) where
  /-- Three-index surgery start indicator `x_{idt}`. -/
  x : ι → δ → ℕ → ℝ
  /-- Four-index disaggregated slot-occupancy indicator `x'_{idkt}`. -/
  x' : ι → δ → ρ → ℕ → ℝ
  /-- Aggregate integer count `y_d` of opened operating rooms on day `d`. -/
  y : δ → ℤ
  /-- Binary indicator `y_{dk}` of whether operating room `k` is opened on day `d`. -/
  yRoom : δ → ρ → ℝ
  /-- Elective surgery postponement indicator `z_i`. -/
  z : ι → ℝ
  /-- Feasibility certificate for the room-capacitated APMIORPS constraints. -/
  feasible : IsAPMIORPSFeasible P x x' y yRoom z

/-- Objective value of a bundled `APMIORPSSchedule`. -/
def APMIORPSSchedule.objective {P : IORPSProblem ι σ δ ρ} (s : APMIORPSSchedule P) : ℝ :=
  apmiorpsObjective P s.x s.y s.z
lemma APMIORPSSchedule.objective_def {P : IORPSProblem ι σ δ ρ} (s : APMIORPSSchedule P) :
    s.objective = apmiorpsObjective P s.x s.y s.z := rfl
/-- Projecting a feasible `APMIORPSSchedule` onto `(x, y, z)` yields a `PMIORPSSchedule`. -/
def APMIORPSSchedule.toPMIORPSSchedule {P : IORPSProblem ι σ δ ρ} (s : APMIORPSSchedule P) :
    PMIORPSSchedule P := ⟨s.x, s.y, s.z, s.feasible.toPMIORPS⟩
/-- Projecting `APMIORPSSchedule` to `PMIORPSSchedule` preserves the objective value. -/
@[simp] theorem pmiorpsObjective_toPMIORPSSchedule_of_ap {P : IORPSProblem ι σ δ ρ}
    (s : APMIORPSSchedule P) : s.toPMIORPSSchedule.objective = s.objective := rfl

private lemma sum_startSlots_le_one_of_feasible {P : IORPSProblem ι σ δ ρ} {x : ι → δ → ℕ → ℝ}
    {y : δ → ℤ} {z : ι → ℝ} (h : IsPMIORPSFeasible P x y z) {i : ι} (hi : i ∈ P.allSurgeries)
    {d : δ} (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i) : (∑ t' ∈ P.startSlots i, x i d t') ≤ 1 := by
  have hday := Finset.single_le_sum (f := fun d' ↦ ∑ t' ∈ P.startSlots i, x i d' t')
    (fun d' hd' ↦ Finset.sum_nonneg fun t' ht' ↦ (h.toInt.binX i hi d' (Finset.mem_filter.mp hd').1
      (Finset.mem_filter.mp hd').2 t' ht').nonneg) (Finset.mem_filter.mpr ⟨hd, hdd⟩)
  exact (P.mem_allSurgeries.mp hi).elim (fun h1 ↦ hday.trans_eq (h.toInt.mandatoryAssign i h1))
    fun h2 ↦ by linarith [hday, h.toInt.electiveAssign i h2, (h.toInt.binZ i h2).nonneg]
private lemma activeOcc_props {P : IORPSProblem ι σ δ ρ} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ}
    {z : ι → ℝ} (h : IsPMIORPSFeasible P x y z) {i : ι} (hi : i ∈ P.allSurgeries) {d : δ}
    (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i) {f : ℕ → ℝ}
    (hf : ∀ t' ∈ P.startSlots i, IsBinary (f t')) (hfx : ∀ t' ∈ P.startSlots i, f t' ≤ x i d t') :
    let occ (tau : ℕ) := ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) tau t', f t'
    (∀ t, IsBinary (occ t)) ∧ (∀ t, 2 ≤ t → P.duration i < t → occ (t - 1) -
      (if t - P.duration i ∈ P.startSlots i then x i d (t - P.duration i) else 0) ≤ occ t) ∧
      (∀ t, 2 ≤ t → t ≤ P.duration i → occ (t - 1) ≤ occ t) := by
  intro occ; have hdur := P.duration_pos i hi
  refine ⟨fun t ↦ ?_, fun t ht2 hlt ↦ ?_, fun t ht2 hle ↦ ?_⟩
  · have hle : occ t ≤ 1 := ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun t' ht' _ ↦ (hf t' ht').nonneg).trans (Finset.sum_le_sum hfx)).trans
      (sum_startSlots_le_one_of_feasible h hi hd hdd)
    by_cases h0 : ∀ t' ∈ (P.startSlots i).filter (IsActiveSlot (P.duration i) t), f t' = 0
    · exact Or.inl (Finset.sum_eq_zero h0)
    · push Not at h0; obtain ⟨t₀, ht₀, hne⟩ := h0
      exact Or.inr (le_antisymm hle ((hf t₀ (Finset.mem_filter.mp ht₀).1).resolve_left hne ▸
        Finset.single_le_sum (fun t' ht' ↦ (hf t' (Finset.mem_filter.mp ht').1).nonneg) ht₀))
  · dsimp [occ]; rw [sub_le_iff_le_add, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_ite_eq'
      (P.startSlots i) (t - P.duration i) (fun _ ↦ x i d (t - P.duration i)),
      ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t' ht' ↦ ?_
    have hf0 := (hf t' ht').nonneg; have hp := P.allSlots_pos t' (P.startSlots_subset i hi ht')
    have hg0 : 0 ≤ if t' = t - P.duration i then x i d (t - P.duration i) else 0 := by
      split_ifs with heq <;> [exact hf0.trans (heq ▸ hfx _ ht'); exact le_rfl]
    by_cases h1 : IsActiveSlot (P.duration i) (t - 1) t'
    · rw [ite_eq_left h1]; by_cases h2 : IsActiveSlot (P.duration i) t t'
      · rw [ite_eq_left h2]; linarith
      · rw [ite_eq_right h2, zero_add]; obtain ⟨_, _⟩ := (isActiveSlot_iff_mem_Icc hp hdur).mp h1
        have heq : t' = t - P.duration i := by_contra fun hne ↦
          h2 ((isActiveSlot_iff_mem_Icc hp hdur).mpr ⟨by omega, by omega⟩)
        rw [ite_eq_left heq]; exact heq ▸ hfx _ ht'
    · rw [ite_eq_right h1]; exact add_nonneg (by split_ifs <;> linarith) hg0
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun t' ht' ↦ by
      rw [Finset.mem_filter] at ht' ⊢; have hp := P.allSlots_pos t' (P.startSlots_subset i hi ht'.1)
      obtain ⟨_, _⟩ := (isActiveSlot_iff_mem_Icc hp hdur).mp ht'.2
      exact ⟨ht'.1, (isActiveSlot_iff_mem_Icc hp hdur).mpr ⟨by omega, by omega⟩⟩)
      fun t' ht' _ ↦ (hf t' (Finset.mem_filter.mp ht').1).nonneg

/-- Lifting `PMIORPSSchedule` via `s.toMIORPSSchedule` constructs a feasible `APMIORPSSchedule`. -/
noncomputable def PMIORPSSchedule.toAPMIORPSSchedule {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) : APMIORPSSchedule P :=
  ⟨s.x, fun i d k t ↦ @ite ℝ (d ≤ P.dueDate i ∧ k ∈ P.availRooms d) (Classical.propDecidable _)
    (∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', s.toMIORPSSchedule.x i d k t')
    0, s.y, s.toMIORPSSchedule.y, s.z, by
    classical
    let m := s.toMIORPSSchedule
    have hpr : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.availRooms d, _ :=
      fun i hi d hd hdd k hk ↦ activeOcc_props s.feasible hi hd hdd
        (m.feasible.binX i hi d hd hdd k hk) fun t' ht' ↦ (Finset.single_le_sum (fun k' hk' ↦
          (m.feasible.binX i hi d hd hdd k' hk' t' ht').nonneg) hk).trans_eq
          (sum_availRooms_toMIORPSSchedule_x s hi hd hdd ht')
    refine ⟨s.feasible, fun i hi d hd hdd k hk t _ ↦ by
        simp only [hdd, hk, and_self, ↓reduceIte]; exact (hpr i hi d hd hdd k hk).1 t,
      m.feasible.binY, fun d hd ↦ sum_availRooms_toMIORPSSchedule_y s hd,
      fun i hi d hd hdd t _ ↦ (Finset.sum_congr rfl fun _ ht' ↦ (sum_availRooms_toMIORPSSchedule_x s
        hi hd hdd (Finset.mem_filter.mp ht').1).symm).trans (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ hk ↦ (ite_eq_left ⟨hdd, hk⟩).symm)),
      fun i hi d hd hdd k hk t _ ht2 hlt ↦ by
        simp only [hdd, hk, and_self, ↓reduceIte]; exact (hpr i hi d hd hdd k hk).2.1 t ht2 hlt,
      fun i hi d hd hdd k hk t _ ht2 hle ↦ by
        simp only [hdd, hk, and_self, ↓reduceIte]; exact (hpr i hi d hd hdd k hk).2.2 t ht2 hle,
      fun d hd k hk t ht ↦ (Finset.sum_congr rfl fun _ hi ↦ ite_eq_left
        ⟨(Finset.mem_filter.mp hi).2, hk⟩).trans_le (m.feasible.roomCapacity d hd k hk t ht),
      fun i hi d hd hdd k hk t _ ↦ by
        simp only [hdd, hk, and_self, ↓reduceIte]; rcases m.feasible.binY d hd k hk with hy0 | hy1
        · exact hy0 ▸ Finset.sum_nonpos fun t' ht' ↦
            (m.feasible.roomOpened i hi d hd hdd k hk t' (Finset.mem_filter.mp ht').1).trans_eq hy0
        · exact hy1 ▸ ((hpr i hi d hd hdd k hk).1 t).le_one⟩⟩

/-- Lifting `PMIORPSSchedule` to `APMIORPSSchedule` preserves the exact objective value. -/
@[simp] theorem apmiorpsObjective_toAPMIORPSSchedule {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) : s.toAPMIORPSSchedule.objective = s.objective := rfl
/-- Existence of a feasible APMIORPS schedule is equivalent to PMIORPS feasibility. -/
theorem exists_apmiorps_iff_exists_pmiorps (P : IORPSProblem ι σ δ ρ) :
    Nonempty (APMIORPSSchedule P) ↔ Nonempty (PMIORPSSchedule P) :=
  ⟨fun ⟨s⟩ ↦ ⟨s.toPMIORPSSchedule⟩, fun ⟨s⟩ ↦ ⟨s.toAPMIORPSSchedule⟩⟩
/-- The set of achievable objective values of APMIORPS coincides with that of PMIORPS. -/
theorem apmiorpsObjectiveSet_eq_pmiorpsObjectiveSet (P : IORPSProblem ι σ δ ρ) :
    {v : ℝ | ∃ s : APMIORPSSchedule P, s.objective = v} =
      {v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v} := by
  ext v; exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.toPMIORPSSchedule, by simp [hs]⟩,
    fun ⟨s, hs⟩ ↦ ⟨s.toAPMIORPSSchedule, by simp [hs]⟩⟩
/-- Existence of a feasible APMIORPS schedule is equivalent to MIORPS feasibility. -/
theorem exists_apmiorps_iff_exists_miorps (P : IORPSProblem ι σ δ ρ) :
    Nonempty (APMIORPSSchedule P) ↔ Nonempty (MIORPSSchedule P) :=
  (exists_apmiorps_iff_exists_pmiorps P).trans (exists_miorps_iff_exists_pmiorps P).symm
/-- The set of achievable objective values of APMIORPS coincides with that of MIORPS. -/
theorem apmiorpsObjectiveSet_eq_miorpsObjectiveSet (P : IORPSProblem ι σ δ ρ) :
    {v : ℝ | ∃ s : APMIORPSSchedule P, s.objective = v} =
      {v : ℝ | ∃ s : MIORPSSchedule P, s.objective = v} :=
  (apmiorpsObjectiveSet_eq_pmiorpsObjectiveSet P).trans
    (miorpsObjectiveSet_eq_pmiorpsObjectiveSet P).symm

/-- Set `T'_i` of time slots in which surgery `i` can potentially be underway. -/
def IORPSProblem.potentialActiveSlots (P : IORPSProblem ι σ δ ρ) (i : ι) : Finset ℕ :=
  (P.startSlots i).biUnion fun s ↦ Finset.Ico s (s + P.duration i)
lemma IORPSProblem.potentialActiveSlots_def (P : IORPSProblem ι σ δ ρ) (i : ι) :
    P.potentialActiveSlots i = (P.startSlots i).biUnion fun s ↦ Finset.Ico s (s + P.duration i) :=
  rfl
@[simp, grind =] lemma IORPSProblem.mem_potentialActiveSlots {P : IORPSProblem ι σ δ ρ} {i : ι}
    {t : ℕ} : t ∈ P.potentialActiveSlots i ↔ ∃ s ∈ P.startSlots i, s ≤ t ∧ t < s + P.duration i :=
  by simp [IORPSProblem.potentialActiveSlots_def]

/-- Literal printed disaggregated feasibility over `P.rooms` without per-room capacity. -/
structure IsLiteralAPMIORPSFeasible (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ)
    (x' : ι → δ → ρ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) : Prop where
  /-- Core three-index PMIORPS feasibility constraints on `(x, y, z)`. -/
  toPMIORPS : IsPMIORPSFeasible P x y z
  /-- Disaggregated slot-occupancy indicators `x'_{idkt}` are binary on `P.rooms` and `T'_i`. -/
  binX' : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.rooms,
    ∀ t ∈ P.potentialActiveSlots i, IsBinary (x' i d k t)
  /-- Active surgery-slot balance across `P.rooms` for every potentially active slot `t ∈ T'_i`. -/
  activeAssign : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
    ∀ t ∈ P.potentialActiveSlots i,
    (∑ s ∈ P.startSlots i with s ≤ t ∧ t < s + P.duration i, x i d s) = ∑ k ∈ P.rooms, x' i d k t
  /-- Room continuity across consecutive slots when `t ≥ 2` and `P.duration i < t`. -/
  roomContPos : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.rooms,
    ∀ t ∈ P.potentialActiveSlots i, 2 ≤ t → P.duration i < t → x' i d k (t - 1) -
      (if t - P.duration i ∈ P.startSlots i then x i d (t - P.duration i) else 0) ≤ x' i d k t
  /-- Room continuity across consecutive slots when `t ≥ 2` and `t ≤ P.duration i`. -/
  roomContNonpos : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ k ∈ P.rooms,
    ∀ t ∈ P.potentialActiveSlots i, 2 ≤ t → t ≤ P.duration i → x' i d k (t - 1) ≤ x' i d k t

private noncomputable def singleRoomOccupancy (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ)
    (k₀ : ρ) (i : ι) (d : δ) (k : ρ) (t : ℕ) : ℝ :=
  @ite ℝ (d ≤ P.dueDate i ∧ k = k₀) (Classical.propDecidable _)
    (∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') 0
private lemma isLiteralAPMIORPSFeasible_singleRoom {P : IORPSProblem ι σ δ ρ}
    {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ} (h : IsPMIORPSFeasible P x y z)
    {k₀ : ρ} (hk₀ : k₀ ∈ P.rooms) :
    IsLiteralAPMIORPSFeasible P x (singleRoomOccupancy P x k₀) y z := by
  classical
  have hpr : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → _ := fun i hi d hd hdd ↦
    activeOcc_props h hi hd hdd (h.toInt.binX i hi d hd hdd) fun _ _ ↦ le_rfl
  refine ⟨h, fun i hi d hd hdd k _ t _ ↦ ?_, fun i hi d _ hdd t _ ↦ ?_,
    fun i hi d hd hdd k _ t _ ht2 hlt ↦ ?_, fun i hi d hd hdd k _ t _ ht2 hle ↦ ?_⟩
  · dsimp [singleRoomOccupancy]
    split_ifs <;> [exact (hpr i hi d hd hdd).1 t; exact Optimization.isBinary_zero]
  · rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [singleRoomOccupancy, hdd, hk])
      (fun hnot ↦ (hnot hk₀).elim)]; simp only [singleRoomOccupancy, hdd, and_self, ↓reduceIte]
    have hdur := P.duration_pos i hi; refine Finset.sum_congr (Finset.filter_congr fun t' ht' ↦ ?_)
      fun _ _ ↦ rfl
    rw [isActiveSlot_iff_mem_Icc (P.allSlots_pos t' (P.startSlots_subset i hi ht')) hdur]; omega
  · dsimp [singleRoomOccupancy]; by_cases hk : k = k₀
    · simp only [hdd, hk, and_self, ↓reduceIte]; exact (hpr i hi d hd hdd).2.1 t ht2 hlt
    · simp only [hdd, hk, and_false, ↓reduceIte, zero_sub, neg_nonpos]
      split_ifs with hm <;> [exact (h.toInt.binX i hi d hd hdd _ hm).nonneg; exact le_rfl]
  · dsimp [singleRoomOccupancy]; by_cases hk : k = k₀
    · simp only [hdd, hk, and_self, ↓reduceIte]; exact (hpr i hi d hd hdd).2.2 t ht2 hle
    · simp only [hdd, hk, and_false, ↓reduceIte, le_refl]

/-- For nonempty `P.rooms`, literal APMIORPS feasibility is equivalent to `IsPMIORPSFeasible`. -/
theorem exists_literalAPMIORPS_iff_isPMIORPSFeasible {P : IORPSProblem ι σ δ ρ}
    (hK : P.rooms.Nonempty) {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ} :
    (∃ x' : ι → δ → ρ → ℕ → ℝ, IsLiteralAPMIORPSFeasible P x x' y z) ↔ IsPMIORPSFeasible P x y z :=
  ⟨fun ⟨_, hx'⟩ ↦ hx'.toPMIORPS, fun h ↦ ⟨singleRoomOccupancy P x hK.choose,
    isLiteralAPMIORPSFeasible_singleRoom h hK.choose_spec⟩⟩

/-- On `twoRoomHospitalProblem`, `twoRoomPMIORPSWitness` admits a literal disaggregated solution in
which concurrent surgeries `0 ≠ 1` share room `0` at slot `1` on day `0`. -/
theorem exists_literalAPMIORPS_room_collision :
    ∃ x' : Fin 3 → Fin 2 → Fin 2 → ℕ → ℝ,
      IsLiteralAPMIORPSFeasible twoRoomHospitalProblem twoRoomPMIORPSWitness.x x'
        twoRoomPMIORPSWitness.y twoRoomPMIORPSWitness.z ∧
      (0 : Fin 3) ∈ scheduledOnDay twoRoomPMIORPSWitness 0 ∧
      (1 : Fin 3) ∈ scheduledOnDay twoRoomPMIORPSWitness 0 ∧ x' 0 0 0 1 = 1 ∧ x' 1 0 0 1 = 1 ∧
      1 < ∑ i ∈ twoRoomHospitalProblem.allSurgeries with 0 ≤ twoRoomHospitalProblem.dueDate i,
        x' i 0 0 1 := by
  classical
  let P₀ := twoRoomHospitalProblem; let w := twoRoomPMIORPSWitness
  let x' := singleRoomOccupancy P₀ w.x 0
  have hval : ∀ i : Fin 3, x' i 0 0 1 = if i = 0 ∨ i = 1 then 1 else 0 := fun i ↦ by
    have hdd : (0 : Fin 2) ≤ P₀.dueDate i := (by decide : ∀ j : Fin 3, (0 : Fin 2) ≤ P₀.dueDate j) i
    dsimp only [x', singleRoomOccupancy]; rw [ite_eq_left ⟨hdd, rfl⟩, (by decide : ∀ j : Fin 3,
      (P₀.startSlots j).filter (IsActiveSlot (P₀.duration j) 1) = {1}) i, Finset.sum_singleton]
    simp [w]
  have hsch : ∀ i : Fin 3, i = 0 ∨ i = 1 → i ∈ scheduledOnDay w 0 := fun i hi ↦
    mem_scheduledOnDay.mpr ⟨(by decide : ∀ j : Fin 3, j ∈ P₀.allSurgeries) i,
      (by decide : ∀ j : Fin 3, (0 : Fin 2) ≤ P₀.dueDate j) i, 1,
      (by decide : ∀ j : Fin 3, 1 ∈ P₀.startSlots j) i, by simp [w, hi]⟩
  refine ⟨x', isLiteralAPMIORPSFeasible_singleRoom w.feasible (by decide : (0 : Fin 2) ∈ P₀.rooms),
    hsch 0 (.inl rfl), hsch 1 (.inr rfl), by simp [hval 0], by simp [hval 1], ?_⟩
  rw [(by decide : P₀.allSurgeries.filter (0 ≤ P₀.dueDate ·) = Finset.univ), Fin.sum_univ_three]
  norm_num [hval 0, hval 1, hval 2]

end DisaggregatedAPMIORPS

/-! ### Constructive backward-pass room reassignment -/

section Algorithm1Core
variable {ι ρ : Type*}

/-- Completion slot `start i + dur i - 1` of surgery `i`. -/
def finishSlot (start dur : ι → ℕ) (i : ι) : ℕ := start i + dur i - 1
lemma finishSlot_def (st dur : ι → ℕ) (i : ι) : finishSlot st dur i = st i + dur i - 1 := rfl
/-- Slotwise room assignment into `O` on `[start i, finishSlot start dur i]` without collisions. -/
def IsSlotwiseRoomAssign (S : Finset ι) (start dur : ι → ℕ) (O : Finset ρ) (assign : ι → ℕ → ρ) :
    Prop := (∀ i ∈ S, ∀ t, start i ≤ t → t ≤ finishSlot start dur i → assign i t ∈ O) ∧
  ∀ t, ∀ i₁ ∈ S, ∀ i₂ ∈ S, start i₁ ≤ t → t ≤ finishSlot start dur i₁ →
    start i₂ ≤ t → t ≤ finishSlot start dur i₂ → assign i₁ t = assign i₂ t → i₁ = i₂
@[simp, grind =] lemma isSlotwiseRoomAssign_iff (S : Finset ι) (start dur : ι → ℕ) (O : Finset ρ)
    (assign : ι → ℕ → ρ) : IsSlotwiseRoomAssign S start dur O assign ↔
      (∀ i ∈ S, ∀ t, start i ≤ t → t ≤ finishSlot start dur i → assign i t ∈ O) ∧
        ∀ t, ∀ i₁ ∈ S, ∀ i₂ ∈ S, start i₁ ≤ t → t ≤ finishSlot start dur i₁ →
          start i₂ ≤ t → t ≤ finishSlot start dur i₂ → assign i₁ t = assign i₂ t → i₁ = i₂ := .rfl

/-- Single-surgery backward reassignment aligning `i` to its completion room via `Equiv.swap`. -/
def reassignSurgeryRoom [DecidableEq ρ] (start dur : ι → ℕ) (i : ι) (assign : ι → ℕ → ρ) :
    ι → ℕ → ρ := fun j t ↦ if start i ≤ t ∧ t ≤ finishSlot start dur i then
  Equiv.swap (assign i t) (assign i (finishSlot start dur i)) (assign j t) else assign j t
lemma reassignSurgeryRoom_def [DecidableEq ρ] (st dur : ι → ℕ) (i : ι) (assign : ι → ℕ → ρ) :
    reassignSurgeryRoom st dur i assign = fun j t ↦ if st i ≤ t ∧ t ≤ finishSlot st dur i
      then Equiv.swap (assign i t) (assign i (finishSlot st dur i)) (assign j t) else assign j t :=
  rfl
lemma reassignSurgeryRoom_self [DecidableEq ρ] (start dur : ι → ℕ) (i : ι) (assign : ι → ℕ → ρ)
    {t : ℕ} (ht1 : start i ≤ t) (ht2 : t ≤ finishSlot start dur i) :
    reassignSurgeryRoom start dur i assign i t = assign i (finishSlot start dur i) := by
  dsimp [reassignSurgeryRoom]; rw [ite_eq_left ⟨ht1, ht2⟩, Equiv.swap_apply_left]
lemma IsSlotwiseRoomAssign.reassign [DecidableEq ρ] {S : Finset ι} {start dur : ι → ℕ}
    {O : Finset ρ} {assign : ι → ℕ → ρ} (hassign : IsSlotwiseRoomAssign S start dur O assign)
    {i : ι} (hi : i ∈ S) (hdur : 0 < dur i) :
    IsSlotwiseRoomAssign S start dur O (reassignSurgeryRoom start dur i assign) := by
  have hk := hassign.1 i hi _ (Nat.le_sub_one_of_lt (Nat.add_lt_add_left hdur _)) le_rfl
  refine ⟨fun j hj t ht1 ht2 ↦ ?_, fun t j₁ hj₁ j₂ hj₂ h1a h1b h2a h2b heq ↦ ?_⟩
  · dsimp [reassignSurgeryRoom]; split_ifs with hact
    · rw [Equiv.swap_apply_def]
      split_ifs <;> [exact hk; exact hassign.1 i hi t hact.1 hact.2; exact hassign.1 j hj t ht1 ht2]
    · exact hassign.1 j hj t ht1 ht2
  · dsimp [reassignSurgeryRoom] at heq; split_ifs at heq <;>
      [exact hassign.2 t j₁ hj₁ j₂ hj₂ h1a h1b h2a h2b ((Equiv.swap _ _).injective heq);
        exact hassign.2 t j₁ hj₁ j₂ hj₂ h1a h1b h2a h2b heq]

/-- List of surgeries in `S` ordered by non-increasing completion slot `finishSlot start dur`. -/
noncomputable def descendingFinishList (start dur : ι → ℕ) (S : Finset ι) : List ι :=
  ((S.image (finishSlot start dur)).sort (fun m n : ℕ ↦ n ≤ m)).flatMap
    fun f ↦ (S.filter fun i ↦ finishSlot start dur i = f).toList
lemma mem_descendingFinishList (start dur : ι → ℕ) (S : Finset ι) (i : ι) :
    i ∈ descendingFinishList start dur S ↔ i ∈ S := by
  simp only [descendingFinishList, List.mem_flatMap, Finset.mem_sort, Finset.mem_image,
    Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨finishSlot start dur i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
lemma nodup_descendingFinishList (start dur : ι → ℕ) (S : Finset ι) :
    (descendingFinishList start dur S).Nodup :=
  List.nodup_flatMap.mpr ⟨fun _ _ ↦ Finset.nodup_toList _, (List.nodup_iff_pairwise_ne.mp
    ((S.image (finishSlot start dur)).sort_nodup (fun m n : ℕ ↦ n ≤ m))).imp fun hne _ ha₁ ha₂ ↦
    hne ((Finset.mem_filter.mp (Finset.mem_toList.mp ha₁)).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_toList.mp ha₂)).2)⟩
lemma pairwise_descendingFinishList (start dur : ι → ℕ) (S : Finset ι) :
    (descendingFinishList start dur S).Pairwise
      (fun a b ↦ finishSlot start dur b ≤ finishSlot start dur a) :=
  List.pairwise_flatMap.mpr ⟨fun _ _ ↦ List.pairwise_iff_forall_sublist.mpr fun {a b} hab ↦ by
      have ha := (Finset.mem_filter.mp (Finset.mem_toList.mp (hab.subset List.mem_cons_self))).2
      have hb := (Finset.mem_filter.mp
        (Finset.mem_toList.mp (hab.subset (List.mem_cons_of_mem a List.mem_cons_self)))).2; omega,
    ((S.image (finishSlot start dur)).pairwise_sort fun m n ↦ n ≤ m).imp fun hle a ha b hb ↦ by
      have ha' := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2; omega⟩
/-- Full backward-pass room reassignment over `S` in non-increasing order of completion slot. -/
noncomputable def backwardRoomPass [DecidableEq ρ] (start dur : ι → ℕ)
    (S : Finset ι) (assign : ι → ℕ → ρ) : ι → ℕ → ρ :=
  (descendingFinishList start dur S).foldl (fun acc i ↦ reassignSurgeryRoom start dur i acc) assign
lemma backwardRoomPass_def [DecidableEq ρ] (start dur : ι → ℕ) (S : Finset ι)
    (assign : ι → ℕ → ρ) : backwardRoomPass start dur S assign =
      (descendingFinishList start dur S).foldl
        (fun acc i ↦ reassignSurgeryRoom start dur i acc) assign := rfl
private lemma foldl_reassignSurgeryRoom_invariant [DecidableEq ι] [DecidableEq ρ]
    (S : Finset ι) (start dur : ι → ℕ) (O : Finset ρ) (hdur : ∀ i ∈ S, 0 < dur i) :
    ∀ (L : List ι) (Proc : Finset ι) (assign : ι → ℕ → ρ), (∀ i ∈ L, i ∈ S) → L.Nodup →
      L.Pairwise (fun a b ↦ finishSlot start dur b ≤ finishSlot start dur a) → (∀ p ∈ Proc, p ∈ S) →
      (∀ p ∈ Proc, p ∉ L) → (∀ p ∈ Proc, ∀ i ∈ L, finishSlot start dur i ≤ finishSlot start dur p) →
      IsSlotwiseRoomAssign S start dur O assign →
      (∀ p ∈ Proc, ∀ t, start p ≤ t → t ≤ finishSlot start dur p →
        assign p t = assign p (finishSlot start dur p)) →
      let final := L.foldl (fun acc i ↦ reassignSurgeryRoom start dur i acc) assign
      IsSlotwiseRoomAssign S start dur O final ∧ ∀ p ∈ Proc ∪ L.toFinset, ∀ t,
        start p ≤ t → t ≤ finishSlot start dur p → final p t = final p (finishSlot start dur p)
  | [], _, assign, _, _, _, _, _, _, hassign, hconst => by simpa using ⟨hassign, hconst⟩
  | i :: rest, Proc, assign, hLS, hnodup, hpw, hProcS, hProcNot, hProcGe, hassign, hconst => by
    have hiS := hLS i List.mem_cons_self; rw [List.nodup_cons] at hnodup
    rw [List.pairwise_cons] at hpw; let assign₁ := reassignSurgeryRoom start dur i assign
    have hfin_i := Nat.le_sub_one_of_lt (Nat.add_lt_add_left (hdur i hiS) (start i))
    have hconst₁ : ∀ p ∈ insert i Proc, ∀ t, start p ≤ t → t ≤ finishSlot start dur p →
        assign₁ p t = assign₁ p (finishSlot start dur p) := fun p hp t ht1 ht2 ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hpP
      · exact (reassignSurgeryRoom_self start dur p assign ht1 ht2).trans
          (reassignSurgeryRoom_self start dur p assign hfin_i le_rfl).symm
      · have hpi : p ≠ i := fun heq ↦ hProcNot p hpP (heq ▸ List.mem_cons_self)
        have hfix : ∀ tau, start p ≤ tau → tau ≤ finishSlot start dur p →
            assign₁ p tau = assign p tau := fun tau htau1 htau2 ↦ by
          dsimp [assign₁, reassignSurgeryRoom]; split_ifs with hact
          · have hfp := And.intro (htau1.trans hact.2) (hProcGe p hpP i List.mem_cons_self)
            exact Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hpi (hassign.2 tau p (hProcS p hpP) i
              hiS htau1 htau2 hact.1 hact.2 heq)) fun heq ↦ hpi (hassign.2 (finishSlot start dur i)
              p (hProcS p hpP) i hiS hfp.1 hfp.2 hfin_i le_rfl ((hconst p hpP _ hfp.1 hfp.2).trans
              ((hconst p hpP tau htau1 htau2).symm.trans heq)))
          · rfl
        exact (hfix t ht1 ht2).trans ((hconst p hpP t ht1 ht2).trans
          (hfix (finishSlot start dur p) (ht1.trans ht2) le_rfl).symm)
    simpa [List.foldl_cons, assign₁, Finset.insert_union, Finset.union_insert] using
      foldl_reassignSurgeryRoom_invariant S start dur O hdur rest (insert i Proc) assign₁
        (fun q hq ↦ hLS q (List.mem_cons_of_mem i hq)) hnodup.2 hpw.2
        (fun p hp ↦ (Finset.mem_insert.mp hp).elim (· ▸ hiS) (hProcS p))
        (fun p hp hm ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ hnodup.1 (h ▸ hm))
          fun h ↦ hProcNot p h (List.mem_cons_of_mem i hm))
        (fun p hp q hq ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hpw.1 q hq)
          fun h ↦ hProcGe p h q (List.mem_cons_of_mem i hq))
        (hassign.reassign hiS (hdur i hiS)) hconst₁

/-- `backwardRoomPass` yields a time-invariant room map in `O` separating overlapping surgeries. -/
theorem backwardRoomPass_spec [DecidableEq ρ] (S : Finset ι) (start dur : ι → ℕ)
    (O : Finset ρ) (hdur : ∀ i ∈ S, 0 < dur i) {assign : ι → ℕ → ρ}
    (hassign : IsSlotwiseRoomAssign S start dur O assign) :
    let finalAssign := backwardRoomPass start dur S assign
    let finalRoom : ι → ρ := fun i ↦ finalAssign i (finishSlot start dur i)
    IsSlotwiseRoomAssign S start dur O finalAssign ∧ (∀ i ∈ S, finalRoom i ∈ O) ∧
      (∀ i ∈ S, ∀ t, start i ≤ t → t ≤ finishSlot start dur i → finalAssign i t = finalRoom i) ∧
      (∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ → (∃ t, (start i₁ ≤ t ∧ t ≤ finishSlot start dur i₁) ∧
        (start i₂ ≤ t ∧ t ≤ finishSlot start dur i₂)) → finalRoom i₁ ≠ finalRoom i₂) := by
  classical
  have hmain := foldl_reassignSurgeryRoom_invariant S start dur O hdur
    (descendingFinishList start dur S) ∅ assign (fun i hi ↦ (mem_descendingFinishList start dur
      S i).mp hi) (nodup_descendingFinishList start dur S)
    (pairwise_descendingFinishList start dur S) (by simp) (by simp) (by simp) hassign (by simp)
  have hconst : ∀ i ∈ S, ∀ t, start i ≤ t → t ≤ finishSlot start dur i →
      backwardRoomPass start dur S assign i t =
        backwardRoomPass start dur S assign i (finishSlot start dur i) := fun i hi t ht1 ht2 ↦
    hmain.2 i (Finset.mem_union_right _ (List.mem_toFinset.mpr
      ((mem_descendingFinishList start dur S i).mpr hi))) t ht1 ht2
  exact ⟨hmain.1, fun i hi ↦ hmain.1.1 i hi (finishSlot start dur i)
    (Nat.le_sub_one_of_lt (Nat.add_lt_add_left (hdur i hi) _)) le_rfl, hconst, fun i₁ hi₁ i₂
      hi₂ hne ⟨t, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ heq ↦ hne (hmain.1.2 t i₁ hi₁ i₂ hi₂ h1a h1b h2a h2b
      ((hconst i₁ hi₁ t h1a h1b).trans (heq.trans (hconst i₂ hi₂ t h2a h2b).symm)))⟩

end Algorithm1Core

/-! ### Direct constructive lift from PMIORPS to MIORPS via backward room pass -/

section Algorithm1ScheduleLift
variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Specialization of `backwardRoomPass_spec` to a feasible `PMIORPSSchedule` on day `d`. -/
theorem backwardRoomPass_schedule_day [DecidableEq ρ] {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) (d : δ) (O : Finset ρ) (hO : O ⊆ P.availRooms d) {assign : ι → ℕ → ρ}
    (hassign : IsSlotwiseRoomAssign (scheduledOnDay s d) (startSlotOf s d) P.duration O assign) :
    let finalAssign := backwardRoomPass (startSlotOf s d) P.duration (scheduledOnDay s d) assign
    let finalRoom : ι → ρ := fun i ↦ finalAssign i (finishSlot (startSlotOf s d) P.duration i)
    (∀ i ∈ scheduledOnDay s d, finalRoom i ∈ P.availRooms d) ∧
      (∀ i ∈ scheduledOnDay s d, ∀ t, startSlotOf s d i ≤ t →
        t ≤ finishSlot (startSlotOf s d) P.duration i → finalAssign i t = finalRoom i) ∧
      (∀ i₁ ∈ scheduledOnDay s d, ∀ i₂ ∈ scheduledOnDay s d, i₁ ≠ i₂ → (∃ t, IsActiveSlot
        (P.duration i₁) t (startSlotOf s d i₁) ∧ IsActiveSlot (P.duration i₂) t (startSlotOf s d
          i₂)) → finalRoom i₁ ≠ finalRoom i₂) := by
  obtain ⟨_, hmemO, hconst, hdisj⟩ := backwardRoomPass_spec (scheduledOnDay s d) (startSlotOf s d)
    P.duration O (fun i hi ↦ P.duration_pos i (mem_scheduledOnDay.mp hi).1) hassign
  exact ⟨fun i hi ↦ hO (hmemO i hi), hconst, fun i₁ hi₁ i₂ hi₂ hne ⟨t, ha₁, ha₂⟩ ↦ hdisj i₁ hi₁
    i₂ hi₂ hne ⟨t, (isActiveSlot_iff_mem_Icc (startSlotOf_pos hi₁) (P.duration_pos i₁
      (mem_scheduledOnDay.mp hi₁).1)).mp ha₁, (isActiveSlot_iff_mem_Icc (startSlotOf_pos hi₂)
      (P.duration_pos i₂ (mem_scheduledOnDay.mp hi₂).1)).mp ha₂⟩⟩

/-- Set of surgeries in `scheduledOnDay s d` whose execution interval contains slot `t`. -/
noncomputable def activeAtSlot {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ)
    (t : ℕ) : Finset ι := (scheduledOnDay s d).filter fun i ↦
  startSlotOf s d i ≤ t ∧ t ≤ finishSlot (startSlotOf s d) P.duration i
lemma activeAtSlot_def {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) (d : δ) (t : ℕ) :
    activeAtSlot s d t = (scheduledOnDay s d).filter fun i ↦
      startSlotOf s d i ≤ t ∧ t ≤ finishSlot (startSlotOf s d) P.duration i := rfl
@[simp, grind =] lemma mem_activeAtSlot {P : IORPSProblem ι σ δ ρ} {s : PMIORPSSchedule P} {d : δ}
    {t : ℕ} {i : ι} : i ∈ activeAtSlot s d t ↔ i ∈ scheduledOnDay s d ∧
      startSlotOf s d i ≤ t ∧ t ≤ finishSlot (startSlotOf s d) P.duration i := Finset.mem_filter

/-- At most `(s.y d).toNat` surgeries in `scheduledOnDay s d` are active at any slot `t : ℕ`, proved
from daily OR capacity at the latest start slot among active surgeries. -/
theorem card_activeAtSlot_le {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) (t : ℕ) : (activeAtSlot s d t).card ≤ (s.y d).toNat := by
  by_cases hne : (activeAtSlot s d t).Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := (activeAtSlot s d t).exists_max_image (startSlotOf s d) hne
    obtain ⟨hi₀_sch, ht₀_le, _⟩ := mem_activeAtSlot.mp hi₀; let t₀ := startSlotOf s d i₀
    have ht₀ : t₀ ∈ P.allSlots := P.mem_allSlots.mpr (Finset.mem_union.mp (P.startSlots_subset i₀
      (mem_scheduledOnDay.mp hi₀_sch).1 (startSlotOf_mem_startSlots hi₀_sch)))
    have h1 : ((activeAtSlot s d t).card : ℝ) ≤ ∑ i ∈ activeAtSlot s d t,
        ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t₀ t', s.x i d t' := by
      simpa using Finset.sum_le_sum (f := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
        obtain ⟨hi_sch, _, hfin⟩ := mem_activeAtSlot.mp hi
        obtain ⟨hi_all, hdd, _⟩ := mem_scheduledOnDay.mp hi_sch
        rw [← startSlotOf_eq_one hi_sch]; rw [finishSlot_def] at hfin
        exact Finset.single_le_sum (fun t' ht' ↦ (s.feasible.toInt.binX i hi_all d hd hdd t'
          (Finset.mem_filter.mp ht').1).nonneg) (Finset.mem_filter.mpr
            ⟨startSlotOf_mem_startSlots hi_sch, (isActiveSlot_iff_mem_Icc (startSlotOf_pos hi_sch)
              (P.duration_pos i hi_all)).mpr ⟨hmax i hi, ht₀_le.trans hfin⟩⟩)
    have hcap := (h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_filter.mpr
        ⟨(mem_scheduledOnDay.mp (mem_activeAtSlot.mp hi).1).1,
          (mem_scheduledOnDay.mp (mem_activeAtSlot.mp hi).1).2.1⟩) fun i hi _ ↦
        Finset.sum_nonneg fun t' ht' ↦ (s.feasible.toInt.binX i (Finset.mem_filter.mp hi).1 d hd
          (Finset.mem_filter.mp hi).2 t' (Finset.mem_filter.mp ht').1).nonneg)).trans
      (s.feasible.toInt.orCapacity d hd t₀ ht₀)
    exact Nat.cast_le.mp ((by exact_mod_cast (Int.toNat_of_nonneg
      (s.feasible.nonnegY d hd)).symm : (s.y d : ℝ) = ((s.y d).toNat : ℝ)) ▸ hcap)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Canonical `(s.y d).toNat`-element subset of `P.availRooms d` opened on day `d`. -/
noncomputable def openedRoomsOf {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) : Finset ρ :=
  @Finset.image _ ρ (Classical.decEq _)
    (fun q : Fin (s.y d).toNat ↦ (dailyRoomEmbed s hd q).1) Finset.univ
lemma openedRoomsOf_subset {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) : openedRoomsOf s hd ⊆ P.availRooms d := fun _ hk ↦ by
  classical
  rcases Finset.mem_image.mp hk with ⟨q, _, rfl⟩; exact (dailyRoomEmbed s hd q).2
lemma card_openedRoomsOf {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) : (openedRoomsOf s hd).card = (s.y d).toNat := by
  classical
  rw [openedRoomsOf, Finset.card_image_of_injective _
    (fun q₁ q₂ hq ↦ (dailyRoomEmbed s hd).injective (Subtype.ext hq)), Finset.card_fin]
/-- Initial slotwise room map into `openedRoomsOf s hd` via `equivFin` and `Fin.castLEEmb`. -/
noncomputable def initialSlotwiseAssign [hρ : Nonempty ρ] {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) {d : δ} (hd : d ∈ P.days) (i : ι) (t : ℕ) : ρ :=
  if hi : i ∈ activeAtSlot s d t then (dailyRoomEmbed s hd (Fin.castLEEmb
    (card_activeAtSlot_le s hd t) ((activeAtSlot s d t).equivFin ⟨i, hi⟩))).1 else
    Classical.arbitrary ρ
/-- The initial slotwise map `initialSlotwiseAssign s hd` satisfies `IsSlotwiseRoomAssign`. -/
theorem isSlotwiseRoomAssign_initialSlotwiseAssign [hρ : Nonempty ρ] {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) {d : δ} (hd : d ∈ P.days) : IsSlotwiseRoomAssign (scheduledOnDay s d)
      (startSlotOf s d) P.duration (openedRoomsOf s hd) (initialSlotwiseAssign s hd) := by
  classical
  refine ⟨fun i hi t ht1 ht2 ↦ ?_, fun t i₁ hi₁ i₂ hi₂ h1a h1b h2a h2b heq ↦ ?_⟩
  · have hact : i ∈ activeAtSlot s d t := mem_activeAtSlot.mpr ⟨hi, ht1, ht2⟩
    dsimp only [initialSlotwiseAssign]; simp only [hact, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · have hact₁ : i₁ ∈ activeAtSlot s d t := mem_activeAtSlot.mpr ⟨hi₁, h1a, h1b⟩
    have hact₂ : i₂ ∈ activeAtSlot s d t := mem_activeAtSlot.mpr ⟨hi₂, h2a, h2b⟩
    dsimp only [initialSlotwiseAssign] at heq; simp only [hact₁, hact₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val ((activeAtSlot s d t).equivFin.injective ((Fin.castLEEmb
      (card_activeAtSlot_le s hd t)).injective ((dailyRoomEmbed s hd).injective (Subtype.ext heq))))

/-- Any scheduled surgery on day `d ∈ P.days` witnesses that the room index type `ρ` is nonempty. -/
lemma nonempty_room_of_mem_scheduledOnDay {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {d : δ} (hd : d ∈ P.days) {i : ι} (hi : i ∈ scheduledOnDay s d) : Nonempty ρ := by
  have hact : i ∈ activeAtSlot s d (startSlotOf s d i) := mem_activeAtSlot.mpr ⟨hi, le_rfl,
    finishSlot_def _ _ _ ▸ Nat.le_sub_one_of_lt
      (Nat.add_lt_add_left (P.duration_pos i (mem_scheduledOnDay.mp hi).1) _)⟩
  have hpos := lt_of_lt_of_le (Finset.card_pos.mpr ⟨i, hact⟩)
    ((card_activeAtSlot_le s hd _).trans (Int.toNat_le.mpr (s.feasible.toInt.orMaxBound d hd)))
  exact ⟨(Finset.card_pos.mp hpos).choose⟩
/-- Room in `openedRoomsOf s hd` assigned to `i ∈ scheduledOnDay s d` after `backwardRoomPass`. -/
noncomputable def alg1AssignedRoom {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) {i : ι} (hi : i ∈ scheduledOnDay s d) : ρ :=
  @backwardRoomPass ι ρ (Classical.decEq _) (startSlotOf s d) P.duration (scheduledOnDay s d)
    (initialSlotwiseAssign (hρ := nonempty_room_of_mem_scheduledOnDay s hd hi) s hd) i
    (finishSlot (startSlotOf s d) P.duration i)
private lemma alg1AssignedRoom_mem_and_ne {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {d : δ} (hd : d ∈ P.days) {i : ι} (hi : i ∈ scheduledOnDay s d) :
    alg1AssignedRoom s hd hi ∈ openedRoomsOf s hd ∧ ∀ i₂ (hi₂ : i₂ ∈ scheduledOnDay s d),
      i ≠ i₂ → ∀ t, IsActiveSlot (P.duration i) t (startSlotOf s d i) →
        IsActiveSlot (P.duration i₂) t (startSlotOf s d i₂) →
        alg1AssignedRoom s hd hi ≠ alg1AssignedRoom s hd hi₂ := by
  classical
  have hinit := isSlotwiseRoomAssign_initialSlotwiseAssign
    (hρ := nonempty_room_of_mem_scheduledOnDay s hd hi) s hd
  have hspec := backwardRoomPass_spec (scheduledOnDay s d) (startSlotOf s d) P.duration
    (openedRoomsOf s hd) (fun j hj ↦ P.duration_pos j (mem_scheduledOnDay.mp hj).1) hinit
  have hday := backwardRoomPass_schedule_day s d (openedRoomsOf s hd)
    (openedRoomsOf_subset s hd) hinit
  refine ⟨?_, fun i₂ hi₂ hne t ha₁ ha₂ ↦ ?_⟩
  · simpa [alg1AssignedRoom] using hspec.2.1 i hi
  · simpa [alg1AssignedRoom] using hday.2.2 i hi i₂ hi₂ hne ⟨t, ha₁, ha₂⟩
/-- Four-index start indicator `x_{idkt}` lifted from `s` via `alg1AssignedRoom`. -/
noncomputable def alg1LiftX {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    (i : ι) (d : δ) (k : ρ) (t : ℕ) : ℝ :=
  @dite ℝ (d ∈ P.days ∧ i ∈ scheduledOnDay s d) (Classical.propDecidable _)
    (fun h ↦ @ite ℝ (k = alg1AssignedRoom s h.1 h.2) (Classical.propDecidable _) (s.x i d t) 0)
    (fun _ ↦ 0)
private lemma sum_availRooms_alg1LiftX {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {i : ι}
    (hi : i ∈ P.allSurgeries) {d : δ} (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i) {t : ℕ}
    (ht : t ∈ P.startSlots i) : (∑ k ∈ P.availRooms d, alg1LiftX s i d k t) = s.x i d t := by
  classical
  dsimp [alg1LiftX]; by_cases hsch : i ∈ scheduledOnDay s d
  · simp only [hd, hsch, and_self, ↓reduceDIte, Finset.sum_ite_eq',
      openedRoomsOf_subset s hd (alg1AssignedRoom_mem_and_ne s hd hsch).1, ↓reduceIte]
  · simp only [hd, hsch, and_false, ↓reduceDIte, Finset.sum_const_zero]
    exact (x_eq_zero_of_notMem_scheduledOnDay hd hi hdd hsch ht).symm
private lemma sum_availRooms_sum_alg1LiftX {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {i : ι} (hi : i ∈ P.allSurgeries) {d : δ} (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i)
    {A : Finset ℕ} (hA : A ⊆ P.startSlots i) :
    (∑ k ∈ P.availRooms d, ∑ t ∈ A, alg1LiftX s i d k t) = ∑ t ∈ A, s.x i d t :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ ht ↦ sum_availRooms_alg1LiftX s hi hd hdd
    (hA ht))
private lemma sum_availRooms_mul_alg1LiftX {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {i : ι} (hi : i ∈ P.allSurgeries) {d : δ} (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i)
    (g : ℕ → ℝ) : (∑ k ∈ P.availRooms d, ∑ t ∈ P.startSlots i, g t * alg1LiftX s i d k t) =
      ∑ t ∈ P.startSlots i, g t * s.x i d t :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun t ht ↦ by
    rw [← Finset.mul_sum, sum_availRooms_alg1LiftX s hi hd hdd ht])
private lemma alg1LiftX_roomCapacity {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) {d : δ}
    (hd : d ∈ P.days) (k : ρ) (t : ℕ) : (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', alg1LiftX s i d k t') ≤ 1 := by
  classical
  by_cases hex : ∃ i₀ ∈ P.allSurgeries.filter (d ≤ P.dueDate ·),
      ∃ t₀' ∈ (P.startSlots i₀).filter (IsActiveSlot (P.duration i₀) t), alg1LiftX s i₀ d k t₀' ≠ 0
  · obtain ⟨i₀, hi₀, t₀', ht₀', hne₀⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun i hi hnei ↦ Finset.sum_eq_zero fun t' ht' ↦ by_contra
      fun hne ↦ by
        rw [Finset.mem_filter] at hi hi₀ ht' ht₀'; dsimp [alg1LiftX] at hne hne₀
        split_ifs at hne with hs₁ hk₁ <;> try exact hne rfl
        split_ifs at hne₀ with hs₀ hk₀ <;> try exact hne₀ rfl
        have ht₁ := eq_startSlotOf hd hs₁.2 ht'.1
          ((s.feasible.toInt.binX i hi.1 d hd hi.2 t' ht'.1).resolve_left hne)
        have ht₀ := eq_startSlotOf hd hs₀.2 ht₀'.1
          ((s.feasible.toInt.binX i₀ hi₀.1 d hd hi₀.2 t₀' ht₀'.1).resolve_left hne₀)
        exact (alg1AssignedRoom_mem_and_ne s hd hs₁.2).2 i₀ hs₀.2 hnei t
          (ht₁ ▸ ht'.2) (ht₀ ▸ ht₀'.2) (hk₁.symm.trans hk₀)) (fun h ↦ (h hi₀).elim)]
    rw [Finset.mem_filter] at hi₀; exact ((Finset.sum_le_sum fun t' ht' ↦ by
      have hnn := (s.feasible.toInt.binX i₀ hi₀.1 d hd hi₀.2 t' (Finset.mem_filter.mp ht').1).nonneg
      dsimp [alg1LiftX]; split_ifs <;> linarith).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t' ht' _ ↦
        (s.feasible.toInt.binX i₀ hi₀.1 d hd hi₀.2 t' ht').nonneg)).trans
      (sum_startSlots_le_one_of_feasible s.feasible hi₀.1 hd hi₀.2)
  · push Not at hex; exact (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun t' ht' ↦
      hex i hi t' ht').trans_le zero_le_one

/-- Constructive lift from `PMIORPSSchedule` to `MIORPSSchedule` via `backwardRoomPass`. -/
noncomputable def PMIORPSSchedule.toMIORPSScheduleAlg1 {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) : MIORPSSchedule P :=
  ⟨alg1LiftX s, fun d k ↦ @dite ℝ (d ∈ P.days) (Classical.propDecidable _)
    (fun hd ↦ @ite ℝ (k ∈ openedRoomsOf s hd) (Classical.propDecidable _) 1 0) (fun _ ↦ 0),
    s.z, by
    classical
    refine ⟨fun i hi d hd hdd _ _ t ht ↦ ?_, fun d hd k _ ↦ ?_, s.feasible.toInt.binZ,
      fun i hi ↦ ?_, fun i hi ↦ ?_, fun _ hd k _ t _ ↦ alg1LiftX_roomCapacity s hd k t,
      fun l hl d hd t ht ↦ ?_, fun l hl d hd ↦ ?_, fun i hi d hd hdd k _ t ht ↦ ?_⟩
    · dsimp [alg1LiftX]; split_ifs <;> [exact s.feasible.toInt.binX i hi d hd hdd t ht;
        exact Optimization.isBinary_zero; exact Optimization.isBinary_zero]
    · simp only [hd, ↓reduceDIte]
      by_cases hm : k ∈ openedRoomsOf s hd <;> simp [hm]
    · exact (Finset.sum_congr rfl fun _ hd' ↦ sum_availRooms_sum_alg1LiftX s
        (P.mem_allSurgeries.mpr (.inl hi)) (Finset.mem_filter.mp hd').1
        (Finset.mem_filter.mp hd').2 subset_rfl).trans (s.feasible.toInt.mandatoryAssign i hi)
    · exact (congrArg (· + s.z i) (Finset.sum_congr rfl fun _ hd' ↦ sum_availRooms_sum_alg1LiftX s
        (P.mem_allSurgeries.mpr (.inr hi)) (Finset.mem_filter.mp hd').1
        (Finset.mem_filter.mp hd').2 subset_rfl)).trans (s.feasible.toInt.electiveAssign i hi)
    · exact (Finset.sum_congr rfl fun _ hi' ↦ sum_availRooms_sum_alg1LiftX s
        (P.surgeonSurgeries_subset l hl (Finset.mem_filter.mp hi').1) hd
        (Finset.mem_filter.mp hi').2 (Finset.filter_subset _ _)).trans_le
        (s.feasible.toInt.surgeonNoOverlap l hl d hd t ht)
    · exact (Finset.sum_congr rfl fun i hi' ↦ sum_availRooms_mul_alg1LiftX s
        (P.surgeonSurgeries_subset l hl (Finset.mem_filter.mp hi').1) hd
        (Finset.mem_filter.mp hi').2 (fun _ ↦ (P.duration i : ℝ))).trans_le
        (s.feasible.toInt.surgeonAvailBound l hl d hd)
    · simp only [alg1LiftX, hd, true_and]; split_ifs with hsch hkr hmem
      · exact (s.feasible.toInt.binX i hi d hd hdd t ht).le_one
      · exact (hmem (hkr ▸ (alg1AssignedRoom_mem_and_ne s hd hsch).1)).elim
      all_goals norm_num⟩

/-- The backward-pass lift `PMIORPSSchedule.toMIORPSScheduleAlg1` preserves the objective value. -/
@[simp] theorem miorpsObjective_toMIORPSScheduleAlg1 {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) : s.toMIORPSScheduleAlg1.objective = s.objective := by
  classical
  rw [MIORPSSchedule.objective_def, PMIORPSSchedule.objective_def, miorpsObjective_def,
    pmiorpsObjective_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun d hd ↦ ?_))
    (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun _ hd' ↦ sum_availRooms_mul_alg1LiftX
      s hi (Finset.mem_filter.mp hd').1 (Finset.mem_filter.mp hd').2 (P.surgeryCost i))
  have hrew : ∀ k ∈ P.availRooms d,
      s.toMIORPSScheduleAlg1.y d k = if k ∈ openedRoomsOf s hd then (1 : ℝ) else 0 := fun k _ ↦ by
    dsimp [PMIORPSSchedule.toMIORPSScheduleAlg1]; simp only [hd, ↓reduceDIte]
    by_cases hm : k ∈ openedRoomsOf s hd <;> simp [hm]
  rw [← Finset.mul_sum, Finset.sum_congr rfl hrew, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (openedRoomsOf_subset s hd), card_openedRoomsOf s hd]
  exact congrArg (P.orOpenCost * ·)
    (by exact_mod_cast Int.toNat_of_nonneg (s.feasible.nonnegY d hd))

end Algorithm1ScheduleLift

/-! ### Genuine-carrier witness for unoccupied target room during backward swap -/

section IdleTargetRoomWitness

private def idleTargetProblem : IORPSProblem (Fin 1) Unit Unit (Fin 2) :=
  { mandatory := {0}, elective := ∅, disjoint_mandatory_elective := by decide, surgeons := {()},
    surgeonSurgeries := fun _ ↦ {0}, surgeonSurgeries_subset := by decide, days := {()},
    rooms := {0, 1}, availRooms := fun _ ↦ {0, 1}, availRooms_subset := by decide,
    normalSlots := {1, 2}, overtimeSlots := ∅, startSlots := fun _ ↦ {1},
    startSlots_subset := by decide, allSlots_pos := by decide, duration := fun _ ↦ 2,
    duration_pos := by decide, dueDate := fun _ ↦ (), surgeonAvail := fun _ _ ↦ 2,
    postponeCost := 100, orOpenCost := 200, overtimeRate := 50 }
private def idleTargetSchedule : PMIORPSSchedule idleTargetProblem :=
  ⟨fun _ _ _ ↦ 1, fun _ ↦ 2, fun _ ↦ 0, by
    let P₁ := idleTargetProblem
    have h1 : ∀ t : ℕ, (∑ _ ∈ ({1} : Finset ℕ) with IsActiveSlot 2 t _, (1 : ℝ)) ≤ 1 := fun t ↦ by
      simpa using Finset.card_filter_le ({1} : Finset ℕ) (IsActiveSlot 2 t)
    refine ⟨⟨fun _ _ _ _ _ _ _ ↦ Optimization.isBinary_one, fun _ _ ↦ Optimization.isBinary_zero,
      fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; simp [idleTargetProblem],
      by simp [idleTargetProblem], fun _ _ t _ ↦ by
        rw [(by decide : P₁.allSurgeries.filter (() ≤ P₁.dueDate ·) = {0}), Finset.sum_singleton]
        exact (h1 t).trans (by norm_num),
      fun _ _ _ _ t _ ↦ by rw [(by decide : (P₁.surgeonSurgeries ()).filter (() ≤ P₁.dueDate ·) =
        {0}), Finset.sum_singleton]; exact h1 t,
      fun _ _ _ _ ↦ by simp [idleTargetProblem], fun d _ ↦ by cases d; decide⟩, fun _ _ ↦ by omega⟩⟩

/-- Two-room, single-surgery hospital schedule admitting a valid `IsSlotwiseRoomAssign` whose
completion room `1` is idle at preceding slot `1`, while `backwardRoomPass` succeeds cleanly. -/
theorem exists_slotwiseRoomAssign_idle_target_room :
    ∃ (P : IORPSProblem (Fin 1) Unit Unit (Fin 2)) (s : PMIORPSSchedule P)
      (assign : Fin 1 → ℕ → Fin 2), P.duration 0 = 2 ∧ scheduledOnDay s () = {0} ∧
      startSlotOf s () 0 = 1 ∧ finishSlot (startSlotOf s ()) P.duration 0 = 2 ∧
      IsSlotwiseRoomAssign (scheduledOnDay s ()) (startSlotOf s ()) P.duration (P.availRooms ())
        assign ∧ assign 0 1 = 0 ∧ assign 0 2 = 1 ∧ (∀ j ∈ scheduledOnDay s (), assign j 1 ≠ 1) ∧
      backwardRoomPass (startSlotOf s ()) P.duration (scheduledOnDay s ()) assign 0 1 = 1 ∧
      backwardRoomPass (startSlotOf s ()) P.duration (scheduledOnDay s ()) assign 0 2 = 1 := by
  let P₁ := idleTargetProblem; let s₁ := idleTargetSchedule
  let assign : Fin 1 → ℕ → Fin 2 := fun _ t ↦ if t = 1 then 0 else 1
  have hsch0 : (0 : Fin 1) ∈ scheduledOnDay s₁ () := mem_scheduledOnDay.mpr
    ⟨P₁.mem_allSurgeries.mpr (.inl (by decide)), le_rfl, 1, by decide, rfl⟩
  have hS : scheduledOnDay s₁ () = {0} := by ext i; fin_cases i; simp [hsch0]
  have hst0 : startSlotOf s₁ () 0 = 1 :=
    (eq_startSlotOf (by decide : () ∈ P₁.days) hsch0 (by decide : 1 ∈ P₁.startSlots 0) rfl).symm
  have hf0 : finishSlot (startSlotOf s₁ ()) P₁.duration 0 = 2 := by rw [finishSlot_def, hst0]; rfl
  have hslot : IsSlotwiseRoomAssign (scheduledOnDay s₁ ()) (startSlotOf s₁ ()) P₁.duration
      (P₁.availRooms ()) assign := by
    rw [isSlotwiseRoomAssign_iff, hS]; refine ⟨fun i hi _ _ _ ↦ ?_, fun _ i₁ hi₁ i₂ hi₂ _ _ _ _ _ ↦
      (Finset.mem_singleton.mp hi₁).trans (Finset.mem_singleton.mp hi₂).symm⟩
    rw [Finset.mem_singleton.mp hi]; dsimp [assign, P₁, idleTargetProblem]; split_ifs <;> decide
  have hfinal : ∀ t, 1 ≤ t → t ≤ 2 → backwardRoomPass (startSlotOf s₁ ()) P₁.duration
      (scheduledOnDay s₁ ()) assign 0 t = 1 := fun t _ _ ↦ by
    rw [backwardRoomPass_def, hS, (by simp [descendingFinishList] :
      descendingFinishList (startSlotOf s₁ ()) P₁.duration {0} = [0]), List.foldl_cons,
      List.foldl_nil, reassignSurgeryRoom_self _ _ 0 assign (by omega) (by omega), hf0]; rfl
  exact ⟨P₁, s₁, assign, rfl, hS, hst0, hf0, hslot, rfl, rfl,
    fun j hj ↦ by rw [hS] at hj; rw [Finset.mem_singleton.mp hj]; decide,
    hfinal 1 le_rfl (by omega), hfinal 2 (by omega) le_rfl⟩

end IdleTargetRoomWitness

end Papers.arxiv_2604_22977
