module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Matthew Menezes, C. Gregory Plaxton,
   "Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
   Implementation", arXiv:2607.16347 (v1), https://arxiv.org/abs/2607.16347. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Scheduling.SingleMachine
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.WithBot

import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jobs, Schedules, Gaps, Slacks, and Feasibility (`1 || ∑ U_j`)

This module formalizes the job, schedule, gap, and slack definitions and Lemmas 2.1–2.3 of
Section 2 of Dean Matthew Menezes and C. Gregory Plaxton,
*"Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and Implementation"*
(`arXiv:2607.16347v1`), under standard Lean axioms:

* **Jobs, job-sets, and schedules**: `Job`, `ids`, `IsJobSet`, `work`, `IsSchedule`, `IsEDF`,
  `IsSJF`, `edfSet`, `sjfSet`, `completionTime`, `IsFeasibleSchedule`, `IsFeasible`, and
  `feasibleSubsets`, built on canonical `Scheduling.completionTimes`, `Scheduling.makespan`,
  `Scheduling.IsEDD`, and `Scheduling.eddSort`.
* **Work prefixes, gaps, slacks, and feasibility characterizations**: `workBefore`, `gap`,
  `slack` (taking values in `WithTop ℝ` with `slack ∅ = ⊤`), `slackAt`, `slackAt_eq_sInf`,
  `slackAt_mono`, `slackAt_insert_of_le`, `feasibleGap`, `feasibleSlack`, and `feasibleToAdd`.

## Main declarations

* `Job`, `ids`, `IsJobSet`, `work`, `IsSchedule`, `IsEDF`, `IsSJF`, `edfSet`, `sjfSet`,
  `completionTime`, `IsFeasibleSchedule`, `IsFeasible`, `feasibleSubsets`.
* `workBefore`, `gap`, `slack`, `slackAt`, `slackAt_eq_sInf`, `slackAt_mono`,
  `slackAt_insert_of_le`, `feasibleGap`, `feasibleSlack`, `feasibleToAdd`.

## Source correspondence

In `main.tex` (`arXiv:2607.16347v1`, Section 2
`\label{sec:prelims}`):

* Jobs, identifiers, work, EDF/SJF schedules, and feasibility:
  `Job`, `ids`, `IsJobSet`, `work`, `IsSchedule`, `IsEDF`, `IsSJF`, `edfSet`, `sjfSet`,
  `completionTime`, `IsFeasibleSchedule`, `IsFeasible`, `feasibleSubsets`.
* `\label{lem:feasibleGap}`: `feasibleGap`, `isFeasible_iff_forall_gap`,
  `isFeasible_iff_forall_pos_gap`.
* `\label{lem:feasibleSlack}`: `feasibleSlack`.
* `\label{lem:feasibleToAdd}`: `feasibleToAdd`, `isFeasible_insert_iff_slackAt`,
  `slackAt_eq_sInf`, `slackAt_mono`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_16347

/-! ### 1. Jobs, Job-Sets, Work, and Schedules -/

/-- A single-machine scheduling job with integer identifier `id`, positive real deadline `d`,
and positive real processing time `p`. -/
@[ext]
structure Job where
  /-- Integer identifier of the job. -/
  id : ℤ
  /-- Positive deadline of the job. -/
  d : ℝ
  /-- Positive processing time of the job. -/
  p : ℝ
  /-- Strict positivity of the deadline. -/
  hd : 0 < d
  /-- Strict positivity of the processing time. -/
  hp : 0 < p

/-- Classical decidable equality on `Job`. -/
noncomputable instance instDecidableEqJob : DecidableEq Job := Classical.decEq Job

/-- Set of integer identifiers occurring in a finite collection of jobs `S`. -/
noncomputable def ids (S : Finset Job) : Finset ℤ := S.image Job.id

/-- Definitional formula for `ids`. -/
theorem ids_def (S : Finset Job) : ids S = S.image Job.id := by rfl

@[simp, grind =] theorem mem_ids_iff {S : Finset Job} {k : ℤ} :
    k ∈ ids S ↔ ∃ α ∈ S, α.id = k := by
  exact Finset.mem_image

@[simp] theorem ids_empty : ids ∅ = ∅ := by exact Finset.image_empty _

@[simp] theorem ids_singleton (α : Job) : ids {α} = {α.id} := by
  exact Finset.image_singleton _ _

@[simp] theorem ids_insert (α : Job) (S : Finset Job) :
    ids (insert α S) = insert α.id (ids S) := by
  exact Finset.image_insert _ _ _

theorem ids_union (X Y : Finset Job) : ids (X ∪ Y) = ids X ∪ ids Y := by
  exact Finset.image_union _ _

/-- A finite collection of jobs `S` is a *job-set* if its jobs have pairwise distinct
identifiers. -/
def IsJobSet (S : Finset Job) : Prop := ∀ α ∈ S, ∀ β ∈ S, α.id = β.id → α = β

/-- Definitional formula for `IsJobSet`. -/
theorem isJobSet_def (S : Finset Job) :
    IsJobSet S = (∀ α ∈ S, ∀ β ∈ S, α.id = β.id → α = β) := by rfl

/-- Characterization of `IsJobSet`. -/
@[grind =] theorem isJobSet_iff {S : Finset Job} :
    IsJobSet S ↔ ∀ α ∈ S, ∀ β ∈ S, α.id = β.id → α = β := by rfl

@[simp] theorem isJobSet_empty : IsJobSet ∅ := by
  exact fun _ h ↦ False.elim (Finset.notMem_empty _ h)

@[simp] theorem isJobSet_singleton (α : Job) : IsJobSet {α} := by
  intro u hu v hv _
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]

/-- Every subset of a job-set is a job-set. -/
theorem IsJobSet.subset {S T : Finset Job} (hS : IsJobSet S) (hTS : T ⊆ S) : IsJobSet T := by
  exact fun α hα β hβ ↦ hS α (hTS hα) β (hTS hβ)

/-- Adjoining a job whose identifier is fresh preserves `IsJobSet`. -/
theorem IsJobSet.insert {X : Finset Job} (hX : IsJobSet X) {α : Job} (hid : α.id ∉ ids X) :
    IsJobSet (insert α X) := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | huX <;>
    rcases Finset.mem_insert.mp hv with rfl | hvX
  · rfl
  · exact absurd (mem_ids_iff.mpr ⟨v, hvX, huv.symm⟩) hid
  · exact absurd (mem_ids_iff.mpr ⟨u, huX, huv⟩) hid
  · exact hX u huX v hvX huv

/-- If `α.id ∉ ids X`, then `α ∉ X`. -/
theorem notMem_of_id_notMem_ids {X : Finset Job} {α : Job} (hid : α.id ∉ ids X) : α ∉ X :=
  fun hα ↦ hid (mem_ids_iff.mpr ⟨α, hα, rfl⟩)

/-- Disjoint identifier sets imply disjoint job collections. -/
theorem disjoint_of_disjoint_ids {X Y : Finset Job} (h : Disjoint (ids X) (ids Y)) :
    Disjoint X Y :=
  Finset.disjoint_left.mpr fun α hαX hαY ↦
    Finset.disjoint_left.mp h (mem_ids_iff.mpr ⟨α, hαX, rfl⟩) (mem_ids_iff.mpr ⟨α, hαY, rfl⟩)

/-- Union of two job-sets with disjoint identifier sets is a job-set. -/
theorem IsJobSet.union_of_disjoint_ids {X Y : Finset Job} (hX : IsJobSet X) (hY : IsJobSet Y)
    (hdisj : Disjoint (ids X) (ids Y)) : IsJobSet (X ∪ Y) := by
  intro u hu v hv huv
  rcases Finset.mem_union.mp hu with huX | huY <;> rcases Finset.mem_union.mp hv with hvX | hvY
  · exact hX u huX v hvX huv
  · exact False.elim (Finset.disjoint_left.mp hdisj
      (mem_ids_iff.mpr ⟨u, huX, rfl⟩) (mem_ids_iff.mpr ⟨v, hvY, huv.symm⟩))
  · exact False.elim (Finset.disjoint_left.mp hdisj
      (mem_ids_iff.mpr ⟨v, hvX, rfl⟩) (mem_ids_iff.mpr ⟨u, huY, huv⟩))
  · exact hY u huY v hvY huv

/-- Total processing time (`\mathrm{work}(S)`) of a finite set of jobs `S`. -/
noncomputable def work (S : Finset Job) : ℝ := ∑ α ∈ S, α.p

/-- Definitional formula for `work`. -/
theorem work_def (S : Finset Job) : work S = ∑ α ∈ S, α.p := by rfl

@[simp, grind =] theorem work_empty : work ∅ = 0 := by exact Finset.sum_empty

@[simp, grind =] theorem work_singleton (α : Job) : work {α} = α.p := by
  exact Finset.sum_singleton _ _

@[simp] theorem work_insert_of_notMem {S : Finset Job} {α : Job} (hα : α ∉ S) :
    work (insert α S) = α.p + work S := by
  exact Finset.sum_insert hα

theorem work_erase_of_mem {S : Finset Job} {α : Job} (hα : α ∈ S) :
    work (S.erase α) = work S - α.p := by
  exact Finset.sum_erase_eq_sub hα

theorem work_union_of_disjoint {X Y : Finset Job} (h : Disjoint X Y) :
    work (X ∪ Y) = work X + work Y := by
  exact Finset.sum_union h

theorem work_nonneg (S : Finset Job) : 0 ≤ work S := by
  exact Finset.sum_nonneg fun α _ ↦ α.hp.le

theorem work_mono {X Y : Finset Job} (hXY : X ⊆ Y) : work X ≤ work Y := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hXY fun α _ _ ↦ α.hp.le

theorem work_sdiff_add {X Y : Finset Job} (hXY : X ⊆ Y) :
    work (Y \ X) + work X = work Y := by
  exact Finset.sum_sdiff hXY

/-- A list `σ` is a *schedule* for `S` if it lists the elements of `S` without repetition. -/
def IsSchedule (S : Finset Job) (σ : List Job) : Prop :=
  σ.Nodup ∧ ∀ α, α ∈ σ ↔ α ∈ S

/-- Definitional formula for `IsSchedule`. -/
theorem isSchedule_def (S : Finset Job) (σ : List Job) :
    IsSchedule S σ = (σ.Nodup ∧ ∀ α, α ∈ σ ↔ α ∈ S) := by rfl

@[grind =] theorem isSchedule_iff {S : Finset Job} {σ : List Job} :
    IsSchedule S σ ↔ σ.Nodup ∧ ∀ α, α ∈ σ ↔ α ∈ S := by rfl

@[simp] theorem isSchedule_empty_nil : IsSchedule ∅ [] := by
  exact ⟨List.nodup_nil, fun α ↦ by simp⟩

/-- Characterization of `IsSchedule` via list permutation of `S.toList`. -/
theorem isSchedule_iff_perm_toList {S : Finset Job} {σ : List Job} :
    IsSchedule S σ ↔ σ.Perm S.toList := by
  rw [isSchedule_iff]
  refine ⟨fun ⟨hnodup, hmem⟩ ↦ ?_, fun hperm ↦ ?_⟩
  · exact (List.perm_ext_iff_of_nodup hnodup S.nodup_toList).mpr fun α ↦
      (hmem α).trans Finset.mem_toList.symm
  · exact ⟨S.nodup_toList.perm hperm.symm, fun α ↦ hperm.mem_iff.trans Finset.mem_toList⟩

theorem IsSchedule.nodup {S : Finset Job} {σ : List Job} (h : IsSchedule S σ) : σ.Nodup := by
  exact h.1

theorem IsSchedule.mem_iff {S : Finset Job} {σ : List Job} (h : IsSchedule S σ) (α : Job) :
    α ∈ σ ↔ α ∈ S := by
  exact h.2 α

theorem IsSchedule.toFinset_eq {S : Finset Job} {σ : List Job} (h : IsSchedule S σ) :
    σ.toFinset = S := by
  ext α
  simp [h.mem_iff]

theorem IsSchedule.length_eq {S : Finset Job} {σ : List Job} (h : IsSchedule S σ) :
    σ.length = S.card := by
  rw [← List.toFinset_card_of_nodup h.nodup, h.toFinset_eq]

/-- Earliest-deadline-first (EDF) predicate on a job list `σ`, directly reusing
`Scheduling.IsEDD`. -/
def IsEDF (σ : List Job) : Prop := Scheduling.IsEDD Job.d σ

/-- Definitional formula for `IsEDF`. -/
theorem isEDF_def (σ : List Job) : IsEDF σ = Scheduling.IsEDD Job.d σ := by rfl

@[simp, grind =] theorem isEDF_iff {σ : List Job} :
    IsEDF σ ↔ σ.Pairwise (fun α β ↦ α.d ≤ β.d) := by
  exact Scheduling.isEDD_iff

theorem IsEDF.sublist {σ₁ σ₂ : List Job} (hsub : σ₁.Sublist σ₂) (h : IsEDF σ₂) :
    IsEDF σ₁ := by
  exact Scheduling.IsEDD.sublist hsub h

/-- Shortest-job-first (SJF) predicate on a job list `σ`: processing times are pairwise
nondecreasing along `σ`. -/
def IsSJF (σ : List Job) : Prop := Scheduling.IsEDD Job.p σ

/-- Definitional formula for `IsSJF`. -/
theorem isSJF_def (σ : List Job) : IsSJF σ = Scheduling.IsEDD Job.p σ := by rfl

@[simp, grind =] theorem isSJF_iff {σ : List Job} :
    IsSJF σ ↔ σ.Pairwise (fun α β ↦ α.p ≤ β.p) := by
  exact Scheduling.isEDD_iff

theorem IsSJF.sublist {σ₁ σ₂ : List Job} (hsub : σ₁.Sublist σ₂) (h : IsSJF σ₂) :
    IsSJF σ₁ := by
  exact Scheduling.IsEDD.sublist hsub h

/-- Set of all EDF schedules of `S`. -/
def edfSet (S : Finset Job) : Set (List Job) := {σ | IsSchedule S σ ∧ IsEDF σ}

/-- Set of all SJF schedules of `S`. -/
def sjfSet (S : Finset Job) : Set (List Job) := {σ | IsSchedule S σ ∧ IsSJF σ}

@[simp, grind =] theorem mem_edfSet_iff {S : Finset Job} {σ : List Job} :
    σ ∈ edfSet S ↔ IsSchedule S σ ∧ IsEDF σ := by rfl

@[simp, grind =] theorem mem_sjfSet_iff {S : Finset Job} {σ : List Job} :
    σ ∈ sjfSet S ↔ IsSchedule S σ ∧ IsSJF σ := by rfl

/-- Every finite job collection admits an EDF schedule. -/
theorem edfSet_nonempty (S : Finset Job) : (edfSet S).Nonempty := by
  refine ⟨Scheduling.eddSort Job.d S.toList, ?_⟩
  rw [mem_edfSet_iff, isEDF_def]
  exact ⟨isSchedule_iff_perm_toList.mpr (Scheduling.eddSort_perm Job.d S.toList),
    Scheduling.isEDD_eddSort Job.d S.toList⟩

/-- Every finite job collection admits an SJF schedule. -/
theorem sjfSet_nonempty (S : Finset Job) : (sjfSet S).Nonempty := by
  refine ⟨Scheduling.eddSort Job.p S.toList, ?_⟩
  rw [mem_sjfSet_iff, isSJF_def]
  exact ⟨isSchedule_iff_perm_toList.mpr (Scheduling.eddSort_perm Job.p S.toList),
    Scheduling.isEDD_eddSort Job.p S.toList⟩

private lemma completionTimesAux_getElem (f : Job → ℝ) (t : ℝ) (σ : List Job)
    (k : ℕ) (hk : k < σ.length) :
    (Scheduling.completionTimesAux f t σ)[k]'(by
        rw [Scheduling.length_completionTimesAux]; exact hk) =
      t + ((σ.take (k + 1)).map f).sum := by
  induction σ generalizing t k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : m < as.length := Nat.lt_of_succ_lt_succ hk
      simp only [Scheduling.completionTimesAux_cons, List.getElem_cons_succ, List.take_succ_cons,
        List.map_cons, List.sum_cons]
      rw [ih (t + f a) m hm, add_assoc]

private lemma sum_toFinset_eq_map_sum {l : List Job} (hl : l.Nodup) (f : Job → ℝ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hl.1), ih hl.2,
      List.map_cons, List.sum_cons]

/-- Completion time of the job at position `k : Fin σ.length` in schedule `σ` starting at time `0`,
defined via `Scheduling.completionTimes`. -/
def completionTime (σ : List Job) (k : Fin σ.length) : ℝ :=
  (Scheduling.completionTimes Job.p σ)[k.val]'(by
    rw [Scheduling.length_completionTimes]; exact k.isLt)

/-- Definitional formula for `completionTime`. -/
theorem completionTime_def (σ : List Job) (k : Fin σ.length) :
    completionTime σ k =
      (Scheduling.completionTimes Job.p σ)[k.val]'(by
        rw [Scheduling.length_completionTimes]; exact k.isLt) := by rfl

/-- Completion time at index `k` equals `Scheduling.makespan Job.p (σ.take (k + 1))`. -/
theorem completionTime_eq_makespan (σ : List Job) (k : Fin σ.length) :
    completionTime σ k = Scheduling.makespan Job.p (σ.take (k.val + 1)) := by
  rw [completionTime_def, Scheduling.makespan_eq_sum]
  have hget := completionTimesAux_getElem Job.p 0 σ k.val k.isLt
  rw [zero_add] at hget
  rw [← hget]
  congr 1

@[simp] theorem completionTime_singleton (α : Job) (k : Fin [α].length) :
    completionTime [α] k = α.p := by
  have hk : k.val = 0 := Nat.lt_one_iff.mp k.isLt
  rw [completionTime_eq_makespan, hk, Scheduling.makespan_eq_sum]
  simp

/-- A schedule `σ` for `S` is *feasible* if every job completes on or before its deadline. -/
def IsFeasibleSchedule (S : Finset Job) (σ : List Job) : Prop :=
  IsSchedule S σ ∧ ∀ k : Fin σ.length, completionTime σ k ≤ σ[k.val].d

/-- Definitional formula for `IsFeasibleSchedule`. -/
theorem isFeasibleSchedule_def (S : Finset Job) (σ : List Job) :
    IsFeasibleSchedule S σ =
      (IsSchedule S σ ∧ ∀ k : Fin σ.length, completionTime σ k ≤ σ[k.val].d) := by rfl

@[grind =] theorem isFeasibleSchedule_iff {S : Finset Job} {σ : List Job} :
    IsFeasibleSchedule S σ ↔
      IsSchedule S σ ∧ ∀ k : Fin σ.length, completionTime σ k ≤ σ[k.val].d := by rfl

/-- A job-set `S` is *feasible* if it admits a feasible schedule. -/
def IsFeasible (S : Finset Job) : Prop := ∃ σ, IsFeasibleSchedule S σ

/-- Definitional formula for `IsFeasible`. -/
theorem isFeasible_def (S : Finset Job) : IsFeasible S = (∃ σ, IsFeasibleSchedule S σ) := by rfl

@[grind =] theorem isFeasible_iff {S : Finset Job} :
    IsFeasible S ↔ ∃ σ, IsFeasibleSchedule S σ := by rfl

/-- The empty job-set is feasible. -/
@[simp] theorem isFeasible_empty : IsFeasible ∅ := by
  exact ⟨[], isSchedule_empty_nil, fun k ↦ Fin.elim0 k⟩

/-- Family of all feasible subsets of `S`. -/
def feasibleSubsets (S : Finset Job) : Set (Finset Job) := {X | X ⊆ S ∧ IsFeasible X}

@[simp, grind =] theorem mem_feasibleSubsets_iff {S X : Finset Job} :
    X ∈ feasibleSubsets S ↔ X ⊆ S ∧ IsFeasible X := by rfl

/-! ### 2. Work Prefixes, Gaps, Slacks, and Feasibility Characterizations -/

/-- Total processing time of jobs in `S` with deadline at most `d`. -/
noncomputable def workBefore (S : Finset Job) (d : ℝ) : ℝ :=
  ∑ α ∈ S.filter (fun α ↦ α.d ≤ d), α.p

/-- Definitional formula for `workBefore`. -/
theorem workBefore_def (S : Finset Job) (d : ℝ) :
    workBefore S d = ∑ α ∈ S.filter (fun α ↦ α.d ≤ d), α.p := by rfl

@[simp, grind =] theorem workBefore_empty (d : ℝ) : workBefore ∅ d = 0 := by
  simp [workBefore_def]

theorem workBefore_of_le_zero (S : Finset Job) {d : ℝ} (hd : d ≤ 0) : workBefore S d = 0 := by
  rw [workBefore_def, Finset.filter_eq_empty_iff.mpr fun α _ hle ↦
    (α.hd.trans_le (hle.trans hd)).false, Finset.sum_empty]

theorem workBefore_nonneg (S : Finset Job) (d : ℝ) : 0 ≤ workBefore S d := by
  exact Finset.sum_nonneg fun α _ ↦ α.hp.le

theorem workBefore_le_work (S : Finset Job) (d : ℝ) : workBefore S d ≤ work S := by
  rw [workBefore_def, work_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun α _ _ ↦ α.hp.le

theorem workBefore_mono_left {X Y : Finset Job} (hXY : X ⊆ Y) (d : ℝ) :
    workBefore X d ≤ workBefore Y d := by
  rw [workBefore_def, workBefore_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hXY)
    fun α _ _ ↦ α.hp.le

theorem workBefore_mono_right (S : Finset Job) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    workBefore S d₁ ≤ workBefore S d₂ := by
  rw [workBefore_def, workBefore_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hα ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hα).1,
      (Finset.mem_filter.mp hα).2.trans hd⟩)
    fun α _ _ ↦ α.hp.le

theorem workBefore_union_of_disjoint {X Y : Finset Job} (h : Disjoint X Y) (d : ℝ) :
    workBefore (X ∪ Y) d = workBefore X d + workBefore Y d := by
  rw [workBefore_def, Finset.filter_union,
    Finset.sum_union (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    workBefore_def, workBefore_def]

theorem workBefore_insert_of_le {X : Finset Job} {α : Job} (hα : α ∉ X) {d : ℝ} (hd : α.d ≤ d) :
    workBefore (insert α X) d = α.p + workBefore X d := by
  rw [workBefore_def, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hd h,
    Finset.sum_insert (fun h ↦ hα (Finset.mem_filter.mp h).1), workBefore_def]

theorem workBefore_insert_of_gt {X : Finset Job} {α : Job} {d : ℝ} (hd : d < α.d) :
    workBefore (insert α X) d = workBefore X d := by
  rw [workBefore_def, Finset.filter_insert,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hd), workBefore_def]

theorem work_eq_workBefore_add_gt (S : Finset Job) (d : ℝ) :
    work S = workBefore S d + ∑ α ∈ S.filter (fun α ↦ d < α.d), α.p := by
  rw [work_def, workBefore_def, ← Finset.sum_filter_add_sum_filter_not S (fun α ↦ α.d ≤ d)]
  congr 2
  ext α
  simp [not_le]

/-- Available slack time `d - \mathrm{work}(S, d)` at deadline `d`. -/
noncomputable def gap (S : Finset Job) (d : ℝ) : ℝ := d - workBefore S d

/-- Definitional formula for `gap`. -/
theorem gap_def (S : Finset Job) (d : ℝ) : gap S d = d - workBefore S d := by rfl

@[simp, grind =] theorem gap_empty (d : ℝ) : gap ∅ d = d := by simp [gap_def]

theorem gap_of_le_zero (S : Finset Job) {d : ℝ} (hd : d ≤ 0) : gap S d = d := by
  rw [gap_def, workBefore_of_le_zero S hd, sub_zero]

theorem gap_insert_of_le {X : Finset Job} {α : Job} (hα : α ∉ X) {d : ℝ} (hd : α.d ≤ d) :
    gap (insert α X) d = gap X d - α.p := by
  rw [gap_def, workBefore_insert_of_le hα hd, gap_def]
  ring

theorem gap_insert_of_gt {X : Finset Job} {α : Job} {d : ℝ} (hd : d < α.d) :
    gap (insert α X) d = gap X d := by
  rw [gap_def, workBefore_insert_of_gt hd, gap_def]

theorem gap_anti_left {X Y : Finset Job} (hXY : X ⊆ Y) (d : ℝ) : gap Y d ≤ gap X d := by
  rw [gap_def, gap_def]
  exact sub_le_sub_left (workBefore_mono_left hXY d) d

/-- Minimum gap across all jobs in `S`, taking value `⊤` (`+∞`) when `S = ∅`. -/
noncomputable def slack (S : Finset Job) : WithTop ℝ :=
  (S.image (fun α ↦ gap S α.d)).min

/-- Definitional formula for `slack`. -/
theorem slack_def (S : Finset Job) :
    slack S = (S.image (fun α ↦ gap S α.d)).min := by rfl

@[simp] theorem slack_empty : slack ∅ = ⊤ := by simp [slack_def]

theorem le_slack_iff {S : Finset Job} {z : WithTop ℝ} :
    z ≤ slack S ↔ ∀ α ∈ S, z ≤ (gap S α.d : WithTop ℝ) := by
  rw [slack_def, Finset.le_min_iff]
  simp

theorem zero_le_slack_iff {S : Finset Job} :
    (0 : WithTop ℝ) ≤ slack S ↔ ∀ α ∈ S, 0 ≤ gap S α.d := by
  rw [le_slack_iff]
  simp

/-- Minimum gap over all deadlines at least `d`, defined on the finite candidate set
`{d} ∪ {α.d | α ∈ S, d ≤ α.d}`. -/
noncomputable def slackAt (S : Finset Job) (d : ℝ) : ℝ :=
  (insert (gap S d) ((S.filter (fun α ↦ d ≤ α.d)).image (fun α ↦ gap S α.d))).min'
    (Finset.insert_nonempty _ _)

/-- Definitional formula for `slackAt`. -/
theorem slackAt_def (S : Finset Job) (d : ℝ) :
    slackAt S d =
      (insert (gap S d) ((S.filter (fun α ↦ d ≤ α.d)).image (fun α ↦ gap S α.d))).min'
        (Finset.insert_nonempty _ _) := by rfl

@[simp] theorem slackAt_empty (d : ℝ) : slackAt ∅ d = d := by
  simp [slackAt_def]

theorem slackAt_le_gap (S : Finset Job) (d : ℝ) : slackAt S d ≤ gap S d := by
  rw [slackAt_def]
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem slackAt_le_gap_of_mem {S : Finset Job} {α : Job} (hα : α ∈ S) {d : ℝ} (hd : d ≤ α.d) :
    slackAt S d ≤ gap S α.d := by
  rw [slackAt_def]
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨α, Finset.mem_filter.mpr ⟨hα, hd⟩, rfl⟩))

theorem le_slackAt_iff {S : Finset Job} {d c : ℝ} :
    c ≤ slackAt S d ↔ c ≤ gap S d ∧ ∀ α ∈ S, d ≤ α.d → c ≤ gap S α.d := by
  rw [slackAt_def, Finset.le_min'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h _ (Or.inl rfl), fun α hα hd ↦ h _ (Or.inr ⟨α, ⟨hα, hd⟩, rfl⟩)⟩,
    fun ⟨h0, h1⟩ y hy ↦ ?_⟩
  rcases hy with rfl | ⟨α, ⟨hα, hd⟩, rfl⟩
  · exact h0
  · exact h1 α hα hd

theorem exists_eq_slackAt (S : Finset Job) (d : ℝ) :
    slackAt S d = gap S d ∨ ∃ α ∈ S, d ≤ α.d ∧ slackAt S d = gap S α.d := by
  have hmem : slackAt S d ∈
      insert (gap S d) ((S.filter (fun α ↦ d ≤ α.d)).image (fun α ↦ gap S α.d)) := by
    rw [slackAt_def]
    exact Finset.min'_mem _ _
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hmem
  rcases hmem with h | ⟨α, ⟨hα, hd⟩, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨α, hα, hd, h.symm⟩

/-- `slackAt S d` equals the infimum `sInf {x | ∃ t, d ≤ t ∧ x = gap S t}` over all times
`t ≥ d`. -/
theorem slackAt_eq_sInf (S : Finset Job) (d : ℝ) :
    slackAt S d = sInf {x : ℝ | ∃ t : ℝ, d ≤ t ∧ x = gap S t} := by
  let T : Set ℝ := {x : ℝ | ∃ t : ℝ, d ≤ t ∧ x = gap S t}
  have hTne : T.Nonempty := ⟨gap S d, d, le_rfl, rfl⟩
  have hTle : ∀ x ∈ T, slackAt S d ≤ x := by
    rintro x ⟨t, ht, rfl⟩
    let F : Finset Job := S.filter (fun α ↦ α.d ≤ t)
    by_cases hFd : ∃ α ∈ F, d ≤ α.d
    · let Fd : Finset Job := F.filter (fun α ↦ d ≤ α.d)
      have hFdne : Fd.Nonempty := by
        obtain ⟨α, hαF, hαd⟩ := hFd
        exact ⟨α, Finset.mem_filter.mpr ⟨hαF, hαd⟩⟩
      obtain ⟨αStar, hαStar_mem, hαStar_max⟩ := Fd.exists_max_image Job.d hFdne
      have hαStar_F : αStar ∈ F := (Finset.mem_filter.mp hαStar_mem).1
      have hαStar_S : αStar ∈ S := (Finset.mem_filter.mp hαStar_F).1
      have hαStar_t : αStar.d ≤ t := (Finset.mem_filter.mp hαStar_F).2
      have hαStar_d : d ≤ αStar.d := (Finset.mem_filter.mp hαStar_mem).2
      have hfilter_eq : S.filter (fun β ↦ β.d ≤ αStar.d) = F := by
        ext β
        simp only [F, Finset.mem_filter]
        refine ⟨fun ⟨hβS, hβd⟩ ↦ ⟨hβS, hβd.trans hαStar_t⟩, fun ⟨hβS, hβt⟩ ↦ ⟨hβS, ?_⟩⟩
        by_cases hβd : d ≤ β.d
        · exact hαStar_max β (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hβS, hβt⟩, hβd⟩)
        · exact (not_le.mp hβd).le.trans hαStar_d
      have hgap_le : gap S αStar.d ≤ gap S t := by
        rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilter_eq]
        exact sub_le_sub_right hαStar_t _
      exact (slackAt_le_gap_of_mem hαStar_S hαStar_d).trans hgap_le
    · push Not at hFd
      have hfilter_eq : S.filter (fun β ↦ β.d ≤ d) = F := by
        ext β
        simp only [F, Finset.mem_filter]
        exact ⟨fun ⟨hβS, hβd⟩ ↦ ⟨hβS, hβd.trans ht⟩,
          fun ⟨hβS, hβt⟩ ↦ ⟨hβS, (hFd β (Finset.mem_filter.mpr ⟨hβS, hβt⟩)).le⟩⟩
      have hgap_le : gap S d ≤ gap S t := by
        rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilter_eq]
        exact sub_le_sub_right ht _
      exact (slackAt_le_gap S d).trans hgap_le
  have hbdd : BddBelow T := ⟨slackAt S d, fun x hx ↦ hTle x hx⟩
  refine le_antisymm (le_csInf hTne hTle) (csInf_le hbdd ?_)
  rcases exists_eq_slackAt S d with h | ⟨α, _, hd, h⟩
  · exact ⟨d, le_rfl, h⟩
  · exact ⟨α.d, hd, h⟩

/-- `slackAt S d` is nondecreasing in `d`. -/
theorem slackAt_mono (S : Finset Job) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    slackAt S d₁ ≤ slackAt S d₂ := by
  rw [le_slackAt_iff]
  refine ⟨?_, fun _ hα hd₂ ↦ slackAt_le_gap_of_mem hα (hd.trans hd₂)⟩
  by_cases hex : ∃ α ∈ S, d₁ ≤ α.d ∧ α.d ≤ d₂
  · let F := S.filter (fun α ↦ d₁ ≤ α.d ∧ α.d ≤ d₂)
    have hFne : F.Nonempty := by
      obtain ⟨α, hα, h1, h2⟩ := hex
      exact ⟨α, Finset.mem_filter.mpr ⟨hα, h1, h2⟩⟩
    obtain ⟨αStar, hαStar_mem, hαStar_max⟩ := F.exists_max_image Job.d hFne
    have hαStar_S : αStar ∈ S := (Finset.mem_filter.mp hαStar_mem).1
    have h1 : d₁ ≤ αStar.d := (Finset.mem_filter.mp hαStar_mem).2.1
    have h2 : αStar.d ≤ d₂ := (Finset.mem_filter.mp hαStar_mem).2.2
    have hfilt : S.filter (fun β ↦ β.d ≤ αStar.d) = S.filter (fun β ↦ β.d ≤ d₂) := by
      ext β; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hβ, hβ1⟩ ↦ ⟨hβ, hβ1.trans h2⟩, fun ⟨hβ, hβ2⟩ ↦ ⟨hβ, ?_⟩⟩
      by_cases hβ1 : d₁ ≤ β.d
      · exact hαStar_max β (Finset.mem_filter.mpr ⟨hβ, hβ1, hβ2⟩)
      · exact (not_le.mp hβ1).le.trans h1
    have hgap : gap S αStar.d ≤ gap S d₂ := by
      rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilt]
      exact sub_le_sub_right h2 _
    exact (slackAt_le_gap_of_mem hαStar_S h1).trans hgap
  · push Not at hex
    have hfilt : S.filter (fun β ↦ β.d ≤ d₁) = S.filter (fun β ↦ β.d ≤ d₂) := by
      ext β; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hβ, hβ1⟩ ↦ ⟨hβ, hβ1.trans hd⟩, fun ⟨hβ, hβ2⟩ ↦ ⟨hβ, ?_⟩⟩
      by_contra hlt
      exact absurd hβ2 (not_le.mpr (hex β hβ (not_le.mp hlt).le))
    have hgap : gap S d₁ ≤ gap S d₂ := by
      rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilt]
      exact sub_le_sub_right hd _
    exact (slackAt_le_gap S d₁).trans hgap

/-- Inserting a job `α ∉ X` with `α.d ≤ d` decreases `slackAt · d` by `α.p`. -/
theorem slackAt_insert_of_le {X : Finset Job} {α : Job} (hα : α ∉ X) {d : ℝ} (hd : α.d ≤ d) :
    slackAt (insert α X) d = slackAt X d - α.p := by
  refine le_antisymm ?_ ?_
  · rcases exists_eq_slackAt X d with h | ⟨γ, hγX, hdγ, h⟩
    · have hle := slackAt_le_gap (insert α X) d
      rw [gap_insert_of_le hα hd, ← h] at hle
      exact hle
    · have hmem : γ ∈ insert α X := Finset.mem_insert_of_mem hγX
      have hle := slackAt_le_gap_of_mem hmem hdγ
      rw [gap_insert_of_le hα (hd.trans hdγ), ← h] at hle
      exact hle
  · rw [le_slackAt_iff]
    refine ⟨?_, ?_⟩
    · rw [gap_insert_of_le hα hd]
      exact sub_le_sub_right (slackAt_le_gap X d) α.p
    · intro γ hγ hdγ
      rcases Finset.mem_insert.mp hγ with rfl | hγX
      · rw [gap_insert_of_le hα le_rfl, le_antisymm hd hdγ]
        exact sub_le_sub_right (slackAt_le_gap X d) γ.p
      · rw [gap_insert_of_le hα (hd.trans hdγ)]
        exact sub_le_sub_right (slackAt_le_gap_of_mem hγX hdγ) α.p

/-- Every EDF schedule of `S` is feasible whenever `0 ≤ gap S α.d` for all `α ∈ S`. -/
theorem isFeasibleSchedule_of_isSchedule_of_isEDF {S : Finset Job} {σ : List Job}
    (hsched : IsSchedule S σ) (hEDF : IsEDF σ) (hgap : ∀ α ∈ S, 0 ≤ gap S α.d) :
    IsFeasibleSchedule S σ := by
  rw [isFeasibleSchedule_iff]
  refine ⟨hsched, fun k ↦ ?_⟩
  set α := σ[k.val]
  have hαS : α ∈ S := (hsched.mem_iff α).mp (List.getElem_mem k.isLt)
  rw [completionTime_eq_makespan, Scheduling.makespan_eq_sum]
  have hnodup : (σ.take (k.val + 1)).Nodup :=
    hsched.nodup.sublist (List.take_sublist (k.val + 1) σ)
  rw [← sum_toFinset_eq_map_sum hnodup]
  have hsub : (σ.take (k.val + 1)).toFinset ⊆ S.filter (fun β ↦ β.d ≤ α.d) := by
    intro β hβ
    rw [List.mem_toFinset] at hβ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hβ
    have hj_lt : j < k.val + 1 := by
      rw [List.length_take] at hj
      exact lt_of_lt_of_le hj (min_le_left _ _)
    have hj_σ : j < σ.length := by
      rw [List.length_take] at hj
      exact lt_of_lt_of_le hj (min_le_right _ _)
    rw [List.getElem_take]
    refine Finset.mem_filter.mpr ⟨(hsched.mem_iff _).mp (List.getElem_mem hj_σ), ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj_lt) with hlt | rfl
    · exact List.pairwise_iff_getElem.mp (isEDF_iff.mp hEDF) j k.val hj_σ k.isLt hlt
    · exact le_rfl
  have hle_wb : ∑ x ∈ (σ.take (k.val + 1)).toFinset, x.p ≤ workBefore S α.d := by
    rw [workBefore_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ ↦ β.hp.le
  have hwb_le : workBefore S α.d ≤ α.d := by
    have h0 := hgap α hαS
    rw [gap_def] at h0
    linarith
  exact hle_wb.trans hwb_le

/-- **Gap Characterization of Feasibility**:
for any finite job collection `S`, if `0 ≤ gap S α.d` for all `α ∈ S`, then `S` is feasible;
conversely, if `S` is feasible, then `0 ≤ gap S d` for all `0 < d`. -/
theorem feasibleGap (S : Finset Job) :
    ((∀ α ∈ S, 0 ≤ gap S α.d) → IsFeasible S) ∧
      (IsFeasible S → ∀ d : ℝ, 0 < d → 0 ≤ gap S d) := by
  refine ⟨fun hgap ↦ ?_, fun hfeas d hd ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := edfSet_nonempty S
    rw [mem_edfSet_iff] at hσ
    exact isFeasible_iff.mpr ⟨σ, isFeasibleSchedule_of_isSchedule_of_isEDF hσ.1 hσ.2 hgap⟩
  · obtain ⟨σ, hσ⟩ := isFeasible_iff.mp hfeas
    obtain ⟨hsched, hcomp⟩ := isFeasibleSchedule_iff.mp hσ
    let F := S.filter (fun α ↦ α.d ≤ d)
    by_cases hFne : F.Nonempty
    · let K : Finset (Fin σ.length) :=
        Finset.univ.filter (fun k : Fin σ.length ↦ σ[k.val] ∈ F)
      have hKne : K.Nonempty := by
        obtain ⟨α₀, hα₀⟩ := hFne
        obtain ⟨k₀, hk₀, rfl⟩ :=
          List.mem_iff_getElem.mp ((hsched.mem_iff α₀).mpr (Finset.mem_filter.mp hα₀).1)
        exact ⟨⟨k₀, hk₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀⟩⟩
      let kStar : Fin σ.length := K.max' hKne
      have hkStar_mem : kStar ∈ K := Finset.max'_mem K hKne
      have hkStar_F : σ[kStar.val] ∈ F := (Finset.mem_filter.mp hkStar_mem).2
      have hkStar_d : σ[kStar.val].d ≤ d := (Finset.mem_filter.mp hkStar_F).2
      have hsub : F ⊆ (σ.take (kStar.val + 1)).toFinset := by
        intro β hβ
        obtain ⟨j, hj, rfl⟩ :=
          List.mem_iff_getElem.mp ((hsched.mem_iff β).mpr (Finset.mem_filter.mp hβ).1)
        have hjK : (⟨j, hj⟩ : Fin σ.length) ∈ K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩
        have hj_le : j ≤ kStar.val := Fin.le_iff_val_le_val.mp (Finset.le_max' K ⟨j, hj⟩ hjK)
        have hj_take : j < (σ.take (kStar.val + 1)).length := by
          rw [List.length_take]
          exact lt_min (Nat.lt_succ_of_le hj_le) hj
        rw [List.mem_toFinset]
        exact List.mem_iff_getElem.mpr ⟨j, hj_take, List.getElem_take⟩
      have hnodup : (σ.take (kStar.val + 1)).Nodup :=
        hsched.nodup.sublist (List.take_sublist (kStar.val + 1) σ)
      have hwb_le : workBefore S d ≤ completionTime σ kStar := by
        rw [workBefore_def, completionTime_eq_makespan, Scheduling.makespan_eq_sum,
          ← sum_toFinset_eq_map_sum hnodup]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ ↦ β.hp.le
      have hcomp_le : completionTime σ kStar ≤ d := (hcomp kStar).trans hkStar_d
      rw [gap_def]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      have hwb0 : workBefore S d = 0 := by
        rw [workBefore_def]
        change ∑ α ∈ F, α.p = 0
        rw [hFne, Finset.sum_empty]
      rw [gap_def, hwb0, sub_zero]
      exact hd.le

/-- Equivalence between feasibility of `S` and nonnegativity of `gap S α.d` for all `α ∈ S`. -/
theorem isFeasible_iff_forall_gap {S : Finset Job} :
    IsFeasible S ↔ ∀ α ∈ S, 0 ≤ gap S α.d :=
  ⟨fun hFeas α _ ↦ (feasibleGap S).2 hFeas α.d α.hd, (feasibleGap S).1⟩

/-- Equivalence between feasibility of `S` and nonnegativity of `gap S d` for all `0 < d`. -/
theorem isFeasible_iff_forall_pos_gap {S : Finset Job} :
    IsFeasible S ↔ ∀ d : ℝ, 0 < d → 0 ≤ gap S d :=
  ⟨(feasibleGap S).2, fun h ↦ (feasibleGap S).1 fun α _ ↦ h α.d α.hd⟩

/-- If `X` is feasible and `0 < d`, then `0 ≤ slackAt X d`. -/
theorem slackAt_nonneg_of_isFeasible {X : Finset Job} (hX : IsFeasible X) {d : ℝ} (hd : 0 < d) :
    0 ≤ slackAt X d :=
  le_slackAt_iff.mpr ⟨(feasibleGap X).2 hX d hd,
    fun α _ hle ↦ (feasibleGap X).2 hX α.d (hd.trans_le hle)⟩

/-- Hereditary property of feasibility under taking subsets. -/
theorem IsFeasible.subset {S X : Finset Job} (hFeas : IsFeasible S) (hXS : X ⊆ S) :
    IsFeasible X :=
  isFeasible_iff_forall_gap.mpr fun α hα ↦
    (isFeasible_iff_forall_gap.mp hFeas α (hXS hα)).trans (gap_anti_left hXS α.d)

/-- **Slack Characterization of Feasibility**:
`S` is feasible if and only if `0 ≤ slack S`. -/
theorem feasibleSlack (S : Finset Job) :
    IsFeasible S ↔ (0 : WithTop ℝ) ≤ slack S :=
  isFeasible_iff_forall_gap.trans zero_le_slack_iff.symm

/-- Insertion feasibility characterization for any job `α ∉ X`. -/
theorem isFeasible_insert_iff_slackAt {X : Finset Job} (hFeas : IsFeasible X) {α : Job}
    (hαX : α ∉ X) :
    IsFeasible (insert α X) ↔ α.p ≤ slackAt X α.d := by
  rw [isFeasible_iff_forall_gap, le_slackAt_iff]
  constructor
  · intro hgap
    refine ⟨?_, fun β hβX hle ↦ ?_⟩
    · have h0 := hgap α (Finset.mem_insert_self α X)
      rw [gap_insert_of_le hαX le_rfl] at h0
      linarith
    · have h0 := hgap β (Finset.mem_insert_of_mem hβX)
      rw [gap_insert_of_le hαX hle] at h0
      linarith
  · rintro ⟨hα, hβs⟩ β hβ
    rcases Finset.mem_insert.mp hβ with rfl | hβX
    · rw [gap_insert_of_le hαX le_rfl]
      linarith
    · by_cases hle : α.d ≤ β.d
      · rw [gap_insert_of_le hαX hle]
        have h1 := hβs β hβX hle
        linarith
      · rw [gap_insert_of_gt (not_le.mp hle)]
        exact isFeasible_iff_forall_gap.mp hFeas β hβX

/-- **Insertion Feasibility Characterization**:
let `X` be a feasible job-set and let `α` be a job with `α.id ∉ ids X`. Then `insert α X` is
feasible if and only if `α.p ≤ slackAt X α.d`. -/
theorem feasibleToAdd {X : Finset Job} (hFeas : IsFeasible X) {α : Job} (hid : α.id ∉ ids X) :
    IsFeasible (insert α X) ↔ α.p ≤ slackAt X α.d :=
  isFeasible_insert_iff_slackAt hFeas (notMem_of_id_notMem_ids hid)

end Papers.arxiv_2607_16347
