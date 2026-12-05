module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jeang, Vladimir Podolskii, "Tight
   Bounds for Online Scheduling in the One-Fast-Many-Slow Machines Setting", arXiv:2602.22108,
   https://arxiv.org/abs/2602.22108. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Fast-Many-Slow (OFMS) Scheduling: Problem Model and Offline Optimum

This module formalizes Section 2 (Preliminaries) and Lemma 1 (`lem:noslowswap`) of
John Jeang and Vladimir Podolskii, *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow
Machines Setting* (`arXiv:2602.22108`).

## Main definitions

- `Machine`, `Task`, `TAP`: tasks `τ_i = (f_i, s_i, t_i)` with `0 < f_i ≤ s_i`, `0 ≤ t_i`, and
  Task Arrival Processes ordered by nondecreasing arrival time.
- `fastMakespan`, `slowMakespan`, `assignmentMakespan`, `optMakespanOn`: offline completion time
  and optimal offline algorithm `OPT` via the threshold candidates `q_0, q_1, ..., q_n`.
- `optMakespanAt` (`C^t`), `optMakespan` (`C^∞`), `optMachineAt` (`OPT(t)`), `optMachine`
  (`OPT(∞)`), `optFastMakespanAt` (`C̃^t`), `knowTime` (`R(P)`).
- `EventuallyCommittingSchedule`, `EventuallyCommittingScheduler`,
  `NeverCommittingSchedule`, `NeverCommittingScheduler`, and `IsCompetitive`.

## Main results

- `optMakespanOn_le_assignmentMakespan`: optimality of `OPT` over all machine partitions.
- `optMakespanOn_eq_threshold`: the canonical threshold assignment achieves `optMakespanOn`.
- `opt_no_slow_swap` (Lemma 1, `lem:noslowswap`): `OPT` never swaps a task from slow to fast.
- `optMakespan_le_eventuallyCommitting_makespan` and
  `optMakespan_le_neverCommitting_makespan`: `optMakespan` lower-bounds every valid schedule.
-/

public section

namespace Papers.arxiv_2602_22108

/-! ### Golden ratio identities -/

/-- Golden ratio identity `φ = 1 + φ⁻¹`. -/
theorem goldenRatio_eq_one_add_inv : Real.goldenRatio = 1 + Real.goldenRatio⁻¹ := by
  have hpos : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hmul :
      Real.goldenRatio * (1 + Real.goldenRatio⁻¹) = Real.goldenRatio * Real.goldenRatio := by
    calc Real.goldenRatio * (1 + Real.goldenRatio⁻¹)
        = Real.goldenRatio + Real.goldenRatio * Real.goldenRatio⁻¹ := by ring
      _ = Real.goldenRatio + 1 := by rw [mul_inv_cancel₀ hpos]
      _ = Real.goldenRatio ^ 2 := hsq.symm
      _ = Real.goldenRatio * Real.goldenRatio := by ring
  exact (mul_left_cancel₀ hpos hmul).symm

/-- Golden ratio identity `1 + φ⁻² < φ`. -/
theorem one_add_inv_goldenRatio_sq_lt : 1 + (Real.goldenRatio ^ 2)⁻¹ < Real.goldenRatio := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hsq_pos : 0 < Real.goldenRatio ^ 2 := by positivity
  have hmul : (1 + (Real.goldenRatio ^ 2)⁻¹) * Real.goldenRatio ^ 2 <
      Real.goldenRatio * Real.goldenRatio ^ 2 := by
    have hlhs : (1 + (Real.goldenRatio ^ 2)⁻¹) * Real.goldenRatio ^ 2 =
        Real.goldenRatio ^ 2 + 1 := by
      rw [add_mul, one_mul, inv_mul_cancel₀ hsq_pos.ne']
    rw [hlhs]
    nlinarith [hsq, h1]
  exact lt_of_mul_lt_mul_right hmul hsq_pos.le

/-- Golden ratio bound `2 / φ < φ`. -/
theorem two_div_goldenRatio_lt : 2 / Real.goldenRatio < Real.goldenRatio := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [div_lt_iff₀ hpos]
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

/-! ### Machines, tasks, and Task Arrival Processes (TAPs) -/

/-- The two machine types in the One-Fast-Many-Slow (OFMS) setting. -/
inductive Machine where
  /-- The single fast machine. -/
  | fast
  /-- One of the infinitely many slow machines. -/
  | slow
  deriving DecidableEq, Repr

/-- A task `τ_i = (f_i, s_i, t_i)` in the OFMS problem, with fast runtime `f_i > 0`,
slow runtime `s_i ≥ f_i`, and arrival time `t_i ≥ 0`. -/
@[ext]
structure Task where
  /-- Runtime on the fast machine (`f_i`). -/
  fast : ℝ
  /-- Runtime on a slow machine (`s_i`). -/
  slow : ℝ
  /-- Arrival time (`t_i`). -/
  arrival : ℝ
  /-- Fast runtime is strictly positive (`f_i > 0`). -/
  fast_pos : 0 < fast
  /-- Slow runtime is at least fast runtime (`s_i ≥ f_i`). -/
  fast_le_slow : fast ≤ slow
  /-- Arrival time is nonnegative (`t_i ≥ 0`). -/
  arrival_nonneg : 0 ≤ arrival

/-- Slow runtime of a task is strictly positive. -/
theorem Task.slow_pos (τ : Task) : 0 < τ.slow :=
  lt_of_lt_of_le τ.fast_pos τ.fast_le_slow

/-- The largeness `s_i + t_i` of a task (Section 2.2). -/
def Task.largeness (τ : Task) : ℝ := τ.slow + τ.arrival

theorem Task.largeness_eq (τ : Task) : τ.largeness = τ.slow + τ.arrival := by rfl

/-- Largeness of a task is strictly positive. -/
theorem Task.largeness_pos (τ : Task) : 0 < τ.largeness := by
  unfold Task.largeness
  linarith [τ.slow_pos, τ.arrival_nonneg]

/-- Runtime of task `τ` on machine `m`. -/
def Machine.runtime (m : Machine) (τ : Task) : ℝ :=
  match m with
  | .fast => τ.fast
  | .slow => τ.slow

@[simp]
theorem Machine.runtime_fast (τ : Task) : Machine.fast.runtime τ = τ.fast := by rfl

@[simp]
theorem Machine.runtime_slow (τ : Task) : Machine.slow.runtime τ = τ.slow := by rfl

/-- Runtime of a task on any machine is strictly positive. -/
theorem Machine.runtime_pos (m : Machine) (τ : Task) : 0 < m.runtime τ := by
  cases m
  · exact τ.fast_pos
  · exact τ.slow_pos

/-- A Task Arrival Process (TAP) `T = {τ_1, ..., τ_n}` with nondecreasing arrival times. -/
@[ext]
structure TAP where
  /-- Number of tasks in the TAP. -/
  n : ℕ
  /-- The sequence of tasks. -/
  tasks : Fin n → Task
  /-- Arrival times are nondecreasing (`t_j ≥ t_i` for `j ≥ i`). -/
  arrival_mono : Monotone fun i ↦ (tasks i).arrival

/-- A TAP is nonempty if it contains at least one task. -/
def TAP.Nonempty (T : TAP) : Prop := 0 < T.n

theorem TAP.nonempty_iff {T : TAP} : T.Nonempty ↔ 0 < T.n := by rfl

/-- The set of tasks in `T` arriving at or before time `t`. -/
noncomputable def TAP.arrivedBy (T : TAP) (t : ℝ) : Finset (Fin T.n) := by
  classical exact Finset.univ.filter fun i ↦ (T.tasks i).arrival ≤ t

theorem TAP.mem_arrivedBy {T : TAP} {t : ℝ} {i : Fin T.n} :
    i ∈ T.arrivedBy t ↔ (T.tasks i).arrival ≤ t := by
  classical
  unfold TAP.arrivedBy
  simp

/-- Monotonicity of the arrived task set with respect to time. -/
@[gcongr]
theorem TAP.arrivedBy_mono (T : TAP) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    T.arrivedBy t₁ ⊆ T.arrivedBy t₂ := by
  intro i hi
  rw [TAP.mem_arrivedBy] at hi ⊢
  exact le_trans hi h

/-- If every task arrives at or before `t`, then `arrivedBy T t = Finset.univ`. -/
theorem TAP.arrivedBy_eq_univ {T : TAP} {t : ℝ} (h : ∀ i, (T.tasks i).arrival ≤ t) :
    T.arrivedBy t = Finset.univ := by
  ext i
  simp [TAP.mem_arrivedBy, h i]

/-- If `t < 0`, no task has arrived by time `t`. -/
theorem TAP.arrivedBy_eq_empty_of_neg {T : TAP} {t : ℝ} (ht : t < 0) :
    T.arrivedBy t = ∅ := by
  ext i
  simp only [TAP.mem_arrivedBy, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_lt_of_le ht (T.tasks i).arrival_nonneg

/-- Total fast-machine workload `Σ_X = ∑_{i ∈ X} f_i` of a task subset `X`. -/
def TAP.fastLoad (T : TAP) (X : Finset (Fin T.n)) : ℝ :=
  ∑ i ∈ X, (T.tasks i).fast

theorem TAP.fastLoad_eq_sum (T : TAP) (X : Finset (Fin T.n)) :
    T.fastLoad X = ∑ i ∈ X, (T.tasks i).fast := by rfl

theorem TAP.fastLoad_add_erase {T : TAP} {X : Finset (Fin T.n)} {i : Fin T.n} (hi : i ∈ X) :
    (T.tasks i).fast + T.fastLoad (by classical exact X.erase i) = T.fastLoad X := by
  classical
  exact Finset.add_sum_erase X (fun j ↦ (T.tasks j).fast) hi

@[simp]
theorem TAP.fastLoad_empty (T : TAP) : T.fastLoad ∅ = 0 := by
  simp [TAP.fastLoad]

@[simp]
theorem TAP.fastLoad_singleton (T : TAP) (i : Fin T.n) :
    T.fastLoad {i} = (T.tasks i).fast := by
  simp [TAP.fastLoad]

theorem TAP.fastLoad_nonneg (T : TAP) (X : Finset (Fin T.n)) : 0 ≤ T.fastLoad X :=
  Finset.sum_nonneg fun i _ ↦ (T.tasks i).fast_pos.le

@[gcongr]
theorem TAP.fastLoad_mono (T : TAP) {X Y : Finset (Fin T.n)} (h : X ⊆ Y) :
    T.fastLoad X ≤ T.fastLoad Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ (T.tasks i).fast_pos.le

theorem TAP.fastLoad_union_disjoint (T : TAP) {X Y : Finset (Fin T.n)} (h : Disjoint X Y) :
    T.fastLoad (X ∪ Y) = T.fastLoad X + T.fastLoad Y :=
  Finset.sum_union h

theorem TAP.fastLoad_union_le (T : TAP) (X Y : Finset (Fin T.n)) :
    T.fastLoad (X ∪ Y) ≤ T.fastLoad X + T.fastLoad Y := by
  classical
  have h := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun i ↦ (T.tasks i).fast)
  have hnonneg : 0 ≤ T.fastLoad (X ∩ Y) := T.fastLoad_nonneg (X ∩ Y)
  unfold TAP.fastLoad at hnonneg ⊢
  linarith

theorem TAP.fast_le_fastLoad {T : TAP} {X : Finset (Fin T.n)} {i : Fin T.n} (hi : i ∈ X) :
    (T.tasks i).fast ≤ T.fastLoad X := by
  simpa using T.fastLoad_mono (Finset.singleton_subset_iff.mpr hi)

/-! ### Pairwise-disjoint open intervals sum bound -/

/-- If a finite family of open intervals `(a_i, a_i + d_i)` with `0 < d_i` is pairwise disjoint
and contained in `[L, B]`, then `L + ∑_{i ∈ X} d_i ≤ B`. -/
theorem sum_le_sub_of_disjoint_open_intervals {ι : Type*}
    (X : Finset ι) (a d : ι → ℝ) (L B : ℝ)
    (hd : ∀ i ∈ X, 0 < d i)
    (hL : ∀ i ∈ X, L ≤ a i)
    (hB : ∀ i ∈ X, a i + d i ≤ B)
    (hdisj : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i)
    (hLB : L ≤ B) :
    L + ∑ i ∈ X, d i ≤ B := by
  classical
  induction X using Finset.strongInduction generalizing L with
  | H X ih =>
    by_cases hX : X.Nonempty
    · obtain ⟨m, hmX, hmmin⟩ := Finset.exists_min_image X a hX
      have hLm : L ≤ a m := hL m hmX
      have hdm : 0 < d m := hd m hmX
      have hBm : a m + d m ≤ B := hB m hmX
      have hss : X.erase m ⊂ X := Finset.erase_ssubset hmX
      have hL' : ∀ i ∈ X.erase m, a m + d m ≤ a i := by
        intro i hi
        have hiX : i ∈ X := Finset.mem_of_mem_erase hi
        have hne : i ≠ m := Finset.ne_of_mem_erase hi
        have hma : a m ≤ a i := hmmin i hiX
        rcases hdisj m hmX i hiX hne.symm with h1 | h2
        · exact h1
        · linarith [hd i hiX]
      have hrec := ih (X.erase m) hss (a m + d m)
        (fun i hi ↦ hd i (Finset.mem_of_mem_erase hi))
        hL'
        (fun i hi ↦ hB i (Finset.mem_of_mem_erase hi))
        (fun i hi j hj hne ↦
          hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hne)
        hBm
      rw [← Finset.add_sum_erase X d hmX]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
      simpa using hLB

/-! ### Offline optimal makespan and `OPT` -/

/-- Minimum completion time of running task subset `F` on the single fast machine, given by
`max_{i ∈ F} (t_i + ∑_{j ∈ F, t_j ≥ t_i} f_j)` (or `0` if `F = ∅`). -/
noncomputable def fastMakespan (T : TAP) (F : Finset (Fin T.n)) : ℝ := by
  classical
  exact if h : F.Nonempty then
    F.sup' h fun i ↦
      (T.tasks i).arrival + T.fastLoad (F.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival)
  else 0

@[simp]
theorem fastMakespan_empty (T : TAP) : fastMakespan T ∅ = 0 := by
  unfold fastMakespan
  simp

theorem fastMakespan_nonneg (T : TAP) (F : Finset (Fin T.n)) : 0 ≤ fastMakespan T F := by
  classical
  unfold fastMakespan
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    let S := F.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival
    have hle := Finset.le_sup' (f := fun i ↦
      (T.tasks i).arrival + T.fastLoad (F.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival))
      hi
    have h1 : 0 ≤ (T.tasks i).arrival := (T.tasks i).arrival_nonneg
    have h2 : 0 ≤ T.fastLoad S := T.fastLoad_nonneg S
    linarith
  · exact le_rfl

theorem arrival_add_fastLoad_le_fastMakespan {T : TAP} {F : Finset (Fin T.n)} {i : Fin T.n}
    (hi : i ∈ F) :
    (T.tasks i).arrival +
      T.fastLoad (by classical exact F.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival) ≤
      fastMakespan T F := by
  classical
  have hF : F.Nonempty := ⟨i, hi⟩
  unfold fastMakespan
  split_ifs
  exact Finset.le_sup' (f := fun i ↦
    (T.tasks i).arrival + T.fastLoad (F.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival))
    hi

theorem fastMakespan_le_iff {T : TAP} {F : Finset (Fin T.n)} {B : ℝ} (hB : 0 ≤ B) :
    fastMakespan T F ≤ B ↔
      ∀ i ∈ F, (T.tasks i).arrival +
        T.fastLoad (by classical exact F.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival) ≤
        B := by
  classical
  unfold fastMakespan
  split_ifs with h
  · rw [Finset.sup'_le_iff]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hB]

@[gcongr]
theorem fastMakespan_mono (T : TAP) {F₁ F₂ : Finset (Fin T.n)} (h : F₁ ⊆ F₂) :
    fastMakespan T F₁ ≤ fastMakespan T F₂ := by
  classical
  rw [fastMakespan_le_iff (fastMakespan_nonneg T F₂)]
  intro i hi
  have hsub : F₁.filter (fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival) ⊆
      F₂.filter (fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival) :=
    Finset.filter_subset_filter _ h
  calc (T.tasks i).arrival +
        T.fastLoad (F₁.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival)
      ≤ (T.tasks i).arrival +
        T.fastLoad (F₂.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival) := by
        gcongr
    _ ≤ fastMakespan T F₂ := arrival_add_fastLoad_le_fastMakespan (h hi)

theorem cutoff_add_fastLoad_le_fastMakespan {T : TAP} {F A : Finset (Fin T.n)} {x : ℝ}
    (hAF : A ⊆ F) (hAne : A.Nonempty) (hx : ∀ i ∈ A, x ≤ (T.tasks i).arrival) :
    x + T.fastLoad A ≤ fastMakespan T F := by
  classical
  obtain ⟨m, hmA, hmmin⟩ := Finset.exists_min_image A (fun i ↦ (T.tasks i).arrival) hAne
  have hsub : A ⊆ F.filter (fun j ↦ (T.tasks m).arrival ≤ (T.tasks j).arrival) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hAF hj, hmmin j hj⟩
  calc x + T.fastLoad A
      ≤ (T.tasks m).arrival + T.fastLoad A := by linarith [hx m hmA]
    _ ≤ (T.tasks m).arrival +
        T.fastLoad (F.filter fun j ↦ (T.tasks m).arrival ≤ (T.tasks j).arrival) := by
        gcongr
    _ ≤ fastMakespan T F := arrival_add_fastLoad_le_fastMakespan (hAF hmA)

theorem fastLoad_le_fastMakespan {T : TAP} {F : Finset (Fin T.n)} :
    T.fastLoad F ≤ fastMakespan T F := by
  by_cases hF : F.Nonempty
  · have h := cutoff_add_fastLoad_le_fastMakespan (x := 0) (Finset.Subset.refl F) hF
      (fun i _ ↦ (T.tasks i).arrival_nonneg)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, TAP.fastLoad_empty, fastMakespan_empty]

theorem arrival_add_fast_le_fastMakespan {T : TAP} {F : Finset (Fin T.n)} {i : Fin T.n}
    (hi : i ∈ F) : (T.tasks i).arrival + (T.tasks i).fast ≤ fastMakespan T F := by
  have h := cutoff_add_fastLoad_le_fastMakespan (A := {i}) (x := (T.tasks i).arrival)
    (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)
    (by simp)
  simpa using h

/-- Maximum slow-machine completion time `max_{i ∈ S} (s_i + t_i)` (or `0` if `S = ∅`). -/
noncomputable def slowMakespan (T : TAP) (S : Finset (Fin T.n)) : ℝ :=
  if h : S.Nonempty then S.sup' h fun i ↦ (T.tasks i).largeness else 0

@[simp]
theorem slowMakespan_empty (T : TAP) : slowMakespan T ∅ = 0 := by
  unfold slowMakespan
  simp

theorem slowMakespan_nonneg (T : TAP) (S : Finset (Fin T.n)) : 0 ≤ slowMakespan T S := by
  unfold slowMakespan
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (T.tasks i).largeness_pos.le (Finset.le_sup' (fun j ↦ (T.tasks j).largeness) hi)
  · exact le_rfl

theorem largeness_le_slowMakespan {T : TAP} {S : Finset (Fin T.n)} {i : Fin T.n} (hi : i ∈ S) :
    (T.tasks i).largeness ≤ slowMakespan T S := by
  unfold slowMakespan
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [hS, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ (T.tasks j).largeness) hi

theorem slowMakespan_le_iff {T : TAP} {S : Finset (Fin T.n)} {B : ℝ} (hB : 0 ≤ B) :
    slowMakespan T S ≤ B ↔ ∀ i ∈ S, (T.tasks i).largeness ≤ B := by
  unfold slowMakespan
  split_ifs with h
  · rw [Finset.sup'_le_iff]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hB]

/-- Completion time of assigning `F` to the fast machine and `U \ F` to slow machines. -/
noncomputable def assignmentMakespan (T : TAP) (U F : Finset (Fin T.n)) : ℝ :=
  max (slowMakespan T (U \ F)) (fastMakespan T F)

theorem assignmentMakespan_eq (T : TAP) (U F : Finset (Fin T.n)) :
    assignmentMakespan T U F = max (slowMakespan T (U \ F)) (fastMakespan T F) := by rfl

/-- The threshold fast-machine subset `{j ∈ U | c < s_j + t_j}`. -/
noncomputable def thresholdFast (T : TAP) (U : Finset (Fin T.n)) (c : ℝ) : Finset (Fin T.n) := by
  classical exact U.filter fun j ↦ c < (T.tasks j).largeness

theorem mem_thresholdFast {T : TAP} {U : Finset (Fin T.n)} {c : ℝ} {j : Fin T.n} :
    j ∈ thresholdFast T U c ↔ j ∈ U ∧ c < (T.tasks j).largeness := by
  classical
  unfold thresholdFast
  simp

theorem thresholdFast_subset (T : TAP) (U : Finset (Fin T.n)) (c : ℝ) :
    thresholdFast T U c ⊆ U := by
  intro j hj
  exact (mem_thresholdFast.mp hj).1

/-- Completion time `K(q_i)` of threshold assignment `q_i` (Section 2.1). -/
noncomputable def candidateMakespan (T : TAP) (U : Finset (Fin T.n)) (i : Fin T.n) : ℝ :=
  assignmentMakespan T U (thresholdFast T U (T.tasks i).largeness)

/-- Optimal offline makespan on a subset `U` of tasks, computed as
`min ({K(q_0)} ∪ {K(q_i) | i ∈ U})` following Section 2.1. -/
noncomputable def optMakespanOn (T : TAP) (U : Finset (Fin T.n)) : ℝ := by
  classical
  exact (insert (fastMakespan T U) (U.image (candidateMakespan T U))).min'
    (Finset.insert_nonempty _ _)

theorem optMakespanOn_le_fastMakespan (T : TAP) (U : Finset (Fin T.n)) :
    optMakespanOn T U ≤ fastMakespan T U := by
  classical
  unfold optMakespanOn
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem optMakespanOn_le_candidateMakespan {T : TAP} {U : Finset (Fin T.n)} {i : Fin T.n}
    (hi : i ∈ U) : optMakespanOn T U ≤ candidateMakespan T U i := by
  classical
  unfold optMakespanOn
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))

theorem optMakespanOn_nonneg (T : TAP) (U : Finset (Fin T.n)) : 0 ≤ optMakespanOn T U := by
  classical
  unfold optMakespanOn
  refine Finset.le_min' _ _ _ ?_
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact fastMakespan_nonneg T U
  · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
    exact le_trans (fastMakespan_nonneg T _) (le_max_right _ _)

/-- Optimality of `OPT` (Section 2.1): `optMakespanOn T U` is at most the completion time of any
partition of `U` into fast tasks `F` and slow tasks `U \ F`. -/
theorem optMakespanOn_le_assignmentMakespan (T : TAP) (U F : Finset (Fin T.n)) :
    optMakespanOn T U ≤ assignmentMakespan T U F := by
  classical
  by_cases hS : (U \ F).Nonempty
  · obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image (U \ F) (fun j ↦ (T.tasks j).largeness) hS
    have hkU : k ∈ U := (Finset.mem_sdiff.mp hkS).1
    have hFsub : thresholdFast T U (T.tasks k).largeness ⊆ F := by
      intro j hj
      rw [mem_thresholdFast] at hj
      by_contra hjF
      have hjS : j ∈ U \ F := Finset.mem_sdiff.mpr ⟨hj.1, hjF⟩
      linarith [hkmax j hjS]
    have hslow : slowMakespan T (U \ thresholdFast T U (T.tasks k).largeness) ≤
        slowMakespan T (U \ F) := by
      rw [slowMakespan_le_iff (slowMakespan_nonneg T (U \ F))]
      intro j hj
      rw [Finset.mem_sdiff, mem_thresholdFast] at hj
      have hjle : (T.tasks j).largeness ≤ (T.tasks k).largeness := by
        by_contra hlt
        exact hj.2 ⟨hj.1, lt_of_not_ge hlt⟩
      exact le_trans hjle (largeness_le_slowMakespan hkS)
    have hfast : fastMakespan T (thresholdFast T U (T.tasks k).largeness) ≤ fastMakespan T F :=
      fastMakespan_mono T hFsub
    calc optMakespanOn T U
        ≤ candidateMakespan T U k := optMakespanOn_le_candidateMakespan hkU
      _ = max (slowMakespan T (U \ thresholdFast T U (T.tasks k).largeness))
              (fastMakespan T (thresholdFast T U (T.tasks k).largeness)) := rfl
      _ ≤ max (slowMakespan T (U \ F)) (fastMakespan T F) := max_le_max hslow hfast
  · have hUF : U ⊆ F := by
      intro j hj
      by_contra hjF
      exact hS ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjF⟩⟩
    calc optMakespanOn T U
        ≤ fastMakespan T U := optMakespanOn_le_fastMakespan T U
      _ ≤ fastMakespan T F := fastMakespan_mono T hUF
      _ ≤ assignmentMakespan T U F := le_max_right _ _

/-- The canonical threshold assignment `{j ∈ U | optMakespanOn T U < s_j + t_j}` achieves
`optMakespanOn T U` (Section 2.1, property that every `j` with `s_j + t_j ≤ c` goes to slow). -/
theorem optMakespanOn_eq_threshold (T : TAP) (U : Finset (Fin T.n)) :
    assignmentMakespan T U (thresholdFast T U (optMakespanOn T U)) = optMakespanOn T U := by
  classical
  apply le_antisymm _ (optMakespanOn_le_assignmentMakespan T U _)
  set c := optMakespanOn T U
  have hc_nonneg : 0 ≤ c := optMakespanOn_nonneg T U
  have hslow : slowMakespan T (U \ thresholdFast T U c) ≤ c := by
    rw [slowMakespan_le_iff hc_nonneg]
    intro j hj
    rw [Finset.mem_sdiff, mem_thresholdFast] at hj
    by_contra hlt
    exact hj.2 ⟨hj.1, lt_of_not_ge hlt⟩
  have hfast : fastMakespan T (thresholdFast T U c) ≤ c := by
    have hmem : c ∈ insert (fastMakespan T U) (U.image (candidateMakespan T U)) :=
      Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with h0 | hi
    · have hsub : thresholdFast T U c ⊆ U := thresholdFast_subset T U c
      calc fastMakespan T (thresholdFast T U c)
          ≤ fastMakespan T U := fastMakespan_mono T hsub
        _ = c := h0.symm
    · rcases Finset.mem_image.mp hi with ⟨k, hkU, hkc⟩
      have hsub : thresholdFast T U c ⊆ thresholdFast T U (T.tasks k).largeness := by
        intro j hj
        rw [mem_thresholdFast] at hj ⊢
        refine ⟨hj.1, ?_⟩
        have hkle : (T.tasks k).largeness ≤ c := by
          have hkS : k ∈ U \ thresholdFast T U (T.tasks k).largeness := by
            rw [Finset.mem_sdiff, mem_thresholdFast]
            exact ⟨hkU, fun h ↦ lt_irrefl _ h.2⟩
          calc (T.tasks k).largeness
              ≤ slowMakespan T (U \ thresholdFast T U (T.tasks k).largeness) :=
                largeness_le_slowMakespan hkS
            _ ≤ candidateMakespan T U k := le_max_left _ _
            _ = c := hkc
        exact lt_of_le_of_lt hkle hj.2
      calc fastMakespan T (thresholdFast T U c)
          ≤ fastMakespan T (thresholdFast T U (T.tasks k).largeness) := fastMakespan_mono T hsub
        _ ≤ candidateMakespan T U k := le_max_right _ _
        _ = c := hkc
  exact max_le hslow hfast

theorem fastMakespan_thresholdFast_le_optMakespanOn (T : TAP) (U : Finset (Fin T.n)) :
    fastMakespan T (thresholdFast T U (optMakespanOn T U)) ≤ optMakespanOn T U := by
  have h := optMakespanOn_eq_threshold T U
  rw [assignmentMakespan] at h
  have hle := le_max_right
    (slowMakespan T (U \ thresholdFast T U (optMakespanOn T U)))
    (fastMakespan T (thresholdFast T U (optMakespanOn T U)))
  linarith

@[gcongr]
theorem optMakespanOn_mono (T : TAP) {U₁ U₂ : Finset (Fin T.n)} (h : U₁ ⊆ U₂) :
    optMakespanOn T U₁ ≤ optMakespanOn T U₂ := by
  classical
  set c₂ := optMakespanOn T U₂
  have h1 : optMakespanOn T U₁ ≤ assignmentMakespan T U₁ (thresholdFast T U₁ c₂) :=
    optMakespanOn_le_assignmentMakespan T U₁ _
  have hslow : slowMakespan T (U₁ \ thresholdFast T U₁ c₂) ≤ c₂ := by
    rw [slowMakespan_le_iff (optMakespanOn_nonneg T U₂)]
    intro j hj
    rw [Finset.mem_sdiff, mem_thresholdFast] at hj
    by_contra hlt
    exact hj.2 ⟨hj.1, lt_of_not_ge hlt⟩
  have hsub : thresholdFast T U₁ c₂ ⊆ thresholdFast T U₂ c₂ := by
    intro j hj
    rw [mem_thresholdFast] at hj ⊢
    exact ⟨h hj.1, hj.2⟩
  have hfast : fastMakespan T (thresholdFast T U₁ c₂) ≤ c₂ :=
    le_trans (fastMakespan_mono T hsub) (fastMakespan_thresholdFast_le_optMakespanOn T U₂)
  exact le_trans h1 (max_le hslow hfast)

theorem arrival_add_fast_le_optMakespanOn {T : TAP} {U : Finset (Fin T.n)} {i : Fin T.n}
    (hi : i ∈ U) : (T.tasks i).arrival + (T.tasks i).fast ≤ optMakespanOn T U := by
  by_cases h : (T.tasks i).largeness ≤ optMakespanOn T U
  · unfold Task.largeness at h
    linarith [(T.tasks i).fast_le_slow]
  · have himem : i ∈ thresholdFast T U (optMakespanOn T U) :=
      mem_thresholdFast.mpr ⟨hi, lt_of_not_ge h⟩
    exact le_trans (arrival_add_fast_le_fastMakespan himem)
      (fastMakespan_thresholdFast_le_optMakespanOn T U)

theorem optMakespanOn_pos {T : TAP} {U : Finset (Fin T.n)} (hU : U.Nonempty) :
    0 < optMakespanOn T U := by
  obtain ⟨i, hi⟩ := hU
  have h := arrival_add_fast_le_optMakespanOn hi
  linarith [(T.tasks i).arrival_nonneg, (T.tasks i).fast_pos]

@[simp]
theorem optMakespanOn_empty (T : TAP) : optMakespanOn T ∅ = 0 := by
  apply le_antisymm _ (optMakespanOn_nonneg T ∅)
  simpa using optMakespanOn_le_fastMakespan T ∅

/-! ### Time-indexed `OPT(t)`, `C^t`, `C^∞`, `C̃^t`, and `R(P)` -/

/-- Optimal offline completion time `C^t` on tasks arriving at or before time `t`. -/
noncomputable def optMakespanAt (T : TAP) (t : ℝ) : ℝ :=
  optMakespanOn T (T.arrivedBy t)

/-- Optimal offline completion time `C^∞` on the entire TAP `T`. -/
noncomputable def optMakespan (T : TAP) : ℝ :=
  optMakespanOn T Finset.univ

/-- Machine assigned to task `i` by `OPT` on task set `U` (slow iff `s_i + t_i ≤ optMakespanOn`). -/
noncomputable def optMachineOn (T : TAP) (U : Finset (Fin T.n)) (i : Fin T.n) : Machine := by
  classical
  exact if (T.tasks i).largeness ≤ optMakespanOn T U then .slow else .fast

/-- Machine assigned to task `i` by `OPT(t)`. -/
noncomputable def optMachineAt (T : TAP) (t : ℝ) (i : Fin T.n) : Machine :=
  optMachineOn T (T.arrivedBy t) i

/-- Machine assigned to task `i` by `OPT(∞)`. -/
noncomputable def optMachine (T : TAP) (i : Fin T.n) : Machine :=
  optMachineOn T Finset.univ i

/-- Tasks assigned to the fast machine by `OPT(t)`. -/
noncomputable def optFastSetAt (T : TAP) (t : ℝ) : Finset (Fin T.n) :=
  thresholdFast T (T.arrivedBy t) (optMakespanAt T t)

/-- Tasks assigned to the fast machine by `OPT(∞)`. -/
noncomputable def optFastSet (T : TAP) : Finset (Fin T.n) :=
  thresholdFast T Finset.univ (optMakespan T)

/-- Runtime `C̃^t` of `OPT(t)`'s fast machine. -/
noncomputable def optFastMakespanAt (T : TAP) (t : ℝ) : ℝ :=
  fastMakespan T (optFastSetAt T t)

/-- Runtime `C̃^∞` of `OPT(∞)`'s fast machine. -/
noncomputable def optFastMakespan (T : TAP) : ℝ :=
  fastMakespan T (optFastSet T)

theorem optMachineAt_slow_iff {T : TAP} {t : ℝ} {i : Fin T.n} :
    optMachineAt T t i = .slow ↔ (T.tasks i).largeness ≤ optMakespanAt T t := by
  classical
  unfold optMachineAt optMachineOn optMakespanAt
  split_ifs with h <;> simp [h]

theorem optMachineAt_fast_iff {T : TAP} {t : ℝ} {i : Fin T.n} :
    optMachineAt T t i = .fast ↔ optMakespanAt T t < (T.tasks i).largeness := by
  classical
  unfold optMachineAt optMachineOn optMakespanAt
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [lt_of_not_ge h]

theorem optMachine_slow_iff {T : TAP} {i : Fin T.n} :
    optMachine T i = .slow ↔ (T.tasks i).largeness ≤ optMakespan T := by
  classical
  unfold optMachine optMachineOn optMakespan
  split_ifs with h <;> simp [h]

theorem optMachine_fast_iff {T : TAP} {i : Fin T.n} :
    optMachine T i = .fast ↔ optMakespan T < (T.tasks i).largeness := by
  classical
  unfold optMachine optMachineOn optMakespan
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [lt_of_not_ge h]

theorem mem_optFastSetAt {T : TAP} {t : ℝ} {i : Fin T.n} :
    i ∈ optFastSetAt T t ↔ (T.tasks i).arrival ≤ t ∧ optMachineAt T t i = .fast := by
  rw [optFastSetAt, mem_thresholdFast, TAP.mem_arrivedBy, optMachineAt_fast_iff]

theorem mem_optFastSet {T : TAP} {i : Fin T.n} :
    i ∈ optFastSet T ↔ optMachine T i = .fast := by
  rw [optFastSet, mem_thresholdFast, optMachine_fast_iff]
  simp

@[gcongr]
theorem optMakespanAt_mono (T : TAP) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    optMakespanAt T t₁ ≤ optMakespanAt T t₂ :=
  optMakespanOn_mono T (T.arrivedBy_mono h)

theorem optMakespanAt_le_optMakespan (T : TAP) (t : ℝ) :
    optMakespanAt T t ≤ optMakespan T :=
  optMakespanOn_mono T (Finset.subset_univ _)

theorem optMakespanAt_nonneg (T : TAP) (t : ℝ) : 0 ≤ optMakespanAt T t :=
  optMakespanOn_nonneg T _

theorem optMakespan_nonneg (T : TAP) : 0 ≤ optMakespan T :=
  optMakespanOn_nonneg T _

theorem optMakespan_pos {T : TAP} (hT : T.Nonempty) : 0 < optMakespan T :=
  optMakespanOn_pos (U := Finset.univ) ⟨⟨0, hT⟩, Finset.mem_univ _⟩

theorem optMakespanAt_eq_of_arrivedBy_eq {T : TAP} {t₁ t₂ : ℝ}
    (h : T.arrivedBy t₁ = T.arrivedBy t₂) : optMakespanAt T t₁ = optMakespanAt T t₂ := by
  unfold optMakespanAt
  rw [h]

theorem optMakespanAt_eq_optMakespan_of_le_all {T : TAP} {t : ℝ}
    (h : ∀ i, (T.tasks i).arrival ≤ t) : optMakespanAt T t = optMakespan T := by
  unfold optMakespanAt optMakespan
  rw [T.arrivedBy_eq_univ h]

theorem optMakespanAt_le_assignmentMakespan (T : TAP) (t : ℝ) (F : Finset (Fin T.n)) :
    optMakespanAt T t ≤ assignmentMakespan T (T.arrivedBy t) F :=
  optMakespanOn_le_assignmentMakespan T (T.arrivedBy t) F

theorem optMakespan_le_assignmentMakespan (T : TAP) (F : Finset (Fin T.n)) :
    optMakespan T ≤ assignmentMakespan T Finset.univ F :=
  optMakespanOn_le_assignmentMakespan T Finset.univ F

theorem optMakespanAt_eq_threshold (T : TAP) (t : ℝ) :
    assignmentMakespan T (T.arrivedBy t) (optFastSetAt T t) = optMakespanAt T t :=
  optMakespanOn_eq_threshold T (T.arrivedBy t)

theorem optFastMakespanAt_eq (T : TAP) (t : ℝ) :
    optFastMakespanAt T t = fastMakespan T (optFastSetAt T t) := by rfl

theorem optFastMakespanAt_le_optMakespanAt (T : TAP) (t : ℝ) :
    optFastMakespanAt T t ≤ optMakespanAt T t :=
  fastMakespan_thresholdFast_le_optMakespanOn T (T.arrivedBy t)

theorem optFastMakespan_le_optMakespan (T : TAP) :
    optFastMakespan T ≤ optMakespan T :=
  fastMakespan_thresholdFast_le_optMakespanOn T Finset.univ

theorem fastLoad_le_optFastMakespanAt {T : TAP} {t : ℝ} {A : Finset (Fin T.n)}
    (hA : A ⊆ optFastSetAt T t) : T.fastLoad A ≤ optFastMakespanAt T t :=
  le_trans fastLoad_le_fastMakespan (fastMakespan_mono T hA)

theorem cutoff_add_fastLoad_le_optFastMakespanAt {T : TAP} {t x : ℝ} {A : Finset (Fin T.n)}
    (hA : A ⊆ optFastSetAt T t) (hAne : A.Nonempty) (hx : ∀ i ∈ A, x ≤ (T.tasks i).arrival) :
    x + T.fastLoad A ≤ optFastMakespanAt T t :=
  cutoff_add_fastLoad_le_fastMakespan hA hAne hx

theorem fastLoad_le_optFastMakespan {T : TAP} {A : Finset (Fin T.n)}
    (hA : A ⊆ optFastSet T) : T.fastLoad A ≤ optFastMakespan T :=
  le_trans fastLoad_le_fastMakespan (fastMakespan_mono T hA)

theorem cutoff_add_fastLoad_le_optMakespan {T : TAP} {x : ℝ} {A : Finset (Fin T.n)}
    (hA : A ⊆ optFastSet T) (hx_opt : x ≤ optMakespan T)
    (hx : ∀ i ∈ A, x ≤ (T.tasks i).arrival) :
    x + T.fastLoad A ≤ optMakespan T := by
  by_cases hAne : A.Nonempty
  · exact le_trans (cutoff_add_fastLoad_le_fastMakespan hA hAne hx)
      (optFastMakespan_le_optMakespan T)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, TAP.fastLoad_empty, add_zero]
    exact hx_opt

theorem arrival_lt_optMakespan (T : TAP) (i : Fin T.n) :
    (T.tasks i).arrival < optMakespan T := by
  have h := arrival_add_fast_le_optMakespanOn (U := Finset.univ) (Finset.mem_univ i)
  unfold optMakespan
  linarith [(T.tasks i).fast_pos]

theorem fast_le_optMakespan (T : TAP) (i : Fin T.n) :
    (T.tasks i).fast ≤ optMakespan T := by
  have h := arrival_add_fast_le_optMakespanOn (U := Finset.univ) (Finset.mem_univ i)
  unfold optMakespan
  linarith [(T.tasks i).arrival_nonneg]

/-- **Lemma 1** (`lem:noslowswap`, `main.tex:246-249`): If `τ_i` is assigned to a slow machine by
`OPT(t₁)`, then it is assigned to a slow machine by `OPT(t₂)` for all `t₂ ≥ t₁`. -/
theorem opt_no_slow_swap (T : TAP) {t₁ t₂ : ℝ} {i : Fin T.n}
    (hslow : optMachineAt T t₁ i = .slow) (hle : t₁ ≤ t₂) :
    optMachineAt T t₂ i = .slow := by
  rw [optMachineAt_slow_iff] at hslow ⊢
  exact le_trans hslow (optMakespanAt_mono T hle)

/-- Corollary of Lemma 1: if `OPT(∞)` assigns `τ_i` to the fast machine, then `OPT(t)` assigns
`τ_i` to the fast machine for every `t`. -/
theorem optMachineAt_fast_of_optMachine_fast (T : TAP) (t : ℝ) {i : Fin T.n}
    (hfast : optMachine T i = .fast) : optMachineAt T t i = .fast := by
  rw [optMachine_fast_iff] at hfast
  rw [optMachineAt_fast_iff]
  exact lt_of_le_of_lt (optMakespanAt_le_optMakespan T t) hfast

/-- The earliest time `R(P)` at which `C^t ≥ P` (Section 2.2). -/
noncomputable def knowTime (T : TAP) (P : ℝ) : ℝ := by
  classical
  let hit : Finset (Fin T.n) := Finset.univ.filter fun i ↦ P ≤ optMakespanAt T (T.tasks i).arrival
  exact if h : hit.Nonempty then
    (hit.image fun i ↦ (T.tasks i).arrival).min' (h.image _)
  else 0

theorem knowTime_nonneg (T : TAP) (P : ℝ) : 0 ≤ knowTime T P := by
  classical
  unfold knowTime
  dsimp only
  split_ifs with h
  · refine Finset.le_min' _ _ _ ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (T.tasks i).arrival_nonneg
  · exact le_rfl

/-- For `P ≤ C^∞` on a nonempty TAP, `R(P)` is attained at some task arrival time and satisfies
`C^{R(P)} ≥ P`. -/
theorem exists_arrival_eq_knowTime {T : TAP} {P : ℝ} (hT : T.Nonempty)
    (hP : P ≤ optMakespan T) :
    ∃ i : Fin T.n, (T.tasks i).arrival = knowTime T P ∧ P ≤ optMakespanAt T (knowTime T P) := by
  classical
  let last : Fin T.n := ⟨T.n - 1, Nat.sub_lt hT Nat.one_pos⟩
  have hlast_univ : T.arrivedBy (T.tasks last).arrival = Finset.univ := by
    refine T.arrivedBy_eq_univ fun j ↦ T.arrival_mono ?_
    exact Nat.le_sub_one_of_lt j.2
  have hlast_hit : P ≤ optMakespanAt T (T.tasks last).arrival := by
    rw [optMakespanAt, hlast_univ]
    exact hP
  let hit : Finset (Fin T.n) := Finset.univ.filter fun i ↦ P ≤ optMakespanAt T (T.tasks i).arrival
  have hhit : hit.Nonempty := ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_hit⟩⟩
  have hmem := Finset.min'_mem (hit.image fun i ↦ (T.tasks i).arrival) (hhit.image _)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
  have hkt : knowTime T P = (hit.image fun i ↦ (T.tasks i).arrival).min' (hhit.image _) := by
    unfold knowTime
    dsimp only
    split_ifs with h
    · congr 1
    · exfalso
      apply h
      obtain ⟨j, hj⟩ := hhit
      exact ⟨j, by simpa [hit] using hj⟩
  rw [← hkt] at heq
  refine ⟨i, heq, ?_⟩
  rw [← heq]
  exact (Finset.mem_filter.mp hi).2

theorem optMakespanAt_knowTime_ge {T : TAP} {P : ℝ} (hT : T.Nonempty)
    (hP : P ≤ optMakespan T) : P ≤ optMakespanAt T (knowTime T P) := by
  obtain ⟨_, _, h⟩ := exists_arrival_eq_knowTime hT hP
  exact h

theorem knowTime_lt_optMakespan {T : TAP} {P : ℝ} (hT : T.Nonempty)
    (hP : P ≤ optMakespan T) : knowTime T P < optMakespan T := by
  obtain ⟨i, hi, _⟩ := exists_arrival_eq_knowTime hT hP
  rw [← hi]
  exact arrival_lt_optMakespan T i

/-- For `0 < P` and any `t < R(P)`, we have `C^t < P`. -/
theorem optMakespanAt_lt_of_lt_knowTime {T : TAP} {P t : ℝ}
    (hPpos : 0 < P) (ht : t < knowTime T P) :
    optMakespanAt T t < P := by
  classical
  by_contra hge
  push Not at hge
  by_cases harr : (T.arrivedBy t).Nonempty
  · obtain ⟨m, hm, hmmax⟩ :=
      Finset.exists_max_image (T.arrivedBy t) (fun i ↦ (T.tasks i).arrival) harr
    have heq : T.arrivedBy (T.tasks m).arrival = T.arrivedBy t := by
      apply Finset.Subset.antisymm
      · exact T.arrivedBy_mono (TAP.mem_arrivedBy.mp hm)
      · intro j hj
        exact TAP.mem_arrivedBy.mpr (hmmax j hj)
    have hm_hit : P ≤ optMakespanAt T (T.tasks m).arrival := by
      rw [optMakespanAt, heq]
      exact hge
    let hit : Finset (Fin T.n) :=
      Finset.univ.filter fun i ↦ P ≤ optMakespanAt T (T.tasks i).arrival
    have hm_in_hit : m ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_hit⟩
    have hhit : hit.Nonempty := ⟨m, hm_in_hit⟩
    have hkt_le : knowTime T P ≤ (T.tasks m).arrival := by
      unfold knowTime
      dsimp only
      split_ifs with h
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simpa [hit] using hm_in_hit))
      · exfalso
        apply h
        exact ⟨m, by simpa [hit] using hm_in_hit⟩
    have hm_le : (T.tasks m).arrival ≤ t := TAP.mem_arrivedBy.mp hm
    linarith
  · have hemp : T.arrivedBy t = ∅ := Finset.not_nonempty_iff_eq_empty.mp harr
    have hzero : optMakespanAt T t = 0 := by
      rw [optMakespanAt, hemp, optMakespanOn_empty]
    linarith

/-! ### Eventually-committing and Never-committing schedulers -/

/-- An eventually-committing schedule for a TAP `T`: each task is assigned irrevocably to a machine
and started at or after its arrival time, with non-overlapping execution on the fast machine. -/
@[ext]
structure EventuallyCommittingSchedule (T : TAP) where
  /-- Assigned machine of task `i`. -/
  machine : Fin T.n → Machine
  /-- Start time of task `i`. -/
  start : Fin T.n → ℝ
  /-- No task begins before its arrival time. -/
  arrival_le_start : ∀ i, (T.tasks i).arrival ≤ start i
  /-- Distinct tasks on the fast machine do not overlap. -/
  fast_disjoint : ∀ i j, i ≠ j → machine i = .fast → machine j = .fast →
    start i + (T.tasks i).fast ≤ start j ∨ start j + (T.tasks j).fast ≤ start i

/-- Finish time of task `i` in an eventually-committing schedule. -/
def EventuallyCommittingSchedule.finishTime {T : TAP}
    (S : EventuallyCommittingSchedule T) (i : Fin T.n) : ℝ :=
  S.start i + (S.machine i).runtime (T.tasks i)

theorem EventuallyCommittingSchedule.finishTime_fast {T : TAP}
    (S : EventuallyCommittingSchedule T) {i : Fin T.n} (h : S.machine i = .fast) :
    S.finishTime i = S.start i + (T.tasks i).fast := by
  unfold EventuallyCommittingSchedule.finishTime
  rw [h, Machine.runtime_fast]

theorem EventuallyCommittingSchedule.finishTime_slow {T : TAP}
    (S : EventuallyCommittingSchedule T) {i : Fin T.n} (h : S.machine i = .slow) :
    S.finishTime i = S.start i + (T.tasks i).slow := by
  unfold EventuallyCommittingSchedule.finishTime
  rw [h, Machine.runtime_slow]

theorem EventuallyCommittingSchedule.start_nonneg {T : TAP}
    (S : EventuallyCommittingSchedule T) (i : Fin T.n) : 0 ≤ S.start i :=
  le_trans (T.tasks i).arrival_nonneg (S.arrival_le_start i)

theorem EventuallyCommittingSchedule.finishTime_nonneg {T : TAP}
    (S : EventuallyCommittingSchedule T) (i : Fin T.n) : 0 ≤ S.finishTime i := by
  unfold EventuallyCommittingSchedule.finishTime
  linarith [S.start_nonneg i, (S.machine i).runtime_pos (T.tasks i)]

/-- The set of tasks assigned to the fast machine by `S`. -/
def EventuallyCommittingSchedule.fastTasks {T : TAP}
    (S : EventuallyCommittingSchedule T) : Finset (Fin T.n) :=
  Finset.univ.filter fun i ↦ S.machine i = .fast

theorem EventuallyCommittingSchedule.mem_fastTasks {T : TAP}
    {S : EventuallyCommittingSchedule T} {i : Fin T.n} :
    i ∈ S.fastTasks ↔ S.machine i = .fast := by
  unfold EventuallyCommittingSchedule.fastTasks
  simp

/-- Completion time `M_f` of `S`'s fast machine (Section 2.2). -/
noncomputable def EventuallyCommittingSchedule.fastMakespan {T : TAP}
    (S : EventuallyCommittingSchedule T) : ℝ :=
  if h : S.fastTasks.Nonempty then S.fastTasks.sup' h S.finishTime else 0

theorem EventuallyCommittingSchedule.fastMakespan_eq_zero_of_empty {T : TAP}
    (S : EventuallyCommittingSchedule T) (h : S.fastTasks = ∅) : S.fastMakespan = 0 := by
  unfold EventuallyCommittingSchedule.fastMakespan
  simp [h]

theorem EventuallyCommittingSchedule.exists_mem_fastTasks_eq_fastMakespan {T : TAP}
    (S : EventuallyCommittingSchedule T) (h : S.fastTasks.Nonempty) :
    ∃ i ∈ S.fastTasks, S.finishTime i = S.fastMakespan := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' h S.finishTime
  refine ⟨i, hi, ?_⟩
  unfold EventuallyCommittingSchedule.fastMakespan
  simp only [h, ↓reduceDIte]
  exact heq.symm

theorem EventuallyCommittingSchedule.fastMakespan_nonneg {T : TAP}
    (S : EventuallyCommittingSchedule T) : 0 ≤ S.fastMakespan := by
  unfold EventuallyCommittingSchedule.fastMakespan
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (S.finishTime_nonneg i) (Finset.le_sup' S.finishTime hi)
  · exact le_rfl

theorem EventuallyCommittingSchedule.finishTime_le_fastMakespan {T : TAP}
    (S : EventuallyCommittingSchedule T) {i : Fin T.n} (hi : S.machine i = .fast) :
    S.finishTime i ≤ S.fastMakespan := by
  have himem : i ∈ S.fastTasks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hne : S.fastTasks.Nonempty := ⟨i, himem⟩
  unfold EventuallyCommittingSchedule.fastMakespan
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' S.finishTime himem

theorem EventuallyCommittingSchedule.fastMakespan_le_iff {T : TAP}
    (S : EventuallyCommittingSchedule T) {B : ℝ} (hB : 0 ≤ B) :
    S.fastMakespan ≤ B ↔ ∀ i, S.machine i = .fast → S.finishTime i ≤ B := by
  unfold EventuallyCommittingSchedule.fastMakespan
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    simp [EventuallyCommittingSchedule.fastTasks]
  · constructor
    · intro _ i hi
      exfalso
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    · intro _
      exact hB

/-- Total completion time (makespan) of an eventually-committing schedule `S`. -/
noncomputable def EventuallyCommittingSchedule.makespan {T : TAP}
    (S : EventuallyCommittingSchedule T) : ℝ :=
  if h : (Finset.univ : Finset (Fin T.n)).Nonempty then
    Finset.univ.sup' h S.finishTime
  else 0

theorem EventuallyCommittingSchedule.makespan_nonneg {T : TAP}
    (S : EventuallyCommittingSchedule T) : 0 ≤ S.makespan := by
  unfold EventuallyCommittingSchedule.makespan
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (S.finishTime_nonneg i) (Finset.le_sup' S.finishTime hi)
  · exact le_rfl

theorem EventuallyCommittingSchedule.finishTime_le_makespan {T : TAP}
    (S : EventuallyCommittingSchedule T) (i : Fin T.n) : S.finishTime i ≤ S.makespan := by
  have hne : (Finset.univ : Finset (Fin T.n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold EventuallyCommittingSchedule.makespan
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' S.finishTime (Finset.mem_univ i)

theorem EventuallyCommittingSchedule.makespan_le_iff {T : TAP}
    (S : EventuallyCommittingSchedule T) {B : ℝ} (hB : 0 ≤ B) :
    S.makespan ≤ B ↔ ∀ i, S.finishTime i ≤ B := by
  unfold EventuallyCommittingSchedule.makespan
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    simp
  · constructor
    · intro _ i
      exfalso
      exact h ⟨i, Finset.mem_univ i⟩
    · intro _
      exact hB

/-- Predicate asserting that `S`'s fast machine is executing some task on the closed interval
`[start i, start i + f_i]` containing `t`. -/
def EventuallyCommittingSchedule.fastBusy {T : TAP}
    (S : EventuallyCommittingSchedule T) (t : ℝ) : Prop :=
  ∃ i : Fin T.n, S.machine i = .fast ∧ S.start i ≤ t ∧ t ≤ S.start i + (T.tasks i).fast

theorem EventuallyCommittingSchedule.fastBusy_iff {T : TAP}
    {S : EventuallyCommittingSchedule T} {t : ℝ} :
    S.fastBusy t ↔
      ∃ i : Fin T.n, S.machine i = .fast ∧ S.start i ≤ t ∧ t ≤ S.start i + (T.tasks i).fast := by
  rfl

/-- Predicate asserting that `S`'s fast machine is free at time `t` in the closed-interval sense
of Section 2.1: `t` lies in the closure of the set of nonnegative times where no fast task is
executing. -/
def EventuallyCommittingSchedule.fastFree {T : TAP}
    (S : EventuallyCommittingSchedule T) (t : ℝ) : Prop :=
  t ∈ closure {r : ℝ | 0 ≤ r ∧ ¬ S.fastBusy r}

theorem EventuallyCommittingSchedule.fastFree_iff {T : TAP}
    {S : EventuallyCommittingSchedule T} {t : ℝ} :
    S.fastFree t ↔ t ∈ closure {r : ℝ | 0 ≤ r ∧ ¬ S.fastBusy r} := by
  rfl

/-- Lower bound: `optMakespan T` is at most the makespan of any eventually-committing schedule. -/
theorem optMakespan_le_eventuallyCommitting_makespan {T : TAP}
    (S : EventuallyCommittingSchedule T) : optMakespan T ≤ S.makespan := by
  classical
  refine le_trans (optMakespanOn_le_assignmentMakespan T Finset.univ S.fastTasks) ?_
  refine max_le ?_ ?_
  · rw [slowMakespan_le_iff S.makespan_nonneg]
    intro i hi
    have hns : S.machine i ≠ .fast := by
      intro hf
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    have hms : S.machine i = .slow := by
      cases hm : S.machine i with
      | fast => exact (hns hm).elim
      | slow => rfl
    have hfin := S.finishTime_le_makespan i
    unfold EventuallyCommittingSchedule.finishTime at hfin
    rw [hms, Machine.runtime_slow] at hfin
    unfold Task.largeness
    linarith [S.arrival_le_start i]
  · rw [fastMakespan_le_iff S.makespan_nonneg]
    intro i hi
    let A := S.fastTasks.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival
    have hsum := sum_le_sub_of_disjoint_open_intervals A S.start (fun j ↦ (T.tasks j).fast)
      (T.tasks i).arrival S.makespan
      (fun j _ ↦ (T.tasks j).fast_pos)
      (fun j hj ↦ le_trans (Finset.mem_filter.mp hj).2 (S.arrival_le_start j))
      (fun j hj ↦ by
        have hfj : S.machine j = .fast :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hfin := S.finishTime_le_makespan j
        unfold EventuallyCommittingSchedule.finishTime at hfin
        rw [hfj, Machine.runtime_fast] at hfin
        exact hfin)
      (fun j hj k hk hne ↦
        S.fast_disjoint j k hne
          (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2)
      (by
        have hfi : S.machine i = .fast := (Finset.mem_filter.mp hi).2
        have hfin := S.finishTime_le_makespan i
        unfold EventuallyCommittingSchedule.finishTime at hfin
        rw [hfi, Machine.runtime_fast] at hfin
        linarith [S.arrival_le_start i, (T.tasks i).fast_pos])
    exact hsum

/-- An online eventually-committing scheduler: produces a valid eventually-committing schedule for
every TAP, obeying online causality with respect to prefixes arriving at or before time `t`. -/
structure EventuallyCommittingScheduler where
  /-- Schedule produced for each TAP `T`. -/
  schedule : (T : TAP) → EventuallyCommittingSchedule T
  /-- Online causality: if `T₁` and `T₂` agree on their first `k` tasks and all remaining tasks
  arrive strictly after `t`, then any of the first `k` tasks started at or before `t` in either
  schedule receives the identical machine and start time in both schedules. -/
  causal : ∀ (T₁ T₂ : TAP) (t : ℝ) (k : ℕ)
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n),
    (∀ i : Fin k, T₁.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ =
                  T₂.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩) →
    (∀ i : Fin T₁.n, k ≤ i.1 → t < (T₁.tasks i).arrival) →
    (∀ i : Fin T₂.n, k ≤ i.1 → t < (T₂.tasks i).arrival) →
    ∀ (i : Fin k),
      ((schedule T₁).start ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ ≤ t ∨
       (schedule T₂).start ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ ≤ t) →
      (schedule T₁).machine ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ =
        (schedule T₂).machine ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ ∧
      (schedule T₁).start ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ =
        (schedule T₂).start ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩

/-- An eventually-committing scheduler `M` is `c`-competitive if its makespan is at most
`c * optMakespan T` on every TAP `T`. -/
def EventuallyCommittingScheduler.IsCompetitive
    (M : EventuallyCommittingScheduler) (c : ℝ) : Prop :=
  ∀ T : TAP, (M.schedule T).makespan ≤ c * optMakespan T

theorem EventuallyCommittingScheduler.isCompetitive_iff
    {M : EventuallyCommittingScheduler} {c : ℝ} :
    M.IsCompetitive c ↔ ∀ T : TAP, (M.schedule T).makespan ≤ c * optMakespan T := by rfl

/-- A never-committing schedule for a TAP `T`: tasks may be held, interrupted, and restarted on
any machine arbitrarily, subject to single-task fast-machine exclusivity, non-execution prior to
arrival, and eventual uninterrupted completion of every task on some machine. -/
structure NeverCommittingSchedule (T : TAP) where
  /-- Machine running task `i` at time `t` (`none` when idle, on standby, or finished). -/
  state : Fin T.n → ℝ → Option Machine
  /-- No task runs strictly before its arrival time. -/
  no_run_before_arrival : ∀ i t, t < (T.tasks i).arrival → state i t = none
  /-- The fast machine executes at most one task at any instant. -/
  fast_exclusive : ∀ t i j, state i t = some .fast → state j t = some .fast → i = j
  /-- Every task completes an uninterrupted run on some machine starting at or after arrival. -/
  completes : ∀ i, ∃ (m : Machine) (a : ℝ), (T.tasks i).arrival ≤ a ∧
    ∀ t, a < t → t < a + m.runtime (T.tasks i) → state i t = some m

/-- Predicate asserting that task `i` completes an uninterrupted run on machine `m` starting at
time `a`. -/
def NeverCommittingSchedule.CompletesOnAt {T : TAP}
    (S : NeverCommittingSchedule T) (i : Fin T.n) (m : Machine) (a : ℝ) : Prop :=
  (T.tasks i).arrival ≤ a ∧
    ∀ t, a < t → t < a + m.runtime (T.tasks i) → S.state i t = some m

theorem NeverCommittingSchedule.completesOnAt_iff {T : TAP}
    {S : NeverCommittingSchedule T} {i : Fin T.n} {m : Machine} {a : ℝ} :
    S.CompletesOnAt i m a ↔
      (T.tasks i).arrival ≤ a ∧
        ∀ t, a < t → t < a + m.runtime (T.tasks i) → S.state i t = some m := by rfl

/-- The minimum completion time of task `i` in a never-committing schedule `S`. -/
noncomputable def NeverCommittingSchedule.taskCompletionTime {T : TAP}
    (S : NeverCommittingSchedule T) (i : Fin T.n) : ℝ :=
  sInf {c : ℝ | ∃ (m : Machine) (a : ℝ), S.CompletesOnAt i m a ∧ a + m.runtime (T.tasks i) ≤ c}

/-- Total completion time (makespan) of a never-committing schedule `S`: the minimum time at
which all tasks have finished running (Section 2.1). -/
noncomputable def NeverCommittingSchedule.makespan {T : TAP}
    (S : NeverCommittingSchedule T) : ℝ :=
  if h : (Finset.univ : Finset (Fin T.n)).Nonempty then
    Finset.univ.sup' h S.taskCompletionTime
  else 0

/-- The infimum of valid completion times for a fixed machine is itself attained. -/
theorem NeverCommittingSchedule.completesOnAt_sInf {T : TAP}
    (S : NeverCommittingSchedule T) (i : Fin T.n) (m : Machine)
    (hne : {a : ℝ | S.CompletesOnAt i m a}.Nonempty) :
    S.CompletesOnAt i m (sInf {a : ℝ | S.CompletesOnAt i m a}) := by
  have hbdd : BddBelow {a : ℝ | S.CompletesOnAt i m a} := ⟨(T.tasks i).arrival, fun a ha ↦ ha.1⟩
  set a₀ := sInf {a : ℝ | S.CompletesOnAt i m a}
  refine ⟨le_csInf hne fun a ha ↦ ha.1, fun t ht1 ht2 ↦ ?_⟩
  obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt hne ht1
  have ha₀a : a₀ ≤ a := csInf_le hbdd ha
  exact ha.2 t hat (lt_of_lt_of_le ht2 (by linarith))

/-- For any task `i`, its `taskCompletionTime` is attained by an actual uninterrupted run on some
machine `m`. -/
theorem NeverCommittingSchedule.exists_completesOnAt_le_taskCompletionTime {T : TAP}
    (S : NeverCommittingSchedule T) (i : Fin T.n) :
    ∃ (m : Machine) (a : ℝ), S.CompletesOnAt i m a ∧
      a + m.runtime (T.tasks i) ≤ S.taskCompletionTime i := by
  set Fset := {a : ℝ | S.CompletesOnAt i .fast a}
  set Sset := {a : ℝ | S.CompletesOnAt i .slow a}
  set Cset := {c : ℝ | ∃ (m : Machine) (a : ℝ),
    S.CompletesOnAt i m a ∧ a + m.runtime (T.tasks i) ≤ c}
  have hCbdd : BddBelow Cset := by
    refine ⟨(T.tasks i).arrival, fun c hc ↦ ?_⟩
    rcases hc with ⟨m, a, ha, hac⟩
    linarith [ha.1, m.runtime_pos (T.tasks i)]
  have hCne : Cset.Nonempty := by
    obtain ⟨m, a, ha1, ha2⟩ := S.completes i
    exact ⟨a + m.runtime (T.tasks i), m, a, ⟨ha1, ha2⟩, le_rfl⟩
  by_cases hF : Fset.Nonempty
  · by_cases hS : Sset.Nonempty
    · have haF := S.completesOnAt_sInf i .fast hF
      have haS := S.completesOnAt_sInf i .slow hS
      by_cases hcmp : sInf Fset + (T.tasks i).fast ≤ sInf Sset + (T.tasks i).slow
      · refine ⟨.fast, sInf Fset, haF, ?_⟩
        refine le_csInf hCne fun c hc ↦ ?_
        rcases hc with ⟨m, a, ha, hac⟩
        cases m
        · have hle : sInf Fset ≤ a := csInf_le ⟨(T.tasks i).arrival, fun x hx ↦ hx.1⟩ ha
          simp only [Machine.runtime_fast] at hac ⊢
          linarith
        · have hle : sInf Sset ≤ a := csInf_le ⟨(T.tasks i).arrival, fun x hx ↦ hx.1⟩ ha
          simp only [Machine.runtime_slow] at hac
          simp only [Machine.runtime_fast]
          linarith
      · refine ⟨.slow, sInf Sset, haS, ?_⟩
        refine le_csInf hCne fun c hc ↦ ?_
        rcases hc with ⟨m, a, ha, hac⟩
        cases m
        · have hle : sInf Fset ≤ a := csInf_le ⟨(T.tasks i).arrival, fun x hx ↦ hx.1⟩ ha
          simp only [Machine.runtime_fast] at hac
          simp only [Machine.runtime_slow]
          linarith
        · have hle : sInf Sset ≤ a := csInf_le ⟨(T.tasks i).arrival, fun x hx ↦ hx.1⟩ ha
          simp only [Machine.runtime_slow] at hac ⊢
          linarith
    · refine ⟨.fast, sInf Fset, S.completesOnAt_sInf i .fast hF, ?_⟩
      refine le_csInf hCne fun c hc ↦ ?_
      rcases hc with ⟨m, a, ha, hac⟩
      cases m
      · have hle : sInf Fset ≤ a := csInf_le ⟨(T.tasks i).arrival, fun x hx ↦ hx.1⟩ ha
        simp only [Machine.runtime_fast] at hac ⊢
        linarith
      · exact (hS ⟨a, ha⟩).elim
  · have hS : Sset.Nonempty := by
      obtain ⟨m, a, ha1, ha2⟩ := S.completes i
      cases m
      · exact (hF ⟨a, ⟨ha1, ha2⟩⟩).elim
      · exact ⟨a, ⟨ha1, ha2⟩⟩
    refine ⟨.slow, sInf Sset, S.completesOnAt_sInf i .slow hS, ?_⟩
    refine le_csInf hCne fun c hc ↦ ?_
    rcases hc with ⟨m, a, ha, hac⟩
    cases m
    · exact (hF ⟨a, ha⟩).elim
    · have hle : sInf Sset ≤ a := csInf_le ⟨(T.tasks i).arrival, fun x hx ↦ hx.1⟩ ha
      simp only [Machine.runtime_slow] at hac ⊢
      linarith

theorem NeverCommittingSchedule.taskCompletionTime_le_of_completesOnAt {T : TAP}
    (S : NeverCommittingSchedule T) {i : Fin T.n} {m : Machine} {a : ℝ}
    (h : S.CompletesOnAt i m a) :
    S.taskCompletionTime i ≤ a + m.runtime (T.tasks i) := by
  apply csInf_le
  · refine ⟨(T.tasks i).arrival, fun c hc ↦ ?_⟩
    rcases hc with ⟨m', a', ha', hac⟩
    linarith [ha'.1, m'.runtime_pos (T.tasks i)]
  · exact ⟨m, a, h, le_rfl⟩

theorem NeverCommittingSchedule.taskCompletionTime_nonneg {T : TAP}
    (S : NeverCommittingSchedule T) (i : Fin T.n) : 0 ≤ S.taskCompletionTime i := by
  obtain ⟨m, a, ha, hle⟩ := S.exists_completesOnAt_le_taskCompletionTime i
  linarith [(T.tasks i).arrival_nonneg, ha.1, m.runtime_pos (T.tasks i)]

theorem NeverCommittingSchedule.makespan_nonneg {T : TAP}
    (S : NeverCommittingSchedule T) : 0 ≤ S.makespan := by
  unfold NeverCommittingSchedule.makespan
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (S.taskCompletionTime_nonneg i) (Finset.le_sup' S.taskCompletionTime hi)
  · exact le_rfl

theorem NeverCommittingSchedule.taskCompletionTime_le_makespan {T : TAP}
    (S : NeverCommittingSchedule T) (i : Fin T.n) :
    S.taskCompletionTime i ≤ S.makespan := by
  have hne : (Finset.univ : Finset (Fin T.n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold NeverCommittingSchedule.makespan
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' S.taskCompletionTime (Finset.mem_univ i)

theorem NeverCommittingSchedule.makespan_le_iff {T : TAP}
    (S : NeverCommittingSchedule T) {B : ℝ} (hB : 0 ≤ B) :
    S.makespan ≤ B ↔ ∀ i, S.taskCompletionTime i ≤ B := by
  unfold NeverCommittingSchedule.makespan
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    simp
  · constructor
    · intro _ i
      exfalso
      exact h ⟨i, Finset.mem_univ i⟩
    · intro _
      exact hB

/-- Lower bound: `optMakespan T` is at most the makespan of any never-committing schedule. -/
theorem optMakespan_le_neverCommitting_makespan {T : TAP}
    (S : NeverCommittingSchedule T) : optMakespan T ≤ S.makespan := by
  classical
  have hchoice : ∀ i : Fin T.n, ∃ m a, S.CompletesOnAt i m a ∧
      a + m.runtime (T.tasks i) ≤ S.makespan := fun i ↦ by
    obtain ⟨m, a, ha, hle⟩ := S.exists_completesOnAt_le_taskCompletionTime i
    exact ⟨m, a, ha, le_trans hle (S.taskCompletionTime_le_makespan i)⟩
  choose m a ha hfin using hchoice
  let F : Finset (Fin T.n) := Finset.univ.filter fun i ↦ m i = .fast
  refine le_trans (optMakespanOn_le_assignmentMakespan T Finset.univ F) ?_
  refine max_le ?_ ?_
  · rw [slowMakespan_le_iff S.makespan_nonneg]
    intro i hi
    have hns : m i ≠ .fast := fun hf ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    have hms : m i = .slow := by
      cases hm : m i with
      | fast => exact (hns hm).elim
      | slow => rfl
    have hfi := hfin i
    rw [hms, Machine.runtime_slow] at hfi
    unfold Task.largeness
    linarith [(ha i).1]
  · rw [fastMakespan_le_iff S.makespan_nonneg]
    intro i hi
    let A := F.filter fun j ↦ (T.tasks i).arrival ≤ (T.tasks j).arrival
    have hdisj : ∀ j ∈ A, ∀ k ∈ A, j ≠ k →
        a j + (T.tasks j).fast ≤ a k ∨ a k + (T.tasks k).fast ≤ a j := by
      intro j hj k hk hne
      by_contra hnot
      push Not at hnot
      have hmj : m j = .fast := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hmk : m k = .fast := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      set mid := (max (a j) (a k) + min (a j + (T.tasks j).fast) (a k + (T.tasks k).fast)) / 2
      have hlt : max (a j) (a k) < min (a j + (T.tasks j).fast) (a k + (T.tasks k).fast) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by linarith [(T.tasks j).fast_pos], hnot.2⟩,
               ⟨hnot.1, by linarith [(T.tasks k).fast_pos]⟩⟩
      have hmid_lo : max (a j) (a k) < mid := by dsimp only [mid]; linarith
      have hmid_hi : mid < min (a j + (T.tasks j).fast) (a k + (T.tasks k).fast) := by
        dsimp only [mid]; linarith
      have hsj : S.state j mid = some .fast := by
        have := (ha j).2 mid (lt_of_le_of_lt (le_max_left _ _) hmid_lo)
          (lt_of_lt_of_le hmid_hi (by rw [hmj, Machine.runtime_fast]; exact min_le_left _ _))
        rwa [hmj] at this
      have hsk : S.state k mid = some .fast := by
        have := (ha k).2 mid (lt_of_le_of_lt (le_max_right _ _) hmid_lo)
          (lt_of_lt_of_le hmid_hi (by rw [hmk, Machine.runtime_fast]; exact min_le_right _ _))
        rwa [hmk] at this
      exact hne (S.fast_exclusive mid j k hsj hsk)
    exact sum_le_sub_of_disjoint_open_intervals A a (fun j ↦ (T.tasks j).fast)
      (T.tasks i).arrival S.makespan
      (fun j _ ↦ (T.tasks j).fast_pos)
      (fun j hj ↦ le_trans (Finset.mem_filter.mp hj).2 (ha j).1)
      (fun j hj ↦ by
        have hmj : m j = .fast := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hfj := hfin j
        rwa [hmj, Machine.runtime_fast] at hfj)
      hdisj
      (by
        have hmi : m i = .fast := (Finset.mem_filter.mp hi).2
        have hfi := hfin i
        rw [hmi, Machine.runtime_fast] at hfi
        linarith [(ha i).1, (T.tasks i).fast_pos])

/-- An online never-committing scheduler: produces a valid never-committing schedule for every
TAP, obeying online causality (identical machine states strictly before any cutoff `t` on TAPs
that agree strictly before `t`). -/
structure NeverCommittingScheduler where
  /-- Schedule produced for each TAP `T`. -/
  schedule : (T : TAP) → NeverCommittingSchedule T
  /-- Online causality: if `T₁` and `T₂` agree on their first `k` tasks and all remaining tasks
  arrive at or after `t`, then at every time `r < t` the machine running each of the first `k`
  tasks coincides in both schedules. -/
  causal : ∀ (T₁ T₂ : TAP) (t : ℝ) (k : ℕ)
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n),
    (∀ i : Fin k, T₁.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ =
                  T₂.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩) →
    (∀ i : Fin T₁.n, k ≤ i.1 → t ≤ (T₁.tasks i).arrival) →
    (∀ i : Fin T₂.n, k ≤ i.1 → t ≤ (T₂.tasks i).arrival) →
    ∀ (i : Fin k) (r : ℝ), r < t →
      (schedule T₁).state ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ r =
      (schedule T₂).state ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ r

/-- A never-committing scheduler `M` is `c`-competitive if its makespan is at most
`c * optMakespan T` on every TAP `T`. -/
def NeverCommittingScheduler.IsCompetitive
    (M : NeverCommittingScheduler) (c : ℝ) : Prop :=
  ∀ T : TAP, (M.schedule T).makespan ≤ c * optMakespan T

theorem NeverCommittingScheduler.isCompetitive_iff
    {M : NeverCommittingScheduler} {c : ℝ} :
    M.IsCompetitive c ↔ ∀ T : TAP, (M.schedule T).makespan ≤ c * optMakespan T := by rfl

/-! ### Canonical embedding and non-vacuity witnesses -/

/-- Every eventually-committing schedule induces a never-committing schedule with the same
completion time. -/
noncomputable def EventuallyCommittingSchedule.toNeverCommitting {T : TAP}
    (S : EventuallyCommittingSchedule T) : NeverCommittingSchedule T where
  state i t := by
    classical
    exact if S.start i ≤ t ∧ t < S.start i + (S.machine i).runtime (T.tasks i) then
      some (S.machine i)
    else none
  no_run_before_arrival i t ht := by
    classical
    simp only [ite_eq_right_iff]
    intro h
    linarith [S.arrival_le_start i]
  fast_exclusive t i j hi hj := by
    classical
    by_contra hne
    split_ifs at hi with h1
    split_ifs at hj with h2
    have hmi : S.machine i = .fast := Option.some.inj hi
    have hmj : S.machine j = .fast := Option.some.inj hj
    rw [hmi, Machine.runtime_fast] at h1
    rw [hmj, Machine.runtime_fast] at h2
    rcases S.fast_disjoint i j hne hmi hmj with h | h <;> linarith
  completes i := by
    classical
    refine ⟨S.machine i, S.start i, S.arrival_le_start i, fun t ht1 ht2 ↦ ?_⟩
    simp only [ht1.le, ht2, and_self, ↓reduceIte]

/-- Every eventually-committing online scheduler is also a never-committing online scheduler. -/
noncomputable def EventuallyCommittingScheduler.toNeverCommitting
    (M : EventuallyCommittingScheduler) : NeverCommittingScheduler where
  schedule T := (M.schedule T).toNeverCommitting
  causal T₁ T₂ t k hk₁ hk₂ heq h₁ h₂ i r hr := by
    classical
    have h₁' : ∀ j : Fin T₁.n, k ≤ j.1 → r < (T₁.tasks j).arrival :=
      fun j hj ↦ lt_of_lt_of_le hr (h₁ j hj)
    have h₂' : ∀ j : Fin T₂.n, k ≤ j.1 → r < (T₂.tasks j).arrival :=
      fun j hj ↦ lt_of_lt_of_le hr (h₂ j hj)
    have htask : T₁.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ =
        T₂.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ := heq i
    unfold EventuallyCommittingSchedule.toNeverCommitting
    dsimp only
    by_cases hs : (M.schedule T₁).start ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ ≤ r ∨
        (M.schedule T₂).start ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ ≤ r
    · obtain ⟨hm, hst⟩ := M.causal T₁ T₂ r k hk₁ hk₂ heq h₁' h₂' i hs
      rw [hm, hst, htask]
    · push Not at hs
      have h1 : ¬ ((M.schedule T₁).start ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ ≤ r ∧
          r < (M.schedule T₁).start ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ +
            ((M.schedule T₁).machine ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩).runtime
              (T₁.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩)) :=
        fun h ↦ not_le_of_gt hs.1 h.1
      have h2 : ¬ ((M.schedule T₂).start ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ ≤ r ∧
          r < (M.schedule T₂).start ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ +
            ((M.schedule T₂).machine ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩).runtime
              (T₂.tasks ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩)) :=
        fun h ↦ not_le_of_gt hs.2 h.1
      simp only [h1, h2, ↓reduceIte]

/-- Concrete non-degenerate example scheduler assigning every task immediately to a slow machine. -/
def allSlowScheduler : EventuallyCommittingScheduler where
  schedule T :=
    { machine := fun _ ↦ .slow
      start := fun i ↦ (T.tasks i).arrival
      arrival_le_start := fun _ ↦ le_rfl
      fast_disjoint := fun _ _ _ h _ ↦ by cases h }
  causal _ _ _ _ _ _ heq _ _ i _ := ⟨rfl, by dsimp only; rw [heq i]⟩

/-- Concrete non-degenerate two-task TAP witnessing inhabitation of `TAP.Nonempty`. -/
def exampleTwoTaskTAP : TAP where
  n := 2
  tasks
    | ⟨0, _⟩ => ⟨1, 2, 0, by norm_num, by norm_num, by norm_num⟩
    | ⟨1, _⟩ => ⟨1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  arrival_mono i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Non-vacuity witness showing `TAP.Nonempty`, `EventuallyCommittingScheduler`, and
`NeverCommittingScheduler` are all inhabited on a non-degenerate two-task instance. -/
theorem ofms_models_nonvacuous :
    exampleTwoTaskTAP.Nonempty ∧
      Nonempty EventuallyCommittingScheduler ∧
      Nonempty NeverCommittingScheduler :=
  ⟨Nat.zero_lt_two, ⟨allSlowScheduler⟩, ⟨allSlowScheduler.toNeverCommitting⟩⟩

end Papers.arxiv_2602_22108
