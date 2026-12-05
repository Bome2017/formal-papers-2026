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

public import Papers.arxiv_2602_22108.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for the Never-Committing Model (Theorem 2)

This module formalizes Section 4 of
John Jeang and Vladimir Podolskii, *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow
Machines Setting* (`arXiv:2602.22108`), proving **Theorem 2**: no online never-committing scheduler
can achieve a competitive ratio of `3 / 2 - ε` for any `ε > 0`.

To handle arbitrary never-committing schedulers — including schedulers that speculatively start the
initial task `τ_0 = (1, 3/2, 0)` on a slow machine and later restart it on the fast machine — the
formal proof implements an adaptive adversary extending `T_0 = [τ_0]` with small fast-only tasks
`τ_j = (Δ, 10, t_j)` aligned against both the `3/2`-ratio threshold and the scheduler's earliest
fast-machine start time `a_i` for `τ_0`, before appending a final fast-only task `τ_L` at time
`u = max(3/4, M_i, a_i + δ)`.

## Main results

- `neverCommitting_not_isCompetitive`: **Theorem 2** (`main.tex:757-759`).
-/

public section

namespace Papers.arxiv_2602_22108

/-! ### Prefix-extension helpers for TAPs and never-committing schedules -/

/-- Append a single task `τ` whose arrival time is at least every existing task's arrival time. -/
private def tapAppend (T : TAP) (τ : Task) (hτ : ∀ i : Fin T.n, (T.tasks i).arrival ≤ τ.arrival) :
    TAP where
  n := T.n + 1
  tasks i := if h : i.1 < T.n then T.tasks ⟨i.1, h⟩ else τ
  arrival_mono i j hij := by
    change i.1 ≤ j.1 at hij
    dsimp only
    split_ifs with hi hj hj
    · exact T.arrival_mono (show (⟨i.1, hi⟩ : Fin T.n) ≤ ⟨j.1, hj⟩ from hij)
    · exact hτ ⟨i.1, hi⟩
    · omega
    · exact le_rfl

private lemma tapAppend_n (T : TAP) (τ : Task)
    (hτ : ∀ i : Fin T.n, (T.tasks i).arrival ≤ τ.arrival) :
    (tapAppend T τ hτ).n = T.n + 1 := rfl

private lemma tapAppend_tasks_lt {T : TAP} {τ : Task}
    (hτ : ∀ i : Fin T.n, (T.tasks i).arrival ≤ τ.arrival)
    {m : ℕ} (hm : m < T.n) (hm' : m < (tapAppend T τ hτ).n) :
    (tapAppend T τ hτ).tasks ⟨m, hm'⟩ = T.tasks ⟨m, hm⟩ := by
  unfold tapAppend; dsimp only; simp [hm]

private lemma tapAppend_tasks_last {T : TAP} {τ : Task}
    (hτ : ∀ i : Fin T.n, (T.tasks i).arrival ≤ τ.arrival)
    (hm : T.n < (tapAppend T τ hτ).n) :
    (tapAppend T τ hτ).tasks ⟨T.n, hm⟩ = τ := by
  unfold tapAppend; dsimp only; simp

private lemma tapAppend_causal (M : NeverCommittingScheduler) (T : TAP) (τ : Task)
    (hτ : ∀ i : Fin T.n, (T.tasks i).arrival ≤ τ.arrival)
    {m : ℕ} (hm : m < T.n) (hm' : m < (tapAppend T τ hτ).n)
    {r : ℝ} (hr : r < τ.arrival) :
    (M.schedule T).state ⟨m, hm⟩ r = (M.schedule (tapAppend T τ hτ)).state ⟨m, hm'⟩ r := by
  have hn : (tapAppend T τ hτ).n = T.n + 1 := rfl
  have h := M.causal T (tapAppend T τ hτ) τ.arrival T.n le_rfl (by omega)
    (fun j ↦ (tapAppend_tasks_lt hτ j.2 (by omega)).symm)
    (fun j hj ↦ (Nat.not_le.mpr j.2 hj).elim)
    (fun j hj ↦ by
      have hj_eq : j = ⟨T.n, by omega⟩ := Fin.ext (by change j.1 = T.n; have := j.2; omega)
      rw [hj_eq, tapAppend_tasks_last])
    ⟨m, hm⟩ r hr
  simpa using h

/-- The initial task `τ_0 = (1, 3/2, 0)` of Section 4. -/
private noncomputable def initTask : Task where
  fast := 1
  slow := (3 : ℝ) / 2
  arrival := 0
  fast_pos := by norm_num
  fast_le_slow := by norm_num
  arrival_nonneg := le_rfl

private lemma initTask_fast : initTask.fast = 1 := rfl
private lemma initTask_slow : initTask.slow = (3 : ℝ) / 2 := rfl
private lemma initTask_arrival : initTask.arrival = 0 := rfl

/-- A forced-fast task `(f, 10, t)` with `f > 0`, `f ≤ 10`, and `t ≥ 0`. -/
private def forcedFastTask (f t : ℝ) (hf : 0 < f) (hf10 : f ≤ 10) (ht : 0 ≤ t) : Task where
  fast := f
  slow := 10
  arrival := t
  fast_pos := hf
  fast_le_slow := hf10
  arrival_nonneg := ht

/-- The base single-task TAP `T_0 = [τ_0]`. -/
private noncomputable def baseTAP : TAP where
  n := 1
  tasks _ := initTask
  arrival_mono _ _ _ := le_rfl

private lemma baseTAP_n : baseTAP.n = 1 := rfl

private lemma baseTAP_optMakespan_le : optMakespan baseTAP ≤ 1 := by
  have h1 : optMakespan baseTAP ≤ assignmentMakespan baseTAP Finset.univ Finset.univ :=
    optMakespan_le_assignmentMakespan baseTAP Finset.univ
  rw [assignmentMakespan_eq] at h1
  refine le_trans h1 (max_le ?_ ?_)
  · rw [Finset.sdiff_self, slowMakespan_empty]; norm_num
  · rw [fastMakespan_le_iff (by norm_num)]
    intro i _
    have hsub : (Finset.univ.filter fun j : Fin baseTAP.n ↦
        (baseTAP.tasks i).arrival ≤ (baseTAP.tasks j).arrival) = {i} := by
      ext j
      have hn : baseTAP.n = 1 := rfl
      have hj : j = i := Fin.ext (by have := i.2; have := j.2; omega)
      simp [hj]
    rw [hsub, TAP.fastLoad_singleton]
    have hi : baseTAP.tasks i = initTask := rfl
    rw [hi, initTask_arrival, initTask_fast]; norm_num

/-- Causality consequence 1: if `τ_0 = (1, 3/2, 0)` completes on `.fast` starting at `a_0 < 5/4`
on `T`, and `T'` extends `T` by appending a task at `s ∈ (a_0, a_0 + 1)`, then `τ_0` cannot
complete on `.slow` on `T'` starting strictly before `s`. -/
private lemma no_early_slow_completion_after_append (M : NeverCommittingScheduler)
    (T : TAP) (hT0 : 0 < T.n) (hτ0 : T.tasks ⟨0, hT0⟩ = initTask)
    (τ : Task) (hτ : ∀ i : Fin T.n, (T.tasks i).arrival ≤ τ.arrival)
    (hT0' : 0 < (tapAppend T τ hτ).n)
    {a0 : ℝ} (ha0_comp : (M.schedule T).CompletesOnAt ⟨0, hT0⟩ .fast a0)
    (ha0_lt : a0 < (5 : ℝ) / 4) (ha0_s : a0 < τ.arrival) (hs_lt : τ.arrival < a0 + 1)
    {b : ℝ} (hb : (M.schedule (tapAppend T τ hτ)).CompletesOnAt ⟨0, hT0'⟩ .slow b) :
    τ.arrival ≤ b := by
  by_contra hlt
  push Not at hlt
  have hb' := NeverCommittingSchedule.completesOnAt_iff.mp hb
  have ha0' := NeverCommittingSchedule.completesOnAt_iff.mp ha0_comp
  have htask0 : (tapAppend T τ hτ).tasks ⟨0, hT0'⟩ = initTask := by
    rw [tapAppend_tasks_lt hτ hT0 hT0', hτ0]
  have hb0 : 0 ≤ b := by
    have := hb'.1; rw [htask0, initTask_arrival] at this; exact this
  have hL_lt_R : max b a0 < min (b + (3 : ℝ) / 2) τ.arrival :=
    lt_min (max_lt (by linarith) (by linarith)) (max_lt hlt ha0_s)
  set r := (max b a0 + min (b + (3 : ℝ) / 2) τ.arrival) / 2
  have hbr : b < r := by dsimp only [r]; linarith [le_max_left b a0]
  have ha0r : a0 < r := by dsimp only [r]; linarith [le_max_right b a0]
  have hr_slow : r < b + (3 : ℝ) / 2 := by
    dsimp only [r]; linarith [min_le_left (b + (3 : ℝ) / 2) τ.arrival]
  have hr_s : r < τ.arrival := by
    dsimp only [r]; linarith [min_le_right (b + (3 : ℝ) / 2) τ.arrival]
  have h_slow : (M.schedule (tapAppend T τ hτ)).state ⟨0, hT0'⟩ r = some .slow := by
    apply hb'.2 r hbr
    rw [htask0, Machine.runtime_slow, initTask_slow]; exact hr_slow
  have h_fast : (M.schedule T).state ⟨0, hT0⟩ r = some .fast := by
    apply ha0'.2 r ha0r
    rw [hτ0, Machine.runtime_fast, initTask_fast]; linarith
  have h_eq := tapAppend_causal M T τ hτ hT0 hT0' hr_s
  rw [h_fast, h_slow] at h_eq
  exact Machine.noConfusion (Option.some.inj h_eq)

/-- Causality consequence 2: under the same extension `a_0 < s` where `a_0` is the infimum of valid
fast start times for `τ_0` on `T`, every valid fast start time `b` for `τ_0` on `T'` satisfies
`a_0 ≤ b`. -/
private lemma fast_start_ge_after_append (M : NeverCommittingScheduler)
    (T : TAP) (hT0 : 0 < T.n) (hτ0 : T.tasks ⟨0, hT0⟩ = initTask)
    (τ : Task) (hτ : ∀ i : Fin T.n, (T.tasks i).arrival ≤ τ.arrival)
    (hT0' : 0 < (tapAppend T τ hτ).n)
    {a0 : ℝ}
    (ha0_inf : ∀ a, (M.schedule T).CompletesOnAt ⟨0, hT0⟩ .fast a → a0 ≤ a)
    (ha0_comp : (M.schedule T).CompletesOnAt ⟨0, hT0⟩ .fast a0)
    (ha0_s : a0 < τ.arrival)
    {b : ℝ} (hb : (M.schedule (tapAppend T τ hτ)).CompletesOnAt ⟨0, hT0'⟩ .fast b) :
    a0 ≤ b := by
  by_contra hlt
  push Not at hlt
  have hb' := NeverCommittingSchedule.completesOnAt_iff.mp hb
  have ha0' := NeverCommittingSchedule.completesOnAt_iff.mp ha0_comp
  have htask0 : (tapAppend T τ hτ).tasks ⟨0, hT0'⟩ = initTask := by
    rw [tapAppend_tasks_lt hτ hT0 hT0', hτ0]
  have hb_on_T : (M.schedule T).CompletesOnAt ⟨0, hT0⟩ .fast b := by
    rw [NeverCommittingSchedule.completesOnAt_iff]
    refine ⟨by have := hb'.1; rwa [htask0, ← hτ0] at this, fun r hr1 hr2 ↦ ?_⟩
    rw [hτ0, Machine.runtime_fast, initTask_fast] at hr2
    by_cases hrs : r < τ.arrival
    · rw [tapAppend_causal M T τ hτ hT0 hT0' hrs]
      apply hb'.2 r hr1
      rw [htask0, Machine.runtime_fast, initTask_fast]; exact hr2
    · apply ha0'.2 r (lt_of_lt_of_le ha0_s (not_lt.mp hrs))
      rw [hτ0, Machine.runtime_fast, initTask_fast]; linarith
  linarith [ha0_inf b hb_on_T]

/-- Disjointness of fast-machine completion intervals in a never-committing schedule yields a lower
bound on `makespan` from any nonempty subset of tasks completing on `.fast` at or after `L`. -/
private lemma fast_subset_makespan_lb {T : TAP} (S : NeverCommittingSchedule T)
    (J : Finset (Fin T.n)) (hJne : J.Nonempty) (start : Fin T.n → ℝ) (L : ℝ)
    (hcomp : ∀ j ∈ J, S.CompletesOnAt j .fast (start j))
    (hfin : ∀ j ∈ J, start j + (T.tasks j).fast ≤ S.makespan)
    (hL : ∀ j ∈ J, L ≤ start j) :
    L + T.fastLoad J ≤ S.makespan := by
  rw [TAP.fastLoad_eq_sum]
  have hL_le : L ≤ S.makespan := by
    obtain ⟨j₀, hj₀⟩ := hJne
    linarith [hL j₀ hj₀, hfin j₀ hj₀, (T.tasks j₀).fast_pos]
  apply sum_le_sub_of_disjoint_open_intervals J start (fun j ↦ (T.tasks j).fast) L S.makespan
  · intro j _; exact (T.tasks j).fast_pos
  · intro j hj; exact hL j hj
  · intro j hj; exact hfin j hj
  · intro i hi j hj hne
    by_contra hnot
    push Not at hnot
    have hlt : max (start i) (start j) <
        min (start i + (T.tasks i).fast) (start j + (T.tasks j).fast) :=
      lt_min (max_lt (by linarith [(T.tasks i).fast_pos]) hnot.1)
        (max_lt hnot.2 (by linarith [(T.tasks j).fast_pos]))
    set r := (max (start i) (start j) +
      min (start i + (T.tasks i).fast) (start j + (T.tasks j).fast)) / 2
    have hi1 : start i < r := by dsimp only [r]; linarith [le_max_left (start i) (start j)]
    have hj1 : start j < r := by dsimp only [r]; linarith [le_max_right (start i) (start j)]
    have hi2 : r < start i + (T.tasks i).fast := by
      dsimp only [r]
      linarith [min_le_left (start i + (T.tasks i).fast) (start j + (T.tasks j).fast)]
    have hj2 : r < start j + (T.tasks j).fast := by
      dsimp only [r]
      linarith [min_le_right (start i + (T.tasks i).fast) (start j + (T.tasks j).fast)]
    have hsi : S.state i r = some .fast :=
      (NeverCommittingSchedule.completesOnAt_iff.mp (hcomp i hi)).2 r hi1
        (by rwa [Machine.runtime_fast])
    have hsj : S.state j r = some .fast :=
      (NeverCommittingSchedule.completesOnAt_iff.mp (hcomp j hj)).2 r hj1
        (by rwa [Machine.runtime_fast])
    exact hne (S.fast_exclusive r i j hsi hsj)
  · exact hL_le

/-! ### Adaptive adversary state and step construction -/

/-- State of the adaptive adversary after appending `i` forced-fast tasks of size `Δ` to `[τ_0]`. -/
private structure AdvState (M : NeverCommittingScheduler) (Δ δ : ℝ) (i : ℕ) where
  tap : TAP
  len_eq : tap.n = i + 1
  task0 : tap.tasks ⟨0, by omega⟩ = initTask
  small_fast : ∀ j : Fin tap.n, 0 < j.1 → (tap.tasks j).fast = Δ
  small_slow : ∀ j : Fin tap.n, 0 < j.1 → (tap.tasks j).slow = 10
  small_arr_pos : ∀ j : Fin tap.n, 0 < j.1 → 0 < (tap.tasks j).arrival
  small_arr_lt : ∀ j : Fin tap.n, 0 < j.1 → (tap.tasks j).arrival < (3 : ℝ) / 4
  gap_step : ∀ j₁ j₂ : Fin tap.n, 0 < j₁.1 → j₁.1 + 1 = j₂.1 →
    (tap.tasks j₁).arrival + Δ ≤ (tap.tasks j₂).arrival
  small_load_lt : (i : ℝ) * Δ < (1 : ℝ) / 2
  /-- Fast-machine finish time `M_i` of `{τ_1, ..., τ_i}` (`0` if `i = 0`, `t_i + Δ` if `i ≥ 1`). -/
  Mval : ℝ
  Mval_zero : i = 0 → Mval = 0
  Mval_pos : 0 < i → Mval = (tap.tasks ⟨i, by omega⟩).arrival + Δ
  /-- Earliest valid fast-machine start time `a_i` of `τ_0` on `tap`. -/
  aVal : ℝ
  aVal_nonneg : 0 ≤ aVal
  aVal_lt : aVal < (5 : ℝ) / 4
  aVal_comp : (M.schedule tap).CompletesOnAt ⟨0, by omega⟩ .fast aVal
  aVal_inf : ∀ a, (M.schedule tap).CompletesOnAt ⟨0, by omega⟩ .fast a → aVal ≤ a
  /-- Two-case invariant `(I) ∨ (II)` tracking whether `M_i` was last pushed by `3/2 * i * Δ` or
  by some earlier `a_r + δ`. -/
  inv : Mval ≤ (3 : ℝ) / 2 * (i : ℝ) * Δ + Δ ∨
    ∃ (r : ℕ) (ar : ℝ), r < i ∧ ar ≤ aVal ∧
      Mval = ar + δ + ((i - r : ℕ) : ℝ) * Δ ∧
      ∀ j : Fin tap.n, r < j.1 → ar + δ ≤ (tap.tasks j).arrival

private lemma advState_Mval_lt {M : NeverCommittingScheduler} {Δ δ : ℝ} {i : ℕ}
    (hΔ : 0 < Δ) (st : AdvState M Δ δ i) : st.Mval < (3 : ℝ) / 4 + Δ := by
  have hlen := st.len_eq
  by_cases hi : i = 0
  · rw [st.Mval_zero hi]; linarith
  · have hipos : 0 < i := Nat.pos_of_ne_zero hi
    rw [st.Mval_pos hipos]
    linarith [st.small_arr_lt ⟨i, by omega⟩ hipos]

private lemma advState_arr_le_Mval {M : NeverCommittingScheduler} {Δ δ : ℝ} {i : ℕ}
    (hΔ : 0 < Δ) (st : AdvState M Δ δ i) (j : Fin st.tap.n) :
    (st.tap.tasks j).arrival ≤ st.Mval := by
  have hlen := st.len_eq
  by_cases hi : i = 0
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
    rw [hj0, st.task0, initTask_arrival, st.Mval_zero hi]
  · have hipos : 0 < i := Nat.pos_of_ne_zero hi
    rw [st.Mval_pos hipos]
    have hjle : j ≤ ⟨i, by omega⟩ := by change j.1 ≤ i; have := j.2; omega
    linarith [st.tap.arrival_mono hjle]

private lemma advState_telescope {M : NeverCommittingScheduler} {Δ δ : ℝ} {i : ℕ}
    (st : AdvState M Δ δ i) :
    ∀ (d m : ℕ) (hm : m < st.tap.n) (_ : 0 < m) (hle : m + d ≤ i),
      (st.tap.tasks ⟨m, hm⟩).arrival + (d : ℝ) * Δ ≤
        (st.tap.tasks ⟨m + d, by have := st.len_eq; omega⟩).arrival := by
  have hlen := st.len_eq
  intro d
  induction d with
  | zero => intro m hm _ _; simp
  | succ d ih =>
    intro m hm hmpos hle
    have h1 := ih m hm hmpos (by omega)
    have h2 := st.gap_step ⟨m + d, by omega⟩ ⟨m + (d + 1), by omega⟩
      (by dsimp only; omega) (by dsimp only; omega)
    push_cast
    linarith

/-- Build the base adversary state `AdvState` for `i = 0` (`T_0 = [τ_0]`). -/
private noncomputable def initAdvState (M : NeverCommittingScheduler) {ε Δ δ : ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ)
    (hcomp : M.IsCompetitive ((3 : ℝ) / 2 - ε)) : AdvState M Δ δ 0 := by
  have hcomp' := NeverCommittingScheduler.isCompetitive_iff.mp hcomp baseTAP
  have hopt : optMakespan baseTAP ≤ 1 := baseTAP_optMakespan_le
  have hopt_pos : 0 < optMakespan baseTAP :=
    optMakespan_pos (TAP.nonempty_iff.mpr Nat.zero_lt_one)
  have hmk_lt : (M.schedule baseTAP).makespan < (3 : ℝ) / 2 := by nlinarith
  have hex : ∃ b : ℝ, (M.schedule baseTAP).CompletesOnAt ⟨0, Nat.zero_lt_one⟩ .fast b ∧
      b + 1 ≤ (M.schedule baseTAP).makespan := by
    obtain ⟨m, a, hca, hfin⟩ :=
      (M.schedule baseTAP).exists_completesOnAt_le_taskCompletionTime ⟨0, Nat.zero_lt_one⟩
    have hmk := (M.schedule baseTAP).taskCompletionTime_le_makespan ⟨0, Nat.zero_lt_one⟩
    cases m with
    | fast =>
      rw [Machine.runtime_fast] at hfin
      have hf1 : (baseTAP.tasks ⟨0, Nat.zero_lt_one⟩).fast = 1 := initTask_fast
      exact ⟨a, hca, by linarith⟩
    | slow =>
      exfalso
      have ha0 : 0 ≤ a := (NeverCommittingSchedule.completesOnAt_iff.mp hca).1
      rw [Machine.runtime_slow] at hfin
      have hslow : (baseTAP.tasks ⟨0, Nat.zero_lt_one⟩).slow = (3 : ℝ) / 2 := initTask_slow
      linarith
  have hne :
      {a : ℝ | (M.schedule baseTAP).CompletesOnAt ⟨0, Nat.zero_lt_one⟩ .fast a}.Nonempty := by
    obtain ⟨b0, hb0_comp, _⟩ := hex; exact ⟨b0, hb0_comp⟩
  let a0 := sInf {a : ℝ | (M.schedule baseTAP).CompletesOnAt ⟨0, Nat.zero_lt_one⟩ .fast a}
  have ha0_comp : (M.schedule baseTAP).CompletesOnAt ⟨0, Nat.zero_lt_one⟩ .fast a0 :=
    (M.schedule baseTAP).completesOnAt_sInf ⟨0, Nat.zero_lt_one⟩ .fast hne
  have ha0_bdd :
      BddBelow {a : ℝ | (M.schedule baseTAP).CompletesOnAt ⟨0, Nat.zero_lt_one⟩ .fast a} :=
    ⟨0, fun a ha ↦ (NeverCommittingSchedule.completesOnAt_iff.mp ha).1⟩
  have ha0_nonneg : 0 ≤ a0 := (NeverCommittingSchedule.completesOnAt_iff.mp ha0_comp).1
  have ha0_lt : a0 < (5 : ℝ) / 4 := by
    obtain ⟨b0, hb0_comp, hb0_fin⟩ := hex
    have ha0_le_b0 : a0 ≤ b0 := csInf_le ha0_bdd hb0_comp
    linarith
  exact
    { tap := baseTAP
      len_eq := rfl
      task0 := rfl
      small_fast := fun j hj ↦ by have := baseTAP_n; have := j.2; omega
      small_slow := fun j hj ↦ by have := baseTAP_n; have := j.2; omega
      small_arr_pos := fun j hj ↦ by have := baseTAP_n; have := j.2; omega
      small_arr_lt := fun j hj ↦ by have := baseTAP_n; have := j.2; omega
      gap_step := fun j₁ _ hj₁ _ ↦ by have := baseTAP_n; have := j₁.2; omega
      small_load_lt := by norm_num
      Mval := 0
      Mval_zero := fun _ ↦ rfl
      Mval_pos := fun h ↦ (Nat.lt_irrefl 0 h).elim
      aVal := a0
      aVal_nonneg := ha0_nonneg
      aVal_lt := ha0_lt
      aVal_comp := ha0_comp
      aVal_inf := fun a ha ↦ csInf_le ha0_bdd ha
      inv := Or.inl (by linarith) }

/-- One adaptive adversary step: when `s := max (3/2 * (i + 1) * Δ) (max st.Mval (st.aVal + δ))`
is strictly less than `3/4`, append `τ_{i+1} = (Δ, 10, s)` and preserve all invariants. -/
private noncomputable def stepAdvState (M : NeverCommittingScheduler) {ε Δ δ : ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hΔ20 : Δ ≤ (1 : ℝ) / 20)
    (hδ : 0 < δ)
    (hcomp : M.IsCompetitive ((3 : ℝ) / 2 - ε))
    {i : ℕ} (st : AdvState M Δ δ i)
    (hs_lt : max ((3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ) (max st.Mval (st.aVal + δ)) < (3 : ℝ) / 4) :
    AdvState M Δ δ (i + 1) := by
  have hlen := st.len_eq
  set s := max ((3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ) (max st.Mval (st.aVal + δ))
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hs_M : st.Mval ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_a : st.aVal + δ ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs_32 : (3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ ≤ s := le_max_left _ _
  have hload_next : ((i + 1 : ℕ) : ℝ) * Δ < (1 : ℝ) / 2 := by linarith
  let τnew : Task := forcedFastTask Δ s hΔ (by linarith) hs_pos.le
  have hτnew_arr : τnew.arrival = s := rfl
  have hmono : ∀ j : Fin st.tap.n, (st.tap.tasks j).arrival ≤ τnew.arrival := fun j ↦
    le_trans (advState_arr_le_Mval hΔ st j) hs_M
  let tap' := tapAppend st.tap τnew hmono
  have htap'_n : tap'.n = st.tap.n + 1 := tapAppend_n st.tap τnew hmono
  have hlen' : tap'.n = (i + 1) + 1 := by omega
  have h0_lt : 0 < st.tap.n := by omega
  have h0_lt' : 0 < tap'.n := by omega
  have hlast_lt' : st.tap.n < tap'.n := by omega
  have htask0' : tap'.tasks ⟨0, h0_lt'⟩ = initTask := by
    rw [tapAppend_tasks_lt hmono h0_lt h0_lt', st.task0]
  have hsf' : ∀ x : Fin tap'.n, 0 < x.1 → (tap'.tasks x).fast = Δ := by
    intro x hx
    by_cases hlt : x.1 < st.tap.n
    · rw [show x = ⟨x.1, x.2⟩ from rfl, tapAppend_tasks_lt hmono hlt x.2]
      exact st.small_fast ⟨x.1, hlt⟩ hx
    · have hx_eq : x = ⟨st.tap.n, hlast_lt'⟩ :=
        Fin.ext (by change x.1 = st.tap.n; have := x.2; omega)
      rw [hx_eq, tapAppend_tasks_last hmono hlast_lt']; rfl
  have hopt_le : optMakespan tap' ≤ 1 + ((i + 1 : ℕ) : ℝ) * Δ := by
    have h1 : optMakespan tap' ≤ assignmentMakespan tap' Finset.univ Finset.univ :=
      optMakespan_le_assignmentMakespan tap' Finset.univ
    rw [assignmentMakespan_eq] at h1
    refine le_trans h1 (max_le ?_ ?_)
    · rw [Finset.sdiff_self, slowMakespan_empty]
      have : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
      linarith
    · rw [fastMakespan_le_iff (by have := mul_nonneg (Nat.cast_nonneg (i + 1)) hΔ.le; linarith)]
      intro j _
      let U := Finset.univ.filter fun x : Fin tap'.n ↦
        (tap'.tasks j).arrival ≤ (tap'.tasks x).arrival
      have hall_load : tap'.fastLoad Finset.univ = 1 + ((i + 1 : ℕ) : ℝ) * Δ := by
        classical
        rw [TAP.fastLoad_eq_sum]
        let z : Fin tap'.n := ⟨0, h0_lt'⟩
        have hsum := Finset.add_sum_erase Finset.univ (fun x ↦ (tap'.tasks x).fast)
          (Finset.mem_univ z)
        have hz_fast : (tap'.tasks z).fast = 1 := by
          rw [show z = ⟨0, h0_lt'⟩ from rfl, htask0']; rfl
        have hrest : ∑ x ∈ Finset.univ.erase z, (tap'.tasks x).fast =
            ((i + 1 : ℕ) : ℝ) * Δ := by
          have hcongr : ∑ x ∈ Finset.univ.erase z, (tap'.tasks x).fast =
              ∑ _x ∈ Finset.univ.erase z, Δ := by
            refine Finset.sum_congr rfl fun x hx ↦ hsf' x ?_
            have hne : x ≠ z := (Finset.mem_erase.mp hx).1
            exact Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
            Finset.card_univ, Fintype.card_fin, hlen', Nat.add_sub_cancel, nsmul_eq_mul]
        linarith
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, h0_lt'⟩ := Fin.ext hj0
        have harr0 : (tap'.tasks j).arrival = 0 := by rw [hj_eq, htask0', initTask_arrival]
        have hle := tap'.fastLoad_mono (Finset.subset_univ U)
        linarith
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hjarr_pos : 0 < (tap'.tasks j).arrival := by
          by_cases hlt : j.1 < st.tap.n
          · rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hlt j.2]
            exact st.small_arr_pos ⟨j.1, hlt⟩ hjpos
          · have hlast : j = ⟨st.tap.n, hlast_lt'⟩ :=
              Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
            rw [hlast, tapAppend_tasks_last hmono hlast_lt']; exact hs_pos
        have hjarr_lt : (tap'.tasks j).arrival < (3 : ℝ) / 4 := by
          by_cases hlt : j.1 < st.tap.n
          · rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hlt j.2]
            exact st.small_arr_lt ⟨j.1, hlt⟩ hjpos
          · have hlast : j = ⟨st.tap.n, hlast_lt'⟩ :=
              Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
            rw [hlast, tapAppend_tasks_last hmono hlast_lt']; exact hs_lt
        have hz_not : (⟨0, h0_lt'⟩ : Fin tap'.n) ∉ U := by
          intro hmem
          have hle := (Finset.mem_filter.mp hmem).2
          have h0 : (tap'.tasks ⟨0, h0_lt'⟩).arrival = 0 := by rw [htask0', initTask_arrival]
          linarith
        have hU_sub : U ⊆ Finset.univ.erase ⟨0, h0_lt'⟩ := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hz_not (heq ▸ hx), Finset.mem_univ x⟩
        have hU_le : tap'.fastLoad U ≤ ((i + 1 : ℕ) : ℝ) * Δ := by
          have h1 := tap'.fastLoad_mono hU_sub
          have hadd := tap'.fastLoad_add_erase (Finset.mem_univ (⟨0, h0_lt'⟩ : Fin tap'.n))
          have hz_fast : (tap'.tasks ⟨0, h0_lt'⟩).fast = 1 := by rw [htask0', initTask_fast]
          linarith
        linarith
  have hcomp' := NeverCommittingScheduler.isCompetitive_iff.mp hcomp tap'
  have hmk_lt : (M.schedule tap').makespan < (3 : ℝ) / 2 * (1 + ((i + 1 : ℕ) : ℝ) * Δ) := by
    have hopt_pos : 0 < optMakespan tap' := optMakespan_pos (TAP.nonempty_iff.mpr h0_lt')
    nlinarith
  have hex' : ∃ b : ℝ, (M.schedule tap').CompletesOnAt ⟨0, h0_lt'⟩ .fast b ∧
      b + 1 ≤ (M.schedule tap').makespan := by
    obtain ⟨m, a, hca, hfin⟩ :=
      (M.schedule tap').exists_completesOnAt_le_taskCompletionTime ⟨0, h0_lt'⟩
    have hmk := (M.schedule tap').taskCompletionTime_le_makespan ⟨0, h0_lt'⟩
    cases m with
    | fast =>
      rw [Machine.runtime_fast] at hfin
      have hf1 : (tap'.tasks ⟨0, h0_lt'⟩).fast = 1 := by rw [htask0', initTask_fast]
      exact ⟨a, hca, by linarith⟩
    | slow =>
      exfalso
      have ha_ge_s : s ≤ a := no_early_slow_completion_after_append M st.tap h0_lt st.task0
        τnew hmono h0_lt' st.aVal_comp st.aVal_lt (by linarith) (by linarith [st.aVal_nonneg]) hca
      rw [Machine.runtime_slow] at hfin
      have hslow0 : (tap'.tasks ⟨0, h0_lt'⟩).slow = (3 : ℝ) / 2 := by rw [htask0', initTask_slow]
      linarith
  have hne' : {a : ℝ | (M.schedule tap').CompletesOnAt ⟨0, h0_lt'⟩ .fast a}.Nonempty := by
    obtain ⟨b', hb'_comp, _⟩ := hex'; exact ⟨b', hb'_comp⟩
  let a' := sInf {a : ℝ | (M.schedule tap').CompletesOnAt ⟨0, h0_lt'⟩ .fast a}
  have ha'_comp : (M.schedule tap').CompletesOnAt ⟨0, h0_lt'⟩ .fast a' :=
    (M.schedule tap').completesOnAt_sInf ⟨0, h0_lt'⟩ .fast hne'
  have ha'_bdd : BddBelow {a : ℝ | (M.schedule tap').CompletesOnAt ⟨0, h0_lt'⟩ .fast a} :=
    ⟨0, fun a ha ↦ by
      have := (NeverCommittingSchedule.completesOnAt_iff.mp ha).1
      rw [htask0', initTask_arrival] at this; exact this⟩
  have ha'_ge_a : st.aVal ≤ a' :=
    fast_start_ge_after_append M st.tap h0_lt st.task0 τnew hmono h0_lt' st.aVal_inf st.aVal_comp
      (by linarith) ha'_comp
  have ha'_lt : a' < (5 : ℝ) / 4 := by
    obtain ⟨b', hb'_comp, hb'_fin⟩ := hex'
    have ha'_le_b' : a' ≤ b' := csInf_le ha'_bdd hb'_comp
    linarith
  have hinv' : s + Δ ≤ (3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ + Δ ∨
      ∃ (r : ℕ) (ar : ℝ), r < i + 1 ∧ ar ≤ a' ∧
        s + Δ = ar + δ + ((i + 1 - r : ℕ) : ℝ) * Δ ∧
        ∀ j : Fin tap'.n, r < j.1 → ar + δ ≤ (tap'.tasks j).arrival := by
    rcases max_choice ((3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ) (max st.Mval (st.aVal + δ)) with
        hs1 | hs2
    · exact Or.inl (by linarith)
    · rcases max_choice st.Mval (st.aVal + δ) with hm1 | hm2
      · have hs_eq_M : s = st.Mval := hs2.trans hm1
        rcases st.inv with hI | ⟨r, ar, hri, har_le, hMeq, hta⟩
        · left
          have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
        · right
          refine ⟨r, ar, Nat.lt_succ_of_lt hri, le_trans har_le ha'_ge_a, ?_, fun j hjr ↦ ?_⟩
          · have hsub : ((i + 1 - r : ℕ) : ℝ) = ((i - r : ℕ) : ℝ) + 1 := by
              have : i + 1 - r = (i - r) + 1 := by omega
              rw [this]; push_cast; ring
            rw [hsub]; linarith
          · by_cases hlt : j.1 < st.tap.n
            · rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hlt j.2]
              exact hta ⟨j.1, hlt⟩ hjr
            · have hlast : j = ⟨st.tap.n, hlast_lt'⟩ :=
                Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
              rw [hlast, tapAppend_tasks_last hmono hlast_lt']
              change ar + δ ≤ s
              have hnn : (0 : ℝ) ≤ ((i - r : ℕ) : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ.le
              linarith
      · have hs_eq_a : s = st.aVal + δ := hs2.trans hm2
        right
        refine ⟨i, st.aVal, Nat.lt_succ_self i, ha'_ge_a, ?_, fun j hjr ↦ ?_⟩
        · have hsub : i + 1 - i = 1 := by omega
          rw [hsub]; push_cast; linarith
        · have hlast : j = ⟨st.tap.n, hlast_lt'⟩ :=
            Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
          rw [hlast, tapAppend_tasks_last hmono hlast_lt']
          change st.aVal + δ ≤ s
          linarith
  exact
    { tap := tap'
      len_eq := hlen'
      task0 := htask0'
      small_fast := hsf'
      small_slow := fun j hj ↦ by
        by_cases hlt : j.1 < st.tap.n
        · rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hlt j.2]
          exact st.small_slow ⟨j.1, hlt⟩ hj
        · have hlast : j = ⟨st.tap.n, hlast_lt'⟩ :=
            Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
          rw [hlast, tapAppend_tasks_last hmono hlast_lt']; rfl
      small_arr_pos := fun j hj ↦ by
        by_cases hlt : j.1 < st.tap.n
        · rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hlt j.2]
          exact st.small_arr_pos ⟨j.1, hlt⟩ hj
        · have hlast : j = ⟨st.tap.n, hlast_lt'⟩ :=
            Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
          rw [hlast, tapAppend_tasks_last hmono hlast_lt']; exact hs_pos
      small_arr_lt := fun j hj ↦ by
        by_cases hlt : j.1 < st.tap.n
        · rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hlt j.2]
          exact st.small_arr_lt ⟨j.1, hlt⟩ hj
        · have hlast : j = ⟨st.tap.n, hlast_lt'⟩ :=
            Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
          rw [hlast, tapAppend_tasks_last hmono hlast_lt']; exact hs_lt
      gap_step := fun j₁ j₂ hj₁ h12 ↦ by
        by_cases hlt₂ : j₂.1 < st.tap.n
        · have hlt₁ : j₁.1 < st.tap.n := by omega
          rw [show j₁ = ⟨j₁.1, j₁.2⟩ from rfl, tapAppend_tasks_lt hmono hlt₁ j₁.2,
            show j₂ = ⟨j₂.1, j₂.2⟩ from rfl, tapAppend_tasks_lt hmono hlt₂ j₂.2]
          exact st.gap_step ⟨j₁.1, hlt₁⟩ ⟨j₂.1, hlt₂⟩ hj₁ h12
        · have hj₂last : j₂ = ⟨st.tap.n, hlast_lt'⟩ :=
            Fin.ext (by change j₂.1 = st.tap.n; have := j₂.2; omega)
          have hj₁eq : j₁.1 = i := by have := j₂.2; omega
          have hlt₁ : j₁.1 < st.tap.n := by omega
          rw [hj₂last, tapAppend_tasks_last hmono hlast_lt',
            show j₁ = ⟨j₁.1, j₁.2⟩ from rfl, tapAppend_tasks_lt hmono hlt₁ j₁.2]
          have hipos : 0 < i := by omega
          have hM := st.Mval_pos hipos
          have hj₁i : (⟨j₁.1, hlt₁⟩ : Fin st.tap.n) = ⟨i, by omega⟩ := Fin.ext hj₁eq
          rw [hj₁i]; change (st.tap.tasks ⟨i, by omega⟩).arrival + Δ ≤ s
          linarith
      small_load_lt := hload_next
      Mval := s + Δ
      Mval_zero := fun h ↦ (Nat.succ_ne_zero i h).elim
      Mval_pos := fun _ ↦ by
        have hlast : (⟨i + 1, by omega⟩ : Fin tap'.n) = ⟨st.tap.n, hlast_lt'⟩ :=
          Fin.ext (by change i + 1 = st.tap.n; omega)
        rw [hlast, tapAppend_tasks_last hmono hlast_lt']; rfl
      aVal := a'
      aVal_nonneg := le_trans st.aVal_nonneg ha'_ge_a
      aVal_lt := ha'_lt
      aVal_comp := ha'_comp
      aVal_inf := fun a ha ↦ csInf_le ha'_bdd ha
      inv := hinv' }

/-- Terminal contradiction: once `max (3/2 * (i + 1) * Δ) (max st.Mval (st.aVal + δ)) ≥ 3/4`,
appending `τ_L = (3/2 - u, 10, u)` with `u = max (3/4) (max st.Mval (st.aVal + δ))` contradicts
`(3/2 - ε)`-competitiveness of `M`. -/
private lemma terminal_contradiction (M : NeverCommittingScheduler) {ε Δ δ : ℝ}
    (_hε : 0 < ε) (hΔ : 0 < Δ) (hΔ20 : Δ ≤ (1 : ℝ) / 20)
    (hΔ_eps : 2 * Δ < ε) (hδ : 0 < δ) (hδ_lt : δ < (1 : ℝ) / 4)
    (hcomp : M.IsCompetitive ((3 : ℝ) / 2 - ε))
    {i : ℕ} (st : AdvState M Δ δ i)
    (hstop : (3 : ℝ) / 4 ≤
      max ((3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ) (max st.Mval (st.aVal + δ))) : False := by
  classical
  have hlen := st.len_eq
  set u := max ((3 : ℝ) / 4) (max st.Mval (st.aVal + δ))
  have hu_ge_34 : (3 : ℝ) / 4 ≤ u := le_max_left _ _
  have hu_ge_M : st.Mval ≤ u := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu_ge_a : st.aVal + δ ≤ u := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_lt : st.Mval < (3 : ℝ) / 4 + Δ := advState_Mval_lt hΔ st
  have hu_lt_32 : u < (3 : ℝ) / 2 :=
    max_lt (by norm_num) (max_lt (by linarith) (by linarith [st.aVal_lt]))
  have hu_lt_a1 : u < st.aVal + 1 :=
    max_lt (by linarith [st.aVal_nonneg])
      (max_lt (by linarith [st.aVal_nonneg]) (by linarith))
  let τL : Task := forcedFastTask ((3 : ℝ) / 2 - u) u (by linarith) (by linarith) (by linarith)
  have hτL_arr : τL.arrival = u := rfl
  have hmono : ∀ j : Fin st.tap.n, (st.tap.tasks j).arrival ≤ τL.arrival := fun j ↦
    le_trans (advState_arr_le_Mval hΔ st j) hu_ge_M
  let tapL := tapAppend st.tap τL hmono
  have htapL_n : tapL.n = st.tap.n + 1 := tapAppend_n st.tap τL hmono
  have hlenL : tapL.n = i + 2 := by omega
  have h0_lt : 0 < st.tap.n := by omega
  have h0_ltL : 0 < tapL.n := by omega
  have hlast_ltL : st.tap.n < tapL.n := by omega
  let z : Fin tapL.n := ⟨0, h0_ltL⟩
  let last : Fin tapL.n := ⟨st.tap.n, hlast_ltL⟩
  have hzl : z ≠ last := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z, last] at this; omega
  have htask0L : tapL.tasks z = initTask := by
    rw [show z = ⟨0, h0_ltL⟩ from rfl, tapAppend_tasks_lt hmono h0_lt h0_ltL, st.task0]
  have htaskLastL : tapL.tasks last = τL :=
    tapAppend_tasks_last hmono hlast_ltL
  have hoptL : optMakespan tapL ≤ (3 : ℝ) / 2 := by
    let F := Finset.univ.erase z
    have h1 : optMakespan tapL ≤ assignmentMakespan tapL Finset.univ F :=
      optMakespan_le_assignmentMakespan tapL F
    rw [assignmentMakespan_eq] at h1
    refine le_trans h1 (max_le ?_ ?_)
    · rw [slowMakespan_le_iff (by norm_num)]
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_erase] at hj
      have hjz : j = z := by by_contra hne; exact hj.2 ⟨hne, Finset.mem_univ j⟩
      rw [hjz, htask0L, Task.largeness_eq, initTask_slow, initTask_arrival]; norm_num
    · rw [fastMakespan_le_iff (by norm_num)]
      intro j hjF
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦
        (Finset.mem_erase.mp hjF).1 (Fin.ext h0)
      let U := F.filter fun x ↦ (tapL.tasks j).arrival ≤ (tapL.tasks x).arrival
      have hU_def : (F.filter fun j_1 ↦ (tapL.tasks j).arrival ≤ (tapL.tasks j_1).arrival) = U := by
        ext x; simp [U]
      rw [hU_def]
      by_cases hlt : j.1 < st.tap.n
      · let Mid := Finset.univ.filter fun x : Fin tapL.n ↦ j.1 ≤ x.1 ∧ x.1 < st.tap.n
        have hU_sub : U ⊆ insert last Mid := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxF, hxarr⟩
          by_cases hxl : x.1 < st.tap.n
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxl⟩)
            by_contra hlt_x
            push Not at hlt_x
            have hxpos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦
              (Finset.mem_erase.mp hxF).1 (Fin.ext h0)
            have htel := advState_telescope st (j.1 - x.1) x.1 hxl hxpos (by omega)
            have hxeq : (⟨x.1 + (j.1 - x.1), by omega⟩ : Fin st.tap.n) = ⟨j.1, hlt⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hxeq] at htel
            have hax := congrArg Task.arrival (tapAppend_tasks_lt hmono hxl x.2)
            have haj := congrArg Task.arrival (tapAppend_tasks_lt hmono hlt j.2)
            rw [hax, haj] at hxarr
            have hpos_d : (0 : ℝ) < ((j.1 - x.1 : ℕ) : ℝ) * Δ :=
              mul_pos (Nat.cast_pos.mpr (by omega)) hΔ
            linarith
          · have hxeq : x = last := Fin.ext (by change x.1 = st.tap.n; have := x.2; omega)
            rw [hxeq]; exact Finset.mem_insert_self _ _
        have hnot_in : last ∉ Mid := fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2.2
        have hMid_load : tapL.fastLoad Mid = ((i + 1 - j.1 : ℕ) : ℝ) * Δ := by
          rw [TAP.fastLoad_eq_sum]
          have hcongr : ∑ x ∈ Mid, (tapL.tasks x).fast = ∑ _x ∈ Mid, Δ := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxl := (Finset.mem_filter.mp hx).2.2
            have hxj := (Finset.mem_filter.mp hx).2.1
            have hxpos : 0 < x.1 := by omega
            have hxf := congrArg Task.fast (tapAppend_tasks_lt hmono hxl x.2)
            rw [hxf]
            exact st.small_fast ⟨x.1, hxl⟩ hxpos
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          have hcard : Mid.card = i + 1 - j.1 := by
            have hbij : Mid.card = (Finset.Ico j.1 st.tap.n).card := by
              refine Finset.card_bij (fun x _ ↦ x.1)
                (fun x hx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun n hn ↦ ⟨⟨n, by have := (Finset.mem_Ico.mp hn).2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩)
            rw [hbij, Nat.card_Ico, hlen]
          rw [hcard]
        have hU_load : tapL.fastLoad U ≤ ((3 : ℝ) / 2 - u) + ((i + 1 - j.1 : ℕ) : ℝ) * Δ := by
          have h1 := tapL.fastLoad_mono hU_sub
          have h2 : tapL.fastLoad (insert last Mid) =
              (tapL.tasks last).fast + tapL.fastLoad Mid := by
            rw [TAP.fastLoad_eq_sum, TAP.fastLoad_eq_sum, Finset.sum_insert hnot_in]
          rw [h2, htaskLastL, hMid_load] at h1
          exact h1
        have htel := advState_telescope st (i - j.1) j.1 hlt hjpos (by omega)
        have hipos : 0 < i := by omega
        have hjeq : (⟨j.1 + (i - j.1), by omega⟩ : Fin st.tap.n) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hjeq] at htel
        have hM := st.Mval_pos hipos
        have hj_arr : (tapL.tasks j).arrival = (st.tap.tasks ⟨j.1, hlt⟩).arrival :=
          congrArg Task.arrival (tapAppend_tasks_lt hmono hlt j.2)
        have hcast : ((i + 1 - j.1 : ℕ) : ℝ) = ((i - j.1 : ℕ) : ℝ) + 1 := by
          have : i + 1 - j.1 = (i - j.1) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hj_arr]; rw [hcast] at hU_load
        linarith
      · have hj_last : j = last := Fin.ext (by change j.1 = st.tap.n; have := j.2; omega)
        have hU_eq : U = {last} := by
          ext x
          rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxF, hxarr⟩
            by_contra hne
            have hxl : x.1 < st.tap.n := by
              have := x.2
              have hval : x.1 ≠ st.tap.n :=
                fun h ↦ hne (Fin.ext (by change x.1 = st.tap.n; exact h))
              omega
            have hxpos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦
              (Finset.mem_erase.mp hxF).1 (Fin.ext h0)
            have hax := congrArg Task.arrival (tapAppend_tasks_lt hmono hxl x.2)
            rw [hj_last, htaskLastL, hax] at hxarr
            have := st.small_arr_lt ⟨x.1, hxl⟩ hxpos
            change u ≤ (st.tap.tasks ⟨x.1, hxl⟩).arrival at hxarr
            linarith
          · rintro rfl; rw [← hj_last]; exact ⟨hjF, le_rfl⟩
        rw [hU_eq, TAP.fastLoad_singleton, hj_last, htaskLastL]
        change u + ((3 : ℝ) / 2 - u) ≤ (3 : ℝ) / 2
        linarith
  have hcompL := NeverCommittingScheduler.isCompetitive_iff.mp hcomp tapL
  have hmk_le : (M.schedule tapL).makespan ≤ ((3 : ℝ) / 2 - ε) * ((3 : ℝ) / 2) := by
    by_cases hc_nn : 0 ≤ (3 : ℝ) / 2 - ε
    · exact le_trans hcompL (mul_le_mul_of_nonneg_left hoptL hc_nn)
    · exfalso
      have hmk_nn := (M.schedule tapL).makespan_nonneg
      have hopt_pos : 0 < optMakespan tapL := optMakespan_pos (TAP.nonempty_iff.mpr h0_ltL)
      nlinarith
  have hmk_lt_94 : (M.schedule tapL).makespan < (9 : ℝ) / 4 := by linarith
  -- Every task in `tapL` must complete on `.fast` before `makespan`.
  have hall_fast : ∀ j : Fin tapL.n, ∃ b : ℝ,
      (M.schedule tapL).CompletesOnAt j .fast b ∧
      b + (tapL.tasks j).fast ≤ (M.schedule tapL).makespan := by
    intro j
    obtain ⟨m, b, hcb, hfin⟩ :=
      (M.schedule tapL).exists_completesOnAt_le_taskCompletionTime j
    have hmk := (M.schedule tapL).taskCompletionTime_le_makespan j
    cases m with
    | fast => rw [Machine.runtime_fast] at hfin; exact ⟨b, hcb, le_trans hfin hmk⟩
    | slow =>
      exfalso
      rw [Machine.runtime_slow] at hfin
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = z := Fin.ext hj0
        rw [hj_eq] at hcb hfin hmk
        have hb_ge_u : u ≤ b := no_early_slow_completion_after_append M st.tap h0_lt st.task0
          τL hmono h0_ltL st.aVal_comp st.aVal_lt (by linarith) hu_lt_a1 hcb
        have hslow0 : (tapL.tasks z).slow = (3 : ℝ) / 2 := by rw [htask0L, initTask_slow]
        linarith
      · have hb0 : 0 ≤ b := le_trans (tapL.tasks j).arrival_nonneg
          (NeverCommittingSchedule.completesOnAt_iff.mp hcb).1
        have hslow10 : (tapL.tasks j).slow = 10 := by
          by_cases hlt : j.1 < st.tap.n
          · rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hlt j.2]
            exact st.small_slow ⟨j.1, hlt⟩ (Nat.pos_of_ne_zero hj0)
          · have hlast : j = last := Fin.ext (by have := j.2; dsimp only [last]; omega)
            rw [hlast, htaskLastL]; rfl
        linarith
  choose start hcomp_f hfin_f using hall_fast
  have hstart0_ge : st.aVal ≤ start z :=
    fast_start_ge_after_append M st.tap h0_lt st.task0 τL hmono h0_ltL st.aVal_inf st.aVal_comp
      (by linarith) (hcomp_f z)
  have hstart_arr : ∀ j : Fin tapL.n, (tapL.tasks j).arrival ≤ start j := fun j ↦
    (NeverCommittingSchedule.completesOnAt_iff.mp (hcomp_f j)).1
  have hall_load_L : tapL.fastLoad Finset.univ = 1 + (i : ℝ) * Δ + ((3 : ℝ) / 2 - u) := by
    have h1 := tapL.fastLoad_add_erase (Finset.mem_univ z)
    have h2 := tapL.fastLoad_add_erase (Finset.mem_erase.mpr ⟨hzl.symm, Finset.mem_univ last⟩)
    have hz_f : (tapL.tasks z).fast = 1 := by rw [htask0L, initTask_fast]
    have hl_f : (tapL.tasks last).fast = (3 : ℝ) / 2 - u := by rw [htaskLastL]; rfl
    let Rest := (Finset.univ.erase z).erase last
    have hRest : tapL.fastLoad Rest = (i : ℝ) * Δ := by
      rw [TAP.fastLoad_eq_sum]
      have hcongr : ∑ x ∈ Rest, (tapL.tasks x).fast = ∑ _x ∈ Rest, Δ := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        have hlt : x.1 < st.tap.n := by
          have := x.2
          have hne : x.1 ≠ st.tap.n := fun h ↦ hx1.1 (Fin.ext (by dsimp only [last]; exact h))
          omega
        have hpos : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ hx2.1 (Fin.ext h)
        rw [show x = ⟨x.1, x.2⟩ from rfl, tapAppend_tasks_lt hmono hlt x.2]
        exact st.small_fast ⟨x.1, hlt⟩ hpos
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : Rest.card = i := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzl.symm, Finset.mem_univ last⟩),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin, hlenL]
        omega
      rw [hcard]
    linarith
  -- Case split on whether `max st.Mval (st.aVal + δ) < 3/4`
  by_cases hmax : max st.Mval (st.aVal + δ) < (3 : ℝ) / 4
  · -- Case 4: `u = 3/4`, so `3/2 * (i + 1) * Δ ≥ 3/4`
    have hu1 : u = (3 : ℝ) / 4 := max_eq_left hmax.le
    have h32 : (3 : ℝ) / 4 ≤ (3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ := by
      rcases le_max_iff.mp hstop with h | h
      · exact h
      · linarith
    have hlb := fast_subset_makespan_lb (M.schedule tapL) Finset.univ ⟨z, Finset.mem_univ z⟩ start 0
      (fun j _ ↦ hcomp_f j) (fun j _ ↦ hfin_f j)
      (fun j _ ↦ le_trans (tapL.tasks j).arrival_nonneg (hstart_arr j))
    rw [hall_load_L, hu1] at hlb
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h32
    linarith
  · push Not at hmax
    have hu2 : u = max st.Mval (st.aVal + δ) := max_eq_right hmax
    rcases max_choice st.Mval (st.aVal + δ) with hm1 | hm2
    · -- `u = st.Mval`
      have hu_eq_M : u = st.Mval := hu2.trans hm1
      rcases st.inv with hI | ⟨r, ar, hri, har_le, hMeq, hta⟩
      · -- Case 3: `u = M_i` and (I) holds
        have hlb := fast_subset_makespan_lb (M.schedule tapL) Finset.univ ⟨z, Finset.mem_univ z⟩
          start 0 (fun j _ ↦ hcomp_f j) (fun j _ ↦ hfin_f j)
          (fun j _ ↦ le_trans (tapL.tasks j).arrival_nonneg (hstart_arr j))
        rw [hall_load_L] at hlb
        linarith
      · -- Case 2: `u = M_i` and (II) holds at `r < i`
        let Tail := Finset.univ.filter fun x : Fin tapL.n ↦ r < x.1 ∧ x.1 < st.tap.n
        let J := insert z (insert last Tail)
        have hlb := fast_subset_makespan_lb (M.schedule tapL) J ⟨z, Finset.mem_insert_self _ _⟩
          start ar (fun j _ ↦ hcomp_f j) (fun j _ ↦ hfin_f j) fun j hj ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hj1
            · exact le_trans har_le hstart0_ge
            · rcases Finset.mem_insert.mp hj1 with rfl | hj2
              · have h1 := hstart_arr last
                rw [htaskLastL] at h1
                change u ≤ start last at h1
                have hnn : (0 : ℝ) ≤ ((i - r : ℕ) : ℝ) * Δ :=
                  mul_nonneg (Nat.cast_nonneg _) hΔ.le
                linarith
              · have hxr := (Finset.mem_filter.mp hj2).2.1
                have hxl := (Finset.mem_filter.mp hj2).2.2
                have h1 := hstart_arr j
                rw [show j = ⟨j.1, j.2⟩ from rfl, tapAppend_tasks_lt hmono hxl j.2] at h1
                linarith [hta ⟨j.1, hxl⟩ hxr]
        have hz_not : z ∉ insert last Tail := by
          intro hm
          rcases Finset.mem_insert.mp hm with h | h
          · exact hzl h
          · have := (Finset.mem_filter.mp h).2.1; dsimp only [z] at this; omega
        have hl_not : last ∉ Tail := fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2.2
        have hTail_load : tapL.fastLoad Tail = ((i - r : ℕ) : ℝ) * Δ := by
          rw [TAP.fastLoad_eq_sum]
          have hcongr : ∑ x ∈ Tail, (tapL.tasks x).fast = ∑ _x ∈ Tail, Δ := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxr := (Finset.mem_filter.mp hx).2.1
            have hxl := (Finset.mem_filter.mp hx).2.2
            have hxpos : 0 < x.1 := by omega
            have hxf := congrArg Task.fast (tapAppend_tasks_lt hmono hxl x.2)
            rw [hxf]
            exact st.small_fast ⟨x.1, hxl⟩ hxpos
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          have hcard : Tail.card = i - r := by
            have hbij : Tail.card = (Finset.Ico (r + 1) st.tap.n).card := by
              refine Finset.card_bij (fun x _ ↦ x.1)
                (fun x hx ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2.1,
                  (Finset.mem_filter.mp hx).2.2⟩)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun n hn ↦ ⟨⟨n, by have := (Finset.mem_Ico.mp hn).2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1,
                    (Finset.mem_Ico.mp hn).2⟩, rfl⟩)
            rw [hbij, Nat.card_Ico, hlen]; omega
          rw [hcard]
        have hJ_load : tapL.fastLoad J = 1 + ((3 : ℝ) / 2 - u) + ((i - r : ℕ) : ℝ) * Δ := by
          rw [TAP.fastLoad_eq_sum, Finset.sum_insert hz_not, Finset.sum_insert hl_not,
            ← TAP.fastLoad_eq_sum, hTail_load]
          have hzf : (tapL.tasks z).fast = 1 := by rw [htask0L, initTask_fast]
          have hlf : (tapL.tasks last).fast = (3 : ℝ) / 2 - u := by rw [htaskLastL]; rfl
          linarith
        linarith
    · -- Case 1: `u = st.aVal + δ`
      have hu_eq_a : u = st.aVal + δ := hu2.trans hm2
      let J : Finset (Fin tapL.n) := {z, last}
      have hlb := fast_subset_makespan_lb (M.schedule tapL) J ⟨z, Finset.mem_insert_self _ _⟩
        start st.aVal (fun j _ ↦ hcomp_f j) (fun j _ ↦ hfin_f j) fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hj1
          · exact hstart0_ge
          · rw [Finset.mem_singleton.mp hj1]
            have h1 := hstart_arr last
            rw [htaskLastL] at h1
            change u ≤ start last at h1
            linarith
      have hJ_load : tapL.fastLoad J = 1 + ((3 : ℝ) / 2 - u) := by
        rw [TAP.fastLoad_eq_sum, Finset.sum_pair hzl]
        have hzf : (tapL.tasks z).fast = 1 := by rw [htask0L, initTask_fast]
        have hlf : (tapL.tasks last).fast = (3 : ℝ) / 2 - u := by rw [htaskLastL]; rfl
        linarith
      linarith

/-- Loop driver for the adaptive adversary: starting from `AdvState M Δ δ i` with fuel `fuel`,
either step to `i + 1` or reach the terminal contradiction. -/
private lemma adversary_loop (M : NeverCommittingScheduler) {ε Δ δ : ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hΔ20 : Δ ≤ (1 : ℝ) / 20)
    (hΔ_eps : 2 * Δ < ε) (hδ : 0 < δ) (hδ_lt : δ < (1 : ℝ) / 4)
    (hcomp : M.IsCompetitive ((3 : ℝ) / 2 - ε)) :
    ∀ (fuel i : ℕ), AdvState M Δ δ i →
      (3 : ℝ) / 4 ≤ (3 : ℝ) / 2 * ((i + fuel + 1 : ℕ) : ℝ) * Δ → False
  | 0, i, st, hfuel => by
    apply terminal_contradiction M hε hΔ hΔ20 hΔ_eps hδ hδ_lt hcomp st
    exact le_trans (by simpa using hfuel) (le_max_left _ _)
  | fuel + 1, i, st, hfuel => by
    by_cases hstop : (3 : ℝ) / 4 ≤
        max ((3 : ℝ) / 2 * ((i + 1 : ℕ) : ℝ) * Δ) (max st.Mval (st.aVal + δ))
    · exact terminal_contradiction M hε hΔ hΔ20 hΔ_eps hδ hδ_lt hcomp st hstop
    · push Not at hstop
      exact adversary_loop M hε hΔ hΔ20 hΔ_eps hδ hδ_lt hcomp fuel (i + 1)
        (stepAdvState M hε hΔ hΔ20 hδ hcomp st hstop)
        (by
          have hnat : i + 1 + fuel + 1 = i + (fuel + 1) + 1 := by omega
          rw [hnat]; exact hfuel)

/-- **Theorem 2** (`main.tex:757-759`): No online never-committing scheduler `M` can achieve a
competitive ratio of `3 / 2 - ε` for any `ε > 0`. -/
theorem neverCommitting_not_isCompetitive (M : NeverCommittingScheduler) {ε : ℝ} (hε : 0 < ε) :
    ¬ M.IsCompetitive ((3 : ℝ) / 2 - ε) := by
  intro hcomp
  obtain ⟨k, hk⟩ := exists_nat_gt (max (20 : ℝ) (2 / ε))
  have hk20 : (20 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_eps : 2 / ε < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set Δ : ℝ := 1 / (k : ℝ)
  set δ : ℝ := Δ / 10
  have hΔ : 0 < Δ := by positivity
  have hΔ20 : Δ ≤ (1 : ℝ) / 20 := by
    dsimp only [Δ]
    exact one_div_le_one_div_of_le (by norm_num) hk20.le
  have hΔ_eps : 2 * Δ < ε := by
    dsimp only [Δ]
    have h1 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_eps
    have h2 : 2 * (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
    rw [h2, div_lt_iff₀ hk_pos]
    linarith
  have hδ : 0 < δ := by positivity
  have hδ_lt : δ < (1 : ℝ) / 4 := by dsimp only [δ]; linarith
  have hfuel : (3 : ℝ) / 4 ≤ (3 : ℝ) / 2 * ((0 + k + 1 : ℕ) : ℝ) * Δ := by
    dsimp only [Δ]
    have h1 : ((0 + k + 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 + 1 / (k : ℝ) := by
      push_cast; rw [zero_add]; field_simp
    have h2 : (3 : ℝ) / 2 * ((0 + k + 1 : ℕ) : ℝ) * (1 / (k : ℝ)) =
        (3 : ℝ) / 2 * (((0 + k + 1 : ℕ) : ℝ) * (1 / (k : ℝ))) := by ring
    rw [h2, h1]
    have : 0 < 1 / (k : ℝ) := by positivity
    linarith
  exact adversary_loop M hε hΔ hΔ20 hΔ_eps hδ hδ_lt hcomp k 0
    (initAdvState M hε hΔ hcomp) hfuel

end Papers.arxiv_2602_22108
