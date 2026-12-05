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

import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free and Busy Interval Structure on the Fast Machine

This module establishes the structural properties of closed free intervals and continuous
busy intervals for an arbitrary `EventuallyCommittingSchedule`, formalizing the "last time a
machine is free" and "stuck task" notions of Sections 2.1 and 3.3 of
John Jeang and Vladimir Podolskii, *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow
Machines Setting* (`arXiv:2602.22108`).

## Main results

- `le_add_fastLoad_of_busy_on`: continuous fast-machine execution on `(L, B)` bounds `B ≤ L + Σ_X`.
- `fastMakespan_le_add_fastLoad_of_no_free_after`: no free time in `(M, H_f)` bounds `H_f`.
- `exists_last_fastFree`: existence and full characterization of the last free time `t_max < H_f`.
- `exists_stuck_task_of_no_late_fastFree`: existence and continuous-execution bound for the
  stuck task `τ_u` running at `t₀` when there are no free times in `[t₀, H_f)`.
-/

public section

namespace Papers.arxiv_2602_22108

/-- If `S`'s fast machine is busy throughout `(L, B)` using tasks in `X ⊆ S.fastTasks` that all
finish by `B`, then `B ≤ L + T.fastLoad X`. -/
theorem le_add_fastLoad_of_busy_on {T : TAP} (S : EventuallyCommittingSchedule T)
    (X : Finset (Fin T.n)) (L B : ℝ) (hLB : L ≤ B)
    (hXsub : X ⊆ S.fastTasks)
    (hXfin : ∀ i ∈ X, S.finishTime i ≤ B)
    (hbusy : ∀ r, L < r → r < B → ∃ i ∈ X, S.start i ≤ r ∧ r ≤ S.finishTime i) :
    B ≤ L + T.fastLoad X := by
  classical
  induction X using Finset.strongInduction generalizing L with
  | H X ih =>
    rcases eq_or_lt_of_le hLB with rfl | hlt
    · linarith [T.fastLoad_nonneg X]
    · let Y := X.filter fun i ↦ S.start i ≤ L ∧ L < S.finishTime i
      have hY : Y.Nonempty := by
        by_contra hYemp
        have hYeq : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYemp
        let Z := X.filter fun i ↦ L < S.start i
        by_cases hZ : Z.Nonempty
        · obtain ⟨m, hmZ, hmmin⟩ := Finset.exists_min_image Z S.start hZ
          have hLm : L < S.start m := (Finset.mem_filter.mp hmZ).2
          set r := (L + min (S.start m) B) / 2
          have hmin_gt : L < min (S.start m) B := lt_min hLm hlt
          have hr1 : L < r := by dsimp only [r]; linarith
          have hr2 : r < B := by dsimp only [r]; linarith [min_le_right (S.start m) B]
          have hr3 : r < S.start m := by dsimp only [r]; linarith [min_le_left (S.start m) B]
          obtain ⟨i, hiX, hist, hifin⟩ := hbusy r hr1 hr2
          by_cases hsi : L < S.start i
          · have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨hiX, hsi⟩
            linarith [hmmin i hiZ]
          · have hiY : i ∈ Y :=
              Finset.mem_filter.mpr ⟨hiX, not_lt.mp hsi, lt_of_lt_of_le hr1 hifin⟩
            rw [hYeq] at hiY
            exact Finset.notMem_empty _ hiY
        · set r := (L + B) / 2
          obtain ⟨i, hiX, hist, hifin⟩ := hbusy r (by dsimp only [r]; linarith)
            (by dsimp only [r]; linarith)
          by_cases hsi : L < S.start i
          · exact hZ ⟨i, Finset.mem_filter.mpr ⟨hiX, hsi⟩⟩
          · have hiY : i ∈ Y := Finset.mem_filter.mpr
              ⟨hiX, not_lt.mp hsi, lt_of_lt_of_le (by dsimp only [r]; linarith) hifin⟩
            rw [hYeq] at hiY
            exact Finset.notMem_empty _ hiY
      obtain ⟨i₀, hi₀Y⟩ := hY
      have hi₀X : i₀ ∈ X := (Finset.mem_filter.mp hi₀Y).1
      have hst₀ : S.start i₀ ≤ L := (Finset.mem_filter.mp hi₀Y).2.1
      have hfin₀ : S.finishTime i₀ ≤ B := hXfin i₀ hi₀X
      have hfi₀ : S.machine i₀ = .fast := S.mem_fastTasks.mp (hXsub hi₀X)
      have hfin_eq : S.finishTime i₀ = S.start i₀ + (T.tasks i₀).fast := S.finishTime_fast hfi₀
      have hrec := ih (X.erase i₀) (Finset.erase_ssubset hi₀X) (S.finishTime i₀) hfin₀
        (Finset.Subset.trans (Finset.erase_subset _ _) hXsub)
        (fun i hi ↦ hXfin i (Finset.mem_of_mem_erase hi))
        (fun r hr1 hr2 ↦ by
          obtain ⟨i, hiX, hist, hifin⟩ := hbusy r
            (lt_trans (Finset.mem_filter.mp hi₀Y).2.2 hr1) hr2
          have hne : i ≠ i₀ := by
            rintro rfl
            linarith
          exact ⟨i, Finset.mem_erase.mpr ⟨hne, hiX⟩, hist, hifin⟩)
      have hload : (T.tasks i₀).fast + T.fastLoad (X.erase i₀) = T.fastLoad X :=
        T.fastLoad_add_erase hi₀X
      linarith

/-- If `S`'s fast machine is never free on `(M, S.fastMakespan)`, then `S.fastMakespan` is at most
`M` plus the total fast runtime of fast tasks finishing strictly after `M`. -/
theorem fastMakespan_le_add_fastLoad_of_no_free_after {T : TAP}
    (S : EventuallyCommittingSchedule T) {M : ℝ} (hM0 : 0 ≤ M) (hMH : M ≤ S.fastMakespan)
    (hnofree : ∀ t, M < t → t < S.fastMakespan → ¬ S.fastFree t) :
    S.fastMakespan ≤
      M + T.fastLoad (by classical exact S.fastTasks.filter fun i ↦ M < S.finishTime i) := by
  classical
  let X := S.fastTasks.filter fun i ↦ M < S.finishTime i
  apply le_add_fastLoad_of_busy_on S X M S.fastMakespan hMH (Finset.filter_subset _ _)
  · intro i hi
    exact S.finishTime_le_fastMakespan (S.mem_fastTasks.mp (Finset.mem_filter.mp hi).1)
  · intro r hr1 hr2
    have hbusy : S.fastBusy r := by
      by_contra hnb
      exact hnofree r hr1 hr2 (S.fastFree_iff.mpr (subset_closure ⟨le_trans hM0 hr1.le, hnb⟩))
    obtain ⟨i, hmi, hist, hifin⟩ := S.fastBusy_iff.mp hbusy
    have hfeq : S.finishTime i = S.start i + (T.tasks i).fast := S.finishTime_fast hmi
    have hiX : i ∈ X := Finset.mem_filter.mpr ⟨S.mem_fastTasks.mpr hmi, by linarith⟩
    exact ⟨i, hiX, hist, hfeq.symm ▸ hifin⟩

/-- If there is some time strictly before `S.fastMakespan` where `S`'s fast machine is free, then
there is a unique last such time `t_max < S.fastMakespan`, preceded by a strictly idle open
interval `(u, t_max)` with `0 ≤ u < t_max`, and followed by continuous fast-machine execution on
`(t_max, S.fastMakespan)`. -/
theorem exists_last_fastFree {T : TAP} (S : EventuallyCommittingSchedule T)
    (hex : ∃ t < S.fastMakespan, S.fastFree t) :
    ∃ t_max : ℝ, S.fastFree t_max ∧ t_max < S.fastMakespan ∧
      (∀ t < S.fastMakespan, S.fastFree t → t ≤ t_max) ∧
      (∃ u, 0 ≤ u ∧ u < t_max ∧ ∀ r, u < r → r < t_max → ¬ S.fastBusy r) ∧
      (∀ i, S.machine i = .fast → S.finishTime i ≤ t_max ∨ t_max ≤ S.start i) ∧
      S.fastMakespan ≤ t_max +
        T.fastLoad (by classical exact S.fastTasks.filter fun i ↦ t_max ≤ S.start i) := by
  classical
  let gapEnds : Finset ℝ := (S.fastTasks.image S.start).filter fun a ↦
    a < S.fastMakespan ∧ ∃ u, 0 ≤ u ∧ u < a ∧ ∀ r, u < r → r < a → ¬ S.fastBusy r
  have hfind : ∀ r₀, 0 ≤ r₀ → r₀ < S.fastMakespan → ¬ S.fastBusy r₀ →
      ∃ a ∈ gapEnds, r₀ < a := by
    intro r₀ hr₀0 hr₀H hnb
    have hFT_ne : S.fastTasks.Nonempty := by
      by_contra hne
      have h0 : S.fastMakespan = 0 :=
        S.fastMakespan_eq_zero_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
      linarith
    obtain ⟨i_last, hi_last, hlast_eq⟩ := S.exists_mem_fastTasks_eq_fastMakespan hFT_ne
    have hmi_last : S.machine i_last = .fast := S.mem_fastTasks.mp hi_last
    have hst_gt : r₀ < S.start i_last := by
      by_contra hle
      push Not at hle
      apply hnb
      rw [S.fastBusy_iff]
      refine ⟨i_last, hmi_last, hle, ?_⟩
      have hfeq := S.finishTime_fast hmi_last
      linarith
    let after := S.fastTasks.filter fun i ↦ r₀ < S.start i
    have hafter_ne : after.Nonempty := ⟨i_last, Finset.mem_filter.mpr ⟨hi_last, hst_gt⟩⟩
    obtain ⟨m, hmA, hmmin⟩ := Finset.exists_min_image after S.start hafter_ne
    have hmFT : m ∈ S.fastTasks := (Finset.mem_filter.mp hmA).1
    have hrm : r₀ < S.start m := (Finset.mem_filter.mp hmA).2
    have hmH : S.start m < S.fastMakespan := by
      have hmm : S.machine m = .fast := S.mem_fastTasks.mp hmFT
      have hfin := S.finishTime_le_fastMakespan hmm
      rw [S.finishTime_fast hmm] at hfin
      linarith [(T.tasks m).fast_pos]
    have hgap : ∀ r, r₀ < r → r < S.start m → ¬ S.fastBusy r := by
      intro r hr1 hr2 hbr
      obtain ⟨j, hmj, hjs, hjf⟩ := S.fastBusy_iff.mp hbr
      by_cases hjgt : r₀ < S.start j
      · have hjA : j ∈ after := Finset.mem_filter.mpr ⟨S.mem_fastTasks.mpr hmj, hjgt⟩
        linarith [hmmin j hjA]
      · exact hnb (S.fastBusy_iff.mpr ⟨j, hmj, not_lt.mp hjgt, le_trans hr1.le hjf⟩)
    refine ⟨S.start m, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hmFT, hmH, r₀, hr₀0, hrm, hgap⟩, hrm⟩
  have hge_ne : gapEnds.Nonempty := by
    obtain ⟨t, htH, htfree⟩ := hex
    rw [S.fastFree_iff, Metric.mem_closure_iff] at htfree
    obtain ⟨r₀, ⟨hr₀0, hnb⟩, hdist⟩ := htfree (S.fastMakespan - t) (sub_pos.mpr htH)
    rw [Real.dist_eq] at hdist
    have hr₀H : r₀ < S.fastMakespan := by
      have := (abs_lt.mp hdist).1
      linarith
    obtain ⟨a, ha, _⟩ := hfind r₀ hr₀0 hr₀H hnb
    exact ⟨a, ha⟩
  set t_max := gapEnds.max' hge_ne
  have htmax_mem : t_max ∈ gapEnds := Finset.max'_mem gapEnds hge_ne
  have htmax_H : t_max < S.fastMakespan := (Finset.mem_filter.mp htmax_mem).2.1
  obtain ⟨u, hu0, hut, hgap⟩ := (Finset.mem_filter.mp htmax_mem).2.2
  have htmax_free : S.fastFree t_max := by
    rw [S.fastFree_iff, Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε / 2) ((t_max - u) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨t_max - δ, ⟨by have : δ ≤ (t_max - u) / 2 := min_le_right _ _; linarith,
      hgap (t_max - δ) (by have : δ ≤ (t_max - u) / 2 := min_le_right _ _; linarith)
        (by linarith)⟩, ?_⟩
    rw [Real.dist_eq]
    have h1 : δ ≤ ε / 2 := min_le_left _ _
    rw [show t_max - (t_max - δ) = δ by ring, abs_of_pos hδ]
    linarith
  have hbusy_after : ∀ r, t_max < r → r < S.fastMakespan → S.fastBusy r := by
    intro r hr1 hr2
    by_contra hnb
    obtain ⟨a, ha, hra⟩ := hfind r (by linarith) hr2 hnb
    have hale : a ≤ t_max := Finset.le_max' gapEnds a ha
    linarith
  have hnofree_after : ∀ t, t_max < t → t < S.fastMakespan → ¬ S.fastFree t := by
    intro t ht1 ht2 htfree
    rw [S.fastFree_iff, Metric.mem_closure_iff] at htfree
    let ε := min (t - t_max) (S.fastMakespan - t)
    have hε : 0 < ε := lt_min (sub_pos.mpr ht1) (sub_pos.mpr ht2)
    obtain ⟨r, ⟨_, hnb⟩, hdist⟩ := htfree ε hε
    rw [Real.dist_eq, abs_lt] at hdist
    have h1 : ε ≤ t - t_max := min_le_left _ _
    have h2 : ε ≤ S.fastMakespan - t := min_le_right _ _
    exact hnb (hbusy_after r (by linarith) (by linarith))
  have hmax_prop : ∀ t < S.fastMakespan, S.fastFree t → t ≤ t_max := by
    intro t htH htfree
    by_contra hgt
    exact hnofree_after t (lt_of_not_ge hgt) htH htfree
  have hnostraddle : ∀ i, S.machine i = .fast → S.finishTime i ≤ t_max ∨ t_max ≤ S.start i := by
    intro i hmi
    by_contra hnot
    push Not at hnot
    have hfeq := S.finishTime_fast hmi
    set r := (max u (S.start i) + t_max) / 2
    have hlt : max u (S.start i) < t_max := max_lt hut hnot.2
    have hr1 : u < r := by dsimp only [r]; linarith [le_max_left u (S.start i)]
    have hr2 : r < t_max := by dsimp only [r]; linarith
    have hrs : S.start i ≤ r := by dsimp only [r]; linarith [le_max_right u (S.start i)]
    exact hgap r hr1 hr2 (S.fastBusy_iff.mpr ⟨i, hmi, hrs, by linarith⟩)
  have hbound : S.fastMakespan ≤ t_max +
      T.fastLoad (S.fastTasks.filter fun i ↦ t_max ≤ S.start i) := by
    have h1 := fastMakespan_le_add_fastLoad_of_no_free_after S (by linarith) htmax_H.le
      hnofree_after
    have hsub : (S.fastTasks.filter fun i ↦ t_max < S.finishTime i) ⊆
        (S.fastTasks.filter fun i ↦ t_max ≤ S.start i) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hmi : S.machine i = .fast := S.mem_fastTasks.mp hi.1
      rcases hnostraddle i hmi with hle | hge
      · linarith
      · exact hge
    exact le_trans h1 (by gcongr)
  exact ⟨t_max, htmax_free, htmax_H, hmax_prop, ⟨u, hu0, hut, hgap⟩, hnostraddle, hbound⟩

/-- If `S`'s fast machine is never free on `[t₀, S.fastMakespan)` with `0 ≤ t₀ < S.fastMakespan`,
then there is a "stuck task" `u` running at `t₀` (`start u ≤ t₀ < finishTime u`), and `S`'s fast
machine runs continuously from `finishTime u` to `S.fastMakespan`. -/
theorem exists_stuck_task_of_no_late_fastFree {T : TAP}
    (S : EventuallyCommittingSchedule T) {t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀H : t₀ < S.fastMakespan)
    (hnofree : ∀ t, t₀ ≤ t → t < S.fastMakespan → ¬ S.fastFree t) :
    ∃ u : Fin T.n, S.machine u = .fast ∧
      S.start u ≤ t₀ ∧ t₀ < S.finishTime u ∧
      S.fastMakespan ≤ S.finishTime u +
        T.fastLoad (by classical exact S.fastTasks.filter fun i ↦ S.finishTime u ≤ S.start i) := by
  classical
  have hbusy_ge : ∀ r, t₀ ≤ r → r < S.fastMakespan → S.fastBusy r := by
    intro r hr1 hr2
    by_contra hnb
    exact hnofree r hr1 hr2 (S.fastFree_iff.mpr (subset_closure ⟨le_trans ht₀0 hr1, hnb⟩))
  let Y := S.fastTasks.filter fun i ↦ S.start i ≤ t₀ ∧ t₀ < S.finishTime i
  have hY : Y.Nonempty := by
    by_contra hYemp
    have hYeq : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYemp
    let Z := S.fastTasks.filter fun i ↦ t₀ < S.start i
    by_cases hZ : Z.Nonempty
    · obtain ⟨m, hmZ, hmmin⟩ := Finset.exists_min_image Z S.start hZ
      have ht₀m : t₀ < S.start m := (Finset.mem_filter.mp hmZ).2
      set r := (t₀ + min (S.start m) S.fastMakespan) / 2
      have hmin_gt : t₀ < min (S.start m) S.fastMakespan := lt_min ht₀m ht₀H
      have hr1 : t₀ < r := by dsimp only [r]; linarith
      have hr2 : r < S.fastMakespan := by
        dsimp only [r]; linarith [min_le_right (S.start m) S.fastMakespan]
      have hr3 : r < S.start m := by
        dsimp only [r]; linarith [min_le_left (S.start m) S.fastMakespan]
      obtain ⟨i, hmi, hist, hifin⟩ := S.fastBusy_iff.mp (hbusy_ge r hr1.le hr2)
      have hfeq := S.finishTime_fast hmi
      by_cases hsi : t₀ < S.start i
      · have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨S.mem_fastTasks.mpr hmi, hsi⟩
        linarith [hmmin i hiZ]
      · have hiY : i ∈ Y := Finset.mem_filter.mpr
          ⟨S.mem_fastTasks.mpr hmi, not_lt.mp hsi, by dsimp only [r] at hifin; linarith⟩
        rw [hYeq] at hiY
        exact Finset.notMem_empty _ hiY
    · set r := (t₀ + S.fastMakespan) / 2
      obtain ⟨i, hmi, hist, hifin⟩ := S.fastBusy_iff.mp
        (hbusy_ge r (by dsimp only [r]; linarith) (by dsimp only [r]; linarith))
      have hfeq := S.finishTime_fast hmi
      by_cases hsi : t₀ < S.start i
      · exact hZ ⟨i, Finset.mem_filter.mpr ⟨S.mem_fastTasks.mpr hmi, hsi⟩⟩
      · have hiY : i ∈ Y := Finset.mem_filter.mpr
          ⟨S.mem_fastTasks.mpr hmi, not_lt.mp hsi, by dsimp only [r] at hifin; linarith⟩
        rw [hYeq] at hiY
        exact Finset.notMem_empty _ hiY
  obtain ⟨u, huY⟩ := hY
  have hmu : S.machine u = .fast := S.mem_fastTasks.mp (Finset.mem_filter.mp huY).1
  have hust : S.start u ≤ t₀ := (Finset.mem_filter.mp huY).2.1
  have hufin_gt : t₀ < S.finishTime u := (Finset.mem_filter.mp huY).2.2
  have hufin_le : S.finishTime u ≤ S.fastMakespan := S.finishTime_le_fastMakespan hmu
  have hbound : S.fastMakespan ≤ S.finishTime u +
      T.fastLoad (S.fastTasks.filter fun i ↦ S.finishTime u ≤ S.start i) := by
    have h1 := fastMakespan_le_add_fastLoad_of_no_free_after S (S.finishTime_nonneg u) hufin_le
      (fun t ht1 ht2 ↦ hnofree t (lt_trans hufin_gt ht1).le ht2)
    have hsub : (S.fastTasks.filter fun i ↦ S.finishTime u < S.finishTime i) ⊆
        (S.fastTasks.filter fun i ↦ S.finishTime u ≤ S.start i) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hmi : S.machine i = .fast := S.mem_fastTasks.mp hi.1
      have hne : i ≠ u := by rintro rfl; linarith [hi.2]
      have hfu := S.finishTime_fast hmu
      have hfi := S.finishTime_fast hmi
      rcases S.fast_disjoint u i hne.symm hmu hmi with h | h
      · linarith
      · linarith [hi.2, (T.tasks u).fast_pos]
    exact le_trans h1 (by gcongr)
  exact ⟨u, hmu, hust, hufin_gt, hbound⟩

end Papers.arxiv_2602_22108
