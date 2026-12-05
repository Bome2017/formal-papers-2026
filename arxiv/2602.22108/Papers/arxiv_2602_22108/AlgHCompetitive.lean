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
public import Papers.arxiv_2602_22108.FreeIntervals
public import Papers.arxiv_2602_22108.AlgorithmH
public import Papers.arxiv_2602_22108.EventuallyCommitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: `φ`-Competitiveness of Algorithm `H`

This module completes Section 3.3 of
John Jeang and Vladimir Podolskii, *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow
Machines Setting* (`arXiv:2602.22108`), proving Claim 1 and Theorem 1 (`thm:competitive`):
Algorithm `H` is a `φ`-competitive eventually-committing scheduler.

## Main results

- `fastMakespan_le_of_stuck_small_fbigPrime_empty`: **Claim 1** (Case 2 of Theorem 1).
- `algH_fastMakespan_le`: fast-machine makespan bound `H_f ≤ φ * C^∞` for every TAP `T`.
- `algH_isCompetitive`: **Theorem 1** (`thm:competitive`).
- `algH_nonvacuous_witness`: joint non-vacuity witness on `exampleTwoTaskTAP`.
-/

public section

namespace Papers.arxiv_2602_22108

/-- **Claim 1** (`main.tex:694-696`, Case 2 of Theorem 1): Under the no-late-gaps and
no-late-`F_small` assumptions with a stuck task `τ_u ∈ F_small` running at `R(C^∞ / φ)`, if
`F_big' = {τ_i ∈ F_big | t_i ≥ start u}` is empty, then `H_f ≤ φ * C^∞`. -/
theorem fastMakespan_le_of_stuck_small_fbigPrime_empty (T : TAP) {u : Fin T.n}
    (hnofree : ∀ t, rcopt T ≤ t → t < (algHSchedule T).fastMakespan → ¬ (algHSchedule T).fastFree t)
    (hnolateSmall : ∀ m ∈ fakeSmallSet T, (algHSchedule T).start m < rcopt T)
    (hu : u ∈ fakeSmallSet T)
    (hufin : rcopt T < (algHSchedule T).finishTime u)
    (hfbig_emp : fbigPrime T ((algHSchedule T).start u) = ∅) :
    (algHSchedule T).fastMakespan ≤ Real.goldenRatio * optMakespan T := by
  classical
  have huf : (algHSchedule T).machine u = .fast :=
    (mem_fakeSet.mp (fakeSmallSet_subset_fakeSet T hu)).1
  set tStar := (algHSchedule T).start u
  have htStar_lt : tStar < optMakespan T := fakeSmall_start_lt_optMakespan hu
  have hufin_eq : (algHSchedule T).finishTime u = tStar + (T.tasks u).fast :=
    (algHSchedule T).finishTime_fast huf
  have hufin_le : (algHSchedule T).finishTime u ≤ (algHSchedule T).fastMakespan :=
    (algHSchedule T).finishTime_le_fastMakespan huf
  have hbound := fastMakespan_le_add_fastLoad_of_no_free_after (algHSchedule T)
    ((algHSchedule T).finishTime_nonneg u) hufin_le
    (fun t ht1 ht2 ↦ hnofree t (lt_trans hufin ht1).le ht2)
  let X := (algHSchedule T).fastTasks.filter fun i ↦
    (algHSchedule T).finishTime u < (algHSchedule T).finishTime i
  have hboundX : (algHSchedule T).fastMakespan ≤ (algHSchedule T).finishTime u + T.fastLoad X := by
    convert hbound using 2
  have hX_prop : ∀ i ∈ X, i ∈ optFastSet T ∧ tStar ≤ (T.tasks i).arrival := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hFT, hifin⟩
    have hmi : (algHSchedule T).machine i = .fast := (algHSchedule T).mem_fastTasks.mp hFT
    have hne : i ≠ u := by rintro rfl; exact lt_irrefl _ hifin
    have hist : (algHSchedule T).finishTime u ≤ (algHSchedule T).start i := by
      rw [hufin_eq] at hifin ⊢
      rw [(algHSchedule T).finishTime_fast hmi] at hifin
      rcases (algHSchedule T).fast_disjoint u i hne.symm huf hmi with h | h
      · exact h
      · linarith [(T.tasks u).fast_pos]
    have hge_tStar : tStar ≤ (T.tasks i).arrival := by
      by_contra hlt
      have hLle := algH_fast_maximal T huf (not_le.mp hlt).le (by linarith [(T.tasks u).fast_pos])
        (by rintro ⟨hs, _⟩; rw [hmi] at hs; exact Machine.noConfusion hs)
      have huL : (T.tasks u).largeness ≤ optMakespan T / Real.goldenRatio :=
        (mem_fakeSmallSet.mp hu).2
      rcases fastTask_mem_actual_or_fake hmi with hA | hF
      · have hopt_lt := optMachine_fast_iff.mp (mem_actualSet.mp hA).2
        have hdiv := div_le_self (optMakespan_nonneg T) Real.one_lt_goldenRatio.le
        linarith
      · rcases fake_mem_big_or_small hF with hB | hS
        · linarith [(mem_fakeBigSet.mp hB).2]
        · linarith [hnolateSmall i hS]
    rcases fastTask_mem_actual_or_fake hmi with hA | hF
    · exact ⟨actualSet_subset_optFastSet T hA, hge_tStar⟩
    · exfalso
      rcases fake_mem_big_or_small hF with hB | hS
      · have hmem : i ∈ fbigPrime T tStar := mem_fbigPrime.mpr ⟨hB, hge_tStar⟩
        rw [hfbig_emp] at hmem; exact Finset.notMem_empty _ hmem
      · linarith [hnolateSmall i hS]
  have hload : tStar + T.fastLoad X ≤ optMakespan T :=
    cutoff_add_fastLoad_le_optMakespan (fun i hi ↦ (hX_prop i hi).1) htStar_lt.le
      (fun i hi ↦ (hX_prop i hi).2)
  have hfu : (T.tasks u).fast ≤ optMakespan T / Real.goldenRatio ^ 2 := fakeSmall_fast_le T hu
  have hinv := one_add_inv_goldenRatio_sq_lt
  have h2 : optMakespan T / Real.goldenRatio ^ 2 =
      (Real.goldenRatio ^ 2)⁻¹ * optMakespan T := by rw [div_eq_inv_mul]
  rw [h2] at hfu
  have hnn := optMakespan_nonneg T
  nlinarith

/-- Fast-machine bound for Algorithm `H`: for every TAP `T`, `H_f ≤ φ * C^∞`. -/
theorem algH_fastMakespan_le (T : TAP) :
    (algHSchedule T).fastMakespan ≤ Real.goldenRatio * optMakespan T := by
  classical
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_eq : Real.goldenRatio * optMakespan T =
      optMakespan T + optMakespan T / Real.goldenRatio := by
    rw [div_eq_inv_mul]
    calc Real.goldenRatio * optMakespan T =
        (1 + Real.goldenRatio⁻¹) * optMakespan T := by rw [← goldenRatio_eq_one_add_inv]
      _ = optMakespan T + Real.goldenRatio⁻¹ * optMakespan T := by ring
  by_cases hT : T.Nonempty
  · have hP_pos : 0 < optMakespan T / Real.goldenRatio := div_pos (optMakespan_pos hT) hφ0
    have hP_le : optMakespan T / Real.goldenRatio ≤ optMakespan T :=
      div_le_self (optMakespan_nonneg T) hφ1.le
    have hrc_nonneg : 0 ≤ rcopt T := rcopt_eq T ▸ knowTime_nonneg T _
    have hrc_lt_opt : rcopt T < optMakespan T := rcopt_eq T ▸ knowTime_lt_optMakespan hT hP_le
    by_cases hHrc : (algHSchedule T).fastMakespan ≤ rcopt T
    · exact le_trans (le_trans hHrc hrc_lt_opt.le)
        (le_mul_of_one_le_left (optMakespan_nonneg T) hφ1.le)
    · push Not at hHrc
      by_cases hgap : ∃ t, rcopt T ≤ t ∧ t < (algHSchedule T).fastMakespan ∧
          (algHSchedule T).fastFree t
      · obtain ⟨t, h1, h2, h3⟩ := hgap
        exact fastMakespan_le_of_late_free T h1 h2 h3
      · push Not at hgap
        by_cases hsmall : ∃ m ∈ fakeSmallSet T, rcopt T ≤ (algHSchedule T).start m
        · exact fastMakespan_le_of_late_small_start T hsmall
        · push Not at hsmall
          obtain ⟨u, huf, hust, hufin, hbound⟩ := exists_stuck_task_of_no_late_fastFree
            (algHSchedule T) hrc_nonneg hHrc hgap
          have hufin_eq : (algHSchedule T).finishTime u =
              (algHSchedule T).start u + (T.tasks u).fast :=
            (algHSchedule T).finishTime_fast huf
          let X := (algHSchedule T).fastTasks.filter fun i ↦
            (algHSchedule T).finishTime u ≤ (algHSchedule T).start i
          have hboundX : (algHSchedule T).fastMakespan ≤
              (algHSchedule T).finishTime u + T.fastLoad X := by
            convert hbound using 2
          by_cases hcase : optMakespan T / Real.goldenRatio < (T.tasks u).largeness
          · -- Case 1: `s_u + t_u > C^∞ / φ`
            let Aearly := (actualSet T).filter fun i ↦ (T.tasks i).arrival < rcopt T
            let Alate := (actualSet T).filter fun i ↦ rcopt T ≤ (T.tasks i).arrival
            have hu_not_X : u ∉ X := fun huX ↦ by
              have := (Finset.mem_filter.mp huX).2
              linarith [(T.tasks u).fast_pos]
            have hsub : insert u X ⊆ (fakeBigSet T ∪ Aearly) ∪ Alate := by
              intro i hi
              rcases Finset.mem_insert.mp hi with rfl | hiX
              · rcases fastTask_mem_actual_or_fake huf with hA | hF
                · by_cases harr : (T.tasks i).arrival < rcopt T
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hA, harr⟩))
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, not_lt.mp harr⟩)
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (mem_fakeBigSet.mpr ⟨hF, hcase⟩))
              · rcases Finset.mem_filter.mp hiX with ⟨hFT, hist⟩
                have hmi : (algHSchedule T).machine i = .fast :=
                  (algHSchedule T).mem_fastTasks.mp hFT
                rcases fastTask_mem_actual_or_fake hmi with hA | hF
                · by_cases harr : (T.tasks i).arrival < rcopt T
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hA, harr⟩))
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, not_lt.mp harr⟩)
                · rcases fake_mem_big_or_small hF with hB | hS
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hB)
                  · exfalso; linarith [hsmall i hS]
            have hload_early : T.fastLoad (fakeBigSet T ∪ Aearly) ≤
                optMakespan T / Real.goldenRatio := by
              by_cases hne : (fakeBigSet T ∪ Aearly).Nonempty
              · let arrs := (fakeBigSet T ∪ Aearly).image fun j ↦ (T.tasks j).arrival
                set tm := arrs.max' (hne.image _)
                have htm_lt : tm < rcopt T := by
                  dsimp only [tm]
                  have hmem := Finset.max'_mem arrs (hne.image _)
                  rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
                  rw [← hkeq]
                  rcases Finset.mem_union.mp hk with hB | hAe
                  · exact fake_arrival_lt_rcopt T (fakeBigSet_subset_fakeSet T hB)
                  · exact (Finset.mem_filter.mp hAe).2
                have hopt_lt : optMakespanAt T tm < optMakespan T / Real.goldenRatio :=
                  optMakespanAt_lt_of_lt_knowTime hP_pos (rcopt_eq T ▸ htm_lt)
                have hsub_opt : fakeBigSet T ∪ Aearly ⊆ optFastSetAt T tm := by
                  intro j hj
                  have hjarr : (T.tasks j).arrival ≤ tm :=
                    Finset.le_max' arrs _ (Finset.mem_image_of_mem _ hj)
                  rcases Finset.mem_union.mp hj with hB | hAe
                  · exact mem_optFastSetAt.mpr ⟨hjarr,
                      optMachineAt_fast_iff.mpr (lt_trans hopt_lt (mem_fakeBigSet.mp hB).2)⟩
                  · exact mem_optFastSetAt.mpr ⟨hjarr,
                      optMachineAt_fast_of_optMachine_fast T tm
                        (mem_actualSet.mp (Finset.mem_filter.mp hAe).1).2⟩
                exact le_trans (le_trans (fastLoad_le_optFastMakespanAt hsub_opt)
                  (optFastMakespanAt_le_optMakespanAt T tm)) hopt_lt.le
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, TAP.fastLoad_empty]
                exact div_nonneg (optMakespan_nonneg T) hφ0.le
            have hload_late : rcopt T + T.fastLoad Alate ≤ optMakespan T :=
              cutoff_add_fastLoad_le_optMakespan
                (Finset.Subset.trans (Finset.filter_subset _ _) (actualSet_subset_optFastSet T))
                hrc_lt_opt.le (fun i hi ↦ (Finset.mem_filter.mp hi).2)
            have huX_load : (T.tasks u).fast + T.fastLoad X = T.fastLoad (insert u X) := by
              rw [TAP.fastLoad_eq_sum, TAP.fastLoad_eq_sum, Finset.sum_insert hu_not_X]
            have htot : T.fastLoad (insert u X) ≤
                T.fastLoad (fakeBigSet T ∪ Aearly) + T.fastLoad Alate :=
              le_trans (T.fastLoad_mono hsub) (T.fastLoad_union_le _ _)
            linarith
          · -- Case 2: `s_u + t_u ≤ C^∞ / φ`
            push Not at hcase
            have huS : u ∈ fakeSmallSet T := by
              rcases fastTask_mem_actual_or_fake huf with hA | hF
              · exfalso
                have hopt_lt := optMachine_fast_iff.mp (mem_actualSet.mp hA).2
                linarith
              · exact mem_fakeSmallSet.mpr ⟨hF, hcase⟩
            set tStar := (algHSchedule T).start u
            have htStar_lt_rc : tStar < rcopt T := hsmall u huS
            have hfu_elig : (T.tasks u).fast / Real.goldenRatio ≤ tStar :=
              isEligible_iff.mp (algH_fast_eligible T huf)
            have hfu_le : (T.tasks u).fast ≤ optMakespan T / Real.goldenRatio ^ 2 :=
              fakeSmall_fast_le T huS
            by_cases hfbne : (fbigPrime T tStar).Nonempty
            · let Fb' := fbigPrime T tStar
              let A1 := (actualSet T).filter fun i ↦
                tStar ≤ (T.tasks i).arrival ∧ (T.tasks i).arrival < rcopt T
              let A2 := (actualSet T).filter fun i ↦
                rcopt T ≤ (T.tasks i).arrival ∧ (T.tasks i).arrival < tStar + (T.tasks u).fast
              let A3 := (actualSet T).filter fun i ↦
                tStar + (T.tasks u).fast ≤ (T.tasks i).arrival
              have hX_sub : X ⊆ (Fb' ∪ A1) ∪ (A2 ∪ A3) := by
                intro i hi
                rcases Finset.mem_filter.mp hi with ⟨hFT, hist⟩
                have hmi : (algHSchedule T).machine i = .fast :=
                  (algHSchedule T).mem_fastTasks.mp hFT
                have hge_tStar : tStar ≤ (T.tasks i).arrival := by
                  by_contra hlt
                  have hLle := algH_fast_maximal T huf (not_le.mp hlt).le
                    (by linarith [(T.tasks u).fast_pos])
                    (by rintro ⟨hs, _⟩; rw [hmi] at hs; exact Machine.noConfusion hs)
                  rcases fastTask_mem_actual_or_fake hmi with hA | hF
                  · have hopt_lt := optMachine_fast_iff.mp (mem_actualSet.mp hA).2
                    linarith
                  · rcases fake_mem_big_or_small hF with hB | hS
                    · linarith [(mem_fakeBigSet.mp hB).2]
                    · linarith [hsmall i hS]
                rcases fastTask_mem_actual_or_fake hmi with hA | hF
                · by_cases h1 : (T.tasks i).arrival < rcopt T
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hA, hge_tStar, h1⟩))
                  · by_cases h2 : (T.tasks i).arrival < tStar + (T.tasks u).fast
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _
                        (Finset.mem_filter.mpr ⟨hA, not_lt.mp h1, h2⟩))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_filter.mpr ⟨hA, not_lt.mp h2⟩))
                · rcases fake_mem_big_or_small hF with hB | hS
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (mem_fbigPrime.mpr ⟨hB, hge_tStar⟩))
                  · exfalso; linarith [hsmall i hS]
              have hFb'_opt : ∀ i ∈ Fb', ∀ r, (T.tasks i).arrival ≤ r →
                  r ≤ tStar + (T.tasks u).fast → optMachineAt T r i = .fast := by
                intro i hi r hri hru
                rcases mem_fbigPrime.mp hi with ⟨hB, hiarr⟩
                have hF := fakeBigSet_subset_fakeSet T hB
                have hmi : (algHSchedule T).machine i = .fast := (mem_fakeSet.mp hF).1
                have hne : i ≠ u := fun heq ↦ by
                  subst heq; linarith [(mem_fakeBigSet.mp hB).2]
                have hist : tStar + (T.tasks u).fast ≤ (algHSchedule T).start i := by
                  rcases (algHSchedule T).fast_disjoint u i hne.symm huf hmi with h | h
                  · exact h
                  · have := (algHSchedule T).arrival_le_start i; linarith [(T.tasks i).fast_pos]
                have hfail := algH_fast_slowCheck_failed T hmi hri (le_trans hru hist)
                by_contra hnotf
                have hslow : optMachineAt T r i = .slow := by
                  cases ho : optMachineAt T r i with
                  | slow => rfl
                  | fast => exact (hnotf ho).elim
                have hle_c : (T.tasks i).largeness ≤ optMakespanAt T r :=
                  optMachineAt_slow_iff.mp hslow
                have hfu_lt_L : (T.tasks u).fast < (T.tasks i).largeness / Real.goldenRatio := by
                  have h1 : optMakespan T / Real.goldenRatio ^ 2 <
                      (T.tasks i).largeness / Real.goldenRatio := by
                    rw [sq, ← div_div]
                    exact div_lt_div_of_pos_right (mem_fakeBigSet.mp hB).2 hφ0
                  exact lt_of_le_of_lt hfu_le h1
                have hφ_L : (T.tasks i).largeness + (T.tasks i).largeness / Real.goldenRatio =
                    Real.goldenRatio * (T.tasks i).largeness := by
                  rw [div_eq_inv_mul]
                  calc (T.tasks i).largeness + Real.goldenRatio⁻¹ * (T.tasks i).largeness =
                      (1 + Real.goldenRatio⁻¹) * (T.tasks i).largeness := by ring
                    _ = Real.goldenRatio * (T.tasks i).largeness := by
                      rw [← goldenRatio_eq_one_add_inv]
                rw [Task.largeness_eq] at hle_c hfu_lt_L hφ_L
                nlinarith
              have hdisj1 : Disjoint Fb' A1 :=
                (disjoint_actualSet_fakeSet T).symm.mono
                  (Finset.Subset.trans (fbigPrime_subset_fakeBigSet T tStar)
                    (fakeBigSet_subset_fakeSet T))
                  (Finset.filter_subset _ _)
              have hdisj12 : Disjoint (Fb' ∪ A1) A2 := by
                rw [Finset.disjoint_left]
                intro j hj1 hj2
                have hrc2 := (Finset.mem_filter.mp hj2).2.1
                rcases Finset.mem_union.mp hj1 with hFb | hA1
                · linarith [fake_arrival_lt_rcopt T
                    (fakeBigSet_subset_fakeSet T (mem_fbigPrime.mp hFb).1)]
                · linarith [(Finset.mem_filter.mp hA1).2.2]
              have hty_ne : (Fb' ∪ A1).Nonempty := hfbne.mono Finset.subset_union_left
              let arrsY := (Fb' ∪ A1).image fun j ↦ (T.tasks j).arrival
              set ty := arrsY.max' (hty_ne.image _)
              have hty_lt_rc : ty < rcopt T := by
                dsimp only [ty]
                have hmem := Finset.max'_mem arrsY (hty_ne.image _)
                rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
                rw [← hkeq]
                rcases Finset.mem_union.mp hk with hFb | hA1
                · exact fake_arrival_lt_rcopt T
                    (fakeBigSet_subset_fakeSet T (mem_fbigPrime.mp hFb).1)
                · exact (Finset.mem_filter.mp hA1).2.2
              have hsub_ty : Fb' ∪ A1 ⊆ optFastSetAt T ty := by
                intro j hj
                have hjarr : (T.tasks j).arrival ≤ ty :=
                  Finset.le_max' arrsY _ (Finset.mem_image_of_mem _ hj)
                rcases Finset.mem_union.mp hj with hFb | hA1
                · exact mem_optFastSetAt.mpr ⟨hjarr,
                    hFb'_opt j hFb ty hjarr (by linarith)⟩
                · exact mem_optFastSetAt.mpr ⟨hjarr,
                    optMachineAt_fast_of_optMachine_fast T ty
                      (mem_actualSet.mp (Finset.mem_filter.mp hA1).1).2⟩
              have hbound_a1 : tStar + T.fastLoad Fb' + T.fastLoad A1 <
                  optMakespan T / Real.goldenRatio := by
                have h1 := cutoff_add_fastLoad_le_optFastMakespanAt hsub_ty hty_ne (x := tStar)
                  fun j hj ↦ by
                    rcases Finset.mem_union.mp hj with hFb | hA1
                    · exact (mem_fbigPrime.mp hFb).2
                    · exact (Finset.mem_filter.mp hA1).2.1
                rw [T.fastLoad_union_disjoint hdisj1] at h1
                have h2 := optFastMakespanAt_le_optMakespanAt T ty
                have h3 := optMakespanAt_lt_of_lt_knowTime hP_pos (rcopt_eq T ▸ hty_lt_rc)
                linarith
              set Δ := optMakespan T / Real.goldenRatio - (tStar + T.fastLoad Fb' + T.fastLoad A1)
              have hA2_le : T.fastLoad A2 ≤ (T.tasks u).fast / Real.goldenRatio + Δ := by
                have htz_ne : ((Fb' ∪ A1) ∪ A2).Nonempty := hty_ne.mono Finset.subset_union_left
                let arrsZ := ((Fb' ∪ A1) ∪ A2).image fun j ↦ (T.tasks j).arrival
                set tz := arrsZ.max' (htz_ne.image _)
                have htz_lt : tz < tStar + (T.tasks u).fast := by
                  dsimp only [tz]
                  have hmem := Finset.max'_mem arrsZ (htz_ne.image _)
                  rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
                  rw [← hkeq]
                  rcases Finset.mem_union.mp hk with h12 | hA2
                  · rcases Finset.mem_union.mp h12 with hFb | hA1
                    · have := fake_arrival_lt_rcopt T
                        (fakeBigSet_subset_fakeSet T (mem_fbigPrime.mp hFb).1)
                      linarith
                    · linarith [(Finset.mem_filter.mp hA1).2.2]
                  · exact (Finset.mem_filter.mp hA2).2.2
                have hsub_tz : (Fb' ∪ A1) ∪ A2 ⊆ optFastSetAt T tz := by
                  intro j hj
                  have hjarr : (T.tasks j).arrival ≤ tz :=
                    Finset.le_max' arrsZ _ (Finset.mem_image_of_mem _ hj)
                  rcases Finset.mem_union.mp hj with h12 | hA2
                  · rcases Finset.mem_union.mp h12 with hFb | hA1
                    · exact mem_optFastSetAt.mpr ⟨hjarr, hFb'_opt j hFb tz hjarr htz_lt.le⟩
                    · exact mem_optFastSetAt.mpr ⟨hjarr,
                        optMachineAt_fast_of_optMachine_fast T tz
                          (mem_actualSet.mp (Finset.mem_filter.mp hA1).1).2⟩
                  · exact mem_optFastSetAt.mpr ⟨hjarr,
                      optMachineAt_fast_of_optMachine_fast T tz
                        (mem_actualSet.mp (Finset.mem_filter.mp hA2).1).2⟩
                have hload_tz : tStar + T.fastLoad Fb' + T.fastLoad A1 + T.fastLoad A2 ≤
                    optMakespanAt T tz := by
                  have h1 := cutoff_add_fastLoad_le_optFastMakespanAt hsub_tz htz_ne (x := tStar)
                    fun j hj ↦ by
                      rcases Finset.mem_union.mp hj with h12 | hA2
                      · rcases Finset.mem_union.mp h12 with hFb | hA1
                        · exact (mem_fbigPrime.mp hFb).2
                        · exact (Finset.mem_filter.mp hA1).2.1
                      · linarith [(Finset.mem_filter.mp hA2).2.1]
                  rw [T.fastLoad_union_disjoint hdisj12, T.fastLoad_union_disjoint hdisj1] at h1
                  linarith [optFastMakespanAt_le_optMakespanAt T tz]
                obtain ⟨i₀, hi₀⟩ := hfbne
                rcases mem_fbigPrime.mp hi₀ with ⟨hi₀B, hi₀arr⟩
                have hi₀F := fakeBigSet_subset_fakeSet T hi₀B
                have hi₀f : (algHSchedule T).machine i₀ = .fast := (mem_fakeSet.mp hi₀F).1
                have hi₀ne : i₀ ≠ u := fun heq ↦ by
                  subst heq; linarith [(mem_fakeBigSet.mp hi₀B).2]
                have hi₀st : tStar + (T.tasks u).fast ≤ (algHSchedule T).start i₀ := by
                  rcases (algHSchedule T).fast_disjoint u i₀ hi₀ne.symm huf hi₀f with h | h
                  · exact h
                  · have := (algHSchedule T).arrival_le_start i₀; linarith [(T.tasks i₀).fast_pos]
                have hi₀_le_tz : (T.tasks i₀).arrival ≤ tz :=
                  Finset.le_max' arrsZ _ (Finset.mem_image_of_mem _
                    (Finset.mem_union_left _ (Finset.mem_union_left _ hi₀)))
                have hfail := algH_fast_slowCheck_failed T hi₀f hi₀_le_tz
                  (le_trans htz_lt.le hi₀st)
                have hsi₀_opt : (T.tasks i₀).slow + tStar ≤ optMakespan T := by
                  have := optMachine_slow_iff.mp (mem_fakeSet.mp hi₀F).2
                  rw [Task.largeness_eq] at this; linarith
                have hmul : Real.goldenRatio * (optMakespan T / Real.goldenRatio - Δ +
                    T.fastLoad A2) < optMakespan T + (T.tasks u).fast := by
                  have hsub_eq : tStar + T.fastLoad Fb' + T.fastLoad A1 =
                      optMakespan T / Real.goldenRatio - Δ := by dsimp only [Δ]; ring
                  rw [← hsub_eq]
                  nlinarith
                have hφ_cancel : Real.goldenRatio * (optMakespan T / Real.goldenRatio) =
                    optMakespan T := mul_div_cancel₀ _ hφ0.ne'
                have hφ_A2 : Real.goldenRatio * T.fastLoad A2 ≤
                    (T.tasks u).fast + Real.goldenRatio * Δ := by linarith
                have hdiv := (le_div_iff₀' hφ0).mpr hφ_A2
                rw [add_div, mul_div_cancel_left₀ _ hφ0.ne'] at hdiv
                exact hdiv
              have hloadX : T.fastLoad X ≤
                  T.fastLoad Fb' + T.fastLoad A1 + T.fastLoad A2 + T.fastLoad A3 := by
                have h1 := T.fastLoad_mono hX_sub
                have h2 := T.fastLoad_union_le (Fb' ∪ A1) (A2 ∪ A3)
                have h3 := T.fastLoad_union_le Fb' A1
                have h4 := T.fastLoad_union_le A2 A3
                linarith
              by_cases hA3ne : A3.Nonempty
              · have hfin_le_opt : tStar + (T.tasks u).fast ≤ optMakespan T := by
                  obtain ⟨a₃, ha₃⟩ := hA3ne
                  exact le_trans (Finset.mem_filter.mp ha₃).2 (arrival_lt_optMakespan T a₃).le
                have hA3_le : tStar + (T.tasks u).fast + T.fastLoad A3 ≤ optMakespan T :=
                  cutoff_add_fastLoad_le_optMakespan
                    (Finset.Subset.trans (Finset.filter_subset _ _) (actualSet_subset_optFastSet T))
                    hfin_le_opt (fun j hj ↦ (Finset.mem_filter.mp hj).2)
                have hsub_eq : tStar + T.fastLoad Fb' + T.fastLoad A1 =
                    optMakespan T / Real.goldenRatio - Δ := by dsimp only [Δ]; ring
                linarith
              · have hA3_emp : A3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA3ne
                rw [hA3_emp, TAP.fastLoad_empty, add_zero] at hloadX
                have hsub_eq : tStar + T.fastLoad Fb' + T.fastLoad A1 =
                    optMakespan T / Real.goldenRatio - Δ := by dsimp only [Δ]; ring
                have hφ_fu : (T.tasks u).fast + (T.tasks u).fast / Real.goldenRatio =
                    Real.goldenRatio * (T.tasks u).fast := by
                  rw [div_eq_inv_mul]
                  calc (T.tasks u).fast + Real.goldenRatio⁻¹ * (T.tasks u).fast =
                      (1 + Real.goldenRatio⁻¹) * (T.tasks u).fast := by ring
                    _ = Real.goldenRatio * (T.tasks u).fast := by
                      rw [← goldenRatio_eq_one_add_inv]
                have hφ_fu_le : Real.goldenRatio * (T.tasks u).fast ≤
                    optMakespan T / Real.goldenRatio := by
                  have h1 : Real.goldenRatio * (optMakespan T / Real.goldenRatio ^ 2) =
                      optMakespan T / Real.goldenRatio := by
                    rw [sq, ← div_div, mul_div_cancel₀ _ hφ0.ne']
                  nlinarith
                have h2div := two_div_goldenRatio_lt
                have hopt_nn := optMakespan_nonneg T
                have htwo : 2 / Real.goldenRatio * optMakespan T =
                    optMakespan T / Real.goldenRatio + optMakespan T / Real.goldenRatio := by ring
                nlinarith
            · exact fastMakespan_le_of_stuck_small_fbigPrime_empty T hgap hsmall huS hufin
                (Finset.not_nonempty_iff_eq_empty.mp hfbne)
  · have hn0 : T.n = 0 := Nat.eq_zero_of_not_pos (mt TAP.nonempty_iff.mpr hT)
    have hFT : (algHSchedule T).fastTasks = ∅ := by
      ext i; exact (Nat.not_lt_zero i.1 (hn0 ▸ i.2)).elim
    rw [(algHSchedule T).fastMakespan_eq_zero_of_empty hFT]
    exact mul_nonneg hφ0.le (optMakespan_nonneg T)

/-- **Theorem 1** (`thm:competitive`, `main.tex:316-318` and restatement `main.tex:590-592`):
Algorithm `H` is a `φ`-competitive eventually-committing scheduler. -/
theorem algH_isCompetitive : algH.IsCompetitive Real.goldenRatio := by
  rw [EventuallyCommittingScheduler.isCompetitive_iff]
  intro T
  rw [algH_schedule_eq, (algHSchedule T).makespan_le_iff
    (mul_nonneg Real.goldenRatio_pos.le (optMakespan_nonneg T))]
  intro i
  cases hm : (algHSchedule T).machine i with
  | slow => exact algH_slow_finish_le T hm
  | fast =>
    exact le_trans ((algHSchedule T).finishTime_le_fastMakespan hm) (algH_fastMakespan_le T)

/-! ### Non-vacuity witness for Algorithm `H` and Section 3 lemmas -/

/-- Joint non-vacuity witness verifying that `algH` attains `≤ φ * C^∞` on the concrete non-trivial
two-task TAP `exampleTwoTaskTAP` where `OPT` uses both the fast and slow machines. -/
theorem algH_nonvacuous_witness :
    0 < optMakespan exampleTwoTaskTAP ∧
      (algH.schedule exampleTwoTaskTAP).makespan ≤
        Real.goldenRatio * optMakespan exampleTwoTaskTAP :=
  ⟨optMakespan_pos ofms_models_nonvacuous.1,
    EventuallyCommittingScheduler.isCompetitive_iff.mp algH_isCompetitive exampleTwoTaskTAP⟩

end Papers.arxiv_2602_22108
