module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.SuperadditiveProperty
public import Papers.arxiv_2604_24237.SuperadditiveAlgo
public import Papers.arxiv_2604_24237.SuperadditiveRealize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Solvable Case: Shifted Superadditive Cost Functions (Theorem 3)

This module completes Section 4.2 of Pawlowski and Froese (arXiv:2604.24237):

* **Lemma 8 (`lem:sup-add-subset`)**: `computeSupAddExposedM_spec` proves exactness of the `O(n^3)`
  enumeration of `ℰ'_sup`.
* **Theorem 3 (`thm:superadditive`)**: `solveSuperadditiveM` and
  `solveSuperadditiveM_correct_and_time` solve `f`-Interval Ordering in `O(n^5)` time whenever
  `f - f(0)` is superadditive.

## Main definitions

* `Papers.arxiv_2604_24237.solveSuperadditiveM`: end-to-end `O(n^5)` solver for Theorem 3.

## Main results

* `computeSupAddExposedM_spec` (Lemma 8, `lem:sup-add-subset`).
* `solveSuperadditiveM_correct_and_time` (Theorem 3, `thm:superadditive`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-- **Lemma 8 (`lem:sup-add-subset`) correctness**: `computeSupAddExposedM ci` returns the exact
deduplicated list of valid compressed representations of `ℰ'_sup` (`supAddExposedPartsFinset ℐ`). -/
theorem computeSupAddExposedM_spec {ℐ : Finset RealInterval} {ci : CompressedInstance}
    (hpts_sorted : ci.pts.toList.Pairwise (· < ·))
    (hbd : ∀ c ∈ ci.intervals, c.r < ci.pts.size)
    (hmem : ∀ I : RealInterval, I ∈ ℐ ↔
      ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
        I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr) :
    let out := (computeSupAddExposedM ci).ret
    out.Nodup ∧
    out.length ≤ 2 * ℐ.card ^ 2 ∧
    (∀ runs ∈ out, IsValidCompressedRuns ci.pts.size runs ∧ runs.length ≤ ℐ.card) ∧
    (∀ E : Set ℝ, E ∈ supAddExposedPartsFinset ℐ ↔
      ∃ runs ∈ out, setOfRuns ci.pts runs = E) := by
  classical
  let g : EndpointGrid := ⟨ci.pts.toList, hpts_sorted⟩
  set m := ci.pts.size
  have hrealize_clip := fun cI hcI sRaw tRaw hs ht s t hst htm h1 h2 =>
    realize_clip_supAdd hpts_sorted hbd hmem cI hcI sRaw tRaw hs ht s t hst htm h1 h2
  -- Global loop invariant tracking `seen[s * m + t] = true ↔ ∃ runs ∈ out, span runs = (s, t)`
  let runsSpan (runs : List (ℕ × ℕ)) : ℕ × ℕ :=
    match runs with
    | [] => (0, 0)
    | q :: rest => (q.1, (q :: rest).getLast (List.cons_ne_nil _ _) |>.2)
  let SeenInv (seen : Array Bool) (out : List (List (ℕ × ℕ))) : Prop :=
    seen.size = m * m ∧
    out.Nodup ∧
    (∀ runs ∈ out, IsValidCompressedRuns m runs ∧ runs.length ≤ ℐ.card ∧
      setOfRuns ci.pts runs ∈ supAddExposedPartsFinset ℐ ∧
      let sp := runsSpan runs
      sp.1 < sp.2 ∧ sp.2 < m ∧ gridTableGet seen m sp.1 sp.2 false = true) ∧
    (∀ s t, s < m → t < m → gridTableGet seen m s t false = true →
      ∃ runs ∈ out, runsSpan runs = (s, t)) ∧
    (∀ r₁ ∈ out, ∀ r₂ ∈ out, runsSpan r₁ = runsSpan r₂ → r₁ = r₂)
  -- Helper: `runsSpan` of `extractUncovRunsAuxM uncov t (t - s) none []` is `(s, t)`
  have hspan_extract : ∀ (uncov : Array Bool) (s t : ℕ) (hst : s < t),
      uncov.getD s false = true → uncov.getD (t - 1) false = true →
      runsSpan (extractUncovRunsAuxM uncov t (t - s) none []).ret = (s, t) := by
    intro uncov s t hst hs_u ht_u
    set runs := (extractUncovRunsAuxM uncov t (t - s) none []).ret
    obtain ⟨hne, hpw, hbd_r, hiff⟩ := extractUncovRunsAuxM_spec uncov s t hst hs_u ht_u
    change runs ≠ [] at hne
    change List.Pairwise (fun p q => p.2 < q.1) runs at hpw
    change ∀ q ∈ runs, s ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ t at hbd_r
    change ∀ k, (∃ q ∈ runs, q.1 ≤ k ∧ k < q.2) ↔
      s ≤ k ∧ k < t ∧ uncov.getD k false = true at hiff
    cases hruns : runs with
    | nil => exact absurd hruns hne
    | cons q0 rest =>
      dsimp only [runsSpan]
      have hq0_mem : q0 ∈ runs := by rw [hruns]; exact List.mem_cons_self
      have hql_mem : (q0 :: rest).getLast (List.cons_ne_nil _ _) ∈ runs := by
        rw [hruns]; exact List.getLast_mem _
      have hs_eq : q0.1 = s := by
        obtain ⟨q, hq, h1, h2⟩ := (hiff s).mpr ⟨le_refl _, hst, hs_u⟩
        have hq0_ge := (hbd_r q0 hq0_mem).1
        rw [hruns, List.mem_cons] at hq
        rcases hq with rfl | hq_rest
        · omega
        · have hpw0 := (List.pairwise_cons.mp (hruns ▸ hpw)).1 q hq_rest
          have hq0_lt := (hbd_r q0 hq0_mem).2.1
          omega
      have ht_eq : ((q0 :: rest).getLast (List.cons_ne_nil _ _)).2 = t := by
        obtain ⟨q, hq, h1, h2⟩ := (hiff (t - 1)).mpr ⟨by omega, by omega, ht_u⟩
        have hql_le := (hbd_r _ hql_mem).2.2
        have hq_idx : ∃ idx, ∃ hidx : idx < (q0 :: rest).length, (q0 :: rest)[idx]'hidx = q :=
          List.getElem_of_mem (hruns ▸ hq)
        obtain ⟨idx, hidx, hget⟩ := hq_idx
        have hlast_eq : (q0 :: rest).getLast (List.cons_ne_nil _ _) =
            (q0 :: rest)[(q0 :: rest).length - 1]'(Nat.sub_lt (by simp) Nat.zero_lt_one) :=
          List.getLast_eq_getElem _
        rcases eq_or_lt_of_le (show idx ≤ (q0 :: rest).length - 1 by omega) with heq | hlt
        · have : q = (q0 :: rest).getLast (List.cons_ne_nil _ _) := by
            rw [← hget, hlast_eq]; congr 1
          rw [this] at h2; omega
        · have hpw_l := (List.pairwise_iff_getElem.mp (hruns ▸ hpw)) idx ((q0 :: rest).length - 1)
            hidx (by omega) hlt
          rw [hget, ← hlast_eq] at hpw_l
          have hql_lt := (hbd_r _ hql_mem).2.1
          omega
      exact Prod.ext hs_eq ht_eq
  -- Preserve `SeenInv` through the nested loops and record span coverage.
  have hInner_inv : ∀ (cI : CompressedInterval) (hcI : cI ∈ ci.intervals)
      (sRaw : ℕ)
      (hs_clip : sRaw = cI.l ∨
        ∃ cL ∈ ci.intervals, cL.l < cI.l ∧ cI.l < cL.r ∧ cL.r < cI.r ∧ sRaw = cL.r)
      (rClips : List ℕ)
      (hr_clips : ∀ tRaw ∈ rClips, tRaw = cI.r ∨
        ∃ cR ∈ ci.intervals, cI.l < cR.l ∧ cR.l < cI.r ∧ cI.r < cR.r ∧ tRaw = cR.l)
      (seen : Array Bool) (out : List (List (ℕ × ℕ))),
      SeenInv seen out →
      let diff := (tallyProperSubsM cI.l cI.r ci.intervals (Array.replicate (m + 1) 0)).ret
      let uncov := (sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)).ret
      let nextU := (buildNextUncovM uncov m m m (Array.replicate (m + 1) m)).ret
      let prevU := (buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)).ret
      let res := (supAddInnerM uncov nextU prevU m sRaw rClips seen out).ret
      SeenInv res.1 res.2 ∧
      (∀ s t, s < m → t < m → gridTableGet seen m s t false = true →
        gridTableGet res.1 m s t false = true) ∧
      (∀ tRaw ∈ rClips,
        let s := nextU.getD sRaw m
        let t := prevU.getD tRaw 0
        sRaw < tRaw → s < t → t < m → gridTableGet res.1 m s t false = true) := by
    intro cI hcI sRaw hs_clip rClips
    set diff := (tallyProperSubsM cI.l cI.r ci.intervals (Array.replicate (m + 1) 0)).ret
    set uncov := (sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)).ret
    set nextU := (buildNextUncovM uncov m m m (Array.replicate (m + 1) m)).ret
    set prevU := (buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)).ret
    obtain ⟨_, hnext⟩ := buildNextUncovM_spec uncov m m m (le_refl m)
      (Array.replicate (m + 1) m) (by simp) (le_refl m) (fun _ h1 h2 => by omega)
      (Or.inl rfl) (fun x h1 h2 => by
        have hxm : x = m := by omega
        subst hxm
        refine ⟨by simp, fun y hy1 hy2 => by omega, Or.inl (by
          rw [array_getD_eq_getElem _ (by simp)]; simp)⟩)
    obtain ⟨_, hprev⟩ := buildPrevUncovEndM_spec uncov m m 0 (le_refl m)
      (Array.replicate (m + 1) 0) (by simp) (by omega) (fun _ h => by omega)
      (Or.inl rfl) (fun x hx => by
        have hx0 : x = 0 := by omega
        subst hx0
        refine ⟨by simp, fun _ h => by omega, Or.inl (by
          rw [array_getD_eq_getElem _ (by simp)]; simp)⟩)
    induction rClips with
    | nil =>
      intro _ seen out hInv
      simp only [supAddInnerM_nil, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨hInv, fun _ _ _ _ h => h, fun _ h => absurd h List.not_mem_nil⟩
    | cons tRaw rest ih =>
      intro hr_clips seen out hInv
      simp only [supAddInnerM_cons, TimeM.ret_bind]
      set s := nextU.getD sRaw m
      set t := prevU.getD tRaw 0
      have ht_clip := hr_clips tRaw List.mem_cons_self
      have hcIr := hbd cI hcI
      have hsRaw_le_m : sRaw ≤ m := by
        rcases hs_clip with rfl | ⟨cL, hcL, _, _, _, rfl⟩
        · exact le_of_lt (lt_trans cI.lt hcIr)
        · exact le_of_lt (hbd cL hcL)
      have htRaw_le_m : tRaw ≤ m := by
        rcases ht_clip with rfl | ⟨cR, hcR, _, hR2, _, rfl⟩
        · exact le_of_lt hcIr
        · exact le_of_lt (lt_trans hR2 hcIr)
      by_cases hcond : sRaw < tRaw ∧ s < t ∧ t < m ∧ (!gridTableGet seen m s t false) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        simp only [TimeM.ret_bind]
        obtain ⟨hst_raw, hst, htm, hnot_seen⟩ := hcond
        have hsm : s < m := lt_trans hst htm
        have hns := hnext sRaw hsRaw_le_m
        change s ≤ m ∧
          (∀ y, sRaw ≤ y → y < m → uncov.getD y false = true → s ≤ y) ∧
          (s = m ∨ sRaw ≤ s ∧ s < m ∧ uncov.getD s false = true) at hns
        have hpt := hprev tRaw htRaw_le_m
        change t ≤ tRaw ∧
          (∀ y < tRaw, uncov.getD y false = true → y + 1 ≤ t) ∧
          (t = 0 ∨ 0 < t ∧ t ≤ tRaw ∧ uncov.getD (t - 1) false = true) at hpt
        have hs_props : sRaw ≤ s ∧ uncov.getD s false = true := by
          rcases hns.2.2 with h | ⟨h1, _, h3⟩
          · omega
          · exact ⟨h1, h3⟩
        have ht_props : t ≤ tRaw ∧ uncov.getD (t - 1) false = true := by
          rcases hpt.2.2 with h | ⟨_, h2, h3⟩
          · omega
          · exact ⟨h2, h3⟩
        have hspan_cond : ∀ k, sRaw ≤ k → k < tRaw → uncov.getD k false = true → s ≤ k ∧ k < t := by
          intro k h1 h2 huk
          exact ⟨hns.2.1 k h1 (lt_of_lt_of_le h2 htRaw_le_m) huk,
            by have := hpt.2.1 k h2 huk; omega⟩
        obtain ⟨hval_r, hlen_r, hsup_r, _⟩ := hrealize_clip cI hcI sRaw tRaw hs_clip ht_clip
          s t hst htm hs_props.1 ht_props.1 hs_props.2 ht_props.2 hspan_cond
        set runs := (extractUncovRunsAuxM uncov t (t - s) none []).ret
        have hsp_eq : runsSpan runs = (s, t) :=
          hspan_extract uncov s t hst hs_props.2 ht_props.2
        set seen' := gridTableSet seen m s t true
        obtain ⟨hsz, hnd, hall_out, hseen_out, huniq_out⟩ := hInv
        have hsz' : seen'.size = m * m := by
          dsimp only [seen']; rw [gridTableSet_size, hsz]
        have hget_seen' : ∀ a b, a < m → b < m →
            gridTableGet seen' m a b false =
              if a = s ∧ b = t then true else gridTableGet seen m a b false := by
          intro a b _ hb
          dsimp only [seen']
          by_cases heq : a = s ∧ b = t
          · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
            rcases heq with ⟨rfl, rfl⟩
            exact gridTableGet_set_eq hsz hsm htm true false
          · simp only [heq, ↓reduceIte]
            exact gridTableGet_set_ne htm hb (fun h => heq (Prod.ext_iff.mp h.symm)) true false
        have hnot_in_out : runs ∉ out := by
          intro hm
          have hst_seen := (hall_out runs hm).2.2.2.2.2
          rw [hsp_eq] at hst_seen
          simp [hst_seen] at hnot_seen
        have hInv' : SeenInv seen' (runs :: out) := by
          refine ⟨hsz', List.nodup_cons.mpr ⟨hnot_in_out, hnd⟩, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · refine ⟨hval_r, hlen_r, hsup_r, ?_⟩
              rw [hsp_eq]; exact ⟨hst, htm, by rw [hget_seen' s t hsm htm]; simp⟩
            · obtain ⟨a1, a2, a3, b1, b2, b3⟩ := hall_out r hr'
              refine ⟨a1, a2, a3, b1, b2, ?_⟩
              rw [hget_seen' _ _ (lt_trans b1 b2) b2]
              split_ifs <;> [rfl; exact b3]
          · intro a b ha hb hgt
            rw [hget_seen' a b ha hb] at hgt
            by_cases heq : a = s ∧ b = t
            · exact ⟨runs, List.mem_cons_self, by rw [hsp_eq, heq.1, heq.2]⟩
            · simp only [heq, ↓reduceIte] at hgt
              obtain ⟨r, hr, hsp⟩ := hseen_out a b ha hb hgt
              exact ⟨r, List.mem_cons_of_mem _ hr, hsp⟩
          · intro r₁ hr₁ r₂ hr₂ hsp_eq'
            rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;>
              rcases List.mem_cons.mp hr₂ with rfl | hr₂'
            · rfl
            · exfalso
              have hseen2 := (hall_out r₂ hr₂').2.2.2.2.2
              rw [← hsp_eq', hsp_eq] at hseen2
              simp [hseen2] at hnot_seen
            · exfalso
              have hseen1 := (hall_out r₁ hr₁').2.2.2.2.2
              rw [hsp_eq', hsp_eq] at hseen1
              simp [hseen1] at hnot_seen
            · exact huniq_out r₁ hr₁' r₂ hr₂' hsp_eq'
        obtain ⟨hInv_f, hmono_f, hcov_f⟩ :=
          ih (fun x hx => hr_clips x (List.mem_cons_of_mem _ hx)) seen' (runs :: out) hInv'
        refine ⟨hInv_f, fun a b ha hb hgt => hmono_f a b ha hb (by
          rw [hget_seen' a b ha hb]; split_ifs <;> [rfl; exact hgt]), fun tR htR h1 h2 h3 => ?_⟩
        rcases List.mem_cons.mp htR with rfl | htR'
        · exact hmono_f s t hsm htm (by rw [hget_seen' s t hsm htm]; simp)
        · exact hcov_f tR htR' h1 h2 h3
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        obtain ⟨hInv_f, hmono_f, hcov_f⟩ :=
          ih (fun x hx => hr_clips x (List.mem_cons_of_mem _ hx)) seen out hInv
        refine ⟨hInv_f, hmono_f, fun tR htR h1 h2 h3 => ?_⟩
        rcases List.mem_cons.mp htR with rfl | htR'
        · have hseen_st : gridTableGet seen m s t false = true := by
            by_contra hnf
            have hf : gridTableGet seen m s t false = false := Bool.eq_false_iff.mpr hnf
            exact hcond ⟨h1, h2, h3, by simp [hf]⟩
          exact hmono_f s t (lt_trans h2 h3) h3 hseen_st
        · exact hcov_f tR htR' h1 h2 h3
  have hMiddle_inv : ∀ (cI : CompressedInterval) (hcI : cI ∈ ci.intervals)
      (rClips lClips : List ℕ)
      (hr_clips : ∀ tRaw ∈ rClips, tRaw = cI.r ∨
        ∃ cR ∈ ci.intervals, cI.l < cR.l ∧ cR.l < cI.r ∧ cI.r < cR.r ∧ tRaw = cR.l)
      (hl_clips : ∀ sRaw ∈ lClips, sRaw = cI.l ∨
        ∃ cL ∈ ci.intervals, cL.l < cI.l ∧ cI.l < cL.r ∧ cL.r < cI.r ∧ sRaw = cL.r)
      (seen : Array Bool) (out : List (List (ℕ × ℕ))),
      SeenInv seen out →
      let diff := (tallyProperSubsM cI.l cI.r ci.intervals (Array.replicate (m + 1) 0)).ret
      let uncov := (sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)).ret
      let nextU := (buildNextUncovM uncov m m m (Array.replicate (m + 1) m)).ret
      let prevU := (buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)).ret
      let res := (supAddMiddleM uncov nextU prevU m rClips lClips seen out).ret
      SeenInv res.1 res.2 ∧
      (∀ s t, s < m → t < m → gridTableGet seen m s t false = true →
        gridTableGet res.1 m s t false = true) ∧
      (∀ sRaw ∈ lClips, ∀ tRaw ∈ rClips,
        let s := nextU.getD sRaw m
        let t := prevU.getD tRaw 0
        sRaw < tRaw → s < t → t < m → gridTableGet res.1 m s t false = true) := by
    intro cI hcI rClips lClips
    induction lClips with
    | nil =>
      intro _ _ seen out hInv
      simp only [supAddMiddleM_nil, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨hInv, fun _ _ _ _ h => h, fun _ h => absurd h List.not_mem_nil⟩
    | cons sRaw rest ih =>
      intro hr_clips hl_clips seen out hInv
      simp only [supAddMiddleM_cons, TimeM.ret_bind]
      obtain ⟨hInv1, hmono1, hcov1⟩ :=
        hInner_inv cI hcI sRaw (hl_clips sRaw List.mem_cons_self) rClips hr_clips seen out hInv
      obtain ⟨hInv2, hmono2, hcov2⟩ :=
        ih hr_clips (fun x hx => hl_clips x (List.mem_cons_of_mem _ hx)) _ _ hInv1
      refine ⟨hInv2, fun s t hs ht hgt => hmono2 s t hs ht (hmono1 s t hs ht hgt),
        fun sR hsR tR htR h1 h2 h3 => ?_⟩
      rcases List.mem_cons.mp hsR with rfl | hsR'
      · exact hmono2 _ _ (lt_trans h2 h3) h3 (hcov1 tR htR h1 h2 h3)
      · exact hcov2 sR hsR' tR htR h1 h2 h3
  have hOuter_inv : ∀ (todo : List CompressedInterval) (htodo : ∀ c ∈ todo, c ∈ ci.intervals)
      (seen : Array Bool) (out : List (List (ℕ × ℕ))),
      SeenInv seen out →
      let res := (supAddOuterM ci.intervals m todo seen out).ret
      SeenInv res.1 res.2 ∧
      (∀ s t, s < m → t < m → gridTableGet seen m s t false = true →
        gridTableGet res.1 m s t false = true) ∧
      (∀ cI ∈ todo,
        let diff := (tallyProperSubsM cI.l cI.r ci.intervals (Array.replicate (m + 1) 0)).ret
        let uncov := (sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)).ret
        let nextU := (buildNextUncovM uncov m m m (Array.replicate (m + 1) m)).ret
        let prevU := (buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)).ret
        ∀ sRaw tRaw,
          (sRaw = cI.l ∨
            ∃ cL ∈ ci.intervals, cL.l < cI.l ∧ cI.l < cL.r ∧ cL.r < cI.r ∧ sRaw = cL.r) →
          (tRaw = cI.r ∨
            ∃ cR ∈ ci.intervals, cI.l < cR.l ∧ cR.l < cI.r ∧ cI.r < cR.r ∧ tRaw = cR.l) →
          let s := nextU.getD sRaw m
          let t := prevU.getD tRaw 0
          sRaw < tRaw → s < t → t < m → gridTableGet res.1 m s t false = true) := by
    intro todo
    induction todo with
    | nil =>
      intro _ seen out hInv
      simp only [supAddOuterM_nil, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨hInv, fun _ _ _ _ h => h, fun _ h => absurd h List.not_mem_nil⟩
    | cons cI rest ih =>
      intro htodo seen out hInv
      simp only [supAddOuterM_cons, TimeM.ret_bind]
      have hcI := htodo cI List.mem_cons_self
      have hl_c : ∀ x ∈ (collectLeftClipsM cI.l cI.r ci.intervals []).ret,
          x = cI.l ∨ ∃ cL ∈ ci.intervals, cL.l < cI.l ∧ cI.l < cL.r ∧ cL.r < cI.r ∧ x = cL.r := by
        intro x hx; rw [collectLeftClipsM_mem] at hx
        rcases hx with h | h | h
        · exact Or.inl h
        · exact absurd h List.not_mem_nil
        · exact Or.inr h
      have hr_c : ∀ x ∈ (collectRightClipsM cI.l cI.r ci.intervals []).ret,
          x = cI.r ∨ ∃ cR ∈ ci.intervals, cI.l < cR.l ∧ cR.l < cI.r ∧ cI.r < cR.r ∧ x = cR.l := by
        intro x hx; rw [collectRightClipsM_mem] at hx
        rcases hx with h | h | h
        · exact Or.inl h
        · exact absurd h List.not_mem_nil
        · exact Or.inr h
      obtain ⟨hInv1, hmono1, hcov1⟩ := hMiddle_inv cI hcI _ _ hr_c hl_c seen out hInv
      obtain ⟨hInv2, hmono2, hcov2⟩ :=
        ih (fun c hc => htodo c (List.mem_cons_of_mem _ hc)) _ _ hInv1
      refine ⟨hInv2, fun s t hs ht hgt => hmono2 s t hs ht (hmono1 s t hs ht hgt),
        fun cJ hcJ sRaw tRaw hs_cl ht_cl h1 h2 h3 => ?_⟩
      rcases List.mem_cons.mp hcJ with rfl | hcJ'
      · have hs_in : sRaw ∈ (collectLeftClipsM cJ.l cJ.r ci.intervals []).ret := by
          rw [collectLeftClipsM_mem]; rcases hs_cl with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have ht_in : tRaw ∈ (collectRightClipsM cJ.l cJ.r ci.intervals []).ret := by
          rw [collectRightClipsM_mem]; rcases ht_cl with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        exact hmono2 _ _ (lt_trans h2 h3) h3 (hcov1 sRaw hs_in tRaw ht_in h1 h2 h3)
      · exact hcov2 cJ hcJ' sRaw tRaw hs_cl ht_cl h1 h2 h3
  -- Instantiate on the full run!
  have hInit : SeenInv (gridTableInit m false) [] := by
    refine ⟨gridTableInit_size m false, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
      fun s t _ _ hgt => ?_, fun _ h => absurd h List.not_mem_nil⟩
    rw [gridTableGet_init] at hgt
    exact Bool.noConfusion hgt
  obtain ⟨hFinal, _, hAllCov⟩ := hOuter_inv ci.intervals (fun _ h => h)
    (gridTableInit m false) [] hInit
  obtain ⟨_, hout_nd, hall_out, hseen_out, _⟩ := hFinal
  simp only [computeSupAddExposedM_eq, TimeM.ret_bind, TimeM.ret_pure]
  set res := (supAddOuterM ci.intervals m ci.intervals (gridTableInit m false) []).ret
  set out := res.2
  -- Show `E ∈ supAddExposedPartsFinset ℐ ↔ ∃ runs ∈ out, setOfRuns ci.pts runs = E`
  have hout_ex : ∀ E : Set ℝ, E ∈ supAddExposedPartsFinset ℐ ↔
      ∃ runs ∈ out, setOfRuns ci.pts runs = E := by
    intro E
    constructor
    · intro hE
      obtain ⟨hEne, σ, hno, k, hE_eq⟩ := mem_supAddExposedPartsFinset.mp hE
      obtain ⟨cI, hcI, hcIr, hIs, hIe⟩ := (hmem (σ k)).mp (σ k).2
      have hI_eq : (σ k : RealInterval) = g.intervalOfIdx cI.l cI.r cI.lt hcIr :=
        RealInterval.ext hIs hIe
      -- Pick max left-clipper `sRaw` and min right-clipper `tRaw` among `beforeSet σ k`
      let leftSet : Finset ℕ := insert cI.l ((ci.intervals.filter fun c =>
        ∃ hc : c.r < m, g.intervalOfIdx c.l c.r c.lt hc ∈ beforeSet σ k ∧
          c.l < cI.l ∧ cI.l < c.r ∧ c.r < cI.r).map (·.r)).toFinset
      let rightSet : Finset ℕ := insert cI.r ((ci.intervals.filter fun c =>
        ∃ hc : c.r < m, g.intervalOfIdx c.l c.r c.lt hc ∈ beforeSet σ k ∧
          cI.l < c.l ∧ c.l < cI.r ∧ cI.r < c.r).map (·.l)).toFinset
      set sRaw := leftSet.max' (Finset.insert_nonempty _ _) with hsRaw_def
      set tRaw := rightSet.min' (Finset.insert_nonempty _ _) with htRaw_def
      have hs_cl : sRaw = cI.l ∨
          ∃ cL ∈ ci.intervals, cL.l < cI.l ∧ cI.l < cL.r ∧ cL.r < cI.r ∧ sRaw = cL.r := by
        have hm := Finset.max'_mem leftSet (Finset.insert_nonempty _ _)
        rw [← hsRaw_def] at hm
        simp only [leftSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
          List.mem_filter] at hm
        rcases hm with h | ⟨cL, ⟨hcL, hdec⟩, h⟩
        · exact Or.inl h
        · obtain ⟨_, _, h1, h2, h3⟩ := of_decide_eq_true hdec
          exact Or.inr ⟨cL, hcL, h1, h2, h3, h.symm⟩
      have ht_cl : tRaw = cI.r ∨
          ∃ cR ∈ ci.intervals, cI.l < cR.l ∧ cR.l < cI.r ∧ cI.r < cR.r ∧ tRaw = cR.l := by
        have hm := Finset.min'_mem rightSet (Finset.insert_nonempty _ _)
        rw [← htRaw_def] at hm
        simp only [rightSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
          List.mem_filter] at hm
        rcases hm with h | ⟨cR, ⟨hcR, hdec⟩, h⟩
        · exact Or.inl h
        · obtain ⟨_, _, h1, h2, h3⟩ := of_decide_eq_true hdec
          exact Or.inr ⟨cR, hcR, h1, h2, h3, h.symm⟩
      have hs_ge_l : cI.l ≤ sRaw := Finset.le_max' leftSet cI.l (Finset.mem_insert_self _ _)
      have ht_le_r : tRaw ≤ cI.r := Finset.min'_le rightSet cI.r (Finset.mem_insert_self _ _)
      -- Identify `E` on `g` via `uncov` and `[sRaw, tRaw)`!
      set diff := (tallyProperSubsM cI.l cI.r ci.intervals (Array.replicate (m + 1) 0)).ret
      set uncov := (sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)).ret
      set nextU := (buildNextUncovM uncov m m m (Array.replicate (m + 1) m)).ret
      set prevU := (buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)).ret
      obtain ⟨_, huncov⟩ := sweepUncovAuxM_spec cI.l cI.r m ci.intervals hbd
      obtain ⟨_, hnext⟩ := buildNextUncovM_spec uncov m m m (le_refl m)
        (Array.replicate (m + 1) m) (by simp) (le_refl m) (fun _ h1 h2 => by omega)
        (Or.inl rfl) (fun x h1 h2 => by
          have hxm : x = m := by omega
          subst hxm
          refine ⟨by simp, fun y hy1 hy2 => by omega,
            Or.inl (by rw [array_getD_eq_getElem _ (by simp)]; simp)⟩)
      obtain ⟨_, hprev⟩ := buildPrevUncovEndM_spec uncov m m 0 (le_refl m)
        (Array.replicate (m + 1) 0) (by simp) (by omega) (fun _ h => by omega)
        (Or.inl rfl) (fun x hx => by
          have hx0 : x = 0 := by omega
          subst hx0
          refine ⟨by simp, fun _ h => by omega,
            Or.inl (by rw [array_getD_eq_getElem _ (by simp)]; simp)⟩)
      have hE_cells : ∀ cell : Fin g.numCells,
          (g.cellInterval cell).startPt ∈ E ↔
            sRaw ≤ cell.val ∧ cell.val < tRaw ∧ uncov.getD cell.val false = true := by
        intro cell
        have hcell_m : cell.val < m := by
          have := lt_of_lt_of_eq cell.isLt (EndpointGrid.numCells_eq _)
          simp only [g, Array.length_toList] at this
          omega
        rw [← hE_eq, exposedPart_eq, Set.mem_sdiff, huncov cell.val hcell_m]
        constructor
        · rintro ⟨hxI, hnot_bef⟩
          have hx_m : (g.cellInterval cell).startPt ∈ g.setOfMask (g.maskOfIdx cI.l cI.r) := by
            rw [g.setOfMask_maskOfIdx cI.lt hcIr, ← hI_eq]; exact hxI
          obtain ⟨c', hc'_m, hxc'⟩ := g.mem_setOfMask.mp hx_m
          have hc'_eq : c' = cell := by
            by_contra hne
            exact Set.disjoint_left.mp (g.cellSet_disjoint hne) hxc' (RealInterval.startPt_mem _)
          obtain ⟨h1, h2⟩ := g.mem_maskOfIdx.mp (hc'_eq ▸ hc'_m)
          have hge_s : sRaw ≤ cell.val := by
            rcases hs_cl with h | ⟨cL, hcL, hL1, hL2, hL3, h⟩
            · omega
            · have hm := Finset.max'_mem leftSet (Finset.insert_nonempty _ _)
              rw [← hsRaw_def] at hm
              simp only [leftSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                List.mem_filter] at hm
              rcases hm with h0 | ⟨cL', ⟨_, hdec⟩, h0⟩
              · omega
              · obtain ⟨hcLr', hKL'_bef, h1', _, _⟩ := of_decide_eq_true hdec
                by_contra hlt; push Not at hlt
                have hx_KL : (g.cellInterval cell).startPt ∈
                    (g.intervalOfIdx cL'.l cL'.r cL'.lt hcLr').toSet := by
                  rw [← g.setOfMask_maskOfIdx cL'.lt hcLr']
                  exact g.mem_setOfMask.mpr ⟨cell, g.mem_maskOfIdx.mpr ⟨by omega, by omega⟩,
                    RealInterval.startPt_mem _⟩
                exact hnot_bef (mem_coveredArea.mpr ⟨_, hKL'_bef, hx_KL⟩)
          have hlt_t : cell.val < tRaw := by
            have hm := Finset.min'_mem rightSet (Finset.insert_nonempty _ _)
            rw [← htRaw_def] at hm
            simp only [rightSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
              List.mem_filter] at hm
            rcases hm with h0 | ⟨cR', ⟨_, hdec⟩, h0⟩
            · omega
            · obtain ⟨hcRr', hKR'_bef, _, _, h3'⟩ := of_decide_eq_true hdec
              by_contra hge; push Not at hge
              have hx_KR : (g.cellInterval cell).startPt ∈
                  (g.intervalOfIdx cR'.l cR'.r cR'.lt hcRr').toSet := by
                rw [← g.setOfMask_maskOfIdx cR'.lt hcRr']
                exact g.mem_setOfMask.mpr ⟨cell, g.mem_maskOfIdx.mpr ⟨by omega, by omega⟩,
                  RealInterval.startPt_mem _⟩
              exact hnot_bef (mem_coveredArea.mpr ⟨_, hKR'_bef, hx_KR⟩)
          refine ⟨hge_s, hlt_t, h1, h2, ?_⟩
          rintro ⟨cK, hcK, hk1, hk2, hk3, hk4, hk5⟩
          have hcKr := hbd cK hcK
          let K := g.intervalOfIdx cK.l cK.r cK.lt hcKr
          have hK_mem : K ∈ ℐ := (hmem K).mpr ⟨cK, hcK, hcKr, rfl, rfl⟩
          have hK_sub_I : IsProperSubinterval K (σ k) := by
            rw [hI_eq, isProperSubinterval_iff]
            refine ⟨g.getElem_le_getElem (lt_trans cI.lt hcIr) (lt_trans cK.lt hcKr) hk1,
              g.getElem_le_getElem hcKr hcIr hk2, fun heq => by
                have := g.getElem_inj (lt_trans cK.lt hcKr) (lt_trans cI.lt hcIr)
                  (congrArg RealInterval.startPt heq)
                have := g.getElem_inj hcKr hcIr (congrArg RealInterval.endPt heq)
                omega⟩
          have hK_bef : K ∈ beforeSet σ k := by
            let idxK := σ.symm ⟨K, hK_mem⟩
            have hne : idxK ≠ k := fun h =>
              ((isProperSubinterval_iff _ _).mp hK_sub_I).2.2
                (by have := congrArg (fun a => (σ a : RealInterval)) h; simpa [idxK] using this)
            have hlt : idxK < k := by
              rcases lt_or_gt_of_ne hne with h | h
              · exact h
              · exfalso
                exact (noIntervalBeforeProperSubinterval_iff σ).mp hno k idxK h
                  (by simpa [idxK] using hK_sub_I)
            exact (mem_beforeSet σ k).mpr ⟨idxK, hlt, by simp [idxK]⟩
          have hxK : (g.cellInterval cell).startPt ∈ K.toSet := by
            rw [← g.setOfMask_maskOfIdx cK.lt hcKr]
            exact g.mem_setOfMask.mpr ⟨cell, g.mem_maskOfIdx.mpr ⟨hk4, hk5⟩,
              RealInterval.startPt_mem _⟩
          exact hnot_bef (mem_coveredArea.mpr ⟨K, hK_bef, hxK⟩)
        · rintro ⟨hge_s, hlt_t, h1, h2, hnotSub⟩
          have hxI : (g.cellInterval cell).startPt ∈ (σ k : RealInterval).toSet := by
            rw [hI_eq, ← g.setOfMask_maskOfIdx cI.lt hcIr]
            exact g.mem_setOfMask.mpr ⟨cell, g.mem_maskOfIdx.mpr ⟨h1, h2⟩,
              RealInterval.startPt_mem _⟩
          refine ⟨hxI, fun hcov => ?_⟩
          obtain ⟨K, hK_bef, hxK⟩ := mem_coveredArea.mp hcov
          obtain ⟨cK, hcK, hcKr, hKs, hKe⟩ := (hmem K).mp (beforeSet_subset σ k hK_bef)
          have hK_eq : K = g.intervalOfIdx cK.l cK.r cK.lt hcKr := RealInterval.ext hKs hKe
          have hcK_cell : cK.l ≤ cell.val ∧ cell.val < cK.r := by
            rw [hK_eq, ← g.setOfMask_maskOfIdx cK.lt hcKr, g.mem_setOfMask] at hxK
            obtain ⟨c', hc'_m, hxc'⟩ := hxK
            have hc'_eq : c' = cell := by
              by_contra hne
              exact Set.disjoint_left.mp (g.cellSet_disjoint hne) hxc' (RealInterval.startPt_mem _)
            exact g.mem_maskOfIdx.mp (hc'_eq ▸ hc'_m)
          by_cases hl : cK.l < cI.l
          · by_cases hr : cK.r < cI.r
            · have hmem_L : cK.r ∈ leftSet := by
                simp only [leftSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                  List.mem_filter]
                exact Or.inr ⟨cK, ⟨hcK,
                  decide_eq_true ⟨hcKr, hK_eq ▸ hK_bef, hl, by omega, hr⟩⟩, rfl⟩
              have := Finset.le_max' leftSet cK.r hmem_L
              omega
            · -- `K` covers all of `I`, contradicting `E.Nonempty`
              obtain ⟨y, hyE⟩ := hEne
              rw [← hE_eq, exposedPart_eq] at hyE
              have hyK : y ∈ K.toSet := by
                rw [hI_eq] at hyE
                rw [hK_eq]
                exact ⟨le_trans (g.getElem_le_getElem (lt_trans cK.lt hcKr) (lt_trans cI.lt hcIr)
                    (le_of_lt hl)) hyE.1.1,
                  lt_of_lt_of_le hyE.1.2 (g.getElem_le_getElem hcIr hcKr (by omega))⟩
              exact hyE.2 (mem_coveredArea.mpr ⟨K, hK_bef, hyK⟩)
          · by_cases hr : cI.r < cK.r
            · by_cases hl2 : cI.l < cK.l
              · have hmem_R : cK.l ∈ rightSet := by
                  simp only [rightSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                    List.mem_filter]
                  exact Or.inr ⟨cK, ⟨hcK,
                    decide_eq_true ⟨hcKr, hK_eq ▸ hK_bef, hl2, by omega, hr⟩⟩, rfl⟩
                have := Finset.min'_le rightSet cK.l hmem_R
                omega
              · obtain ⟨y, hyE⟩ := hEne
                rw [← hE_eq, exposedPart_eq] at hyE
                have hyK : y ∈ K.toSet := by
                  rw [hI_eq] at hyE
                  rw [hK_eq]
                  exact ⟨le_trans (g.getElem_le_getElem (lt_trans cK.lt hcKr) (lt_trans cI.lt hcIr)
                      (by omega)) hyE.1.1,
                    lt_of_lt_of_le hyE.1.2 (g.getElem_le_getElem hcIr hcKr (le_of_lt hr))⟩
                exact hyE.2 (mem_coveredArea.mpr ⟨K, hK_bef, hyK⟩)
            · -- `cI.l ≤ cK.l ∧ cK.r ≤ cI.r`: proper subinterval (since `K ≠ σ k`!)
              have hne_K : K ≠ (σ k : RealInterval) := fun h => by
                obtain ⟨j, hjk, hjeq⟩ := (mem_beforeSet σ k).mp hK_bef
                exact ne_of_lt hjk (σ.injective (Subtype.ext (hjeq.trans h)))
              have hstrict : cI.l < cK.l ∨ cK.r < cI.r := by
                by_contra hno'; push Not at hno'
                have hl_eq : cK.l = cI.l := by omega
                have hr_eq : cK.r = cI.r := by omega
                exact hne_K (by
                  rw [hK_eq, hI_eq]
                  exact RealInterval.ext
                    (by change ci.pts[cK.l]'_ = ci.pts[cI.l]'_; simp only [hl_eq])
                    (by change ci.pts[cK.r]'_ = ci.pts[cI.r]'_; simp only [hr_eq]))
              exact hnotSub ⟨cK, hcK, by omega, by omega, hstrict, hcK_cell.1, hcK_cell.2⟩
      -- Pick any cell in `E` to get `sRaw < tRaw`, `s < t < m`
      obtain ⟨y0, hy0⟩ := hEne
      have hy0_I : y0 ∈ (g.intervalOfIdx cI.l cI.r cI.lt hcIr).toSet :=
        hI_eq ▸ exposedPart_subset σ k (hE_eq.symm ▸ hy0)
      rw [← g.setOfMask_maskOfIdx cI.lt hcIr, g.mem_setOfMask] at hy0_I
      obtain ⟨cell0, _, hy0_c⟩ := hy0_I
      have hcell0_E : (g.cellInterval cell0).startPt ∈ E := by
        -- Cell `cell0` is contained in `E` (since `E` is a union of cells on `g`)
        rw [← hE_eq, exposedPart_eq] at hy0 ⊢
        refine ⟨(by
          rw [hI_eq, ← g.setOfMask_maskOfIdx cI.lt hcIr]
          exact g.mem_setOfMask.mpr ⟨cell0, g.mem_maskOfIdx.mpr (by
            have := g.mem_setOfMask.mp ((g.setOfMask_maskOfIdx cI.lt hcIr).symm ▸ (hI_eq ▸ hy0.1))
            obtain ⟨c', hc', hxc'⟩ := this
            have heq : c' = cell0 := by
              by_contra hne; exact Set.disjoint_left.mp (g.cellSet_disjoint hne) hxc' hy0_c
            exact g.mem_maskOfIdx.mp (heq ▸ hc')), RealInterval.startPt_mem _⟩), fun hcov => ?_⟩
        obtain ⟨K, hK_bef, h0K⟩ := mem_coveredArea.mp hcov
        obtain ⟨cK, hcK, hcKr, hKs, hKe⟩ := (hmem K).mp (beforeSet_subset σ k hK_bef)
        have hK_eq : K = g.intervalOfIdx cK.l cK.r cK.lt hcKr := RealInterval.ext hKs hKe
        rw [hK_eq, ← g.setOfMask_maskOfIdx cK.lt hcKr, g.mem_setOfMask] at h0K
        obtain ⟨c', hc', hxc'⟩ := h0K
        have heq : c' = cell0 := by
          by_contra hne
          exact Set.disjoint_left.mp (g.cellSet_disjoint hne) hxc' (RealInterval.startPt_mem _)
        have hy0_K : y0 ∈ K.toSet := by
          rw [hK_eq, ← g.setOfMask_maskOfIdx cK.lt hcKr]
          exact g.mem_setOfMask.mpr ⟨cell0, heq ▸ hc', hy0_c⟩
        exact hy0.2 (mem_coveredArea.mpr ⟨K, hK_bef, hy0_K⟩)
      obtain ⟨hc0_1, hc0_2, hc0_u⟩ := (hE_cells cell0).mp hcell0_E
      have hsRaw_le_m : sRaw ≤ m := by
        rcases hs_cl with h | ⟨cL, hcL, _, _, _, h⟩
        · rw [h]; exact le_of_lt (lt_trans cI.lt hcIr)
        · rw [h]; exact le_of_lt (hbd cL hcL)
      have htRaw_le_m : tRaw ≤ m := le_trans ht_le_r (le_of_lt hcIr)
      set s := nextU.getD sRaw m
      set t := prevU.getD tRaw 0
      have hcell0_m : cell0.val < m := by
        have := lt_of_lt_of_eq cell0.isLt (EndpointGrid.numCells_eq _)
        simp only [g, Array.length_toList] at this; omega
      have hs_le_c0 : s ≤ cell0.val := (hnext sRaw hsRaw_le_m).2.1 cell0.val hc0_1 hcell0_m hc0_u
      have hc0_lt_t : cell0.val + 1 ≤ t := (hprev tRaw htRaw_le_m).2.1 cell0.val hc0_2 hc0_u
      have hst : s < t := by omega
      have htm : t < m := lt_of_le_of_lt (hprev tRaw htRaw_le_m).1 (lt_of_le_of_lt ht_le_r hcIr)
      have hseen_st : gridTableGet res.1 m s t false = true :=
        hAllCov cI hcI sRaw tRaw hs_cl ht_cl (by omega) hst htm
      obtain ⟨runs, hruns_out, hruns_sp⟩ := hseen_out s t (lt_trans hst htm) htm hseen_st
      refine ⟨runs, hruns_out, ?_⟩
      -- Both `setOfRuns ci.pts runs` and `E` lie in `supAddExposedPartsFinset ℐ` with span `(s,t)`.
      have hE_runs : setOfRuns ci.pts runs ∈ supAddExposedPartsFinset ℐ :=
        (hall_out runs hruns_out).2.2.1
      have hval_runs := isValidCompressedRuns_iff.mp (hall_out runs hruns_out).1
      -- Both `setOfRuns ci.pts runs` and `E` have span `(ci.pts[s], ci.pts[t])`.
      have hdec_runs : IsIntervalDecomposition (setOfRuns ci.pts runs)
          (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) => g.intervalOfIdx q.1 q.2 hq.1 hq.2)
            (fun q hq => hval_runs.2.2 q hq)) := by
        have hpw_r : (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
            g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hval_runs.2.2 q hq)).Pairwise
            (fun A B => A.endPt < B.startPt) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_pmap] at ha hb
          simp only [List.getElem_pmap]
          have hrel := List.pairwise_iff_getElem.mp hval_runs.2.1 a b ha hb hab
          have hba := hval_runs.2.2 runs[a] (List.getElem_mem ha)
          have hbb := hval_runs.2.2 runs[b] (List.getElem_mem hb)
          exact g.getElem_lt_getElem hba.2 (lt_trans hbb.1 hbb.2) hrel
        refine isIntervalDecomposition_iff.mpr ⟨hpw_r, ?_⟩
        ext x; simp only [mem_setOfRuns, Set.mem_iUnion, exists_prop, List.mem_pmap]
        constructor
        · rintro ⟨q, hq, hx⟩
          have hqb := hval_runs.2.2 q hq
          refine ⟨g.intervalOfIdx q.1 q.2 hqb.1 hqb.2, ⟨q, hq, rfl⟩, ?_⟩
          rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
            array_getD_eq_getElem ci.pts hqb.2] at hx
          exact hx
        · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
          have hqb := hval_runs.2.2 q hq
          refine ⟨q, hq, ?_⟩
          rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
            array_getD_eq_getElem ci.pts hqb.2]
          exact hx
      have hne_pmap : (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hval_runs.2.2 q hq)) ≠ [] := by
        intro h; exact hval_runs.1 (by simpa using congrArg List.length h)
      obtain ⟨hst_r, _, _, hchar_r⟩ :=
        supAddExposed_eq_span_sdiff_properSubs hE_runs hdec_runs hne_pmap
      obtain ⟨csE, hcsE⟩ := exists_intervalDecomposition_of_mem_exposedParts
        (mem_exposedParts.mpr ⟨⟨y0, hy0⟩, σ, k, hE_eq⟩)
      have hne_csE : csE ≠ [] := by
        intro h; have hy0' := hy0; rw [hcsE.union_eq, h] at hy0'; simp at hy0'
      obtain ⟨hst_E, _, _, hchar_E⟩ := supAddExposed_eq_span_sdiff_properSubs hE hcsE hne_csE
      -- Both spans equal `(ci.pts[s], ci.pts[t])`!
      obtain ⟨q0, rest, hruns⟩ := List.exists_cons_of_ne_nil hval_runs.1
      have hsp_pair : q0.1 = s ∧ ((q0 :: rest).getLast (List.cons_ne_nil _ _)).2 = t := by
        simpa [hruns, runsSpan] using hruns_sp
      have hq0_s : (runs[0]'(List.length_pos_of_ne_nil hval_runs.1)).1 = s := by
        simp only [hruns, List.getElem_cons_zero]
        exact hsp_pair.1
      have hql_t : (runs[runs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hval_runs.1)
          Nat.zero_lt_one)).2 = t := by
        have hlast : (q0 :: rest)[(q0 :: rest).length - 1]'(Nat.sub_lt (by simp) Nat.zero_lt_one) =
            (q0 :: rest).getLast (List.cons_ne_nil _ _) := (List.getLast_eq_getElem _).symm
        simp only [hruns]
        rw [hlast]
        exact hsp_pair.2
      have hsp_r_s : ((runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hval_runs.2.2 q hq))[0]'(
            List.length_pos_of_ne_nil hne_pmap)).startPt =
          ci.pts[s]'(lt_trans hst htm) := by
        simp only [List.getElem_pmap]
        change ci.pts[(runs[0]'(List.length_pos_of_ne_nil hval_runs.1)).1]'_ = ci.pts[s]'_
        simp only [hq0_s]
      have hsp_r_t : ((runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hval_runs.2.2 q hq))[
            (runs.pmap _ _).length - 1]'(
              Nat.sub_lt (List.length_pos_of_ne_nil hne_pmap) Nat.zero_lt_one)).endPt =
          ci.pts[t]'htm := by
        simp only [List.getElem_pmap, List.length_pmap]
        change ci.pts[(runs[runs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hval_runs.1)
          Nat.zero_lt_one)).2]'_ = ci.pts[t]'htm
        simp only [hql_t]
      have hns_s := hnext sRaw hsRaw_le_m
      change s ≤ m ∧
        (∀ y, sRaw ≤ y → y < m → uncov.getD y false = true → s ≤ y) ∧
        (s = m ∨ sRaw ≤ s ∧ s < m ∧ uncov.getD s false = true) at hns_s
      have hpt_t := hprev tRaw htRaw_le_m
      change t ≤ tRaw ∧
        (∀ y < tRaw, uncov.getD y false = true → y + 1 ≤ t) ∧
        (t = 0 ∨ 0 < t ∧ t ≤ tRaw ∧ uncov.getD (t - 1) false = true) at hpt_t
      have hsp_E_s : (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt =
          ci.pts[s]'(lt_trans hst htm) := by
        have hns := hns_s.2.2
        have hs_in_E : ci.pts[s]'(lt_trans hst htm) ∈ E := by
          rcases hns with hm_eq | ⟨hs1, hs2, hsu⟩
          · omega
          · have hcell_s : s < g.numCells := by
              rw [EndpointGrid.numCells_eq]; simp only [g, Array.length_toList]; omega
            refine (hE_cells ⟨s, hcell_s⟩).mpr ?_
            change sRaw ≤ s ∧ s < tRaw ∧ uncov.getD s false = true
            exact ⟨hs1, lt_of_lt_of_le hst hpt_t.1, hsu⟩
        have hle1 : (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt ≤
            ci.pts[s]'(lt_trans hst htm) := by
          obtain ⟨C, hC, hxC⟩ := hcsE.mem_iff.mp hs_in_E
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC
          rcases eq_or_lt_of_le (Nat.zero_le idx) with rfl | hpos
          · exact hxC.1
          · have hpw := (List.pairwise_iff_getElem.mp hcsE.pairwise) 0 idx
              (List.length_pos_of_ne_nil hne_csE) hidx hpos
            linarith [(csE[0]'(List.length_pos_of_ne_nil hne_csE)).lt, hxC.1]
        have hle2 : ci.pts[s]'(lt_trans hst htm) ≤
            (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt := by
          have hc0_in : (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt ∈ E :=
            hcsE.mem_iff.mpr ⟨_, List.getElem_mem _, RealInterval.startPt_mem _⟩
          have hc0_I : (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt ∈
              (g.intervalOfIdx cI.l cI.r cI.lt hcIr).toSet :=
            hI_eq ▸ exposedPart_subset σ k (hE_eq.symm ▸ hc0_in)
          rw [← g.setOfMask_maskOfIdx cI.lt hcIr, g.mem_setOfMask] at hc0_I
          obtain ⟨cell, _, hc0_cell⟩ := hc0_I
          have hcell_lt : cell.val < m := by
            have := lt_of_lt_of_eq cell.isLt (EndpointGrid.numCells_eq _)
            simp only [g, Array.length_toList] at this; omega
          have hcell_E : (g.cellInterval cell).startPt ∈ E := by
            -- `startPt` of `csE[0]` equals `(g.cellInterval cell).startPt`!
            have hcell_sub : (g.cellInterval cell).startPt ≤
                (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt := hc0_cell.1
            by_contra hnot
            -- `startPt` of `csE[0]` is a grid endpoint, so it cannot lie strictly inside `cell`.
            have h0_ep := (supAddExposed_eq_span_sdiff_properSubs hE hcsE hne_csE).2.1
            have h0_pts : (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt ∈ ci.pts.toList := by
              obtain ⟨K, hK, hKeq⟩ := mem_endpointsFinset.mp h0_ep
              obtain ⟨cK, _, hcKr, hKs, hKe⟩ := (hmem K).mp hK
              rcases hKeq with h | h
              · rw [h, hKs]; exact List.getElem_mem _
              · rw [h, hKe]; exact List.getElem_mem _
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h0_pts
            have hidx_eq : idx = cell.val := by
              rcases lt_trichotomy idx cell.val with h1 | h2 | h3
              · have := g.getElem_lt_getElem hidx hcell_lt h1
                change ci.pts.toList[idx]'hidx < (g.cellInterval cell).startPt at this
                rw [hget] at this; linarith
              · exact h2
              · have hk1 : cell.val + 1 < g.pts.length := by
                  have := lt_of_lt_of_eq cell.isLt (EndpointGrid.numCells_eq _)
                  simp only [g, Array.length_toList] at this ⊢; omega
                have := g.getElem_le_getElem (i := cell.val + 1) hk1 hidx (by omega)
                change (g.cellInterval cell).endPt ≤ ci.pts.toList[idx]'hidx at this
                rw [hget] at this; linarith [hc0_cell.2]
            have hpt_eq : (g.cellInterval cell).startPt =
                (csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt := by
              rw [← hget]
              change ci.pts.toList[cell.val]'_ = ci.pts.toList[idx]'hidx
              simp only [hidx_eq]
            exact hnot (hpt_eq ▸ hc0_in)
          obtain ⟨hc1, _, hcu⟩ := (hE_cells cell).mp hcell_E
          have hs_le_c : s ≤ cell.val := hns_s.2.1 cell.val hc1 hcell_lt hcu
          exact le_trans (g.getElem_le_getElem (lt_trans hst htm) hcell_lt hs_le_c) hc0_cell.1
        exact le_antisymm hle1 hle2
      have hsp_E_t : (csE[csE.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_csE)
          Nat.zero_lt_one)).endPt = ci.pts[t]'htm := by
        set cl := csE[csE.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_csE)
          Nat.zero_lt_one)
        have hpt := hpt_t.2.2
        have hle1 : ci.pts[t]'htm ≤ cl.endPt := by
          rcases hpt with h0 | ⟨ht1, ht2, htu⟩
          · omega
          · have hcell_t : t - 1 < g.numCells := by
              rw [EndpointGrid.numCells_eq]; simp only [g, Array.length_toList]; omega
            have hct_E : (g.cellInterval ⟨t - 1, hcell_t⟩).startPt ∈ E := by
              refine (hE_cells ⟨t - 1, hcell_t⟩).mpr ?_
              change sRaw ≤ t - 1 ∧ t - 1 < tRaw ∧ uncov.getD (t - 1) false = true
              exact ⟨by omega, by omega, htu⟩
            -- The cell `⟨t - 1, _⟩` lies in `E`, so its right end `ci.pts[t] ≤ cl.endPt`.
            obtain ⟨C, hC, hxC⟩ := hcsE.mem_iff.mp hct_E
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC
            have hC_le_cl : csE[idx].endPt ≤ cl.endPt := by
              rcases eq_or_lt_of_le (show idx ≤ csE.length - 1 by omega) with heq | hlt
              · have : csE[idx]'hidx = cl := by dsimp only [cl]; congr 1
                rw [this]
              · have hpw := (List.pairwise_iff_getElem.mp hcsE.pairwise) idx (csE.length - 1)
                  hidx (by omega) hlt
                linarith [cl.lt]
            -- Since `cl.endPt` is a grid point above `ci.pts[t - 1]`, `ci.pts[t] ≤ cl.endPt`.
            have hcl_ep := (supAddExposed_eq_span_sdiff_properSubs hE hcsE hne_csE).2.2.1
            have hcl_pts : cl.endPt ∈ ci.pts.toList := by
              obtain ⟨K, hK, hKeq⟩ := mem_endpointsFinset.mp hcl_ep
              obtain ⟨cK, _, hcKr, hKs, hKe⟩ := (hmem K).mp hK
              rcases hKeq with h | h
              · rw [h, hKs]; exact List.getElem_mem _
              · rw [h, hKe]; exact List.getElem_mem _
            obtain ⟨idx_e, hidx_e, hget_e⟩ := List.getElem_of_mem hcl_pts
            have hlt_e : (g.cellInterval ⟨t - 1, hcell_t⟩).startPt < cl.endPt :=
              lt_of_lt_of_le hxC.2 hC_le_cl
            have hge_idx : t ≤ idx_e := by
              by_contra hlt_i; push Not at hlt_i
              have := g.getElem_le_getElem hidx_e (by omega : t - 1 < m) (by omega)
              change ci.pts.toList[idx_e]'hidx_e ≤ (g.cellInterval ⟨t - 1, hcell_t⟩).startPt at this
              rw [hget_e] at this; linarith
            rw [← hget_e]
            exact g.getElem_le_getElem htm hidx_e hge_idx
        have hle2 : cl.endPt ≤ ci.pts[t]'htm := by
          have hcl_ep := (supAddExposed_eq_span_sdiff_properSubs hE hcsE hne_csE).2.2.1
          have hcl_pts : cl.endPt ∈ ci.pts.toList := by
            obtain ⟨K, hK, hKeq⟩ := mem_endpointsFinset.mp hcl_ep
            obtain ⟨cK, _, hcKr, hKs, hKe⟩ := (hmem K).mp hK
            rcases hKeq with h | h
            · rw [h, hKs]; exact List.getElem_mem _
            · rw [h, hKe]; exact List.getElem_mem _
          obtain ⟨idx_e, hidx_e, hget_e⟩ := List.getElem_of_mem hcl_pts
          have hidx_e_m : idx_e < m := by simpa [Array.length_toList] using hidx_e
          by_contra hgt; push Not at hgt
          have hidx_gt_t : t < idx_e := by
            by_contra hle_i; push Not at hle_i
            have := g.getElem_le_getElem hidx_e htm hle_i
            change ci.pts.toList[idx_e]'hidx_e ≤ ci.pts[t]'htm at this
            rw [hget_e] at this; linarith
          -- Then `idx_e - 1 ≥ t` is a cell whose midpoint (and start) lies in `cl ⊆ E`!
          have hcell_idx : idx_e - 1 < g.numCells := by
            rw [EndpointGrid.numCells_eq]; simp only [g, Array.length_toList]; omega
          have hidx1_m : idx_e - 1 < m := by omega
          have hget_e' : ci.pts[idx_e]'hidx_e_m = cl.endPt := hget_e
          have hy_in_cell :
              (max cl.startPt (ci.pts[idx_e - 1]'hidx1_m) + ci.pts[idx_e]'hidx_e_m) / 2 ∈
                (g.cellInterval ⟨idx_e - 1, hcell_idx⟩).toSet := by
            have hlt1 : ci.pts[idx_e - 1]'hidx1_m < ci.pts[idx_e]'hidx_e_m :=
              g.getElem_lt_getElem hidx1_m hidx_e_m (by omega)
            have hlt2 : cl.startPt < ci.pts[idx_e]'hidx_e_m := hget_e'.symm ▸ cl.lt
            have hst_eq : (g.cellInterval ⟨idx_e - 1, hcell_idx⟩).startPt =
                ci.pts[idx_e - 1]'hidx1_m := rfl
            have hend_eq : (g.cellInterval ⟨idx_e - 1, hcell_idx⟩).endPt =
                ci.pts[idx_e]'hidx_e_m := by
              change ci.pts[idx_e - 1 + 1]'_ = ci.pts[idx_e]'hidx_e_m
              simp only [Nat.sub_add_cancel (by omega : 1 ≤ idx_e)]
            rw [RealInterval.mem_toSet_iff, hst_eq, hend_eq]
            exact ⟨by linarith [le_max_right cl.startPt (ci.pts[idx_e - 1]'hidx1_m),
                max_lt hlt2 hlt1],
              by linarith [max_lt hlt2 hlt1]⟩
          have hy_in_E :
              (max cl.startPt (ci.pts[idx_e - 1]'hidx1_m) + ci.pts[idx_e]'hidx_e_m) / 2 ∈ E := by
            have hlt1 : ci.pts[idx_e - 1]'hidx1_m < ci.pts[idx_e]'hidx_e_m :=
              g.getElem_lt_getElem hidx1_m hidx_e_m (by omega)
            have hlt2 : cl.startPt < ci.pts[idx_e]'hidx_e_m := hget_e'.symm ▸ cl.lt
            refine hcsE.mem_iff.mpr ⟨cl, List.getElem_mem _, ?_⟩
            rw [RealInterval.mem_toSet_iff, ← hget_e']
            exact ⟨by linarith [le_max_left cl.startPt (ci.pts[idx_e - 1]'hidx1_m),
                max_lt hlt2 hlt1],
              by linarith [max_lt hlt2 hlt1]⟩
          -- Hence `(g.cellInterval ⟨idx_e - 1, hcell_idx⟩).startPt ∈ E`!
          have hcell_in_E : (g.cellInterval ⟨idx_e - 1, hcell_idx⟩).startPt ∈ E := by
            rw [← hE_eq, exposedPart_eq] at hy_in_E ⊢
            have hy_mask := g.mem_setOfMask.mp ((g.setOfMask_maskOfIdx cI.lt hcIr).symm ▸
              (hI_eq ▸ hy_in_E.1))
            obtain ⟨c', hc', hy_c'⟩ := hy_mask
            have hc'_eq : c' = ⟨idx_e - 1, hcell_idx⟩ := by
              by_contra hne
              exact Set.disjoint_left.mp (g.cellSet_disjoint hne) hy_c' hy_in_cell
            refine ⟨(by
              rw [hI_eq, ← g.setOfMask_maskOfIdx cI.lt hcIr]
              exact g.mem_setOfMask.mpr
                ⟨⟨idx_e - 1, hcell_idx⟩, hc'_eq ▸ hc', RealInterval.startPt_mem _⟩), fun hcov => ?_⟩
            obtain ⟨K, hK_bef, h0K⟩ := mem_coveredArea.mp hcov
            obtain ⟨cK, _, hcKr, hKs, hKe⟩ := (hmem K).mp (beforeSet_subset σ k hK_bef)
            have hK_eq : K = g.intervalOfIdx cK.l cK.r cK.lt hcKr := RealInterval.ext hKs hKe
            rw [hK_eq, ← g.setOfMask_maskOfIdx cK.lt hcKr, g.mem_setOfMask] at h0K
            obtain ⟨c'', hc'', h0c''⟩ := h0K
            have hc''_eq : c'' = ⟨idx_e - 1, hcell_idx⟩ := by
              by_contra hne
              exact Set.disjoint_left.mp (g.cellSet_disjoint hne) h0c'' (RealInterval.startPt_mem _)
            have hyK : (max cl.startPt (ci.pts[idx_e - 1]'hidx1_m) + ci.pts[idx_e]'hidx_e_m) / 2 ∈
                K.toSet := by
              rw [hK_eq, ← g.setOfMask_maskOfIdx cK.lt hcKr]
              exact g.mem_setOfMask.mpr ⟨⟨idx_e - 1, hcell_idx⟩, hc''_eq ▸ hc'', hy_in_cell⟩
            exact hy_in_E.2 (mem_coveredArea.mpr ⟨K, hK_bef, hyK⟩)
          obtain ⟨_, hlt_tR, hcu⟩ := (hE_cells ⟨idx_e - 1, hcell_idx⟩).mp hcell_in_E
          have hle_t : (idx_e - 1) + 1 ≤ t := hpt_t.2.1 (idx_e - 1) hlt_tR hcu
          omega
        exact le_antisymm hle2 hle1
      rw [hchar_r hst_r, hchar_E hst_E]
      have hJeq : (⟨((runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hval_runs.2.2 q hq))[0]'(
            List.length_pos_of_ne_nil hne_pmap)).startPt,
          ((runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hval_runs.2.2 q hq))[
            (runs.pmap _ _).length - 1]'(
              Nat.sub_lt (List.length_pos_of_ne_nil hne_pmap) Nat.zero_lt_one)).endPt,
          hst_r⟩ : RealInterval) =
          ⟨(csE[0]'(List.length_pos_of_ne_nil hne_csE)).startPt,
           (csE[csE.length - 1]'(
             Nat.sub_lt (List.length_pos_of_ne_nil hne_csE) Nat.zero_lt_one)).endPt,
           hst_E⟩ :=
        RealInterval.ext (hsp_r_s.trans hsp_E_s.symm) (hsp_r_t.trans hsp_E_t.symm)
      rw [hJeq]
    · rintro ⟨runs, hruns, rfl⟩
      exact (hall_out runs hruns).2.2.1
  -- Length bound `out.length ≤ 2 * ℐ.card ^ 2` via injectivity into `supAddExposedPartsFinset ℐ`
  have hout_len : out.length ≤ 2 * ℐ.card ^ 2 := by
    rw [← List.toFinset_card_of_nodup hout_nd]
    have hle : out.toFinset.card ≤ (supAddExposedPartsFinset ℐ).card := by
      refine Finset.card_le_card_of_injOn (fun runs => setOfRuns ci.pts runs) ?_ ?_
      · intro runs hr; exact (hout_ex _).mpr ⟨runs, List.mem_toFinset.mp hr, rfl⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        -- Both valid runs with same set must be equal by `isIntervalDecomposition_unique`
        have hv₁ := isValidCompressedRuns_iff.mp (hall_out r₁ (List.mem_toFinset.mp hr₁)).1
        have hv₂ := isValidCompressedRuns_iff.mp (hall_out r₂ (List.mem_toFinset.mp hr₂)).1
        have hdec : ∀ (r : List (ℕ × ℕ)) (hr : IsValidCompressedRuns m r),
            IsIntervalDecomposition (setOfRuns ci.pts r)
              (r.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) => g.intervalOfIdx q.1 q.2 hq.1 hq.2)
                (fun q hq => (isValidCompressedRuns_iff.mp hr).2.2 q hq)) := by
          intro r hr
          have hv := isValidCompressedRuns_iff.mp hr
          have hpw : (r.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
              g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv.2.2 q hq)).Pairwise
              (fun A B => A.endPt < B.startPt) := by
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            simp only [List.length_pmap] at ha hb
            simp only [List.getElem_pmap]
            have hrel := List.pairwise_iff_getElem.mp hv.2.1 a b ha hb hab
            have hba := hv.2.2 r[a] (List.getElem_mem ha)
            have hbb := hv.2.2 r[b] (List.getElem_mem hb)
            exact g.getElem_lt_getElem hba.2 (lt_trans hbb.1 hbb.2) hrel
          refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
          ext x; simp only [mem_setOfRuns, Set.mem_iUnion, exists_prop, List.mem_pmap]
          constructor
          · rintro ⟨q, hq, hx⟩
            have hqb := hv.2.2 q hq
            refine ⟨g.intervalOfIdx q.1 q.2 hqb.1 hqb.2, ⟨q, hq, rfl⟩, ?_⟩
            rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
              array_getD_eq_getElem ci.pts hqb.2] at hx
            exact hx
          · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
            have hqb := hv.2.2 q hq
            refine ⟨q, hq, ?_⟩
            rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
              array_getD_eq_getElem ci.pts hqb.2]
            exact hx
        have hd1 := hdec r₁ (hall_out r₁ (List.mem_toFinset.mp hr₁)).1
        have hd2 := hdec r₂ (hall_out r₂ (List.mem_toFinset.mp hr₂)).1
        dsimp only at heq
        have hd1' : IsIntervalDecomposition (setOfRuns ci.pts r₂)
            (r₁.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) => g.intervalOfIdx q.1 q.2 hq.1 hq.2)
              (fun q hq => hv₁.2.2 q hq)) := by
          rw [← heq]; exact hd1
        have hlist := isIntervalDecomposition_unique hd1' hd2
        have hlen : r₁.length = r₂.length := by
          have := congrArg List.length hlist; simpa using this
        refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
        have hgi := congrArg (fun L => L[i]?) hlist
        have hi₁' : i < (r₁.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
            g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv₁.2.2 q hq)).length := by simp [hi₁]
        have hi₂' : i < (r₂.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
            g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv₂.2.2 q hq)).length := by simp [hi₂]
        rw [List.getElem?_eq_getElem hi₁', List.getElem?_eq_getElem hi₂'] at hgi
        simp only [Option.some.injEq, List.getElem_pmap] at hgi
        have hbi := hv₁.2.2 r₁[i] (List.getElem_mem hi₁)
        have hbj := hv₂.2.2 r₂[i] (List.getElem_mem hi₂)
        exact Prod.ext
          (g.getElem_inj (lt_trans hbi.1 hbi.2) (lt_trans hbj.1 hbj.2)
            (congrArg RealInterval.startPt hgi))
          (g.getElem_inj hbi.2 hbj.2 (congrArg RealInterval.endPt hgi))
    exact le_trans hle (card_supAddExposedPartsFinset_le ℐ)
  exact ⟨hout_nd, hout_len, fun r hr => ⟨(hall_out r hr).1, (hall_out r hr).2.1⟩, hout_ex⟩

/-! ### Theorem 3 (`thm:superadditive`): End-to-end `O(n^5)` solver -/

/-- **Theorem 3 (`thm:superadditive`)**: End-to-end `O(n^5)` solver for cost functions `f` where
`f - f(0)` is superadditive, combining coordinate compression, Lemma 3 preprocessing, Lemma 8
exposed-part enumeration, and Algorithm 1. -/
@[expose] noncomputable def solveSuperadditiveM (L : List RealInterval) (f : ℝ → ℝ) :
    TimeM ℕ (Option ℝ) := do
  let ci ← compressIntervalsM L
  let pre ← preprocCoveredIntervalsM ci
  let exposedList ← computeSupAddExposedM ci
  let tbl ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 exposedList f
  sumTableComponentsM ci.pts.size tbl pre.2.2.2

/-- **Theorem 3 (`thm:superadditive`)**: For every cost function `f` such that `f - f(0)` is
superadditive, `solveSuperadditiveM L f` returns `some (optCost f ℐ)` in `O(n^5)` time. -/
theorem solveSuperadditiveM_correct_and_time {ℐ : Finset RealInterval} {L : List RealInterval}
    (hL_nd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) {f : ℝ → ℝ} (hf : ShiftedSuperadditive f) :
    (solveSuperadditiveM L f).ret = some (optCost f ℐ) ∧
    (solveSuperadditiveM L f).time ≤ 100 * (ℐ.card + 1) ^ 5 := by
  classical
  have hcard : L.length = ℐ.card := by
    have hto : L.toFinset = ℐ := by ext I; simp [hL_mem]
    rw [← hto, List.toFinset_card_of_nodup hL_nd]
  obtain ⟨hpts_sorted, hpts_sz, hpts_eq, hbd, hnd, hci_len, hmem⟩ :=
    compressIntervalsM_spec hL_nd hL_mem
  set ci := (compressIntervalsM L).ret
  obtain ⟨hpre, hcov_len, htop_bd, htop_len, htop_decomp⟩ :=
    preprocCoveredIntervalsM_spec hpts_sorted hpts_eq hbd hnd hmem
  set pre := (preprocCoveredIntervalsM ci).ret
  obtain ⟨_, hexp_len, hexp_val, hexp_ex⟩ :=
    computeSupAddExposedM_spec hpts_sorted hbd hmem
  set expList := (computeSupAddExposedM ci).ret
  constructor
  · unfold solveSuperadditiveM
    simp only [TimeM.ret_bind]
    obtain ⟨σ, hσ_opt, hσ_no⟩ :=
      exists_optimal_noIntervalBeforeProperSubinterval_of_shiftedSuperadditive hf ℐ
    refine algComputeOptM_correct_of_subset hpre expList
      (fun r hr => (hexp_val r hr).1)
      (fun r hr => by
        obtain ⟨hne, σ, _, k, heq⟩ := mem_supAddExposedPartsFinset.mp ((hexp_ex _).mpr ⟨r, hr, rfl⟩)
        exact mem_exposedParts.mpr ⟨hne, σ, k, heq⟩)
      f ⟨σ, hσ_opt, fun k hne =>
        (hexp_ex _).mp (mem_supAddExposedPartsFinset.mpr ⟨hne, σ, hσ_no, k, rfl⟩)⟩
      pre.2.2.2 htop_bd htop_decomp
  · unfold solveSuperadditiveM
    simp only [TimeM.time_bind]
    set n := ℐ.card
    change (compressIntervalsM L).time + ((preprocCoveredIntervalsM ci).time +
        ((computeSupAddExposedM ci).time +
        ((algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time +
        (sumTableComponentsM ci.pts.size
          (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
          pre.2.2.2).time))) ≤
      100 * (n + 1) ^ 5
    have ht1 := compressIntervalsM_time_le L
    rw [hcard] at ht1
    have hlog2n : Nat.clog 2 (2 * n) ≤ n + 1 := by
      refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr ?_
      induction n with
      | zero => simp
      | succ k ih =>
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    have ht1' : (compressIntervalsM L).time ≤ 5 * n * (n + 1) + 6 * n + 3 := by
      have := Nat.mul_le_mul_left (5 * n) hlog2n; omega
    have ht2 := preprocCoveredIntervalsM_time_le ci (hci_len.symm ▸ hpts_sz)
    rw [hci_len] at ht2
    have ht3 := computeSupAddExposedM_time_le ci (hci_len.symm ▸ hpts_sz)
    rw [hci_len] at ht3
    have ht4 := algComputeOptM_time_le ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
      (fun r hr => hci_len.symm ▸ (hexp_val r hr).2)
    rw [hci_len] at ht4
    have ht4_le : pre.1.length * (expList.length * (5 * n + 10) + 2) + 1 ≤
        n ^ 2 * (2 * n ^ 2 * (5 * n + 10) + 2) + 1 := by
      refine Nat.add_le_add_right (Nat.mul_le_mul hcov_len ?_) 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hexp_len) 2
    have ht5 := sumTableComponentsM_time_le ci.pts.size
      (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret pre.2.2.2
    have hexp1 : n ^ 2 * (2 * n ^ 2 * (5 * n + 10) + 2) =
        10 * n ^ 5 + 20 * n ^ 4 + 2 * n ^ 2 := by ring
    have hexp2 : (n + 1) ^ 5 =
        n ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1 := by ring
    have hexp3 : 25 * (n + 1) ^ 3 = 25 * n ^ 3 + 75 * n ^ 2 + 75 * n + 25 := by ring
    have hexp4 : 5 * n * (n + 1) = 5 * n ^ 2 + 5 * n := by ring
    omega

end Papers.arxiv_2604_24237
