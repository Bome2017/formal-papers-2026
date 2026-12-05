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

public import Papers.arxiv_2604_24237.ParameterizedSubintervalsAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Complexity by Proper Subinterval Count `s_ℐ` — Correctness and FPT Solver

This module proves the exactness and FPT running-time bounds for **Theorem 8
(`thm:fpt-subintervals`)** in Section 6 of Pawlowski and Froese (`arXiv:2604.24237`):

* `computeExposedBySubintervalsM_spec`: exact deduplicated enumeration of `ℰ_ℐ` in
  `O((n + 1)⁴ · 2^{s_ℐ})` time.
* `solveBySubintervalsM_correct_and_time`: full FPT algorithm solving `f-IO` in
  `O((n + 1)⁵ · 2^{s_ℐ})` time.
* `solveBySubintervalsM_agreeable_poly`: `O((n + 1)⁵)` polynomial-time specialization on agreeable
  instances (`s_ℐ = 0`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-! ### Correctness and FPT time bound of `computeExposedBySubintervalsM` -/

theorem computeExposedBySubintervalsM_spec {ℐ : Finset RealInterval} {ci : CompressedInstance}
    {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool} {containedCount : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount) :
    let out := (computeExposedBySubintervalsM ci isCovered).ret
    out.Nodup ∧
    out.length = (exposedPartsFinset ℐ).card ∧
    (∀ runs ∈ out, IsValidCompressedRuns ci.pts.size runs ∧ runs.length ≤ ℐ.card) ∧
    (∀ E : Set ℝ, E ∈ exposedParts ℐ ↔ ∃ runs ∈ out, setOfRuns ci.pts runs = E) ∧
    (computeExposedBySubintervalsM ci isCovered).time ≤
      64 * (ℐ.card + 1) ^ 4 * 2 ^ subintervalParam ℐ := by
  classical
  set m := ci.pts.size
  set n := ℐ.card
  set sP := subintervalParam ℐ
  set extremes := (buildCovExtremesAuxM isCovered m m
    (Array.replicate m 0) (Array.replicate m 0)).ret
  set minArr := extremes.1
  set maxArr := extremes.2
  obtain ⟨_, _, hmin_spec, hmax_spec, _⟩ := buildCovExtremesAuxM_spec isCovered m m (le_refl m)
    (Array.replicate m 0) (Array.replicate m 0) (by simp) (by simp)
  let g := hpre.toGrid
  have hg_len : g.pts.length = m := Array.length_toList
  have hlen_ci : ci.intervals.length = n := by
    have hbij : ci.intervals.toFinset.card = ℐ.card := by
      refine Finset.card_bij (fun c _ =>
        if h : c ∈ ci.intervals then
          g.intervalOfIdx c.l c.r c.lt (hpre.intervals_inBounds c h)
        else ⟨0, 1, by norm_num⟩) ?_ ?_ ?_
      · intro c hc
        have hc' := List.mem_toFinset.mp hc
        simp only [hc', ↓reduceDIte]
        exact (hpre.intervals_mem_iff _).mpr ⟨c, hc', hpre.intervals_inBounds c hc', rfl, rfl⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        have hc₁' := List.mem_toFinset.mp hc₁
        have hc₂' := List.mem_toFinset.mp hc₂
        simp only [hc₁', hc₂', ↓reduceDIte] at heq
        have hr1 := hpre.intervals_inBounds c₁ hc₁'
        have hr2 := hpre.intervals_inBounds c₂ hc₂'
        have hl := g.getElem_inj (lt_trans c₁.lt hr1) (lt_trans c₂.lt hr2)
          (congrArg RealInterval.startPt heq)
        have hr := g.getElem_inj hr1 hr2 (congrArg RealInterval.endPt heq)
        have hcext : ∀ (a b : CompressedInterval), a.l = b.l → a.r = b.r → a = b := by
          rintro ⟨al, ar, _⟩ ⟨bl, br, _⟩ rfl rfl; rfl
        exact hcext c₁ c₂ hl hr
      · intro I hI
        obtain ⟨c, hc, hcr, hs, he⟩ := (hpre.intervals_mem_iff I).mp hI
        refine ⟨c, List.mem_toFinset.mpr hc, ?_⟩
        simp only [hc, ↓reduceDIte]
        exact RealInterval.ext hs.symm he.symm
    change ci.intervals.length = ℐ.card
    rw [← hbij, List.toFinset_card_of_nodup hpre.intervals_nodup]
  have hm_le : m ≤ 2 * n := by
    have hnd_pts : ci.pts.toList.Nodup :=
      hpre.pts_sorted.imp (fun {a b} h => ne_of_lt h)
    have hset : ci.pts.toList.toFinset = endpointsFinset ℐ := by
      ext x; simp [hpre.pts_eq_endpoints]
    have hm_eq : m = (endpointsFinset ℐ).card := by
      rw [← hset, List.toFinset_card_of_nodup hnd_pts]
      exact (Array.length_toList).symm
    exact hm_eq ▸ card_endpointsFinset_le ℐ
  -- Bound on `strictSubs.length` whenever `(s, t)` has an interval-exposed witness.
  have hstrict_card : ∀ s t, s < t → t < m →
      (hasIntervalExposedWitnessM ci.intervals s t
        (minArr.getD s s) (maxArr.getD t t)).ret = true →
      (filterStrictSubsM s t ci.intervals).ret.length ≤ sP ∧
      (filterStrictSubsM s t ci.intervals).ret.length + 1 ≤ n := by
    intro s t hst htm hok
    obtain ⟨cI, hcI, hcIl, hcIr_ge, _, _⟩ := (hasIntervalExposedWitnessM_ret _ _ _ _ _).mp hok
    have hcIr := hpre.intervals_inBounds cI hcI
    let I := g.intervalOfIdx cI.l cI.r cI.lt hcIr
    have hI_mem : I ∈ ℐ := (hpre.intervals_mem_iff I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
    obtain ⟨hnd_s, hmem_s⟩ := filterStrictSubsM_spec s t ci.intervals
    set subs := (filterStrictSubsM s t ci.intervals).ret
    have hsubs_nd : subs.Nodup := hnd_s hpre.intervals_nodup
    have hle_sP : subs.length ≤ sP := by
      have hcard_le : subs.toFinset.card ≤ (properSubintervals ℐ I).card := by
        refine Finset.card_le_card_of_injOn
          (fun c => if h : c ∈ ci.intervals then
            g.intervalOfIdx c.l c.r c.lt (hpre.intervals_inBounds c h) else I) ?_ ?_
        · intro c hc
          obtain ⟨hc_in, hcl, hcr⟩ := (hmem_s c).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hc))
          simp only [hc_in, ↓reduceDIte]
          have hc_rm := hpre.intervals_inBounds c hc_in
          have hK_mem : g.intervalOfIdx c.l c.r c.lt hc_rm ∈ ℐ :=
            (hpre.intervals_mem_iff _).mpr ⟨c, hc_in, hc_rm, rfl, rfl⟩
          have hK_prop : IsProperSubinterval (g.intervalOfIdx c.l c.r c.lt hc_rm) I := by
            refine (RealInterval.isProperSubinterval_iff _ _).mpr ⟨?_, ?_, Or.inl ?_⟩
            · exact le_of_lt (g.getElem_lt_getElem (lt_trans cI.lt hcIr)
                (lt_trans c.lt hc_rm) (by omega))
            · exact le_of_lt (g.getElem_lt_getElem hc_rm hcIr (by omega))
            · exact g.getElem_lt_getElem (lt_trans cI.lt hcIr)
                (lt_trans c.lt hc_rm) (by omega)
          exact Finset.mem_coe.mpr (mem_properSubintervals.mpr ⟨hK_mem, hK_prop⟩)
        · intro c₁ hc₁ c₂ hc₂ heq
          have hc₁' := ((hmem_s c₁).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hc₁))).1
          have hc₂' := ((hmem_s c₂).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hc₂))).1
          simp only [hc₁', hc₂', ↓reduceDIte] at heq
          have hr1 := hpre.intervals_inBounds c₁ hc₁'
          have hr2 := hpre.intervals_inBounds c₂ hc₂'
          have hl := g.getElem_inj (lt_trans c₁.lt hr1) (lt_trans c₂.lt hr2)
            (congrArg RealInterval.startPt heq)
          have hr := g.getElem_inj hr1 hr2 (congrArg RealInterval.endPt heq)
          have hcext : ∀ (a b : CompressedInterval), a.l = b.l → a.r = b.r → a = b := by
            rintro ⟨al, ar, _⟩ ⟨bl, br, _⟩ rfl rfl; rfl
          exact hcext c₁ c₂ hl hr
      rw [← List.toFinset_card_of_nodup hsubs_nd]
      exact le_trans hcard_le (card_properSubintervals_le_subintervalParam hI_mem)
    have hlt_n : subs.length + 1 ≤ n := by
      have hssub : subs.toFinset ⊂ ci.intervals.toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun heq => ?_⟩
        · exact List.mem_toFinset.mpr ((hmem_s c).mp (List.mem_toFinset.mp hc)).1
        · have hcI_sub : cI ∈ subs := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hcI)
          have := ((hmem_s cI).mp hcI_sub).2.1
          omega
      have hlt := Finset.card_lt_card hssub
      rw [List.toFinset_card_of_nodup hsubs_nd, List.toFinset_card_of_nodup hpre.intervals_nodup,
        hlen_ci] at hlt
      omega
    exact ⟨hle_sP, hlt_n⟩
  -- Define per-`(s, t)` output predicate `P s t x`.
  let pairDedup : ℕ → ℕ → List (List (ℕ × ℕ)) := fun s t =>
    let strictSubs := (filterStrictSubsM s t ci.intervals).ret
    let raw := (enumSubsetsRunsM strictSubs [(s, t)] []).ret
    let sorted := (mergeSortCostM (ci.intervals.length + 1) runsLexLe raw).ret
    (dedupSortedM (ci.intervals.length + 1) (fun a b => decide (a = b)) sorted).ret
  let P : ℕ → ℕ → List (ℕ × ℕ) → Prop := fun s t x =>
    s < t ∧
    (hasIntervalExposedWitnessM ci.intervals s t
      (minArr.getD s s) (maxArr.getD t t)).ret = true ∧
    x ∈ pairDedup s t
  -- Properties of `pairDedup s t` for valid `s < t < m` with `ok = true`.
  have hpairDedup_spec : ∀ s t, s < t → t < m →
      (hasIntervalExposedWitnessM ci.intervals s t
        (minArr.getD s s) (maxArr.getD t t)).ret = true →
      (pairDedup s t).Nodup ∧
      (∀ x ∈ pairDedup s t,
        IsValidCompressedRuns m x ∧ alphaRunsSpan x = (s, t) ∧ x.length ≤ n ∧
        ∃ sub : List CompressedInterval, sub.Sublist (filterStrictSubsM s t ci.intervals).ret ∧
          ∀ k : ℕ, runsCoverCell x k ↔
            runsCoverCell [(s, t)] k ∧ ∀ c ∈ sub, ¬ (c.l ≤ k ∧ k < c.r)) ∧
      (∀ sub : List CompressedInterval, sub.Sublist (filterStrictSubsM s t ci.intervals).ret →
        ∃ x ∈ pairDedup s t,
          IsValidCompressedRuns m x ∧
          ∀ k : ℕ, runsCoverCell x k ↔
            runsCoverCell [(s, t)] k ∧ ∀ c ∈ sub, ¬ (c.l ≤ k ∧ k < c.r)) := by
    intro s t hst htm hok
    set subs := (filterStrictSubsM s t ci.intervals).ret with hsubs_def
    have hsubs_mem := (filterStrictSubsM_spec s t ci.intervals).2
    have hsubs_bd : ∀ c ∈ subs, c.r < m := fun c hc =>
      hpre.intervals_inBounds c ((hsubs_mem c).mp hc).1
    have hsubs_in : ∀ c ∈ subs, s < c.l ∧ c.r < t := fun c hc => ((hsubs_mem c).mp hc).2
    have hsubs_len : subs.length + 1 ≤ n := (hstrict_card s t hst htm hok).2
    set raw := (enumSubsetsRunsM subs [(s, t)] []).ret
    set sorted := (mergeSortCostM (ci.intervals.length + 1) runsLexLe raw).ret
    have hsort_pw := mergeSortCostM_pairwise (ci.intervals.length + 1) runsLexLe
      runsLexLe_total (fun _ _ _ h1 h2 => runsLexLe_trans h1 h2) raw
    have hsort_perm := mergeSortCostM_perm (ci.intervals.length + 1) runsLexLe raw
    obtain ⟨_, hdd_nd, hdd_mem⟩ := dedupSortedM_spec (ci.intervals.length + 1)
      (fun _ _ h1 h2 => runsLexLe_antisymm h1 h2) hsort_pw
    have hmem_iff : ∀ x, x ∈ pairDedup s t ↔ x ∈ raw := fun x => by
      dsimp only [pairDedup]
      rw [hdd_mem x, hsort_perm.mem_iff]
    obtain ⟨hfwd, hbwd⟩ := enumSubsetsRunsM_spec subs hsubs_bd [(s, t)] []
      (List.pairwise_singleton _ _) (fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hst, htm⟩)
    refine ⟨hdd_nd, ?_, ?_⟩
    · intro x hx
      rcases hfwd x ((hmem_iff x).mp hx) with hnil | ⟨hpw_x, hbd_x, hlen_x, sub, hsub, hcov_x⟩
      · exact absurd hnil List.not_mem_nil
      · obtain ⟨hval_x, hspan_x⟩ := valid_and_span_of_strict_subs hst hpw_x hbd_x
          (fun c hc => hsubs_in c (hsub.subset hc)) hcov_x
        exact ⟨hval_x, hspan_x, by simp only [List.length_singleton] at hlen_x; omega,
          sub, hsub, hcov_x⟩
    · intro sub hsub
      obtain ⟨x, hx_raw, hpw_x, hbd_x, hcov_x⟩ := hbwd sub hsub
      obtain ⟨hval_x, _⟩ := valid_and_span_of_strict_subs hst hpw_x hbd_x
        (fun c hc => hsubs_in c (hsub.subset hc)) hcov_x
      exact ⟨x, (hmem_iff x).mpr hx_raw, hval_x, hcov_x⟩
  -- Apply `sub_forPairLoopM_spec` and `sub_forPairLoopM_time_le` to the outer loop.
  let loopBody : ℕ → ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ))) :=
    fun s t acc => do
      let ok ← hasIntervalExposedWitnessM ci.intervals s t
        (minArr.getD s s) (maxArr.getD t t)
      if ok then
        let strictSubs ← filterStrictSubsM s t ci.intervals
        let raw ← enumSubsetsRunsM strictSubs [(s, t)] []
        let sorted ← mergeSortCostM (ci.intervals.length + 1) runsLexLe raw
        let dedup ← dedupSortedM (ci.intervals.length + 1) (fun a b => decide (a = b)) sorted
        TimeM.tick dedup.length
        return (dedup ++ acc)
      else
        return acc
  have hloop_body_spec : ∀ s < m, ∀ t < m, s < t → ∀ acc,
      acc.Nodup → (∀ x ∈ acc, ¬ P s t x) →
      (loopBody s t acc).ret.Nodup ∧ (∀ x, x ∈ (loopBody s t acc).ret ↔ x ∈ acc ∨ P s t x) := by
    intro s _ t htm hst acc hnd_a hnot_a
    dsimp only [loopBody]
    simp only [TimeM.ret_bind]
    by_cases hok : (hasIntervalExposedWitnessM ci.intervals s t
        (minArr.getD s s) (maxArr.getD t t)).ret = true
    · simp only [hok, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hdd_nd := (hpairDedup_spec s t hst htm hok).1
      refine ⟨List.nodup_append.mpr ⟨hdd_nd, hnd_a, fun a ha b hb heq => ?_⟩, fun x => ?_⟩
      · subst heq; exact hnot_a a hb ⟨hst, hok, ha⟩
      · simp only [List.mem_append, P, hst, hok, true_and, or_comm]
        rfl
    · have hf : (hasIntervalExposedWitnessM ci.intervals s t
          (minArr.getD s s) (maxArr.getD t t)).ret = false := Bool.eq_false_iff.mpr hok
      simp only [hf, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
      exact ⟨hnd_a, fun x => ⟨Or.inl, fun h => h.elim id (fun hP => absurd hP.2.1 hok)⟩⟩
  have hloop_disj : ∀ s₁ t₁ s₂ t₂, s₁ < m → s₂ < m → t₁ < m → t₂ < m →
      (s₁ ≠ s₂ ∨ t₁ ≠ t₂) → ∀ x, P s₁ t₁ x → ¬ P s₂ t₂ x := by
    intro s₁ t₁ s₂ t₂ _ _ ht₁ ht₂ hne x h1 h2
    have hsp1 := ((hpairDedup_spec s₁ t₁ h1.1 ht₁ h1.2.1).2.1 x h1.2.2).2.1
    have hsp2 := ((hpairDedup_spec s₂ t₂ h2.1 ht₂ h2.2.1).2.1 x h2.2.2).2.1
    have heq := hsp1.symm.trans hsp2
    rcases hne with h | h
    · exact h (congrArg Prod.fst heq)
    · exact h (congrArg Prod.snd heq)
  obtain ⟨hout_nd, hout_mem⟩ := sub_forPairLoopM_spec m loopBody P m hloop_body_spec hloop_disj
    [] List.nodup_nil (fun _ _ _ _ _ _ h => absurd h List.not_mem_nil)
  rw [computeExposedBySubintervalsM_eq]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  set out := (forPairLoopM m (fun _ => true) loopBody m []).ret
  have hout_val : ∀ runs ∈ out, IsValidCompressedRuns m runs ∧ runs.length ≤ n := by
    intro runs hr
    rcases (hout_mem runs).mp hr with hnil | ⟨s, _, t, htm, hst, _, hok, hmem_d⟩
    · exact absurd hnil List.not_mem_nil
    · have hspec := (hpairDedup_spec s t hst htm hok).2.1 runs hmem_d
      exact ⟨hspec.1, hspec.2.2.1⟩
  have hout_ex : ∀ E : Set ℝ, E ∈ exposedParts ℐ ↔ ∃ runs ∈ out, setOfRuns ci.pts runs = E := by
    intro E
    constructor
    · -- Completeness: every `E ∈ exposedParts ℐ` is generated at its outer span `(s, t)`.
      intro hE
      obtain ⟨hEne, I, hI_mem, Pset, hP_sub, _, hE_eq⟩ := mem_exposedParts_iff.mp hE
      obtain ⟨cI, hcI, hcIr, hIs, hIe⟩ := (hpre.intervals_mem_iff I).mp hI_mem
      obtain ⟨cs, hcs⟩ := exists_intervalDecomposition_of_mem_exposedParts hE
      have hcs_eq := intervalComponents_eq hcs
      have hcs_ne : cs ≠ [] := by
        intro h; obtain ⟨x, hx⟩ := hEne
        rw [hcs.union_eq, h] at hx; simp at hx
      have hlen_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_ne
      set c0 := cs[0]'hlen_pos
      set clast := cs[cs.length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one)
      have hc0_mem : c0 ∈ cs := List.getElem_mem hlen_pos
      have hclast_mem : clast ∈ cs := List.getElem_mem (Nat.sub_lt hlen_pos Nat.zero_lt_one)
      have ha_ep := (exposedPart_component_endpoints_mem hE (hcs_eq ▸ hc0_mem)).1
      have hb_ep := (exposedPart_component_endpoints_mem hE (hcs_eq ▸ hclast_mem)).2
      obtain ⟨s, hs_lt, hs_eq⟩ := List.getElem_of_mem ((hpre.pts_eq_endpoints _).mpr ha_ep)
      obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem ((hpre.pts_eq_endpoints _).mpr hb_ep)
      have hsm : s < m := hs_lt
      have htm : t < m := ht_lt
      have hab_real : c0.startPt < clast.endPt := by
        by_cases h1 : cs.length = 1
        · have : clast = c0 := by dsimp only [clast, c0]; congr 1; omega
          rw [this]; exact c0.lt
        · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) 0 (cs.length - 1) hlen_pos
            (by omega) (by omega)
          linarith [c0.lt, clast.lt]
      have hst : s < t := by
        by_contra hge; push Not at hge
        have hle := g.getElem_le_getElem htm hsm hge
        change ci.pts.toList[t]'htm ≤ ci.pts.toList[s]'hsm at hle
        rw [ht_eq, hs_eq] at hle; linarith
      have hE_sub_st : ∀ x ∈ E, ci.pts[s]'hsm ≤ x ∧ x < ci.pts[t]'htm := by
        intro x hxE
        obtain ⟨C, hC_mem, hxC⟩ := hcs.mem_iff.mp hxE
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC_mem
        have h1 : c0.startPt ≤ x := by
          rcases eq_or_lt_of_le (Nat.zero_le idx) with rfl | hpos
          · exact hxC.1
          · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) 0 idx hlen_pos hidx hpos
            linarith [c0.lt, hxC.1]
        have h2 : x < clast.endPt := by
          rcases eq_or_lt_of_le (show idx ≤ cs.length - 1 by omega) with heq | hlt
          · have : cs[idx]'hidx = clast := by dsimp only [clast]; congr 1
            rw [this] at hxC; exact hxC.2
          · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) idx (cs.length - 1) hidx
              (by omega) hlt
            linarith [clast.lt, hxC.2]
        have hs' : ci.pts[s]'hsm = c0.startPt := hs_eq
        have ht' : ci.pts[t]'htm = clast.endPt := ht_eq
        exact ⟨hs'.symm ▸ h1, ht'.symm ▸ h2⟩
      have hI_l_le : cI.l ≤ s := by
        have ha_E : c0.startPt ∈ E := hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
        have ha_I : I.startPt ≤ c0.startPt := (hE_eq ▸ ha_E).1.1
        by_contra hgt; push Not at hgt
        have hlt := g.getElem_lt_getElem hsm (lt_trans cI.lt hcIr) hgt
        change ci.pts.toList[s]'hsm < ci.pts[cI.l]'(lt_trans cI.lt hcIr) at hlt
        rw [hs_eq, ← hIs] at hlt; linarith
      have ht_le_Ir : t ≤ cI.r := by
        have hIe_ge : clast.endPt ≤ I.endPt := by
          by_contra hgt; push Not at hgt
          set y := (max clast.startPt I.endPt + clast.endPt) / 2
          have hy_clast : y ∈ clast.toSet := by
            dsimp only [y]
            exact ⟨by linarith [le_max_left clast.startPt I.endPt, max_lt clast.lt hgt],
              by linarith [max_lt clast.lt hgt]⟩
          have hy_I := (hE_eq ▸ (hcs.mem_iff.mpr ⟨clast, hclast_mem, hy_clast⟩)).1.2
          dsimp only [y] at hy_I
          linarith [le_max_right clast.startPt I.endPt, max_lt clast.lt hgt]
        by_contra hgt; push Not at hgt
        have hlt := g.getElem_lt_getElem hcIr htm hgt
        change ci.pts[cI.r]'hcIr < ci.pts.toList[t]'htm at hlt
        rw [← hIe, ht_eq] at hlt; linarith
      obtain ⟨ds, hds⟩ := exists_intervalDecomposition_coveredArea hP_sub
      have hleft_cond : cI.l = s ∨ minArr.getD s s ≤ cI.l := by
        by_cases heq : cI.l = s
        · exact Or.inl heq
        · right
          have hlt : cI.l < s := by omega
          have hsub_P : (g.intervalOfIdx cI.l s hlt hsm).toSet ⊆ coveredArea Pset := by
            intro x hx
            have hxI : x ∈ I.toSet := ⟨hIs.symm ▸ hx.1,
              lt_of_lt_of_le hx.2 (hIe.symm ▸ g.getElem_le_getElem hsm hcIr (by omega))⟩
            by_contra hnotP
            have hxE : x ∈ E := hE_eq.symm ▸ ⟨hxI, hnotP⟩
            have h1 : ci.pts[s]'hsm ≤ x := (hE_sub_st x hxE).1
            have h2 : x < ci.pts[s]'hsm := hx.2
            linarith
          obtain ⟨DL, hDL_mem, hsub_DL⟩ := hds.subset_component hsub_P
          have hDL_cov : IsCoveredInterval ℐ DL :=
            (component_of_coveredArea_isCoveredInterval hP_sub hds hDL_mem).1
          obtain ⟨hDL1, hDL2⟩ := (RealInterval.toSet_subset_iff _ _).mp hsub_DL
          have hDL_end : DL.endPt = ci.pts[s]'hsm := by
            apply le_antisymm _ hDL2
            by_contra hgt; push Not at hgt
            have hs_DL : ci.pts[s]'hsm ∈ DL.toSet :=
              ⟨le_trans hDL1 (le_of_lt (g.intervalOfIdx cI.l s hlt hsm).lt), hgt⟩
            have hs_E : ci.pts[s]'hsm ∈ E := by
              have : ci.pts[s]'hsm = c0.startPt := hs_eq
              rw [this]; exact hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
            exact (hE_eq ▸ hs_E).2 (hds.mem_iff.mpr ⟨DL, hDL_mem, hs_DL⟩)
          have hDLs_ep : DL.startPt ∈ ci.pts.toList := by
            obtain ⟨K, hK, hKs⟩ := (endpoints_of_isCoveredInterval hDL_cov).1
            rw [← hKs]
            exact (hpre.pts_eq_endpoints _).mpr (startPt_mem_endpointsFinset hK)
          obtain ⟨lD, hlD, hlDs⟩ := List.getElem_of_mem hDLs_ep
          have hlD_m : lD < m := hlD
          have hlD_le : lD ≤ cI.l := by
            by_contra hgt; push Not at hgt
            have hlt' : ci.pts[cI.l]'(lt_trans cI.lt hcIr) < ci.pts.toList[lD]'hlD_m :=
              g.getElem_lt_getElem (lt_trans cI.lt hcIr) hlD_m hgt
            have hDL1' : DL.startPt ≤ ci.pts[cI.l]'(lt_trans cI.lt hcIr) := hDL1
            rw [hlDs] at hlt'; linarith
          have hlD_lt_s : lD < s := lt_of_le_of_lt hlD_le hlt
          have hDL_eq : DL = g.intervalOfIdx lD s hlD_lt_s hsm :=
            RealInterval.ext hlDs.symm hDL_end
          have hcov_b : gridTableGet isCovered m lD s false = true :=
            (hpre.isCovered_spec lD s hlD_lt_s hsm).mpr
              (by convert hDL_cov using 1; exact hDL_eq.symm)
          exact le_trans ((hmin_spec s hsm).2.1 lD hlD_lt_s hcov_b) hlD_le
      have hright_cond : cI.r = t ∨ cI.r ≤ maxArr.getD t t := by
        by_cases heq : cI.r = t
        · exact Or.inl heq
        · right
          have hlt : t < cI.r := by omega
          have hsub_P : (g.intervalOfIdx t cI.r hlt hcIr).toSet ⊆ coveredArea Pset := by
            intro x hx
            have hxI : x ∈ I.toSet :=
              ⟨le_trans (hIs.symm ▸ g.getElem_le_getElem (lt_trans cI.lt hcIr) htm (by omega)) hx.1,
               hIe.symm ▸ hx.2⟩
            by_contra hnotP
            have hxE : x ∈ E := hE_eq.symm ▸ ⟨hxI, hnotP⟩
            have h1 : x < ci.pts[t]'htm := (hE_sub_st x hxE).2
            have h2 : ci.pts[t]'htm ≤ x := hx.1
            linarith
          obtain ⟨DR, hDR_mem, hsub_DR⟩ := hds.subset_component hsub_P
          have hDR_cov : IsCoveredInterval ℐ DR :=
            (component_of_coveredArea_isCoveredInterval hP_sub hds hDR_mem).1
          obtain ⟨hDR1, hDR2⟩ := (RealInterval.toSet_subset_iff _ _).mp hsub_DR
          have hDR2' : ci.pts[cI.r]'hcIr ≤ DR.endPt := hDR2
          have htIr_lt : ci.pts[t]'htm < ci.pts[cI.r]'hcIr := g.getElem_lt_getElem htm hcIr hlt
          have hDR_start : DR.startPt = ci.pts[t]'htm := by
            apply le_antisymm hDR1
            by_contra hlt_s; push Not at hlt_s
            have ht' : ci.pts[t]'htm = clast.endPt := ht_eq
            have hlt1 : clast.startPt < ci.pts[t]'htm := ht'.symm ▸ clast.lt
            set y := (max clast.startPt DR.startPt + ci.pts[t]'htm) / 2
            have hyDR : y ∈ DR.toSet := by
              dsimp only [y]
              exact ⟨by linarith [le_max_right clast.startPt DR.startPt, max_lt hlt1 hlt_s],
                by linarith [max_lt hlt1 hlt_s, htIr_lt, hDR2']⟩
            have hyE : y ∈ E := by
              refine hcs.mem_iff.mpr ⟨clast, hclast_mem, ?_⟩
              dsimp only [y]
              exact ⟨by linarith [le_max_left clast.startPt DR.startPt, max_lt hlt1 hlt_s],
                by rw [← ht']; linarith [max_lt hlt1 hlt_s]⟩
            exact (hE_eq ▸ hyE).2 (hds.mem_iff.mpr ⟨DR, hDR_mem, hyDR⟩)
          have hDRe_ep : DR.endPt ∈ ci.pts.toList := by
            obtain ⟨K, hK, hKe⟩ := (endpoints_of_isCoveredInterval hDR_cov).2
            rw [← hKe]
            exact (hpre.pts_eq_endpoints _).mpr (endPt_mem_endpointsFinset hK)
          obtain ⟨rD, hrD, hrDe⟩ := List.getElem_of_mem hDRe_ep
          have hrD_m : rD < m := hrD
          have hIr_le : cI.r ≤ rD := by
            by_contra hlt_r; push Not at hlt_r
            have hlt' : ci.pts.toList[rD]'hrD_m < ci.pts[cI.r]'hcIr :=
              g.getElem_lt_getElem hrD_m hcIr hlt_r
            rw [hrDe] at hlt'; linarith
          have ht_lt_rD : t < rD := lt_of_lt_of_le hlt hIr_le
          have hDR_eq : DR = g.intervalOfIdx t rD ht_lt_rD hrD_m :=
            RealInterval.ext hDR_start hrDe.symm
          have hcov_b : gridTableGet isCovered m t rD false = true :=
            (hpre.isCovered_spec t rD ht_lt_rD hrD_m).mpr
              (by convert hDR_cov using 1; exact hDR_eq.symm)
          exact le_trans hIr_le ((hmax_spec t htm).2.1 rD ht_lt_rD hrD_m hcov_b)
      have hok : (hasIntervalExposedWitnessM ci.intervals s t
          (minArr.getD s s) (maxArr.getD t t)).ret = true :=
        (hasIntervalExposedWitnessM_ret _ _ _ _ _).mpr
          ⟨cI, hcI, hI_l_le, ht_le_Ir, hleft_cond, hright_cond⟩
      set subs := (filterStrictSubsM s t ci.intervals).ret
      let sub := subs.filter fun c =>
        decide (∃ hr : c.r < m, g.intervalOfIdx c.l c.r c.lt hr ∈ Pset)
      have hsub_sl : sub.Sublist subs := List.filter_sublist
      obtain ⟨runs, hruns_d, hruns_val, hruns_cov⟩ :=
        (hpairDedup_spec s t hst htm hok).2.2 sub hsub_sl
      have hruns_out : runs ∈ out :=
        (hout_mem runs).mpr (Or.inr ⟨s, hsm, t, htm, hst, hst, hok, hruns_d⟩)
      refine ⟨runs, hruns_out, ?_⟩
      have hrv := isValidCompressedRuns_iff.mp hruns_val
      ext x
      by_cases hx_st : ci.pts[s]'hsm ≤ x ∧ x < ci.pts[t]'htm
      · obtain ⟨k, hks, hkt, hxk1, hxk2⟩ := exists_cell_of_mem_Ico (g := g) hst htm hx_st.1 hx_st.2
        have hk1 : k + 1 < m := lt_of_le_of_lt hkt htm
        have hkm : k < m := by omega
        have hk_g : k < g.pts.length := hg_len.symm ▸ hkm
        have hxk1' : ci.pts[k]'hkm ≤ x := hxk1
        have hxk2' : x < ci.pts[k + 1]'hk1 := hxk2
        rw [mem_setOfRuns_iff_runsCoverCell (g := g) rfl hrv.2.2 hk1 hxk1' hxk2', hruns_cov k]
        have hst_cov : runsCoverCell [(s, t)] k :=
          (runsCoverCell_iff [(s, t)] k).mpr ⟨(s, t), List.mem_cons_self, hks, hkt⟩
        simp only [hst_cov, true_and]
        rw [← hE_eq, Set.mem_sdiff]
        have hxI : x ∈ I.toSet :=
          ⟨le_trans (hIs.symm ▸ g.getElem_le_getElem (lt_trans cI.lt hcIr) hsm hI_l_le) hx_st.1,
           lt_of_lt_of_le hx_st.2 (hIe.symm ▸ g.getElem_le_getElem htm hcIr ht_le_Ir)⟩
        simp only [hxI, true_and, mem_coveredArea, not_exists, not_and]
        constructor
        · intro hall K hKP hxK
          obtain ⟨cK, hcK, hcKr, hKs, hKe⟩ := (hpre.intervals_mem_iff K).mp (hP_sub hKP)
          have hK_eq : K = g.intervalOfIdx cK.l cK.r cK.lt hcKr := RealInterval.ext hKs hKe
          have hs_lt_Kl : s < cK.l := by
            by_contra hle; push Not at hle
            have hle_pt : K.startPt ≤ ci.pts[s]'hsm :=
              hKs.symm ▸ g.getElem_le_getElem (lt_trans cK.lt hcKr) hsm hle
            have ha_K : c0.startPt ∈ K.toSet :=
              ⟨hs_eq ▸ hle_pt, lt_of_le_of_lt (hs_eq ▸ hx_st.1) hxK.2⟩
            have ha_E : c0.startPt ∈ E := hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
            exact (hE_eq ▸ ha_E).2 (mem_coveredArea.mpr ⟨K, hKP, ha_K⟩)
          have hKr_lt_t : cK.r < t := by
            by_contra hge; push Not at hge
            have hge_pt : clast.endPt ≤ K.endPt :=
              ht_eq ▸ (hKe.symm ▸ g.getElem_le_getElem htm hcKr hge)
            have hK_lt_b : K.startPt < clast.endPt :=
              lt_of_le_of_lt hxK.1 (ht_eq ▸ hx_st.2)
            set y := (max K.startPt clast.startPt + clast.endPt) / 2
            have hyK : y ∈ K.toSet := by
              dsimp only [y]
              exact ⟨by linarith [le_max_left K.startPt clast.startPt, max_lt hK_lt_b clast.lt],
                by linarith [max_lt hK_lt_b clast.lt, hge_pt]⟩
            have hyE : y ∈ E := by
              refine hcs.mem_iff.mpr ⟨clast, hclast_mem, ?_⟩
              dsimp only [y]
              exact ⟨by linarith [le_max_right K.startPt clast.startPt, max_lt hK_lt_b clast.lt],
                by linarith [max_lt hK_lt_b clast.lt]⟩
            exact (hE_eq ▸ hyE).2 (mem_coveredArea.mpr ⟨K, hKP, hyK⟩)
          have hcK_sub : cK ∈ sub := by
            refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨hcKr, hK_eq ▸ hKP⟩⟩
            exact (filterStrictSubsM_spec s t ci.intervals).2 cK |>.mpr ⟨hcK, hs_lt_Kl, hKr_lt_t⟩
          have hk_in : cK.l ≤ k ∧ k < cK.r := by
            constructor
            · by_contra hlt; push Not at hlt
              have hle := g.getElem_le_getElem hk1 (lt_trans cK.lt hcKr) (by omega)
              change ci.pts[k + 1]'hk1 ≤ ci.pts[cK.l]'(lt_trans cK.lt hcKr) at hle
              linarith [hxK.1, hKs]
            · by_contra hge; push Not at hge
              have hle := g.getElem_le_getElem hcKr hk_g hge
              change ci.pts[cK.r]'hcKr ≤ ci.pts[k]'hkm at hle
              linarith [hxK.2, hKe]
          exact hall cK hcK_sub hk_in.1 hk_in.2
        · intro hnotP c hc_sub hcl hkr
          obtain ⟨hc_subs, hdec⟩ := List.mem_filter.mp hc_sub
          obtain ⟨hcr, hcP⟩ := of_decide_eq_true hdec
          have hxK : x ∈ (g.intervalOfIdx c.l c.r c.lt hcr).toSet := by
            have h1 := g.getElem_le_getElem (lt_trans c.lt hcr) hk_g hcl
            have h2 := g.getElem_le_getElem hk1 hcr (by omega)
            exact ⟨le_trans h1 hxk1, lt_of_lt_of_le hxk2 h2⟩
          exact hnotP _ hcP hxK
      · constructor
        · intro hx_r
          exfalso
          rw [mem_setOfRuns] at hx_r
          obtain ⟨q, hq, hxq⟩ := hx_r
          have hqb := hrv.2.2 q hq
          rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
            array_getD_eq_getElem ci.pts hqb.2] at hxq
          have hq_s : s ≤ q.1 := by
            have hq_cov : runsCoverCell runs q.1 :=
              (runsCoverCell_iff runs q.1).mpr ⟨q, hq, le_refl _, hqb.1⟩
            obtain ⟨h1, _⟩ := (hruns_cov q.1).mp hq_cov
            obtain ⟨p, hp, hp1, _⟩ := (runsCoverCell_iff [(s, t)] q.1).mp h1
            rw [List.mem_singleton.mp hp] at hp1; exact hp1
          have hq_t : q.2 ≤ t := by
            have hq_cov : runsCoverCell runs (q.2 - 1) :=
              (runsCoverCell_iff runs (q.2 - 1)).mpr ⟨q, hq, by omega, by omega⟩
            obtain ⟨h1, _⟩ := (hruns_cov (q.2 - 1)).mp hq_cov
            obtain ⟨p, hp, _, hp2⟩ := (runsCoverCell_iff [(s, t)] (q.2 - 1)).mp h1
            rw [List.mem_singleton.mp hp] at hp2; omega
          have hle1 : ci.pts[s]'hsm ≤ ci.pts[q.1]'(lt_trans hqb.1 hqb.2) :=
            g.getElem_le_getElem hsm (lt_trans hqb.1 hqb.2) hq_s
          have hle2 : ci.pts[q.2]'hqb.2 ≤ ci.pts[t]'htm := g.getElem_le_getElem hqb.2 htm hq_t
          exact hx_st ⟨le_trans hle1 hxq.1, lt_of_lt_of_le hxq.2 hle2⟩
        · intro hxE
          exact absurd (hE_sub_st x hxE) hx_st
    · -- Soundness: every `runs ∈ out` represents a genuine exposed part in `exposedParts ℐ`.
      rintro ⟨runs, hruns_out, rfl⟩
      rcases (hout_mem runs).mp hruns_out with hnil | ⟨s, hsm, t, htm, hst, _, hok, hruns_d⟩
      · exact absurd hnil List.not_mem_nil
      obtain ⟨hval_r, _, _, sub, hsub_sl, hcov_r⟩ :=
        (hpairDedup_spec s t hst htm hok).2.1 runs hruns_d
      have hrv := isValidCompressedRuns_iff.mp hval_r
      have hsubs_mem := (filterStrictSubsM_spec s t ci.intervals).2
      obtain ⟨cI, hcI, hI_l_le, ht_le_Ir, hleft_cond, hright_cond⟩ :=
        (hasIntervalExposedWitnessM_ret _ _ _ _ _).mp hok
      have hcIr : cI.r < m := hpre.intervals_inBounds cI hcI
      let I := g.intervalOfIdx cI.l cI.r cI.lt hcIr
      have hI_mem : I ∈ ℐ := (hpre.intervals_mem_iff I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
      have hPL_ex : ∃ PL : Finset RealInterval, PL ⊆ ℐ ∧
          (∀ x ∈ coveredArea PL, x < ci.pts[s]'hsm) ∧
          (∀ x, I.startPt ≤ x → x < ci.pts[s]'hsm → x ∈ coveredArea PL) := by
        rcases hleft_cond with heq | hmin_le
        · refine ⟨∅, Finset.empty_subset _,
            fun _ h => by rw [coveredArea_empty] at h; exact h.elim, fun x h1 h2 => ?_⟩
          have : I.startPt = ci.pts[s]'hsm := by
            change ci.pts[cI.l]'(lt_trans cI.lt hcIr) = ci.pts[s]'hsm; simp only [heq]
          linarith
        · by_cases heq : cI.l = s
          · refine ⟨∅, Finset.empty_subset _,
              fun _ h => by rw [coveredArea_empty] at h; exact h.elim, fun x h1 h2 => ?_⟩
            have : I.startPt = ci.pts[s]'hsm := by
              change ci.pts[cI.l]'(lt_trans cI.lt hcIr) = ci.pts[s]'hsm; simp only [heq]
            linarith
          · rcases (hmin_spec s hsm).2.2 with heq_m | ⟨hmin_lt, hcov_m⟩
            · change minArr.getD s s ≤ cI.l at hmin_le
              change minArr.getD s s = s at heq_m; omega
            · have hcovI := (hpre.isCovered_spec (minArr.getD s s) s hmin_lt hsm).mp hcov_m
              obtain ⟨PL, hPL_sub, hPL_eq⟩ := isCoveredInterval_iff.mp hcovI
              refine ⟨PL, hPL_sub, fun x hx => ?_, fun x h1 h2 => ?_⟩
              · rw [hPL_eq] at hx; exact hx.2
              · rw [hPL_eq]
                exact ⟨le_trans (g.getElem_le_getElem (lt_trans hmin_lt hsm)
                  (lt_trans cI.lt hcIr) hmin_le) h1, h2⟩
      have hPR_ex : ∃ PR : Finset RealInterval, PR ⊆ ℐ ∧
          (∀ x ∈ coveredArea PR, ci.pts[t]'htm ≤ x) ∧
          (∀ x, ci.pts[t]'htm ≤ x → x < I.endPt → x ∈ coveredArea PR) := by
        rcases hright_cond with heq | hmax_ge
        · refine ⟨∅, Finset.empty_subset _,
            fun _ h => by rw [coveredArea_empty] at h; exact h.elim, fun x h1 h2 => ?_⟩
          have : I.endPt = ci.pts[t]'htm := by
            change ci.pts[cI.r]'hcIr = ci.pts[t]'htm; simp only [heq]
          linarith
        · by_cases heq : cI.r = t
          · refine ⟨∅, Finset.empty_subset _,
              fun _ h => by rw [coveredArea_empty] at h; exact h.elim, fun x h1 h2 => ?_⟩
            have : I.endPt = ci.pts[t]'htm := by
              change ci.pts[cI.r]'hcIr = ci.pts[t]'htm; simp only [heq]
            linarith
          · rcases (hmax_spec t htm).2.2 with heq_m | ⟨hmax_gt, hmax_m, hcov_m⟩
            · change cI.r ≤ maxArr.getD t t at hmax_ge
              change maxArr.getD t t = t at heq_m; omega
            · have hcovI := (hpre.isCovered_spec t (maxArr.getD t t) hmax_gt hmax_m).mp hcov_m
              obtain ⟨PR, hPR_sub, hPR_eq⟩ := isCoveredInterval_iff.mp hcovI
              refine ⟨PR, hPR_sub, fun x hx => ?_, fun x h1 h2 => ?_⟩
              · rw [hPR_eq] at hx; exact hx.1
              · rw [hPR_eq]
                exact ⟨h1, lt_of_lt_of_le h2 (g.getElem_le_getElem hcIr hmax_m hmax_ge)⟩
      obtain ⟨PL, hPL_sub, hPL_lt, hPL_cov⟩ := hPL_ex
      obtain ⟨PR, hPR_sub, hPR_ge, hPR_cov⟩ := hPR_ex
      have hsub_bd : ∀ c ∈ sub, c.r < m := fun c hc =>
        hpre.intervals_inBounds c ((hsubs_mem c).mp (hsub_sl.subset hc)).1
      let PQ : Finset RealInterval :=
        (sub.pmap (fun c (hc : c.r < m) => g.intervalOfIdx c.l c.r c.lt hc) hsub_bd).toFinset
      have hPQ_sub : PQ ⊆ ℐ := by
        intro K hK
        obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp hK)
        have hc_in := ((hsubs_mem c).mp (hsub_sl.subset hc)).1
        exact (hpre.intervals_mem_iff _).mpr ⟨c, hc_in, hsub_bd c hc, rfl, rfl⟩
      let Pset : Finset RealInterval := PL ∪ PR ∪ PQ
      have hP_sub : Pset ⊆ ℐ :=
        Finset.union_subset (Finset.union_subset hPL_sub hPR_sub) hPQ_sub
      have hcov_P : ∀ x, x ∈ coveredArea Pset ↔
          x ∈ coveredArea PL ∨ x ∈ coveredArea PR ∨ x ∈ coveredArea PQ := by
        intro x; simp only [Pset, coveredArea_union, Set.mem_union, or_assoc]
      have hs_not_P : ci.pts[s]'hsm ∉ coveredArea Pset := by
        rw [hcov_P]; push Not
        refine ⟨fun h => lt_irrefl _ (hPL_lt _ h),
          fun h => not_lt.mpr (hPR_ge _ h) (g.getElem_lt_getElem hsm htm hst),
          fun h => ?_⟩
        obtain ⟨K, hKPQ, hxK⟩ := mem_coveredArea.mp h
        obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp hKPQ)
        have hcl : s < c.l := ((hsubs_mem c).mp (hsub_sl.subset hc)).2.1
        have hlt := g.getElem_lt_getElem hsm (lt_trans c.lt (hsub_bd c hc)) hcl
        exact not_lt.mpr hxK.1 hlt
      have hI_not_P : I ∉ Pset := fun hIP => hs_not_P (mem_coveredArea.mpr ⟨I, hIP,
        g.getElem_le_getElem (lt_trans cI.lt hcIr) hsm hI_l_le,
        g.getElem_lt_getElem hsm hcIr (lt_of_lt_of_le hst ht_le_Ir)⟩)
      have hset_eq : setOfRuns ci.pts runs = I.toSet \ coveredArea Pset := by
        ext x
        by_cases hx_st : ci.pts[s]'hsm ≤ x ∧ x < ci.pts[t]'htm
        · obtain ⟨k, hks, hkt, hxk1, hxk2⟩ :=
            exists_cell_of_mem_Ico (g := g) hst htm hx_st.1 hx_st.2
          have hk1 : k + 1 < m := lt_of_le_of_lt hkt htm
          have hkm : k < m := by omega
          have hk_g : k < g.pts.length := hg_len.symm ▸ hkm
          have hxk1' : ci.pts[k]'hkm ≤ x := hxk1
          have hxk2' : x < ci.pts[k + 1]'hk1 := hxk2
          rw [mem_setOfRuns_iff_runsCoverCell (g := g) rfl hrv.2.2 hk1 hxk1' hxk2', hcov_r k]
          have hst_cov : runsCoverCell [(s, t)] k :=
            (runsCoverCell_iff [(s, t)] k).mpr ⟨(s, t), List.mem_cons_self, hks, hkt⟩
          simp only [hst_cov, true_and, Set.mem_sdiff]
          have hxI : x ∈ I.toSet :=
            ⟨le_trans (g.getElem_le_getElem (lt_trans cI.lt hcIr) hsm hI_l_le) hx_st.1,
             lt_of_lt_of_le hx_st.2 (g.getElem_le_getElem htm hcIr ht_le_Ir)⟩
          have hx_notL : x ∉ coveredArea PL := fun h => not_lt.mpr hx_st.1 (hPL_lt x h)
          have hx_notR : x ∉ coveredArea PR := fun h => not_lt.mpr (hPR_ge x h) hx_st.2
          simp only [hxI, true_and, hcov_P, hx_notL, hx_notR, false_or, mem_coveredArea,
            not_exists, not_and]
          constructor
          · intro hall K hKPQ hxK
            obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp hKPQ)
            have hcr := hsub_bd c hc
            have hcl : c.l ≤ k := by
              by_contra hlt; push Not at hlt
              have hle := g.getElem_le_getElem hk1 (lt_trans c.lt hcr) (by omega)
              exact not_lt.mpr hxK.1 (lt_of_lt_of_le hxk2 hle)
            have hkr : k < c.r := by
              by_contra hge; push Not at hge
              have hle := g.getElem_le_getElem hcr hk_g hge
              exact not_lt.mpr hle (lt_of_le_of_lt hxk1 hxK.2)
            exact hall c hc hcl hkr
          · intro hall c hc hcl hkr
            have hcr := hsub_bd c hc
            have hK_mem : g.intervalOfIdx c.l c.r c.lt hcr ∈ PQ :=
              List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨c, hc, rfl⟩)
            have hxK : x ∈ (g.intervalOfIdx c.l c.r c.lt hcr).toSet :=
              ⟨le_trans (g.getElem_le_getElem (lt_trans c.lt hcr) hk_g hcl) hxk1,
               lt_of_lt_of_le hxk2 (g.getElem_le_getElem hk1 hcr (by omega))⟩
            exact hall _ hK_mem hxK
        · constructor
          · intro hx_r
            exfalso
            rw [mem_setOfRuns] at hx_r
            obtain ⟨q, hq, hxq⟩ := hx_r
            have hqb := hrv.2.2 q hq
            rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
              array_getD_eq_getElem ci.pts hqb.2] at hxq
            have hq_s : s ≤ q.1 := by
              have hq_cov : runsCoverCell runs q.1 :=
                (runsCoverCell_iff runs q.1).mpr ⟨q, hq, le_refl _, hqb.1⟩
              obtain ⟨h1, _⟩ := (hcov_r q.1).mp hq_cov
              obtain ⟨p, hp, hp1, _⟩ := (runsCoverCell_iff [(s, t)] q.1).mp h1
              rw [List.mem_singleton.mp hp] at hp1; exact hp1
            have hq_t : q.2 ≤ t := by
              have hq_cov : runsCoverCell runs (q.2 - 1) :=
                (runsCoverCell_iff runs (q.2 - 1)).mpr ⟨q, hq, by omega, by omega⟩
              obtain ⟨h1, _⟩ := (hcov_r (q.2 - 1)).mp hq_cov
              obtain ⟨p, hp, _, hp2⟩ := (runsCoverCell_iff [(s, t)] (q.2 - 1)).mp h1
              rw [List.mem_singleton.mp hp] at hp2; omega
            have hle1 : ci.pts[s]'hsm ≤ ci.pts[q.1]'(lt_trans hqb.1 hqb.2) :=
              g.getElem_le_getElem hsm (lt_trans hqb.1 hqb.2) hq_s
            have hle2 : ci.pts[q.2]'hqb.2 ≤ ci.pts[t]'htm := g.getElem_le_getElem hqb.2 htm hq_t
            exact hx_st ⟨le_trans hle1 hxq.1, lt_of_lt_of_le hxq.2 hle2⟩
          · rintro ⟨hxI, hx_notP⟩
            exfalso
            by_cases hlt_s : x < ci.pts[s]'hsm
            · exact hx_notP ((hcov_P x).mpr (Or.inl (hPL_cov x hxI.1 hlt_s)))
            · push Not at hlt_s
              have hge_t : ci.pts[t]'htm ≤ x := by
                by_contra hlt_t; push Not at hlt_t; exact hx_st ⟨hlt_s, hlt_t⟩
              exact hx_notP ((hcov_P x).mpr (Or.inr (Or.inl (hPR_cov x hge_t hxI.2))))
      have hne_set : (setOfRuns ci.pts runs).Nonempty := by
        refine ⟨ci.pts[s]'hsm, ?_⟩
        rw [hset_eq]
        exact ⟨⟨g.getElem_le_getElem (lt_trans cI.lt hcIr) hsm hI_l_le,
          g.getElem_lt_getElem hsm hcIr (lt_of_lt_of_le hst ht_le_Ir)⟩, hs_not_P⟩
      exact mem_exposedParts_iff.mpr ⟨hne_set, I, hI_mem, Pset, hP_sub, hI_not_P, hset_eq.symm⟩
  -- Bijection between `out` and `exposedPartsFinset ℐ` gives exact cardinality.
  have hout_card : out.length = (exposedPartsFinset ℐ).card := by
    rw [← List.toFinset_card_of_nodup hout_nd]
    refine Finset.card_bij (fun runs _ => setOfRuns ci.pts runs) ?_ ?_ ?_
    · intro runs hr
      exact mem_exposedPartsFinset.mpr ((hout_ex _).mpr ⟨runs, List.mem_toFinset.mp hr, rfl⟩)
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (hout_val r₁ (List.mem_toFinset.mp hr₁)).1
      have h2 := (hout_val r₂ (List.mem_toFinset.mp hr₂)).1
      have hv₁ := isValidCompressedRuns_iff.mp h1
      have hv₂ := isValidCompressedRuns_iff.mp h2
      have hdec : ∀ (r : List (ℕ × ℕ)) (hr : IsValidCompressedRuns m r),
          IsIntervalDecomposition (setOfRuns ci.pts r)
            (r.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) => g.intervalOfIdx q.1 q.2 hq.1 hq.2)
              (fun q hq => (isValidCompressedRuns_iff.mp hr).2.2 q hq)) := by
        intro r hr
        have hv := isValidCompressedRuns_iff.mp hr
        refine isIntervalDecomposition_iff.mpr ⟨?_, ?_⟩
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have ha' : a < r.length := by simpa using ha
          have hb' : b < r.length := by simpa using hb
          simp only [List.getElem_pmap]
          exact g.getElem_lt_getElem (hv.2.2 _ (List.getElem_mem ha')).2
            (lt_trans (hv.2.2 _ (List.getElem_mem hb')).1 (hv.2.2 _ (List.getElem_mem hb')).2)
            ((List.pairwise_iff_getElem.mp hv.2.1) a b ha' hb' hab)
        · ext x
          simp only [Set.mem_iUnion, List.mem_pmap, exists_prop, mem_setOfRuns]
          constructor
          · rintro ⟨q, hq, hxq⟩
            have hqb := hv.2.2 q hq
            rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
              array_getD_eq_getElem ci.pts hqb.2] at hxq
            exact ⟨g.intervalOfIdx q.1 q.2 hqb.1 hqb.2, ⟨q, hq, rfl⟩, hxq⟩
          · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
            have hqb := hv.2.2 q hq
            refine ⟨q, hq, ?_⟩
            rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
              array_getD_eq_getElem ci.pts hqb.2]
            exact hx
      set L₁ := r₁.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv₁.2.2 q hq)
      set L₂ := r₂.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv₂.2.2 q hq)
      have hd1' : IsIntervalDecomposition (setOfRuns ci.pts r₂) L₁ := by
        rw [← heq]; exact hdec r₁ h1
      have hlist : L₁ = L₂ := isIntervalDecomposition_unique hd1' (hdec r₂ h2)
      have hlen_eq : r₁.length = r₂.length := by
        have := congrArg List.length hlist; simpa [L₁, L₂] using this
      refine List.ext_getElem hlen_eq fun i hi₁ hi₂ => ?_
      have hi₁' : i < L₁.length := by simp [L₁, hi₁]
      have hi₂' : i < L₂.length := by simp [L₂, hi₂]
      have hgi : L₁[i]'hi₁' = L₂[i]'hi₂' := by
        have := congrArg (fun L => L[i]?) hlist
        rw [List.getElem?_eq_getElem hi₁', List.getElem?_eq_getElem hi₂'] at this
        exact Option.some.inj this
      simp only [L₁, L₂, List.getElem_pmap] at hgi
      have hbi₁ := hv₁.2.2 r₁[i] (List.getElem_mem hi₁)
      have hbi₂ := hv₂.2.2 r₂[i] (List.getElem_mem hi₂)
      exact Prod.ext
        (g.getElem_inj (lt_trans hbi₁.1 hbi₁.2) (lt_trans hbi₂.1 hbi₂.2)
          (congrArg RealInterval.startPt hgi))
        (g.getElem_inj hbi₁.2 hbi₂.2 (congrArg RealInterval.endPt hgi))
    · intro E hE
      obtain ⟨runs, hr, rfl⟩ := (hout_ex E).mp (mem_exposedPartsFinset.mp hE)
      exact ⟨runs, List.mem_toFinset.mpr hr, rfl⟩
  -- Running time bound: `≤ 64 * (n + 1)^4 * 2^{s_ℐ}`.
  refine ⟨hout_nd, hout_card, hout_val, hout_ex, ?_⟩
  have h2pow_pos : 1 ≤ 2 ^ sP := Nat.one_le_two_pow
  set B := 9 * (n + 1) ^ 2 * 2 ^ sP
  have hbody_time : ∀ s < m, ∀ t < m, s < t → ∀ acc, (loopBody s t acc).time ≤ B := by
    intro s _ t htm hst acc
    dsimp only [loopBody]
    simp only [TimeM.time_bind]
    have hw : (hasIntervalExposedWitnessM ci.intervals s t
        (minArr.getD s s) (maxArr.getD t t)).time ≤ n + 1 := by
      simpa [hlen_ci] using hasIntervalExposedWitnessM_time_le ci.intervals s t
        (minArr.getD s s) (maxArr.getD t t)
    by_cases hok : (hasIntervalExposedWitnessM ci.intervals s t
        (minArr.getD s s) (maxArr.getD t t)).ret = true
    · simp only [hok, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hf : (filterStrictSubsM s t ci.intervals).time = n + 1 := by
        rw [filterStrictSubsM_time, hlen_ci]
      set subs := (filterStrictSubsM s t ci.intervals).ret
      have hsubs_le_sP : subs.length ≤ sP := (hstrict_card s t hst htm hok).1
      have hsubs_le_n : subs.length + 1 ≤ n := (hstrict_card s t hst htm hok).2
      have hsubs_bd : ∀ c ∈ subs, c.r < m := fun c hc =>
        hpre.intervals_inBounds c ((filterStrictSubsM_spec s t ci.intervals).2 c |>.mp hc).1
      have henum := enumSubsetsRunsM_time_le (m := m) (R := n) subs hsubs_bd [(s, t)] []
        (List.pairwise_singleton _ _)
        (fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hst, htm⟩)
        (by simp only [List.length_singleton]; omega)
      set raw := (enumSubsetsRunsM subs [(s, t)] []).ret
      have hraw_len : raw.length = 2 ^ subs.length := by
        simpa [raw] using enumSubsetsRunsM_length subs [(s, t)] []
      have hpow_le : 2 ^ subs.length ≤ 2 ^ sP := Nat.pow_le_pow_right (by omega) hsubs_le_sP
      have hclog_le : Nat.clog 2 raw.length ≤ n := by
        rw [hraw_len]
        have hc1 : Nat.clog 2 (2 ^ subs.length) ≤ subs.length :=
          (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_refl _)
        omega
      have hsort_le : (mergeSortCostM (ci.intervals.length + 1) runsLexLe raw).time ≤
          (n + 1) ^ 2 * 2 ^ sP := by
        have h1 : raw.length * Nat.clog 2 raw.length ≤ 2 ^ sP * (n + 1) :=
          Nat.mul_le_mul (hraw_len ▸ hpow_le) (by omega)
        calc (mergeSortCostM (ci.intervals.length + 1) runsLexLe raw).time
            ≤ (ci.intervals.length + 1) * (raw.length * Nat.clog 2 raw.length) :=
              mergeSortCostM_time_le _ _ _
          _ = (n + 1) * (raw.length * Nat.clog 2 raw.length) := by rw [hlen_ci]
          _ ≤ (n + 1) * (2 ^ sP * (n + 1)) := Nat.mul_le_mul_left (n + 1) h1
          _ = (n + 1) ^ 2 * 2 ^ sP := by ring
      set sorted := (mergeSortCostM (ci.intervals.length + 1) runsLexLe raw).ret
      have hsorted_len : sorted.length = 2 ^ subs.length := by
        rw [mergeSortCostM_length, hraw_len]
      have hdd_le : (dedupSortedM (ci.intervals.length + 1)
          (fun a b => decide (a = b)) sorted).time ≤ (n + 1) * 2 ^ sP + 1 := by
        calc (dedupSortedM (ci.intervals.length + 1)
              (fun a b => decide (a = b)) sorted).time
            ≤ sorted.length * (ci.intervals.length + 1) + 1 := dedupSortedM_time_le _ _ _
          _ = 2 ^ subs.length * (n + 1) + 1 := by rw [hsorted_len, hlen_ci]
          _ ≤ 2 ^ sP * (n + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right (n + 1) hpow_le) 1
          _ = (n + 1) * 2 ^ sP + 1 := by rw [Nat.mul_comm]
      have hdd_len : (dedupSortedM (ci.intervals.length + 1)
          (fun a b => decide (a = b)) sorted).ret.length ≤ 2 ^ sP := by
        have h0 := dedupSortedM_length_le (ci.intervals.length + 1)
          (fun a b => decide (a = b)) sorted
        rw [hsorted_len] at h0
        exact le_trans h0 hpow_le
      have henum_le : (enumSubsetsRunsM subs [(s, t)] []).time ≤ (n + 3) * 2 ^ sP := by
        have h1 := Nat.mul_le_mul_left (n + 3) hpow_le
        omega
      have hlin : 2 * n + 3 ≤ (2 * n + 3) * 2 ^ sP :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hcomb : (n + 1) ^ 2 + 4 * n + 8 ≤ 9 * (n + 1) ^ 2 := by
        have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have hmul_comb : ((n + 1) ^ 2 + 4 * n + 8) * 2 ^ sP ≤ B := by
        dsimp only [B]; exact Nat.mul_le_mul_right (2 ^ sP) hcomb
      have hdist : ((n + 1) ^ 2 + 4 * n + 8) * 2 ^ sP =
          (n + 1) ^ 2 * 2 ^ sP + (n + 3) * 2 ^ sP + (n + 1) * 2 ^ sP +
          (2 * n + 3) * 2 ^ sP + 2 ^ sP := by ring
      omega
    · have hf : (hasIntervalExposedWitnessM ci.intervals s t
          (minArr.getD s s) (maxArr.getD t t)).ret = false := Bool.eq_false_iff.mpr hok
      simp only [hf, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
      have h1 : n + 1 ≤ 9 * (n + 1) ^ 2 := by
        have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have h2 : 9 * (n + 1) ^ 2 ≤ B := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hloop_t := sub_forPairLoopM_time_le m loopBody m B hbody_time []
  have ht_ext := buildCovExtremesAuxM_time isCovered m m
    (Array.replicate m 0) (Array.replicate m 0) (le_refl m)
  have hm_le' : m ≤ 2 * (n + 1) := by omega
  have hpow2 : 1 ≤ (n + 1) ^ 2 * 2 ^ sP := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hB1 : B + 1 ≤ 10 * (n + 1) ^ 2 * 2 ^ sP := by
    have h1 : 10 * (n + 1) ^ 2 * 2 ^ sP = B + (n + 1) ^ 2 * 2 ^ sP := by dsimp only [B]; ring
    omega
  have hmB : m * (B + 1) + 2 ≤ 22 * (n + 1) ^ 3 * 2 ^ sP := by
    have h1 : m * (B + 1) ≤ 2 * (n + 1) * (10 * (n + 1) ^ 2 * 2 ^ sP) :=
      Nat.mul_le_mul hm_le' hB1
    have h2 : 2 * (n + 1) * (10 * (n + 1) ^ 2 * 2 ^ sP) = 20 * (n + 1) ^ 3 * 2 ^ sP := by ring
    have h3 : 1 ≤ (n + 1) ^ 3 * 2 ^ sP := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have h4 : 22 * (n + 1) ^ 3 * 2 ^ sP =
        20 * (n + 1) ^ 3 * 2 ^ sP + 2 * ((n + 1) ^ 3 * 2 ^ sP) := by ring
    omega
  have hloop_le : m * (m * (B + 1) + 2) + 1 ≤ 45 * (n + 1) ^ 4 * 2 ^ sP := by
    have h1 : m * (m * (B + 1) + 2) ≤ 2 * (n + 1) * (22 * (n + 1) ^ 3 * 2 ^ sP) :=
      Nat.mul_le_mul hm_le' hmB
    have h2 : 2 * (n + 1) * (22 * (n + 1) ^ 3 * 2 ^ sP) = 44 * (n + 1) ^ 4 * 2 ^ sP := by ring
    have h3 : 1 ≤ (n + 1) ^ 4 * 2 ^ sP := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have h4 : 45 * (n + 1) ^ 4 * 2 ^ sP =
        44 * (n + 1) ^ 4 * 2 ^ sP + (n + 1) ^ 4 * 2 ^ sP := by ring
    omega
  have hext_le : 2 * m + 2 + (m * (2 * m + 3) + 1) ≤ 19 * (n + 1) ^ 4 * 2 ^ sP := by
    have h1 : m * (2 * m + 3) ≤ 2 * (n + 1) * (4 * (n + 1) + 3) :=
      Nat.mul_le_mul hm_le' (by omega)
    have h2 : 2 * (n + 1) * (4 * (n + 1) + 3) = 8 * (n + 1) ^ 2 + 6 * (n + 1) := by ring
    have h3 : n + 1 ≤ (n + 1) ^ 2 := by
      have : (n + 1) ^ 2 = (n + 1) * (n + 1) := sq (n + 1)
      calc n + 1 = (n + 1) * 1 := (mul_one _).symm
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (n + 1) ^ 2 := this.symm
    have h4 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (n + 1) ^ 4 ≤ (n + 1) ^ 4 * 2 ^ sP := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (by omega)
    have h7 : 19 * ((n + 1) ^ 4 * 2 ^ sP) = 19 * (n + 1) ^ 4 * 2 ^ sP := by ring
    omega
  have hsum : 64 * (n + 1) ^ 4 * 2 ^ sP =
      19 * (n + 1) ^ 4 * 2 ^ sP + 45 * (n + 1) ^ 4 * 2 ^ sP := by ring
  change 2 * m + 2 + ((buildCovExtremesAuxM isCovered m m
      (Array.replicate m 0) (Array.replicate m 0)).time +
      (forPairLoopM m (fun _ => true) loopBody m []).time) ≤
    64 * (n + 1) ^ 4 * 2 ^ sP
  omega

/-! ### Full FPT solver correctness & running time (**Theorem 8 (`thm:fpt-subintervals`)**) -/

/-- **Theorem 8 (`thm:fpt-subintervals`)**: `solveBySubintervalsM L f` computes `optCost f ℐ`
exactly in `O((n + 1)⁵ · 2^{s_ℐ})` fixed-parameter tractable time. -/
theorem solveBySubintervalsM_correct_and_time {ℐ : Finset RealInterval} {L : List RealInterval}
    (hnd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) (f : ℝ → ℝ) :
    (solveBySubintervalsM L f).ret = some (optCost f ℐ) ∧
    (solveBySubintervalsM L f).time ≤ 128 * (ℐ.card + 1) ^ 5 * 2 ^ subintervalParam ℐ := by
  classical
  have hcard : L.length = ℐ.card := by
    have hset : L.toFinset = ℐ := by ext I; simp [hL_mem]
    rw [← hset, List.toFinset_card_of_nodup hnd]
  obtain ⟨hpts_sorted, hpts_sz, hpts_eq, hbd, hci_nd, hci_len, hmem⟩ :=
    compressIntervalsM_spec hnd hL_mem
  set ci := (compressIntervalsM L).ret
  obtain ⟨hpre, hcov_len, htop_bd, htop_len, htop_decomp⟩ :=
    preprocCoveredIntervalsM_spec hpts_sorted hpts_eq hbd hci_nd hmem
  set pre := (preprocCoveredIntervalsM ci).ret
  obtain ⟨_, hexp_card, hexp_val, hexp_ex, hexp_time⟩ :=
    computeExposedBySubintervalsM_spec hpre
  set expList := (computeExposedBySubintervalsM ci pre.2.1).ret
  constructor
  · rw [solveBySubintervalsM_eq]
    simp only [TimeM.ret_bind]
    obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    refine algComputeOptM_correct_of_subset hpre expList
      (fun r hr => (hexp_val r hr).1)
      (fun r hr => (hexp_ex _).mpr ⟨r, hr, rfl⟩)
      f ⟨σ, (isOptimalOrdering_iff_eq_optCost f σ).mpr hσ, fun k hne =>
        (hexp_ex _).mp (mem_exposedParts.mpr ⟨hne, σ, k, rfl⟩)⟩
      pre.2.2.2 htop_bd htop_decomp
  · rw [solveBySubintervalsM_eq]
    simp only [TimeM.time_bind]
    set n := ℐ.card
    set sP := subintervalParam ℐ
    set U := (n + 1) ^ 5 * 2 ^ sP
    have hU_def : U = (n + 1) ^ 5 * 2 ^ sP := rfl
    change (compressIntervalsM L).time + ((preprocCoveredIntervalsM ci).time +
        ((computeExposedBySubintervalsM ci pre.2.1).time +
        ((algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time +
        (sumTableComponentsM ci.pts.size
          (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
          pre.2.2.2).time))) ≤
      128 * (n + 1) ^ 5 * 2 ^ sP
    have h2pos : 1 ≤ 2 ^ sP := Nat.one_le_two_pow
    have hU_pos : 1 ≤ U := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hp15 : (n + 1) ≤ (n + 1) ^ 5 := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (by omega : 1 ≤ 5)
    have hp25 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp35 : (n + 1) ^ 3 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp45 : (n + 1) ^ 4 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp5_U : (n + 1) ^ 5 ≤ U := Nat.le_mul_of_pos_right _ (by omega)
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
    have ht1_le : (compressIntervalsM L).time ≤ 15 * U := by
      have ha := Nat.mul_le_mul_left (5 * n) hlog2n
      have hb : 5 * n * (n + 1) + 6 * n + 3 ≤ 15 * (n + 1) ^ 2 := by
        have h1 : 5 * n * (n + 1) = 5 * n ^ 2 + 5 * n := by ring
        have h2 : 15 * (n + 1) ^ 2 = 15 * n ^ 2 + 30 * n + 15 := by ring
        omega
      have hc : 15 * (n + 1) ^ 2 ≤ 15 * U := Nat.mul_le_mul_left 15 (le_trans hp25 hp5_U)
      omega
    have ht2 := preprocCoveredIntervalsM_time_le ci (hci_len.symm ▸ hpts_sz)
    rw [hci_len] at ht2
    have ht2_le : (preprocCoveredIntervalsM ci).time ≤ 25 * U := by
      have ha : 24 * n ^ 3 + 18 * n ^ 2 + 7 * n + 4 ≤ 25 * (n + 1) ^ 3 := by
        have : 25 * (n + 1) ^ 3 = 25 * n ^ 3 + 75 * n ^ 2 + 75 * n + 25 := by ring
        omega
      have hb : 25 * (n + 1) ^ 3 ≤ 25 * U := Nat.mul_le_mul_left 25 (le_trans hp35 hp5_U)
      omega
    have ht3_le : (computeExposedBySubintervalsM ci pre.2.1).time ≤ 64 * U := by
      have ha : 64 * (n + 1) ^ 4 * 2 ^ sP ≤ 64 * U := by
        have h1 : 64 * (n + 1) ^ 4 * 2 ^ sP ≤ 64 * (n + 1) ^ 5 * 2 ^ sP :=
          Nat.mul_le_mul_right (2 ^ sP) (Nat.mul_le_mul_left 64 hp45)
        have h2 : 64 * (n + 1) ^ 5 * 2 ^ sP = 64 * U := by rw [hU_def]; ring
        omega
      exact le_trans hexp_time ha
    have ht4 := algComputeOptM_time_le ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
      (fun r hr => hci_len.symm ▸ (hexp_val r hr).2)
    rw [hci_len] at ht4
    have hexp_le : expList.length ≤ 2 * (n + 1) ^ 2 * 2 ^ sP := by
      rw [hexp_card]
      have h1 := card_exposedPartsFinset_le_of_subintervals ℐ
      have h2 : 2 * n ^ 2 ≤ 2 * (n + 1) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
      exact le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hcov_le : pre.1.length ≤ (n + 1) ^ 2 :=
      le_trans hcov_len (Nat.pow_le_pow_left (by omega) 2)
    have ht4_le : (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time ≤
        23 * U := by
      have h5n : 5 * n + 10 ≤ 10 * (n + 1) := by omega
      have hprod : pre.1.length * (expList.length * (5 * n + 10)) ≤ 20 * U := by
        have h1 : pre.1.length * (expList.length * (5 * n + 10)) ≤
            (n + 1) ^ 2 * (2 * (n + 1) ^ 2 * 2 ^ sP * (10 * (n + 1))) :=
          Nat.mul_le_mul hcov_le (Nat.mul_le_mul hexp_le h5n)
        have h2 : (n + 1) ^ 2 * (2 * (n + 1) ^ 2 * 2 ^ sP * (10 * (n + 1))) = 20 * U := by
          rw [hU_def]; ring
        omega
      have hexp_mul : pre.1.length * (expList.length * (5 * n + 10) + 2) =
          pre.1.length * (expList.length * (5 * n + 10)) + 2 * pre.1.length := by ring
      have hcov_U : pre.1.length ≤ U := le_trans hcov_le (le_trans hp25 hp5_U)
      omega
    have ht5 := sumTableComponentsM_time_le ci.pts.size
      (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret pre.2.2.2
    have ht5_le : (sumTableComponentsM ci.pts.size
        (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
        pre.2.2.2).time ≤ U := by
      have h1 : pre.2.2.2.length + 1 ≤ n + 1 := by omega
      exact le_trans ht5 (le_trans h1 (le_trans hp15 hp5_U))
    have h128 : 128 * (n + 1) ^ 5 * 2 ^ sP = 128 * U := by rw [hU_def]; ring
    omega

/-- Polynomial-time corollary of **Theorem 8 (`thm:fpt-subintervals`)** for agreeable interval
instances (`s_ℐ = 0`): `solveBySubintervalsM` solves `f-IO` in `O((n + 1)⁵)` time. -/
theorem solveBySubintervalsM_agreeable_poly {ℐ : Finset RealInterval} {L : List RealInterval}
    (hnd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) (hagr : IsAgreeable ℐ) (f : ℝ → ℝ) :
    (solveBySubintervalsM L f).ret = some (optCost f ℐ) ∧
    (solveBySubintervalsM L f).time ≤ 128 * (ℐ.card + 1) ^ 5 := by
  obtain ⟨hret, htime⟩ := solveBySubintervalsM_correct_and_time hnd hL_mem f
  rw [(subintervalParam_eq_zero_iff_isAgreeable ℐ).mpr hagr, pow_zero, mul_one] at htime
  exact ⟨hret, htime⟩

end Papers.arxiv_2604_24237
