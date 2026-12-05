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

public import Papers.arxiv_2604_24237.ParameterizedAlphaAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# Parameterized Complexity by `α_ℐ` — Correctness and XP Solver (Section 6, Theorem 7)

This module proves the exact equivalence between `IsAlphaPattern` and `exposedParts ℐ`, establishes
`computeExposedByAlphaM_spec`, and proves **Theorem 7 (`thm:parameter-alpha`)**
(`solveByAlphaM_correct_and_time` and `solveByAlphaM_poly_of_const_alpha`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-- Exact equivalence between `IsAlphaPattern` and membership in `exposedParts ℐ`. -/
private theorem mem_exposedParts_iff_alphaPattern {ℐ : Finset RealInterval}
    {ci : CompressedInstance} {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool}
    {containedCount : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount)
    {runs : List (ℕ × ℕ)} (hval : IsValidCompressedRuns ci.pts.size runs) :
    let m := ci.pts.size
    let extremes := (buildCovExtremesAuxM isCovered m m
      (Array.replicate m 0) (Array.replicate m 0)).ret
    setOfRuns ci.pts runs ∈ exposedParts ℐ ↔
      IsAlphaPattern ci.intervals isCovered extremes.1 extremes.2 m runs := by
  classical
  dsimp only
  set m := ci.pts.size
  set extremes := (buildCovExtremesAuxM isCovered m m
    (Array.replicate m 0) (Array.replicate m 0)).ret
  set minArr := extremes.1
  set maxArr := extremes.2
  obtain ⟨_, _, hmin_spec, hmax_spec, _⟩ := buildCovExtremesAuxM_spec isCovered m m (le_refl m)
    (Array.replicate m 0) (Array.replicate m 0) (by simp) (by simp)
  have hval' := isValidCompressedRuns_iff.mp hval
  let g := hpre.toGrid
  have hdec_runs : IsIntervalDecomposition (setOfRuns ci.pts runs)
      (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) => g.intervalOfIdx q.1 q.2 hq.1 hq.2)
        (fun q hq => hval'.2.2 q hq)) := by
    have hpw : (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
        g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hval'.2.2 q hq)).Pairwise
        (fun A B => A.endPt < B.startPt) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_pmap] at ha hb
      simp only [List.getElem_pmap]
      have hrel := List.pairwise_iff_getElem.mp hval'.2.1 a b ha hb hab
      have hba := hval'.2.2 runs[a] (List.getElem_mem ha)
      have hbb := hval'.2.2 runs[b] (List.getElem_mem hb)
      exact g.getElem_lt_getElem hba.2 (lt_trans hbb.1 hbb.2) hrel
    refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
    ext x
    simp only [mem_setOfRuns, Set.mem_iUnion, exists_prop, List.mem_pmap]
    constructor
    · rintro ⟨q, hq, hx⟩
      have hqb := hval'.2.2 q hq
      refine ⟨g.intervalOfIdx q.1 q.2 hqb.1 hqb.2, ⟨q, hq, rfl⟩, ?_⟩
      rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
        array_getD_eq_getElem ci.pts hqb.2] at hx
      exact hx
    · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
      have hqb := hval'.2.2 q hq
      refine ⟨q, hq, ?_⟩
      rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
        array_getD_eq_getElem ci.pts hqb.2]
      exact hx
  obtain ⟨q0, rest, hruns_cons⟩ := List.exists_cons_of_ne_nil hval'.1
  set s := q0.1
  set t := ((q0 :: rest).getLast (List.cons_ne_nil _ _)).2
  have hsp_eq : alphaRunsSpan runs = (s, t) := by simp [hruns_cons, alphaRunsSpan_cons, s, t]
  have hq0_bd := hval'.2.2 q0 (by rw [hruns_cons]; exact List.mem_cons_self)
  have hql_mem : (q0 :: rest).getLast (List.cons_ne_nil _ _) ∈ runs := by
    rw [hruns_cons]; exact List.getLast_mem _
  have hql_bd := hval'.2.2 _ hql_mem
  have hsm : s < m := lt_trans hq0_bd.1 hq0_bd.2
  have htm : t < m := hql_bd.2
  have hst : s < t := by
    cases hrest : rest with
    | nil =>
      have : (q0 :: rest).getLast (List.cons_ne_nil _ _) = q0 := by simp [hrest]
      have : t = q0.2 := by dsimp only [t]; rw [this]
      omega
    | cons q1 rest' =>
      have hpw0 := (List.pairwise_cons.mp (hruns_cons ▸ hval'.2.1)).1
        ((q0 :: rest).getLast (List.cons_ne_nil _ _))
        (by
          have : (q0 :: rest).getLast (List.cons_ne_nil _ _) =
              (q1 :: rest').getLast (List.cons_ne_nil _ _) := by simp [hrest]
          rw [this, hrest]; exact List.getLast_mem _)
      have : q0.2 < ((q0 :: rest).getLast (List.cons_ne_nil _ _)).1 := hpw0
      omega
  have hs_in_E : ci.pts[s]'hsm ∈ setOfRuns ci.pts runs := by
    rw [mem_setOfRuns]
    refine ⟨q0, by rw [hruns_cons]; exact List.mem_cons_self, ?_⟩
    rw [array_getD_eq_getElem ci.pts (lt_trans hq0_bd.1 hq0_bd.2),
      array_getD_eq_getElem ci.pts hq0_bd.2]
    exact ⟨le_refl _, g.getElem_lt_getElem (lt_trans hq0_bd.1 hq0_bd.2) hq0_bd.2 hq0_bd.1⟩
  have hE_sub_st : setOfRuns ci.pts runs ⊆ (g.intervalOfIdx s t hst htm).toSet := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_setOfRuns.mp hx
    have hqb := hval'.2.2 q hq
    rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
      array_getD_eq_getElem ci.pts hqb.2] at hxq
    have hs_le : s ≤ q.1 := by
      rw [hruns_cons, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact le_refl _
      · have := (List.pairwise_cons.mp (hruns_cons ▸ hval'.2.1)).1 q hq'
        omega
    have hq_le : q.2 ≤ t := by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hruns_cons ▸ hq)
      have hlast_eq := List.getLast_eq_getElem (List.cons_ne_nil q0 rest)
      rcases eq_or_lt_of_le (show idx ≤ (q0 :: rest).length - 1 by omega) with heq | hlt
      · have : q = (q0 :: rest).getLast (List.cons_ne_nil _ _) := by
          rw [← hget, hlast_eq]; congr 1
        rw [this]
      · have hpw := (List.pairwise_iff_getElem.mp (hruns_cons ▸ hval'.2.1)) idx
          ((q0 :: rest).length - 1) hidx (by omega) hlt
        rw [hget, ← hlast_eq] at hpw
        omega
    exact ⟨le_trans (g.getElem_le_getElem hsm (lt_trans hqb.1 hqb.2) hs_le) hxq.1,
      lt_of_lt_of_le hxq.2 (g.getElem_le_getElem hqb.2 htm hq_le)⟩
  constructor
  · intro hE_exp
    obtain ⟨_, I, hI, P, hP, _, hIP⟩ := mem_exposedParts_iff.mp hE_exp
    obtain ⟨cI, hcI, hcIr, hIs, hIe⟩ := (hpre.intervals_mem_iff I).mp hI
    obtain ⟨ds, hds⟩ := exists_intervalDecomposition_coveredArea hP
    have hI_l_le : cI.l ≤ s := by
      have h1 : I.startPt ≤ ci.pts[s]'hsm := (hIP ▸ hs_in_E).1.1
      by_contra hlt; push Not at hlt
      have hlt' : ci.pts[s]'hsm < ci.pts[cI.l]'(lt_trans cI.lt hcIr) :=
        g.getElem_lt_getElem hsm (lt_trans cI.lt hcIr) hlt
      rw [← hIs] at hlt'; linarith
    have ht_le_Ir : t ≤ cI.r := by
      have hql_s_in : ci.pts[((q0 :: rest).getLast (List.cons_ne_nil _ _)).1]'(
          lt_trans hql_bd.1 hql_bd.2) ∈ setOfRuns ci.pts runs := by
        rw [mem_setOfRuns]
        refine ⟨_, hql_mem, ?_⟩
        rw [array_getD_eq_getElem ci.pts (lt_trans hql_bd.1 hql_bd.2),
          array_getD_eq_getElem ci.pts hql_bd.2]
        exact ⟨le_refl _, g.getElem_lt_getElem (lt_trans hql_bd.1 hql_bd.2) hql_bd.2 hql_bd.1⟩
      -- Every `x` in the last run lies in `I.toSet`, so `ci.pts[t] ≤ I.endPt`.
      have hsub_last : (g.intervalOfIdx ((q0 :: rest).getLast (List.cons_ne_nil _ _)).1 t
          hql_bd.1 htm).toSet ⊆ I.toSet := fun x hx => by
        have hxE : x ∈ setOfRuns ci.pts runs := by
          rw [mem_setOfRuns]
          refine ⟨_, hql_mem, ?_⟩
          rw [array_getD_eq_getElem ci.pts (lt_trans hql_bd.1 hql_bd.2),
            array_getD_eq_getElem ci.pts hql_bd.2]
          exact hx
        exact (hIP ▸ hxE).1
      have h2 := ((RealInterval.toSet_subset_iff _ _).mp hsub_last).2
      change ci.pts[t]'htm ≤ I.endPt at h2
      by_contra hlt; push Not at hlt
      have hlt' : ci.pts[cI.r]'hcIr < ci.pts[t]'htm := g.getElem_lt_getElem hcIr htm hlt
      rw [← hIe] at hlt'; linarith
    -- (1) Every interior gap `(runs[i].2, runs[i + 1].1)` is a covered interval in `isCovered`.
    have hgap : ∀ (i : ℕ) (hi : i + 1 < runs.length),
        gridTableGet isCovered m (runs[i]'(by omega)).2 (runs[i + 1]'hi).1 false = true := by
      intro i hi
      set a := (runs[i]'(by omega)).2
      set b := (runs[i + 1]'hi).1
      have hba := hval'.2.2 (runs[i]'(by omega)) (List.getElem_mem (by omega))
      have hbb := hval'.2.2 (runs[i + 1]'hi) (List.getElem_mem hi)
      have hab : a < b :=
        (List.pairwise_iff_getElem.mp hval'.2.1) i (i + 1) (by omega) hi (by omega)
      have hbm : b < m := lt_trans hbb.1 hbb.2
      have ham : a < m := lt_trans hab hbm
      have hgap_sub_P : (g.intervalOfIdx a b hab hbm).toSet ⊆ coveredArea P := by
        intro x hx
        have hs_le_a : s ≤ a := by
          have h0_le : s ≤ (runs[i]'(by omega)).1 := by
            rcases eq_or_lt_of_le (Nat.zero_le i) with h0 | hpos
            · have : runs[i]'(by omega) = q0 := by simp [← h0, hruns_cons]
              rw [this]
            · have := (List.pairwise_iff_getElem.mp hval'.2.1) 0 i (by omega) (by omega) hpos
              have h0q : runs[0]'(by omega) = q0 := by simp [hruns_cons]
              rw [h0q] at this; omega
          omega
        have hb_le_t : b ≤ t := by
          have h1_le : (runs[i + 1]'hi).2 ≤ t := by
            have hlast_eq := List.getLast_eq_getElem (List.cons_ne_nil q0 rest)
            rcases eq_or_lt_of_le (show i + 1 ≤ runs.length - 1 by omega) with heq | hlt
            · have : runs[i + 1]'hi = (q0 :: rest).getLast (List.cons_ne_nil _ _) := by
                simp only [hruns_cons] at heq ⊢
                rw [hlast_eq]; congr 1
              rw [this]
            · have hpw := (List.pairwise_iff_getElem.mp hval'.2.1) (i + 1) (runs.length - 1)
                hi (by omega) hlt
              have hlast_r : runs[runs.length - 1]'(by omega) =
                  (q0 :: rest).getLast (List.cons_ne_nil _ _) := by
                simp only [hruns_cons]; exact hlast_eq.symm
              rw [hlast_r] at hpw; omega
          omega
        have hxI : x ∈ I.toSet := by
          have h1 : ci.pts[cI.l]'(lt_trans cI.lt hcIr) ≤ x :=
            le_trans (g.getElem_le_getElem (lt_trans cI.lt hcIr) ham (by omega)) hx.1
          have h2 : x < ci.pts[cI.r]'hcIr :=
            lt_of_lt_of_le hx.2 (g.getElem_le_getElem hbm hcIr (by omega))
          rw [← hIs] at h1; rw [← hIe] at h2; exact ⟨h1, h2⟩
        have hx_not_E : x ∉ setOfRuns ci.pts runs := by
          intro hxE
          obtain ⟨q, hq, hxq⟩ := mem_setOfRuns.mp hxE
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
          have hqidx := hval'.2.2 runs[idx] (List.getElem_mem hidx)
          rw [array_getD_eq_getElem ci.pts (lt_trans hqidx.1 hqidx.2),
            array_getD_eq_getElem ci.pts hqidx.2] at hxq
          by_cases hle : idx ≤ i
          · have h2le : (runs[idx]'hidx).2 ≤ a := by
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact le_refl _
              · have := (List.pairwise_iff_getElem.mp hval'.2.1) idx i hidx (by omega) hlt
                omega
            have hle_pt : ci.pts[(runs[idx]'hidx).2]'hqidx.2 ≤ ci.pts[a]'ham :=
              g.getElem_le_getElem hqidx.2 ham h2le
            have hx1 : ci.pts[a]'ham ≤ x := hx.1
            linarith [hx1, hxq.2]
          · have hge : i + 1 ≤ idx := by omega
            have hb_le' : b ≤ (runs[idx]'hidx).1 := by
              rcases eq_or_lt_of_le hge with rfl | hlt
              · exact le_refl _
              · have := (List.pairwise_iff_getElem.mp hval'.2.1) (i + 1) idx hi hidx hlt
                omega
            have hle_pt : ci.pts[b]'hbm ≤ ci.pts[(runs[idx]'hidx).1]'(lt_trans hqidx.1 hqidx.2) :=
              g.getElem_le_getElem hbm (lt_trans hqidx.1 hqidx.2) hb_le'
            have hx2 : x < ci.pts[b]'hbm := hx.2
            linarith [hx2, hxq.1]
        by_contra hnotP
        exact hx_not_E (hIP ▸ ⟨hxI, hnotP⟩)
      obtain ⟨D, hD_mem, hgap_sub_D⟩ := hds.subset_component hgap_sub_P
      have hD_cov : IsCoveredInterval ℐ D :=
        (component_of_coveredArea_isCoveredInterval hP hds hD_mem).1
      have hD_eq : D = g.intervalOfIdx a b hab hbm := by
        obtain ⟨hD1, hD2⟩ := (RealInterval.toSet_subset_iff _ _).mp hgap_sub_D
        have hD1' : D.startPt ≤ ci.pts[a]'ham := hD1
        have hD2' : ci.pts[b]'hbm ≤ D.endPt := hD2
        have hab_lt : ci.pts[a]'ham < ci.pts[b]'hbm := g.getElem_lt_getElem ham hbm hab
        refine RealInterval.ext (le_antisymm hD1 ?_) (le_antisymm ?_ hD2)
        · by_contra hlt; push Not at hlt
          -- Pick `y = (max (runs[i].1) D.startPt + ci.pts[a]) / 2` in `runs[i] ∩ D`!
          have hlt' : D.startPt < ci.pts[a]'ham := hlt
          set p_i := ci.pts[(runs[i]'(by omega)).1]'(lt_trans hba.1 hba.2)
          have hlt1 : p_i < ci.pts[a]'ham :=
            g.getElem_lt_getElem (lt_trans hba.1 hba.2) ham hba.1
          set y := (max p_i D.startPt + ci.pts[a]'ham) / 2
          have hyD : y ∈ D.toSet := by
            dsimp only [y]
            exact ⟨by linarith [le_max_right p_i D.startPt, max_lt hlt1 hlt'],
             by linarith [max_lt hlt1 hlt', hab_lt, hD2']⟩
          have hyE : y ∈ setOfRuns ci.pts runs := by
            rw [mem_setOfRuns]
            refine ⟨runs[i]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [array_getD_eq_getElem ci.pts (lt_trans hba.1 hba.2),
              array_getD_eq_getElem ci.pts hba.2]
            change p_i ≤ y ∧ y < ci.pts[a]'ham
            dsimp only [y]
            exact ⟨by linarith [le_max_left p_i D.startPt, max_lt hlt1 hlt'],
              by linarith [max_lt hlt1 hlt']⟩
          exact (hIP ▸ hyE).2 (hds.mem_iff.mpr ⟨D, hD_mem, hyD⟩)
        · by_contra hgt; push Not at hgt
          have hb_D : ci.pts[b]'hbm ∈ D.toSet :=
            ⟨le_trans hD1 (le_of_lt (g.intervalOfIdx a b hab hbm).lt), hgt⟩
          have hb_E : ci.pts[b]'hbm ∈ setOfRuns ci.pts runs := by
            rw [mem_setOfRuns]
            refine ⟨runs[i + 1]'hi, List.getElem_mem hi, ?_⟩
            rw [array_getD_eq_getElem ci.pts (lt_trans hbb.1 hbb.2),
              array_getD_eq_getElem ci.pts hbb.2]
            exact ⟨le_refl _, g.getElem_lt_getElem (lt_trans hbb.1 hbb.2) hbb.2 hbb.1⟩
          exact (hIP ▸ hb_E).2 (hds.mem_iff.mpr ⟨D, hD_mem, hb_D⟩)
      exact (hpre.isCovered_spec a b hab hbm).mpr (by convert hD_cov using 1; exact hD_eq.symm)
    -- (2) Outer witness condition via `hasIntervalExposedWitnessM_ret`.
    have hleft_cond : cI.l = s ∨ minArr.getD s s ≤ cI.l := by
      by_cases heq : cI.l = s
      · exact Or.inl heq
      · right
        have hlt : cI.l < s := by omega
        have hsub_P : (g.intervalOfIdx cI.l s hlt hsm).toSet ⊆ coveredArea P := by
          intro x hx
          have hxI : x ∈ I.toSet := by
            refine ⟨by rw [hIs]; exact hx.1, ?_⟩
            rw [hIe]
            exact lt_of_lt_of_le hx.2 (g.getElem_le_getElem hsm hcIr (by omega))
          have hx_not_E : x ∉ setOfRuns ci.pts runs := fun hxE => by
            have h1 : ci.pts[s]'hsm ≤ x := (hE_sub_st hxE).1
            have h2 : x < ci.pts[s]'hsm := hx.2
            linarith
          by_contra hnotP
          exact hx_not_E (hIP ▸ ⟨hxI, hnotP⟩)
        obtain ⟨DL, hDL_mem, hsub_DL⟩ := hds.subset_component hsub_P
        have hDL_cov : IsCoveredInterval ℐ DL :=
          (component_of_coveredArea_isCoveredInterval hP hds hDL_mem).1
        obtain ⟨hDL1, hDL2⟩ := (RealInterval.toSet_subset_iff _ _).mp hsub_DL
        have hDL1' : DL.startPt ≤ ci.pts[cI.l]'(lt_trans cI.lt hcIr) := hDL1
        have hDL_end : DL.endPt = ci.pts[s]'hsm := by
          apply le_antisymm _ hDL2
          by_contra hgt; push Not at hgt
          have hs_DL : ci.pts[s]'hsm ∈ DL.toSet :=
            ⟨le_trans hDL1 (le_of_lt (g.intervalOfIdx cI.l s hlt hsm).lt), hgt⟩
          exact (hIP ▸ hs_in_E).2 (hds.mem_iff.mpr ⟨DL, hDL_mem, hs_DL⟩)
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
        have hsub_P : (g.intervalOfIdx t cI.r hlt hcIr).toSet ⊆ coveredArea P := by
          intro x hx
          have hxI : x ∈ I.toSet := by
            refine ⟨?_, by rw [hIe]; exact hx.2⟩
            rw [hIs]
            exact le_trans (g.getElem_le_getElem (lt_trans cI.lt hcIr) htm (by omega)) hx.1
          have hx_not_E : x ∉ setOfRuns ci.pts runs := fun hxE => by
            have h1 : x < ci.pts[t]'htm := (hE_sub_st hxE).2
            have h2 : ci.pts[t]'htm ≤ x := hx.1
            linarith
          by_contra hnotP
          exact hx_not_E (hIP ▸ ⟨hxI, hnotP⟩)
        obtain ⟨DR, hDR_mem, hsub_DR⟩ := hds.subset_component hsub_P
        have hDR_cov : IsCoveredInterval ℐ DR :=
          (component_of_coveredArea_isCoveredInterval hP hds hDR_mem).1
        obtain ⟨hDR1, hDR2⟩ := (RealInterval.toSet_subset_iff _ _).mp hsub_DR
        have hDR2' : ci.pts[cI.r]'hcIr ≤ DR.endPt := hDR2
        have htIr_lt : ci.pts[t]'htm < ci.pts[cI.r]'hcIr := g.getElem_lt_getElem htm hcIr hlt
        have hDR_start : DR.startPt = ci.pts[t]'htm := by
          apply le_antisymm hDR1
          by_contra hlt_s; push Not at hlt_s
          set ql := (q0 :: rest).getLast (List.cons_ne_nil _ _)
          set p_l := ci.pts[ql.1]'(lt_trans hql_bd.1 hql_bd.2)
          have hlt1 : p_l < ci.pts[t]'htm :=
            g.getElem_lt_getElem (lt_trans hql_bd.1 hql_bd.2) htm hql_bd.1
          set y := (max p_l DR.startPt + ci.pts[t]'htm) / 2
          have hyDR : y ∈ DR.toSet := by
            dsimp only [y]
            exact ⟨by linarith [le_max_right p_l DR.startPt, max_lt hlt1 hlt_s],
             by linarith [max_lt hlt1 hlt_s, htIr_lt, hDR2']⟩
          have hyE : y ∈ setOfRuns ci.pts runs := by
            rw [mem_setOfRuns]
            refine ⟨ql, hql_mem, ?_⟩
            rw [array_getD_eq_getElem ci.pts (lt_trans hql_bd.1 hql_bd.2),
              array_getD_eq_getElem ci.pts hql_bd.2]
            change p_l ≤ y ∧ y < ci.pts[t]'htm
            dsimp only [y]
            exact ⟨by linarith [le_max_left p_l DR.startPt, max_lt hlt1 hlt_s],
              by linarith [max_lt hlt1 hlt_s]⟩
          exact (hIP ▸ hyE).2 (hds.mem_iff.mpr ⟨DR, hDR_mem, hyDR⟩)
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
    refine isAlphaPattern_iff.mpr ⟨hval, hgap, ?_⟩
    dsimp only
    rw [hsp_eq, hasIntervalExposedWitnessM_ret]
    exact ⟨cI, hcI, hI_l_le, ht_le_Ir, hleft_cond, hright_cond⟩
  · -- Sufficiency: build `P = PL ∪ PR ∪ ⋃ P_i ⊆ ℐ` with `I ∉ P` and `I \ C(P) = setOfRuns`.
    intro hpat
    obtain ⟨_, hgap, hok⟩ := isAlphaPattern_iff.mp hpat
    dsimp only at hok
    rw [hsp_eq, hasIntervalExposedWitnessM_ret] at hok
    obtain ⟨cI, hcI, hI_l_le, ht_le_Ir, hleft_cond, hright_cond⟩ := hok
    have hcIr : cI.r < m := hpre.intervals_inBounds cI hcI
    let I := g.intervalOfIdx cI.l cI.r cI.lt hcIr
    have hI_mem : I ∈ ℐ := (hpre.intervals_mem_iff I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
    have hPL_ex : ∃ PL : Finset RealInterval, PL ⊆ ℐ ∧
        (∀ x ∈ coveredArea PL, x < ci.pts[s]'hsm) ∧
        (∀ x, I.startPt ≤ x → x < ci.pts[s]'hsm → x ∈ coveredArea PL) := by
      rcases hleft_cond with heq | hmin_le
      · refine ⟨∅, Finset.empty_subset _, fun _ h => by rw [coveredArea_empty] at h; exact h.elim,
          fun x h1 h2 => ?_⟩
        have : I.startPt = ci.pts[s]'hsm := by
          change ci.pts[cI.l]'(lt_trans cI.lt hcIr) = ci.pts[s]'hsm; simp only [heq]
        linarith
      · by_cases heq : cI.l = s
        · refine ⟨∅, Finset.empty_subset _, fun _ h => by rw [coveredArea_empty] at h; exact h.elim,
            fun x h1 h2 => ?_⟩
          have : I.startPt = ci.pts[s]'hsm := by
            change ci.pts[cI.l]'(lt_trans cI.lt hcIr) = ci.pts[s]'hsm; simp only [heq]
          linarith
        · rcases (hmin_spec s hsm).2.2 with heq_m | ⟨hmin_lt, hcov_m⟩
          · change minArr.getD s s ≤ cI.l at hmin_le
            change minArr.getD s s = s at heq_m
            omega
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
      · refine ⟨∅, Finset.empty_subset _, fun _ h => by rw [coveredArea_empty] at h; exact h.elim,
          fun x h1 h2 => ?_⟩
        have : I.endPt = ci.pts[t]'htm := by
          change ci.pts[cI.r]'hcIr = ci.pts[t]'htm; simp only [heq]
        linarith
      · by_cases heq : cI.r = t
        · refine ⟨∅, Finset.empty_subset _, fun _ h => by rw [coveredArea_empty] at h; exact h.elim,
            fun x h1 h2 => ?_⟩
          have : I.endPt = ci.pts[t]'htm := by
            change ci.pts[cI.r]'hcIr = ci.pts[t]'htm; simp only [heq]
          linarith
        · rcases (hmax_spec t htm).2.2 with heq_m | ⟨hmax_gt, hmax_m, hcov_m⟩
          · change cI.r ≤ maxArr.getD t t at hmax_ge
            change maxArr.getD t t = t at heq_m
            omega
          · have hcovI := (hpre.isCovered_spec t (maxArr.getD t t) hmax_gt hmax_m).mp hcov_m
            obtain ⟨PR, hPR_sub, hPR_eq⟩ := isCoveredInterval_iff.mp hcovI
            refine ⟨PR, hPR_sub, fun x hx => ?_, fun x h1 h2 => ?_⟩
            · rw [hPR_eq] at hx; exact hx.1
            · rw [hPR_eq]
              exact ⟨h1, lt_of_lt_of_le h2 (g.getElem_le_getElem hcIr hmax_m hmax_ge)⟩
    have hgap_ex : ∀ i : Fin (runs.length - 1),
        ∃ PG : Finset RealInterval, PG ⊆ ℐ ∧
          coveredArea PG = (g.intervalOfIdx (runs[i.val]'(by omega)).2
            (runs[i.val + 1]'(by omega)).1
            ((List.pairwise_iff_getElem.mp hval'.2.1) i.val (i.val + 1) (by omega) (by omega)
              (by omega))
            (lt_trans (hval'.2.2 (runs[i.val + 1]'(by omega)) (List.getElem_mem (by omega))).1
              (hval'.2.2 (runs[i.val + 1]'(by omega)) (List.getElem_mem (by omega))).2)).toSet := by
      intro i
      have hi1 : i.val + 1 < runs.length := by omega
      have hbb := hval'.2.2 (runs[i.val + 1]'hi1) (List.getElem_mem hi1)
      have hab := (List.pairwise_iff_getElem.mp hval'.2.1) i.val (i.val + 1) (by omega) hi1
        (by omega)
      have hcovI := (hpre.isCovered_spec _ _ hab (lt_trans hbb.1 hbb.2)).mp (hgap i.val hi1)
      exact isCoveredInterval_iff.mp hcovI
    obtain ⟨PL, hPL_sub, hPL_lt, hPL_cov⟩ := hPL_ex
    obtain ⟨PR, hPR_sub, hPR_ge, hPR_cov⟩ := hPR_ex
    let PG_fn : Fin (runs.length - 1) → Finset RealInterval := fun i => (hgap_ex i).choose
    let P : Finset RealInterval := PL ∪ PR ∪ Finset.univ.biUnion PG_fn
    have hP_sub : P ⊆ ℐ := by
      intro K hK
      simp only [P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hK
      rcases hK with (h1 | h2) | ⟨i, hi⟩
      · exact hPL_sub h1
      · exact hPR_sub h2
      · exact (hgap_ex i).choose_spec.1 hi
    have hcov_P : ∀ x, x ∈ coveredArea P ↔
        x ∈ coveredArea PL ∨ x ∈ coveredArea PR ∨
        ∃ i : Fin (runs.length - 1), x ∈ coveredArea (PG_fn i) := by
      intro x
      simp only [P, mem_coveredArea, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨K, (h1 | h2) | ⟨i, hi⟩, hxK⟩
        · exact Or.inl ⟨K, h1, hxK⟩
        · exact Or.inr (Or.inl ⟨K, h2, hxK⟩)
        · exact Or.inr (Or.inr ⟨i, K, hi, hxK⟩)
      · rintro (⟨K, h1, hxK⟩ | ⟨K, h2, hxK⟩ | ⟨i, K, hi, hxK⟩)
        · exact ⟨K, Or.inl (Or.inl h1), hxK⟩
        · exact ⟨K, Or.inl (Or.inr h2), hxK⟩
        · exact ⟨K, Or.inr ⟨i, hi⟩, hxK⟩
    have hEq : setOfRuns ci.pts runs = I.toSet \ coveredArea P := by
      ext x
      constructor
      · intro hxE
        have hx_st := hE_sub_st hxE
        have hxI : x ∈ I.toSet :=
          ⟨le_trans (g.getElem_le_getElem (lt_trans cI.lt hcIr) hsm hI_l_le) hx_st.1,
           lt_of_lt_of_le hx_st.2 (g.getElem_le_getElem htm hcIr ht_le_Ir)⟩
        refine ⟨hxI, fun hxP => ?_⟩
        rw [hcov_P] at hxP
        have hx_st1 : ci.pts[s]'hsm ≤ x := hx_st.1
        have hx_st2 : x < ci.pts[t]'htm := hx_st.2
        rcases hxP with h1 | h2 | ⟨i, hi⟩
        · linarith [hPL_lt x h1, hx_st1]
        · linarith [hPR_ge x h2, hx_st2]
        · rw [(hgap_ex i).choose_spec.2] at hi
          obtain ⟨q, hq, hxq⟩ := mem_setOfRuns.mp hxE
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
          have hqb := hval'.2.2 runs[idx] (List.getElem_mem hidx)
          rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
            array_getD_eq_getElem ci.pts hqb.2] at hxq
          have hba := hval'.2.2 (runs[i.val]'(by omega)) (List.getElem_mem (by omega))
          have hbb := hval'.2.2 (runs[i.val + 1]'(by omega)) (List.getElem_mem (by omega))
          have hi1 : ci.pts[(runs[i.val]'(by omega)).2]'hba.2 ≤ x := hi.1
          have hi2 : x < ci.pts[(runs[i.val + 1]'(by omega)).1]'(lt_trans hbb.1 hbb.2) := hi.2
          by_cases hle : idx ≤ i.val
          · have h2le : (runs[idx]'hidx).2 ≤ (runs[i.val]'(by omega)).2 := by
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact le_refl _
              · have := (List.pairwise_iff_getElem.mp hval'.2.1) idx i.val hidx (by omega) hlt
                omega
            have hle_pt : ci.pts[(runs[idx]'hidx).2]'hqb.2 ≤
                ci.pts[(runs[i.val]'(by omega)).2]'hba.2 :=
              g.getElem_le_getElem hqb.2 hba.2 h2le
            linarith [hi1, hxq.2]
          · have hge : i.val + 1 ≤ idx := by omega
            have hb_le : (runs[i.val + 1]'(by omega)).1 ≤ (runs[idx]'hidx).1 := by
              rcases eq_or_lt_of_le hge with rfl | hlt
              · exact le_refl _
              · have := (List.pairwise_iff_getElem.mp hval'.2.1) (i.val + 1) idx (by omega) hidx hlt
                omega
            have hle_pt : ci.pts[(runs[i.val + 1]'(by omega)).1]'(lt_trans hbb.1 hbb.2) ≤
                ci.pts[(runs[idx]'hidx).1]'(lt_trans hqb.1 hqb.2) :=
              g.getElem_le_getElem (lt_trans hbb.1 hbb.2) (lt_trans hqb.1 hqb.2) hb_le
            linarith [hi2, hxq.1]
      · rintro ⟨hxI, hx_notP⟩
        have hx_ge_s : ci.pts[s]'hsm ≤ x := by
          by_contra hlt; push Not at hlt
          exact hx_notP ((hcov_P x).mpr (Or.inl (hPL_cov x hxI.1 hlt)))
        have hx_lt_t : x < ci.pts[t]'htm := by
          by_contra hge; push Not at hge
          exact hx_notP ((hcov_P x).mpr (Or.inr (Or.inl (hPR_cov x hge hxI.2))))
        -- Find the largest run index `i` with `ci.pts[runs[i].1] ≤ x`.
        let S : Finset (Fin runs.length) := Finset.univ.filter fun j =>
          ci.pts[(runs[j.val]'j.isLt).1]'(
            lt_trans (hval'.2.2 _ (List.getElem_mem j.isLt)).1
              (hval'.2.2 _ (List.getElem_mem j.isLt)).2) ≤ x
        have hSne : S.Nonempty := by
          refine ⟨⟨0, List.length_pos_of_ne_nil hval'.1⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩⟩
          have h0q : runs[0]'(List.length_pos_of_ne_nil hval'.1) = q0 := by simp [hruns_cons]
          have h0_lt : (runs[0]'(List.length_pos_of_ne_nil hval'.1)).1 < ci.pts.size :=
            lt_trans (hval'.2.2 _ (List.getElem_mem (List.length_pos_of_ne_nil hval'.1))).1
              (hval'.2.2 _ (List.getElem_mem (List.length_pos_of_ne_nil hval'.1))).2
          have : ci.pts[(runs[0]'(List.length_pos_of_ne_nil hval'.1)).1]'h0_lt = ci.pts[s]'hsm := by
            simp only [h0q, s]
          rwa [this]
        let jmax := S.max' hSne
        have hjmax_S := Finset.max'_mem S hSne
        have hstart_le : ci.pts[(runs[jmax.val]'jmax.isLt).1]'_ ≤ x :=
          (Finset.mem_filter.mp hjmax_S).2
        have hjb := hval'.2.2 (runs[jmax.val]'jmax.isLt) (List.getElem_mem jmax.isLt)
        have hx_lt_end : x < ci.pts[(runs[jmax.val]'jmax.isLt).2]'hjb.2 := by
          by_contra hge; push Not at hge
          by_cases hlast : jmax.val + 1 < runs.length
          · let jnext : Fin runs.length := ⟨jmax.val + 1, hlast⟩
            have hjnb := hval'.2.2 (runs[jmax.val + 1]'hlast) (List.getElem_mem hlast)
            have hx_lt_next :
                x < ci.pts[(runs[jmax.val + 1]'hlast).1]'(lt_trans hjnb.1 hjnb.2) := by
              by_contra hge_n; push Not at hge_n
              have hmem_n : jnext ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_n⟩
              have := Finset.le_max' S jnext hmem_n
              have : jmax.val + 1 ≤ jmax.val := Fin.le_def.mp this
              omega
            have hx_gap : x ∈ coveredArea (PG_fn ⟨jmax.val, by omega⟩) := by
              rw [(hgap_ex ⟨jmax.val, by omega⟩).choose_spec.2]
              exact ⟨hge, hx_lt_next⟩
            exact hx_notP ((hcov_P x).mpr (Or.inr (Or.inr ⟨⟨jmax.val, by omega⟩, hx_gap⟩)))
          · have hj_last : runs[jmax.val]'jmax.isLt =
                (q0 :: rest).getLast (List.cons_ne_nil _ _) := by
              have hjeq : jmax.val = runs.length - 1 := by omega
              have hlast_eq := List.getLast_eq_getElem (List.cons_ne_nil q0 rest)
              simp only [hruns_cons] at hjeq ⊢
              rw [hlast_eq]; congr 1
            have : ci.pts[(runs[jmax.val]'jmax.isLt).2]'hjb.2 = ci.pts[t]'htm := by
              simp only [hj_last, t]
            linarith
        rw [mem_setOfRuns]
        refine ⟨runs[jmax.val]'jmax.isLt, List.getElem_mem jmax.isLt, ?_⟩
        rw [array_getD_eq_getElem ci.pts (lt_trans hjb.1 hjb.2),
          array_getD_eq_getElem ci.pts hjb.2]
        exact ⟨hstart_le, hx_lt_end⟩
    have hI_not_P : I ∉ P := by
      intro hIP_mem
      have hs_I : ci.pts[s]'hsm ∈ I.toSet := (hEq ▸ hs_in_E).1
      have hs_P : ci.pts[s]'hsm ∈ coveredArea P := mem_coveredArea.mpr ⟨I, hIP_mem, hs_I⟩
      exact (hEq ▸ hs_in_E).2 hs_P
    exact mem_exposedParts_iff.mpr
      ⟨⟨ci.pts[s]'hsm, hs_in_E⟩, I, hI_mem, P, hP_sub, hI_not_P, hEq.symm⟩

/-- Specification and XP running-time bound of `computeExposedByAlphaM`: computes the exact
deduplicated list of all non-empty exposed parts in `ℰ_ℐ` without requiring `α_ℐ` as input. -/
theorem computeExposedByAlphaM_spec {ℐ : Finset RealInterval} {ci : CompressedInstance}
    {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool} {containedCount : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount) :
    let out := (computeExposedByAlphaM ci isCovered).ret
    out.Nodup ∧
    out.length = (exposedPartsFinset ℐ).card ∧
    (∀ runs ∈ out, IsValidCompressedRuns ci.pts.size runs ∧ runs.length ≤ ℐ.card) ∧
    (∀ E : Set ℝ, E ∈ exposedParts ℐ ↔ ∃ runs ∈ out, setOfRuns ci.pts runs = E) ∧
    (computeExposedByAlphaM ci isCovered).time ≤
      16 * (2 * ℐ.card + 2) ^ (2 * alphaParam ℐ + 4) := by
  classical
  dsimp only
  set m := ci.pts.size
  set n := ℐ.card
  set α := alphaParam ℐ
  set extremes := (buildCovExtremesAuxM isCovered m m
    (Array.replicate m 0) (Array.replicate m 0)).ret
  set minArr := extremes.1
  set maxArr := extremes.2
  have hlen_ci : ci.intervals.length = n := by
    have hnd := hpre.intervals_nodup
    have hbij : ℐ.card = ci.intervals.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun I hI => ((hpre.intervals_mem_iff I).mp hI).choose) ?_ ?_ ?_
      · intro I hI
        exact List.mem_toFinset.mpr ((hpre.intervals_mem_iff I).mp hI).choose_spec.1
      · intro I₁ hI₁ I₂ hI₂ heq
        obtain ⟨_, hr₁, hs₁, he₁⟩ := ((hpre.intervals_mem_iff I₁).mp hI₁).choose_spec
        obtain ⟨_, hr₂, hs₂, he₂⟩ := ((hpre.intervals_mem_iff I₂).mp hI₂).choose_spec
        exact RealInterval.ext (by rw [hs₁, hs₂]; simp only [heq])
          (by rw [he₁, he₂]; simp only [heq])
      · intro c hc
        have hc_in := List.mem_toFinset.mp hc
        have hcr := hpre.intervals_inBounds c hc_in
        let I := hpre.toGrid.intervalOfIdx c.l c.r c.lt hcr
        have hI_in : I ∈ ℐ := (hpre.intervals_mem_iff I).mpr ⟨c, hc_in, hcr, rfl, rfl⟩
        refine ⟨I, hI_in, ?_⟩
        obtain ⟨hc', hcr', hs', he'⟩ := ((hpre.intervals_mem_iff I).mp hI_in).choose_spec
        have hl_eq := hpre.toGrid.getElem_inj
          (lt_trans ((hpre.intervals_mem_iff I).mp hI_in).choose.lt hcr')
          (lt_trans c.lt hcr) hs'.symm
        have hr_eq := hpre.toGrid.getElem_inj hcr' hcr he'.symm
        have hcext : ∀ (a b : CompressedInterval), a.l = b.l → a.r = b.r → a = b := by
          rintro ⟨al, ar, _⟩ ⟨bl, br, _⟩ rfl rfl; rfl
        exact hcext _ _ hl_eq hr_eq
    exact hbij.symm
  have hm_le : m ≤ 2 * n := by
    have h1 : m = (endpointsFinset ℐ).card := by
      have hnd_pts : ci.pts.toList.Nodup :=
        hpre.pts_sorted.imp (fun {a b} h => ne_of_lt h)
      have hset : ci.pts.toList.toFinset = endpointsFinset ℐ := by
        ext x; simp [hpre.pts_eq_endpoints]
      rw [← hset, List.toFinset_card_of_nodup hnd_pts]
      exact (Array.length_toList).symm
    exact h1 ▸ card_endpointsFinset_le ℐ
  -- Helper: every `E ∈ exposedParts ℐ` has a valid compressed run-list with same length as
  -- `intervalComponents E`.
  have hrep_ex : ∀ E ∈ exposedParts ℐ,
      ∃ runs, IsValidCompressedRuns m runs ∧ setOfRuns ci.pts runs = E ∧
        runs.length = (intervalComponents E).length := by
    intro E hE
    obtain ⟨cs, hcs⟩ := exists_intervalDecomposition_of_mem_exposedParts hE
    have hcs_eq := intervalComponents_eq hcs
    have hcs_ne : cs ≠ [] := by
      intro h; obtain ⟨x, hx⟩ := (mem_exposedParts_iff.mp hE).1
      rw [hcs.union_eq, h] at hx; simp at hx
    have hidx_ex : ∀ C ∈ cs, ∃ l r, ∃ hlr : l < r, ∃ hr : r < m,
        C.startPt = ci.pts[l]'(lt_trans hlr hr) ∧ C.endPt = ci.pts[r]'hr := by
      intro C hC
      have hep := exposedPart_component_endpoints_mem hE (hcs_eq ▸ hC)
      obtain ⟨l, hl, hls⟩ := List.getElem_of_mem ((hpre.pts_eq_endpoints _).mpr hep.1)
      obtain ⟨r, hr, hrs⟩ := List.getElem_of_mem ((hpre.pts_eq_endpoints _).mpr hep.2)
      have hlm : l < m := hl
      have hrm : r < m := hr
      have hlr : l < r := by
        by_contra hge; push Not at hge
        have := hpre.toGrid.getElem_le_getElem hrm hlm hge
        change ci.pts.toList[r]'hrm ≤ ci.pts.toList[l]'hlm at this
        rw [hrs, hls] at this; linarith [C.lt]
      exact ⟨l, r, hlr, hrm, hls.symm, hrs.symm⟩
    let mkRun : RealInterval → ℕ × ℕ := fun C =>
      if h : C ∈ cs then
        ((hidx_ex C h).choose, (hidx_ex C h).choose_spec.choose)
      else (0, 0)
    let runs := cs.map mkRun
    have hruns_len : runs.length = (intervalComponents E).length := by simp [runs, hcs_eq]
    have hget_run : ∀ (i : ℕ) (hi : i < cs.length),
        let q := runs[i]'(by simp [runs, hi])
        ∃ hlr : q.1 < q.2, ∃ hr : q.2 < m,
          (cs[i]'hi).startPt = ci.pts[q.1]'(lt_trans hlr hr) ∧
          (cs[i]'hi).endPt = ci.pts[q.2]'hr := by
      intro i hi
      simp only [runs, List.getElem_map, mkRun, List.getElem_mem hi, ↓reduceDIte]
      exact (hidx_ex (cs[i]'hi) (List.getElem_mem hi)).choose_spec.choose_spec
    have hval_r : IsValidCompressedRuns m runs := by
      refine isValidCompressedRuns_iff.mpr ⟨by simp [runs, hcs_ne], ?_, fun q hq => ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        have ha' : a < cs.length := by simpa [runs] using ha
        have hb' : b < cs.length := by simpa [runs] using hb
        obtain ⟨hla, hra, _, hae⟩ := hget_run a ha'
        obtain ⟨hlb, hrb, hbs, _⟩ := hget_run b hb'
        have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) a b ha' hb' hab
        by_contra hge; push Not at hge
        have hle := hpre.toGrid.getElem_le_getElem (lt_trans hlb hrb) hra hge
        change ci.pts[(runs[b]'hb).1]'(lt_trans hlb hrb) ≤ ci.pts[(runs[a]'ha).2]'hra at hle
        rw [← hae, ← hbs] at hle
        linarith
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hi' : i < cs.length := by simpa [runs] using hi
        obtain ⟨hl, hr, _, _⟩ := hget_run i hi'
        exact ⟨hl, hr⟩
    have hset_eq : setOfRuns ci.pts runs = E := by
      ext x
      rw [mem_setOfRuns, hcs.mem_iff]
      constructor
      · rintro ⟨q, hq, hxq⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hi' : i < cs.length := by simpa [runs] using hi
        obtain ⟨hl, hr, hs, he⟩ := hget_run i hi'
        rw [array_getD_eq_getElem ci.pts (lt_trans hl hr),
          array_getD_eq_getElem ci.pts hr] at hxq
        exact ⟨cs[i]'hi', List.getElem_mem hi', by
          change (cs[i]'hi').startPt ≤ x ∧ x < (cs[i]'hi').endPt
          rw [hs, he]; exact hxq⟩
      · rintro ⟨C, hC, hxC⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
        obtain ⟨hl, hr, hs, he⟩ := hget_run i hi
        refine ⟨runs[i]'(by simp [runs, hi]), List.getElem_mem _, ?_⟩
        rw [array_getD_eq_getElem ci.pts (lt_trans hl hr),
          array_getD_eq_getElem ci.pts hr, ← hs, ← he]
        exact hxC
    exact ⟨runs, hval_r, hset_eq, hruns_len⟩
  -- Any valid run-list `runs` satisfies `(intervalComponents (setOfRuns ci.pts runs)).length =
  -- runs.length`.
  have hlen_comp : ∀ runs, IsValidCompressedRuns m runs →
      (intervalComponents (setOfRuns ci.pts runs)).length = runs.length := by
    intro runs hvr
    have hvr' := isValidCompressedRuns_iff.mp hvr
    have hdec : IsIntervalDecomposition (setOfRuns ci.pts runs)
        (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) => hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
          (fun q hq => hvr'.2.2 q hq)) := by
      have hpw : (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hvr'.2.2 q hq)).Pairwise
          (fun A B => A.endPt < B.startPt) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.length_pmap] at ha hb
        simp only [List.getElem_pmap]
        have hrel := List.pairwise_iff_getElem.mp hvr'.2.1 a b ha hb hab
        have hba := hvr'.2.2 runs[a] (List.getElem_mem ha)
        have hbb := hvr'.2.2 runs[b] (List.getElem_mem hb)
        exact hpre.toGrid.getElem_lt_getElem hba.2 (lt_trans hbb.1 hbb.2) hrel
      refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
      ext x; simp only [mem_setOfRuns, Set.mem_iUnion, exists_prop, List.mem_pmap]
      constructor
      · rintro ⟨q, hq, hx⟩
        have hqb := hvr'.2.2 q hq
        refine ⟨hpre.toGrid.intervalOfIdx q.1 q.2 hqb.1 hqb.2, ⟨q, hq, rfl⟩, ?_⟩
        rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
          array_getD_eq_getElem ci.pts hqb.2] at hx
        exact hx
      · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
        have hqb := hvr'.2.2 q hq
        refine ⟨q, hq, ?_⟩
        rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
          array_getD_eq_getElem ci.pts hqb.2]
        exact hx
    rw [intervalComponents_eq hdec, List.length_pmap]
  -- Layer non-emptiness for `rem < α`, and emptiness at `rem = α`.
  have hlayer_empty_at_α :
      (enumRunsLayerM ci.intervals isCovered minArr maxArr m α).ret = [] := by
    cases h : (enumRunsLayerM ci.intervals isCovered minArr maxArr m α).ret with
    | nil => rfl
    | cons runs rest =>
      have hr : runs ∈ (enumRunsLayerM ci.intervals isCovered minArr maxArr m α).ret := by
        rw [h]; exact List.mem_cons_self
      obtain ⟨hlen, hpat⟩ :=
        (enumRunsLayerM_spec ci.intervals isCovered minArr maxArr m α).2 runs |>.mp hr
      have hE := (mem_exposedParts_iff_alphaPattern hpre (isAlphaPattern_iff.mp hpat).1).mpr hpat
      have hle := length_intervalComponents_le_alphaParam hE
      rw [hlen_comp runs (isAlphaPattern_iff.mp hpat).1, hlen] at hle
      omega
  have hlayer_nonempty : ∀ rem < α,
      (enumRunsLayerM ci.intervals isCovered minArr maxArr m rem).ret ≠ [] := by
    have hα_ex : α > 0 → ∃ runs, runs.length = α ∧
        IsAlphaPattern ci.intervals isCovered minArr maxArr m runs := by
      intro hpos
      have hne_exp : (exposedPartsFinset ℐ).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : α = 0 := by dsimp only [α]; rw [alphaParam_eq_sup, hemp]; rfl
        omega
      obtain ⟨E, hE_mem, hE_sup⟩ := Finset.exists_mem_eq_sup (exposedPartsFinset ℐ) hne_exp
        (fun S => (intervalComponents S).length)
      obtain ⟨runs, hvr, hset, hlen⟩ := hrep_ex E (mem_exposedPartsFinset.mp hE_mem)
      have hpat := (mem_exposedParts_iff_alphaPattern hpre hvr).mp
        (hset.symm ▸ mem_exposedPartsFinset.mp hE_mem)
      exact ⟨runs, by rw [hlen, ← hE_sup, ← alphaParam_eq_sup], hpat⟩
    have hdown : ∀ k, k < α → ∃ runs, runs.length = k + 1 ∧
        IsAlphaPattern ci.intervals isCovered minArr maxArr m runs := by
      intro k hk
      suffices ∀ d, k + d + 1 ≤ α → ∃ runs, runs.length = α - d ∧
          IsAlphaPattern ci.intervals isCovered minArr maxArr m runs by
        obtain ⟨runs, hlen, hpat⟩ := this (α - (k + 1)) (by omega)
        exact ⟨runs, by omega, hpat⟩
      intro d
      induction d with
      | zero =>
        intro _
        simpa using hα_ex (by omega)
      | succ d ih =>
        intro hd
        obtain ⟨runs, hlen, hpat⟩ := ih (by omega)
        obtain ⟨runs', hlen', hpat'⟩ := exists_alphaPattern_pred (k := α - (d + 1) - 1)
          (by omega) hpat
        exact ⟨runs', by omega, hpat'⟩
    intro rem hrem
    obtain ⟨runs, hlen, hpat⟩ := hdown rem hrem
    intro hemp
    have hmem := (enumRunsLayerM_spec ci.intervals isCovered minArr maxArr m rem).2 runs |>.mpr
      ⟨hlen, hpat⟩
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  -- Analyze `enumAllByAlphaAuxM` starting at `rem ≤ α` with `fuel ≥ α - rem + 1`.
  have haux_spec : ∀ (k : ℕ) (fuel : ℕ) (rem : ℕ) (acc : List (List (ℕ × ℕ))),
      rem + k = α → α - rem + 1 ≤ fuel →
      acc.Nodup →
      (∀ x, x ∈ acc ↔ 1 ≤ x.length ∧ x.length ≤ rem ∧
        IsAlphaPattern ci.intervals isCovered minArr maxArr m x) →
      let out := (enumAllByAlphaAuxM ci.intervals isCovered minArr maxArr m fuel rem acc).ret
      out.Nodup ∧
      (∀ x, x ∈ out ↔ 1 ≤ x.length ∧ x.length ≤ α ∧
        IsAlphaPattern ci.intervals isCovered minArr maxArr m x) ∧
      (enumAllByAlphaAuxM ci.intervals isCovered minArr maxArr m fuel rem acc).time ≤
        (k + 1) * ((m + 1) ^ (2 * α + 2) * (n + m + 9)) := by
    intro k
    induction k with
    | zero =>
      intro fuel rem acc hsum hfuel hnd_a hmem_a
      have hrem_α : rem = α := by omega
      subst hrem_α
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [enumAllByAlphaAuxM_succ]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        have hemp :
            (enumRunsLayerM ci.intervals isCovered minArr maxArr m α).ret.isEmpty = true := by
          rw [hlayer_empty_at_α]; rfl
        simp only [hemp, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        refine ⟨hnd_a, hmem_a, ?_⟩
        have ht := enumRunsLayerM_time_le ci.intervals isCovered minArr maxArr m α
        rw [hlen_ci] at ht
        have h1 : 1 ≤ (m + 1) ^ (2 * α + 2) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    | succ k ih =>
      intro fuel rem acc hsum hfuel hnd_a hmem_a
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [enumAllByAlphaAuxM_succ]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        set layer := (enumRunsLayerM ci.intervals isCovered minArr maxArr m rem).ret
        have hne_l : layer ≠ [] := hlayer_nonempty rem (by omega)
        have hnot_emp : layer.isEmpty = false := by
          cases h : layer with
          | nil => exact absurd h hne_l
          | cons _ _ => rfl
        simp only [hnot_emp, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          TimeM.time_tick]
        obtain ⟨hnd_l, hmem_l⟩ := enumRunsLayerM_spec ci.intervals isCovered minArr maxArr m rem
        have hnd_app : (layer ++ acc).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd_l, hnd_a, fun x hx₁ y hy₂ heq => ?_⟩
          subst heq
          have h1 := ((hmem_l x).mp hx₁).1
          have h2 := ((hmem_a x).mp hy₂).2.1
          omega
        have hmem_app : ∀ x, x ∈ layer ++ acc ↔
            1 ≤ x.length ∧ x.length ≤ rem + 1 ∧
              IsAlphaPattern ci.intervals isCovered minArr maxArr m x := by
          intro x
          rw [List.mem_append, hmem_l x, hmem_a x]
          constructor
          · rintro (⟨h1, hpat⟩ | ⟨h1, h2, hpat⟩)
            · exact ⟨by omega, by omega, hpat⟩
            · exact ⟨h1, by omega, hpat⟩
          · rintro ⟨h1, h2, hpat⟩
            rcases eq_or_lt_of_le h2 with heq | hlt
            · exact Or.inl ⟨heq, hpat⟩
            · exact Or.inr ⟨h1, by omega, hpat⟩
        obtain ⟨hnd_f, hmem_f, htime_f⟩ := ih fuel (rem + 1) (layer ++ acc) (by omega) (by omega)
          hnd_app hmem_app
        refine ⟨hnd_f, hmem_f, ?_⟩
        have ht_l := enumRunsLayerM_time_le ci.intervals isCovered minArr maxArr m rem
        rw [hlen_ci] at ht_l
        have hpow_le : (m + 1) ^ (2 * rem + 2) ≤ (m + 1) ^ (2 * α + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have ht_l' : (enumRunsLayerM ci.intervals isCovered minArr maxArr m rem).time + 2 ≤
            (m + 1) ^ (2 * α + 2) * (n + m + 8) :=
          le_trans ht_l (Nat.mul_le_mul_right _ hpow_le)
        -- Bound `layer.length ≤ (m + 1) ^ (2 * α + 2)` via injectivity into `exposedPartsFinset ℐ`!
        have hlen_l_le : layer.length ≤ (m + 1) ^ (2 * α + 2) := by
          let encL : List (ℕ × ℕ) → (Fin (rem + 1) → Fin (m + 1) × Fin (m + 1)) := fun r i =>
            if h : i.val < r.length then
              let q := r[i.val]'h
              if hq : q.1 < m + 1 ∧ q.2 < m + 1 then (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
              else (⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ m⟩)
            else (⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ m⟩)
          have henc_inj : Set.InjOn encL ↑layer.toFinset := by
            intro r₁ hr₁ r₂ hr₂ heq
            have hm1 := (hmem_l r₁).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hr₁))
            have hm2 := (hmem_l r₂).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hr₂))
            have hv1 := isValidCompressedRuns_iff.mp (isAlphaPattern_iff.mp hm1.2).1
            have hv2 := isValidCompressedRuns_iff.mp (isAlphaPattern_iff.mp hm2.2).1
            refine List.ext_getElem (hm1.1.trans hm2.1.symm) fun i hi₁ hi₂ => ?_
            have hfi := congrFun heq ⟨i, by omega⟩
            dsimp only [encL] at hfi
            have hbd1 := hv1.2.2 r₁[i] (List.getElem_mem hi₁)
            have hbd2 := hv2.2.2 r₂[i] (List.getElem_mem hi₂)
            have hq1 : (r₁[i]'hi₁).1 < m + 1 ∧ (r₁[i]'hi₁).2 < m + 1 := ⟨by omega, by omega⟩
            have hq2 : (r₂[i]'hi₂).1 < m + 1 ∧ (r₂[i]'hi₂).2 < m + 1 := ⟨by omega, by omega⟩
            simp only [hi₁, hi₂, hq1, hq2, ↓reduceDIte] at hfi
            exact Prod.ext
              (congrArg Fin.val (congrArg Prod.fst hfi))
              (congrArg Fin.val (congrArg Prod.snd hfi))
          calc layer.length = layer.toFinset.card := (List.toFinset_card_of_nodup hnd_l).symm
            _ ≤ (Finset.univ : Finset (Fin (rem + 1) → Fin (m + 1) × Fin (m + 1))).card :=
              Finset.card_le_card_of_injOn encL (fun _ _ => Finset.mem_univ _) henc_inj
            _ = ((m + 1) * (m + 1)) ^ (rem + 1) := by
              simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
            _ = (m + 1) ^ (2 * rem + 2) := by
              rw [← sq, ← pow_mul, mul_add, mul_one]
            _ ≤ (m + 1) ^ (2 * α + 2) := hpow_le
        have hstep_sum :
            (k + 1 + 1) * ((m + 1) ^ (2 * α + 2) * (n + m + 9)) =
            (m + 1) ^ (2 * α + 2) * (n + m + 9) +
            (k + 1) * ((m + 1) ^ (2 * α + 2) * (n + m + 9)) := by ring
        rw [hstep_sum]
        have hadd1 : (m + 1) ^ (2 * α + 2) * (n + m + 9) =
            (m + 1) ^ (2 * α + 2) * (n + m + 8) + (m + 1) ^ (2 * α + 2) := by ring
        omega
  have hα_le_n : α ≤ n := alphaParam_le_card ℐ
  obtain ⟨hout_nd, hout_mem, hout_time⟩ := haux_spec α (ci.intervals.length + 1) 0 []
    (Nat.zero_add α) (by omega) List.nodup_nil
    (fun x => ⟨fun h => absurd h List.not_mem_nil, fun ⟨h1, h2, _⟩ => by omega⟩)
  rw [computeExposedByAlphaM_eq]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  set out := (enumAllByAlphaAuxM ci.intervals isCovered minArr maxArr m
    (ci.intervals.length + 1) 0 []).ret
  have hout_val : ∀ runs ∈ out, IsValidCompressedRuns m runs ∧ runs.length ≤ n := by
    intro runs hr
    obtain ⟨_, hle, hpat⟩ := (hout_mem runs).mp hr
    exact ⟨(isAlphaPattern_iff.mp hpat).1, le_trans hle hα_le_n⟩
  have hout_ex : ∀ E : Set ℝ, E ∈ exposedParts ℐ ↔ ∃ runs ∈ out, setOfRuns ci.pts runs = E := by
    intro E
    constructor
    · intro hE
      obtain ⟨runs, hvr, hset, hlen⟩ := hrep_ex E hE
      have hpat := (mem_exposedParts_iff_alphaPattern hpre hvr).mp (hset.symm ▸ hE)
      have hpos : 1 ≤ runs.length := List.length_pos_of_ne_nil (isValidCompressedRuns_iff.mp hvr).1
      have hle_α : runs.length ≤ α := hlen ▸ length_intervalComponents_le_alphaParam hE
      exact ⟨runs, (hout_mem runs).mpr ⟨hpos, hle_α, hpat⟩, hset⟩
    · rintro ⟨runs, hr, rfl⟩
      have hpat := ((hout_mem runs).mp hr).2.2
      exact (mem_exposedParts_iff_alphaPattern hpre (isAlphaPattern_iff.mp hpat).1).mpr hpat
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
            (r.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
                hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
              (fun q hq => (isValidCompressedRuns_iff.mp hr).2.2 q hq)) := by
        intro r hr
        have hv := isValidCompressedRuns_iff.mp hr
        have hpw : (r.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
            hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
            (fun q hq => hv.2.2 q hq)).Pairwise (fun A B => A.endPt < B.startPt) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_pmap] at ha hb
          simp only [List.getElem_pmap]
          have hrel := List.pairwise_iff_getElem.mp hv.2.1 a b ha hb hab
          have hba := hv.2.2 r[a] (List.getElem_mem ha)
          have hbb := hv.2.2 r[b] (List.getElem_mem hb)
          exact hpre.toGrid.getElem_lt_getElem hba.2 (lt_trans hbb.1 hbb.2) hrel
        refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
        ext x; simp only [mem_setOfRuns, Set.mem_iUnion, exists_prop, List.mem_pmap]
        constructor
        · rintro ⟨q, hq, hx⟩
          have hqb := hv.2.2 q hq
          refine ⟨hpre.toGrid.intervalOfIdx q.1 q.2 hqb.1 hqb.2, ⟨q, hq, rfl⟩, ?_⟩
          rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
            array_getD_eq_getElem ci.pts hqb.2] at hx
          exact hx
        · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
          have hqb := hv.2.2 q hq
          refine ⟨q, hq, ?_⟩
          rw [array_getD_eq_getElem ci.pts (lt_trans hqb.1 hqb.2),
            array_getD_eq_getElem ci.pts hqb.2]
          exact hx
      have hd1 := hdec r₁ h1
      have hd2 := hdec r₂ h2
      set L₁ := r₁.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv₁.2.2 q hq)
      set L₂ := r₂.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < m) =>
          hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv₂.2.2 q hq)
      have hd1' : IsIntervalDecomposition (setOfRuns ci.pts r₂) L₁ := by rw [← heq]; exact hd1
      have hlist : L₁ = L₂ := isIntervalDecomposition_unique hd1' hd2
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
        (hpre.toGrid.getElem_inj (lt_trans hbi₁.1 hbi₁.2) (lt_trans hbi₂.1 hbi₂.2)
          (congrArg RealInterval.startPt hgi))
        (hpre.toGrid.getElem_inj hbi₁.2 hbi₂.2 (congrArg RealInterval.endPt hgi))
    · intro E hE
      obtain ⟨runs, hr, rfl⟩ := (hout_ex E).mp (mem_exposedPartsFinset.mp hE)
      exact ⟨runs, List.mem_toFinset.mpr hr, rfl⟩
  refine ⟨hout_nd, hout_card, hout_val, hout_ex, ?_⟩
  have ht_ext := buildCovExtremesAuxM_time isCovered m m
    (Array.replicate m 0) (Array.replicate m 0) (le_refl m)
  set B := 2 * n + 2
  have hB_ge : 2 ≤ B := by omega
  have hm1_le : m + 1 ≤ B := by omega
  have hα1_le : α + 1 ≤ B := by omega
  have hnm9_le : n + m + 9 ≤ 5 * B := by omega
  have hpow1 : (m + 1) ^ (2 * α + 2) ≤ B ^ (2 * α + 2) := Nat.pow_le_pow_left hm1_le _
  have haux_le : (α + 1) * ((m + 1) ^ (2 * α + 2) * (n + m + 9)) ≤ 5 * B ^ (2 * α + 4) := by
    have h1 : (α + 1) * ((m + 1) ^ (2 * α + 2) * (n + m + 9)) ≤
        B * (B ^ (2 * α + 2) * (5 * B)) :=
      Nat.mul_le_mul hα1_le (Nat.mul_le_mul hpow1 hnm9_le)
    have h2 : B * (B ^ (2 * α + 2) * (5 * B)) = 5 * B ^ (2 * α + 4) := by
      have : 2 * α + 4 = (2 * α + 2) + 1 + 1 := by omega
      rw [this, pow_succ, pow_succ]; ring
    omega
  have hB2_le : B ^ 2 ≤ B ^ (2 * α + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have ht_ext' : 2 * m + 2 + (m * (2 * m + 3) + 1) ≤ 3 * B ^ 2 := by
    have : B ^ 2 = (2 * n + 2) * (2 * n + 2) := sq B
    nlinarith
  nlinarith

/-! ### Full XP solver correctness & running time (**Theorem 7 (`thm:parameter-alpha`)**) -/

/-- **Theorem 7 (`thm:parameter-alpha`)**: `solveByAlphaM L f` computes `optCost f ℐ`
exactly in `O((2n + 2)^{2α_ℐ + 4})` time without requiring `α_ℐ` as input. -/
theorem solveByAlphaM_correct_and_time {ℐ : Finset RealInterval} {L : List RealInterval}
    (hnd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) (f : ℝ → ℝ) :
    (solveByAlphaM L f).ret = some (optCost f ℐ) ∧
    (solveByAlphaM L f).time ≤ 64 * (2 * ℐ.card + 2) ^ (2 * alphaParam ℐ + 4) := by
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
  obtain ⟨_, hexp_card, hexp_val, hexp_ex, hexp_time⟩ := computeExposedByAlphaM_spec hpre
  set expList := (computeExposedByAlphaM ci pre.2.1).ret
  constructor
  · rw [solveByAlphaM_eq]
    simp only [TimeM.ret_bind]
    obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    refine algComputeOptM_correct_of_subset hpre expList
      (fun r hr => (hexp_val r hr).1)
      (fun r hr => (hexp_ex _).mpr ⟨r, hr, rfl⟩)
      f ⟨σ, (isOptimalOrdering_iff_eq_optCost f σ).mpr hσ, fun k hne =>
        (hexp_ex _).mp (mem_exposedParts.mpr ⟨hne, σ, k, rfl⟩)⟩
      pre.2.2.2 htop_bd htop_decomp
  · rw [solveByAlphaM_eq]
    simp only [TimeM.time_bind]
    set n := ℐ.card
    set α := alphaParam ℐ
    set B := 2 * n + 2
    have hB_ge : 2 ≤ B := by omega
    change (compressIntervalsM L).time + ((preprocCoveredIntervalsM ci).time +
        ((computeExposedByAlphaM ci pre.2.1).time +
        ((algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time +
        (sumTableComponentsM ci.pts.size
          (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
          pre.2.2.2).time))) ≤
      64 * B ^ (2 * α + 4)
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
    have ht4 := algComputeOptM_time_le ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
      (fun r hr => hci_len.symm ▸ (hexp_val r hr).2)
    rw [hci_len] at ht4
    have ht5 := sumTableComponentsM_time_le ci.pts.size
      (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret pre.2.2.2
    have hB_def : B = 2 * n + 2 := rfl
    have hB_sq : B ^ 2 = (2 * n + 2) * (2 * n + 2) := by rw [hB_def, sq]
    have h2n2_le : 2 * n ^ 2 ≤ B ^ 2 := by
      have : n ^ 2 = n * n := sq n
      have h1 : n * n ≤ (2 * n + 2) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : 2 * (n * n) ≤ (2 * n + 2) * (2 * n + 2) := by
        have ha : 2 * n ≤ 2 * n + 2 := by omega
        have hb : n ≤ 2 * n + 2 := by omega
        calc 2 * (n * n) = (2 * n) * n := by ring
          _ ≤ (2 * n + 2) * (2 * n + 2) := Nat.mul_le_mul ha hb
      rw [hB_sq, this]; exact h2
    have hexp_le : expList.length ≤ B ^ (2 * α) := by
      rw [hexp_card]
      calc (exposedPartsFinset ℐ).card ≤ (2 * n ^ 2) ^ α := card_exposedPartsFinset_le_of_alpha ℐ
        _ ≤ (B ^ 2) ^ α := Nat.pow_le_pow_left h2n2_le α
        _ = B ^ (2 * α) := by rw [← pow_mul]
    have hB4 : B ^ 4 ≤ B ^ (2 * α + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB3 : B ^ 3 ≤ B ^ (2 * α + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB2 : B ^ 2 ≤ B ^ (2 * α + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB1 : B ≤ B ^ (2 * α + 4) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ B) (by omega : 1 ≤ 2 * α + 4)
    have hn2_le_B2 : n ^ 2 ≤ B ^ 2 := by
      exact Nat.pow_le_pow_left (by omega : n ≤ B) 2
    have hcov_le : pre.1.length ≤ B ^ 2 := le_trans hcov_len hn2_le_B2
    have hprod_alg : n ^ 2 * expList.length * (5 * n + 10) ≤ 6 * B ^ (2 * α + 4) := by
      have h2 : 5 * n + 10 ≤ 5 * B := by omega
      have h3 : n ^ 2 * expList.length * (5 * n + 10) ≤ B ^ 2 * B ^ (2 * α) * (5 * B) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn2_le_B2 hexp_le) h2
      have h4 : B ^ 2 * B ^ (2 * α) * (5 * B) = 5 * B ^ (2 * α + 3) := by
        have : 2 * α + 3 = 2 + 2 * α + 1 := by omega
        rw [this, pow_succ, pow_add]; ring
      have h5 : B ^ (2 * α + 3) ≤ B ^ (2 * α + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ht4_le :
        (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time ≤
          30 * B ^ (2 * α + 4) := by
      have hcov_term : pre.1.length * (expList.length * (5 * n + 10) + 2) ≤
          n ^ 2 * expList.length * (5 * n + 10) + 2 * B ^ 2 := by
        have h1 : pre.1.length * (expList.length * (5 * n + 10) + 2) =
            pre.1.length * (expList.length * (5 * n + 10)) + 2 * pre.1.length := by ring
        have h2 : pre.1.length * (expList.length * (5 * n + 10)) ≤
            n ^ 2 * (expList.length * (5 * n + 10)) := Nat.mul_le_mul_right _ hcov_len
        have h3 : n ^ 2 * (expList.length * (5 * n + 10)) =
            n ^ 2 * expList.length * (5 * n + 10) := by ring
        omega
      omega
    have ht125 : (compressIntervalsM L).time + (preprocCoveredIntervalsM ci).time +
        (sumTableComponentsM ci.pts.size
          (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
          pre.2.2.2).time ≤ 18 * B ^ (2 * α + 4) := by
      have h1 : 5 * n * (n + 1) + 6 * n + 3 ≤ 4 * B ^ 2 := by
        have hB2_eq : B ^ 2 = 4 * n ^ 2 + 8 * n + 4 := by rw [hB_def]; ring
        have h5_eq : 5 * n * (n + 1) = 5 * n ^ 2 + 5 * n := by ring
        omega
      have h2 : 24 * n ^ 3 + 18 * n ^ 2 + 7 * n + 4 ≤ 10 * B ^ 3 := by
        have hB3_eq : B ^ 3 = 8 * n ^ 3 + 24 * n ^ 2 + 24 * n + 8 := by rw [hB_def]; ring
        omega
      have h5 : pre.2.2.2.length + 1 ≤ B := by omega
      omega
    omega

/-- Polynomial-time XP corollary of **Theorem 7 (`thm:parameter-alpha`)**: for any fixed constant
`k : ℕ`, `f-IO` on instances with `α_ℐ ≤ k` is solved in `O(n^{2k + 4})` time. -/
theorem solveByAlphaM_poly_of_const_alpha (k : ℕ) :
    ∃ C : ℕ, ∀ (ℐ : Finset RealInterval) (L : List RealInterval) (f : ℝ → ℝ),
      L.Nodup → (∀ I, I ∈ L ↔ I ∈ ℐ) → alphaParam ℐ ≤ k →
      (solveByAlphaM L f).ret = some (optCost f ℐ) ∧
      (solveByAlphaM L f).time ≤ C * (ℐ.card + 1) ^ (2 * k + 4) := by
  refine ⟨64 * 2 ^ (2 * k + 4), fun ℐ L f hnd hL_mem hα => ?_⟩
  obtain ⟨hret, htime⟩ := solveByAlphaM_correct_and_time hnd hL_mem f
  refine ⟨hret, ?_⟩
  have hpow : (2 * ℐ.card + 2) ^ (2 * alphaParam ℐ + 4) ≤
      (2 * ℐ.card + 2) ^ (2 * k + 4) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfac : (2 * ℐ.card + 2) ^ (2 * k + 4) =
      2 ^ (2 * k + 4) * (ℐ.card + 1) ^ (2 * k + 4) := by
    rw [show 2 * ℐ.card + 2 = 2 * (ℐ.card + 1) by omega, mul_pow]
  calc (solveByAlphaM L f).time
      ≤ 64 * (2 * ℐ.card + 2) ^ (2 * alphaParam ℐ + 4) := htime
    _ ≤ 64 * (2 * ℐ.card + 2) ^ (2 * k + 4) := Nat.mul_le_mul_left 64 hpow
    _ = 64 * 2 ^ (2 * k + 4) * (ℐ.card + 1) ^ (2 * k + 4) := by rw [hfac, mul_assoc]

end Papers.arxiv_2604_24237
