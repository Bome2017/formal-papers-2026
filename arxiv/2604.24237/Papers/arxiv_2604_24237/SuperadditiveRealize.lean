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
import Mathlib.Tactic.Linarith

/-!
# Soundness Realizer for Shifted Superadditive Exposed Parts (Lemma 8 Helper)

This module proves `realize_clip_supAdd`: every clipped candidate extracted by
`computeSupAddExposedM` from an interval `cI` with valid left/right clippers is realized by a
proper-subinterval-respecting ordering and therefore belongs to `supAddExposedPartsFinset ℐ`.

## Main results

* `realize_clip_supAdd`: soundness realization lemma used in Lemma 8 (`computeSupAddExposedM_spec`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-- Every clipped candidate extracted in `computeSupAddExposedM` is realized by a
proper-subinterval-respecting ordering and belongs to `supAddExposedPartsFinset ℐ`. -/
theorem realize_clip_supAdd {ℐ : Finset RealInterval} {ci : CompressedInstance}
    (hpts_sorted : ci.pts.toList.Pairwise (· < ·))
    (hbd : ∀ c ∈ ci.intervals, c.r < ci.pts.size)
    (hmem : ∀ I : RealInterval, I ∈ ℐ ↔
      ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
        I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr)
    (cI : CompressedInterval) (hcI : cI ∈ ci.intervals)
    (sRaw tRaw : ℕ)
    (hs_clip : sRaw = cI.l ∨
      ∃ cL ∈ ci.intervals, cL.l < cI.l ∧ cI.l < cL.r ∧ cL.r < cI.r ∧ sRaw = cL.r)
    (ht_clip : tRaw = cI.r ∨
      ∃ cR ∈ ci.intervals, cI.l < cR.l ∧ cR.l < cI.r ∧ cI.r < cR.r ∧ tRaw = cR.l)
    (s t : ℕ) (hst : s < t) (htm : t < ci.pts.size)
    (hsRaw_le : sRaw ≤ s) (ht_le : t ≤ tRaw) :
    let m := ci.pts.size
    let g : EndpointGrid := ⟨ci.pts.toList, hpts_sorted⟩
    let diff := (tallyProperSubsM cI.l cI.r ci.intervals (Array.replicate (m + 1) 0)).ret
    let uncov := (sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)).ret
    uncov.getD s false = true →
    uncov.getD (t - 1) false = true →
    (∀ k, sRaw ≤ k → k < tRaw → uncov.getD k false = true → s ≤ k ∧ k < t) →
    let runs := (extractUncovRunsAuxM uncov t (t - s) none []).ret
    IsValidCompressedRuns m runs ∧
    runs.length ≤ ℐ.card ∧
    setOfRuns ci.pts runs ∈ supAddExposedPartsFinset ℐ ∧
    (∀ k : Fin g.numCells, k.val < m →
      ((∃ q ∈ runs, q.1 ≤ k.val ∧ k.val < q.2) ↔
        s ≤ k.val ∧ k.val < t ∧ uncov.getD k.val false = true)) := by
  classical
  dsimp only
  let g : EndpointGrid := ⟨ci.pts.toList, hpts_sorted⟩
  set m := ci.pts.size
  intro hs_u ht_u hspan
  have hcIr : cI.r < m := hbd cI hcI
  let I := g.intervalOfIdx cI.l cI.r cI.lt hcIr
  have hI_mem : I ∈ ℐ := (hmem I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
  set diff := (tallyProperSubsM cI.l cI.r ci.intervals (Array.replicate (m + 1) 0)).ret
  set uncov := (sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)).ret
  obtain ⟨_, huncov⟩ := sweepUncovAuxM_spec cI.l cI.r m ci.intervals hbd
  set runs := (extractUncovRunsAuxM uncov t (t - s) none []).ret
  obtain ⟨hne_r, hpw_r, hbd_r, hiff_r⟩ := extractUncovRunsAuxM_spec uncov s t hst hs_u ht_u
  change runs ≠ [] at hne_r
  change List.Pairwise (fun p q => p.2 < q.1) runs at hpw_r
  change ∀ q ∈ runs, s ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ t at hbd_r
  change ∀ k, (∃ q ∈ runs, q.1 ≤ k ∧ k < q.2) ↔
    s ≤ k ∧ k < t ∧ uncov.getD k false = true at hiff_r
  have hval_r : IsValidCompressedRuns m runs :=
    isValidCompressedRuns_iff.mpr ⟨hne_r, hpw_r, fun q hq =>
      ⟨(hbd_r q hq).2.1, lt_of_le_of_lt (hbd_r q hq).2.2 htm⟩⟩
  have hL_set : ∃ PL : Finset RealInterval, PL ⊆ ℐ ∧
      (∀ K ∈ PL, K.startPt < I.startPt ∧ I.startPt < K.endPt ∧ K.endPt < I.endPt) ∧
      (∀ x ∈ I.toSet, x ∈ coveredArea PL ↔ x < ci.pts[sRaw]'(by
        have := (huncov s (lt_trans hst htm)).mp hs_u; omega)) := by
    rcases hs_clip with rfl | ⟨cL, hcL, hL1, hL2, hL3, rfl⟩
    · refine ⟨∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _), fun x hx => ?_⟩
      rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_lt]
      exact hx.1
    · have hcLr : cL.r < m := hbd cL hcL
      let KL := g.intervalOfIdx cL.l cL.r cL.lt hcLr
      have hKL_mem : KL ∈ ℐ := (hmem KL).mpr ⟨cL, hcL, hcLr, rfl, rfl⟩
      refine ⟨{KL}, Finset.singleton_subset_iff.mpr hKL_mem, fun K hK => ?_, fun x hx => ?_⟩
      · rw [Finset.mem_singleton.mp hK]
        exact ⟨g.getElem_lt_getElem (lt_trans cL.lt hcLr) (lt_trans cI.lt hcIr) hL1,
          g.getElem_lt_getElem (lt_trans cI.lt hcIr) hcLr hL2,
          g.getElem_lt_getElem hcLr hcIr hL3⟩
      · rw [coveredArea_singleton]
        have h1 : KL.startPt < I.startPt :=
          g.getElem_lt_getElem (lt_trans cL.lt hcLr) (lt_trans cI.lt hcIr) hL1
        exact ⟨fun h => h.2, fun h => ⟨le_trans (le_of_lt h1) hx.1, h⟩⟩
  have hR_set : ∃ PR : Finset RealInterval, PR ⊆ ℐ ∧
      (∀ K ∈ PR, I.startPt < K.startPt ∧ K.startPt < I.endPt ∧ I.endPt < K.endPt) ∧
      (∀ x ∈ I.toSet, x ∈ coveredArea PR ↔ ci.pts[tRaw]'(by
        rcases ht_clip with rfl | ⟨cR, hcR, _, hR2, _, rfl⟩
        · exact hcIr
        · exact lt_trans hR2 hcIr) ≤ x) := by
    rcases ht_clip with rfl | ⟨cR, hcR, hR1, hR2, hR3, rfl⟩
    · refine ⟨∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _), fun x hx => ?_⟩
      rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_le]
      exact hx.2
    · have hcRr : cR.r < m := hbd cR hcR
      let KR := g.intervalOfIdx cR.l cR.r cR.lt hcRr
      have hKR_mem : KR ∈ ℐ := (hmem KR).mpr ⟨cR, hcR, hcRr, rfl, rfl⟩
      refine ⟨{KR}, Finset.singleton_subset_iff.mpr hKR_mem, fun K hK => ?_, fun x hx => ?_⟩
      · rw [Finset.mem_singleton.mp hK]
        exact ⟨g.getElem_lt_getElem (lt_trans cI.lt hcIr) (lt_trans cR.lt hcRr) hR1,
          g.getElem_lt_getElem (lt_trans cR.lt hcRr) hcIr hR2,
          g.getElem_lt_getElem hcIr hcRr hR3⟩
      · rw [coveredArea_singleton]
        have h1 : I.endPt < KR.endPt := g.getElem_lt_getElem hcIr hcRr hR3
        exact ⟨fun h => h.1, fun h => ⟨h, lt_trans hx.2 h1⟩⟩
  obtain ⟨PL, hPL_sub, hPL_prop, hPL_cov⟩ := hL_set
  obtain ⟨PR, hPR_sub, hPR_prop, hPR_cov⟩ := hR_set
  -- Downward-closed set `Q := {K ∈ ℐ | K ⊂ I ∨ ∃ J ∈ PL ∪ PR, K ⊆ J}`
  let Q : Finset RealInterval :=
    ℐ.filter fun K => IsProperSubinterval K I ∨ ∃ J ∈ PL ∪ PR, K.toSet ⊆ J.toSet
  have hI_not_Q : I ∉ Q := by
    simp only [Q, Finset.mem_filter, not_and, not_or, not_exists]
    intro _
    refine ⟨fun h => ((isProperSubinterval_iff I I).mp h).2.2 rfl, fun J hJ hsub => ?_⟩
    obtain ⟨h1, h2⟩ := (RealInterval.toSet_subset_iff I J).mp hsub
    rcases Finset.mem_union.mp hJ with hL | hR
    · linarith [(hPL_prop J hL).2.2]
    · linarith [(hPR_prop J hR).1]
  have hQ_sub : Q ⊆ ℐ := Finset.filter_subset _ _
  have hQ_down : ∀ K ∈ ℐ, ∀ J ∈ insert I Q, IsProperSubinterval K J → K ∈ Q := by
    intro K hK J hJ hKJ
    refine Finset.mem_filter.mpr ⟨hK, ?_⟩
    rcases Finset.mem_insert.mp hJ with rfl | hJQ
    · exact Or.inl hKJ
    · rcases (Finset.mem_filter.mp hJQ).2 with hJI | ⟨M, hM, hJM⟩
      · exact Or.inl (hKJ.trans hJI)
      · exact Or.inr ⟨M, hM, Set.Subset.trans hKJ.subset hJM⟩
  -- Build an ordering `σ`: `Q` (by length), then `I`, then `ℐ \ insert I Q` (by length)
  let sortLen (S : Finset RealInterval) : List RealInterval :=
    S.toList.mergeSort (fun A B => decide (A.length ≤ B.length))
  have hsort_perm : ∀ S : Finset RealInterval, (sortLen S).Perm S.toList :=
    fun S => List.mergeSort_perm _ _
  have hsort_pw : ∀ S : Finset RealInterval,
      (sortLen S).Pairwise (fun A B => A.length ≤ B.length) := by
    intro S
    have hpw := List.pairwise_mergeSort
      (le := fun A B : RealInterval => decide (A.length ≤ B.length))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by rcases le_total a.length b.length with h | h <;> simp [h]) S.toList
    exact hpw.imp fun h => of_decide_eq_true h
  let R : Finset RealInterval := ℐ \ insert I Q
  let Lall : List RealInterval := sortLen Q ++ [I] ++ sortLen R
  have hLall_nd : Lall.Nodup := by
    have hQ_nd : (sortLen Q).Nodup := (hsort_perm Q).nodup_iff.mpr (Finset.nodup_toList Q)
    have hR_nd : (sortLen R).Nodup := (hsort_perm R).nodup_iff.mpr (Finset.nodup_toList R)
    dsimp only [Lall]
    rw [List.append_assoc, List.nodup_append]
    refine ⟨hQ_nd, List.nodup_cons.mpr ⟨?_, hR_nd⟩, ?_⟩
    · intro hmem_R
      have := Finset.mem_toList.mp ((hsort_perm R).subset hmem_R)
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self _ _)
    · intro a ha b hb heq; subst heq
      have haQ : a ∈ Q := Finset.mem_toList.mp ((hsort_perm Q).subset ha)
      rcases List.mem_cons.mp hb with rfl | hbR
      · exact hI_not_Q haQ
      · have := Finset.mem_toList.mp ((hsort_perm R).subset hbR)
        exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_of_mem haQ)
  have hLall_mem : ∀ K, K ∈ Lall ↔ K ∈ ℐ := by
    intro K
    simp only [Lall, List.mem_append, List.mem_singleton]
    rw [(hsort_perm Q).mem_iff, (hsort_perm R).mem_iff, Finset.mem_toList, Finset.mem_toList]
    constructor
    · rintro ((h1 | rfl) | h2)
      · exact hQ_sub h1
      · exact hI_mem
      · exact (Finset.mem_sdiff.mp h2).1
    · intro hK
      by_cases h1 : K ∈ Q
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : K = I
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hK, by simp [h1, h2]⟩)
  have hLall_toFinset : Lall.toFinset = ℐ := by ext K; simp [hLall_mem]
  have hLall_len : Lall.length = ℐ.card := by
    rw [← hLall_toFinset, List.toFinset_card_of_nodup hLall_nd]
  let σ : Ordering ℐ := Equiv.ofBijective
    (fun k : Fin ℐ.card => ⟨Lall[k.val]'(hLall_len.symm ▸ k.isLt),
      (hLall_mem _).mp (List.getElem_mem _)⟩)
    ⟨fun a b hab => by
       have hinj := List.nodup_iff_injective_getElem.mp hLall_nd
       have hfin : (⟨a.val, hLall_len.symm ▸ a.isLt⟩ : Fin Lall.length) =
           ⟨b.val, hLall_len.symm ▸ b.isLt⟩ := hinj (congrArg Subtype.val hab)
       exact Fin.ext (congrArg (fun x : Fin Lall.length => x.val) hfin),
     fun x => by
       obtain ⟨p, hp, hget⟩ := List.getElem_of_mem ((hLall_mem x.1).mpr x.2)
       exact ⟨⟨p, hLall_len ▸ hp⟩, Subtype.ext hget⟩⟩
  have hsp : Lall = sortLen Q ++ (I :: sortLen R) := by
    simp only [Lall, List.append_assoc, List.singleton_append]
  have hσ_no : NoIntervalBeforeProperSubinterval σ := by
    rw [noIntervalBeforeProperSubinterval_iff]
    intro i j hij hsub_ji
    have hlen_lt : (σ j : RealInterval).length < (σ i : RealInterval).length := hsub_ji.length_lt
    have hij_v : i.val < j.val := Fin.lt_def.mp hij
    set pQ := (sortLen Q).length
    have hget_Lall : ∀ k : Fin ℐ.card,
        (σ k : RealInterval) = Lall[k.val]'(hLall_len.symm ▸ k.isLt) := fun _ => rfl
    by_cases hi1 : i.val < pQ
    · have hi_Q : (σ i : RealInterval) ∈ Q := by
        rw [hget_Lall]
        have hmem_sQ : Lall[i.val]'(hLall_len.symm ▸ i.isLt) ∈ sortLen Q := by
          simp only [hsp]; rw [List.getElem_append_left hi1]; exact List.getElem_mem hi1
        exact Finset.mem_toList.mp ((hsort_perm Q).subset hmem_sQ)
      have hj_Q : (σ j : RealInterval) ∈ Q :=
        hQ_down (σ j) (σ j).2 (σ i) (Finset.mem_insert_of_mem hi_Q) hsub_ji
      have hj1 : j.val < pQ := by
        by_contra hge; push Not at hge
        have hmem_tail : Lall[j.val]'(hLall_len.symm ▸ j.isLt) ∈ I :: sortLen R := by
          simp only [hsp]; rw [List.getElem_append_right hge]; exact List.getElem_mem _
        rw [← hget_Lall j] at hmem_tail
        rcases List.mem_cons.mp hmem_tail with heq | hmem_R
        · exact hI_not_Q (heq ▸ hj_Q)
        · have := Finset.mem_toList.mp ((hsort_perm R).subset hmem_R)
          exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_of_mem hj_Q)
      have hpw_Q := List.pairwise_iff_getElem.mp (hsort_pw Q) i.val j.val hi1 hj1 hij_v
      have hgi : (σ i : RealInterval) = (sortLen Q)[i.val]'hi1 := by
        rw [hget_Lall]; simp only [hsp]; exact List.getElem_append_left hi1
      have hgj : (σ j : RealInterval) = (sortLen Q)[j.val]'hj1 := by
        rw [hget_Lall]; simp only [hsp]; exact List.getElem_append_left hj1
      rw [hgi, hgj] at hlen_lt; linarith
    · by_cases hi2 : i.val = pQ
      · have hi_I : (σ i : RealInterval) = I := by
          rw [hget_Lall]; simp only [hsp]
          rw [List.getElem_append_right (by omega : (sortLen Q).length ≤ i.val)]
          have hsub0 : i.val - (sortLen Q).length = 0 := by omega
          simp [hsub0]
        have hj_Q : (σ j : RealInterval) ∈ Q :=
          hQ_down (σ j) (σ j).2 I (Finset.mem_insert_self _ _) (hi_I ▸ hsub_ji)
        have hmem_R : Lall[j.val]'(hLall_len.symm ▸ j.isLt) ∈ sortLen R := by
          have hge : (sortLen Q ++ [I]).length ≤ j.val := by simp; omega
          have hsp2 : Lall = (sortLen Q ++ [I]) ++ sortLen R := rfl
          simp only [hsp2]; rw [List.getElem_append_right hge]; exact List.getElem_mem _
        rw [← hget_Lall j] at hmem_R
        have := Finset.mem_toList.mp ((hsort_perm R).subset hmem_R)
        exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_of_mem hj_Q)
      · have hge_i : (sortLen Q ++ [I]).length ≤ i.val := by simp; omega
        have hge_j : (sortLen Q ++ [I]).length ≤ j.val := by omega
        have hi_R : i.val - (pQ + 1) < (sortLen R).length := by
          have : Lall.length = pQ + 1 + (sortLen R).length := by simp [Lall, pQ]; omega
          omega
        have hj_R : j.val - (pQ + 1) < (sortLen R).length := by
          have : Lall.length = pQ + 1 + (sortLen R).length := by simp [Lall, pQ]; omega
          omega
        have hpw_R := List.pairwise_iff_getElem.mp (hsort_pw R)
          (i.val - (pQ + 1)) (j.val - (pQ + 1)) hi_R hj_R (by omega)
        have hsp2 : Lall = (sortLen Q ++ [I]) ++ sortLen R := rfl
        have hgi : (σ i : RealInterval) = (sortLen R)[i.val - (pQ + 1)]'hi_R := by
          rw [hget_Lall]; simp only [hsp2]; rw [List.getElem_append_right hge_i]
          have hlen : (sortLen Q ++ [I]).length = pQ + 1 := by simp [pQ]
          simp only [hlen]
        have hgj : (σ j : RealInterval) = (sortLen R)[j.val - (pQ + 1)]'hj_R := by
          rw [hget_Lall]; simp only [hsp2]; rw [List.getElem_append_right hge_j]
          have hlen : (sortLen Q ++ [I]).length = pQ + 1 := by simp [pQ]
          simp only [hlen]
        rw [hgi, hgj] at hlen_lt; linarith
  -- Compute `exposedPart σ kI = setOfRuns ci.pts runs`!
  have hpQ_lt : (sortLen Q).length < ℐ.card := by
    have : (sortLen Q).length < Lall.length := by simp [Lall]
    omega
  let kI : Fin ℐ.card := ⟨(sortLen Q).length, hpQ_lt⟩
  have hσkI : (σ kI : RealInterval) = I := by
    change Lall[(sortLen Q).length]'(hLall_len.symm ▸ hpQ_lt) = I
    simp only [hsp]; rw [List.getElem_append_right (le_refl _)]; simp
  have hbef_kI : beforeSet σ kI = Q := by
    ext K
    rw [mem_beforeSet]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha_lt : a.val < (sortLen Q).length := Fin.lt_def.mp ha
      have hget : (σ a : RealInterval) = (sortLen Q)[a.val]'ha_lt := by
        change Lall[a.val]'(hLall_len.symm ▸ a.isLt) = _
        simp only [hsp]; exact List.getElem_append_left ha_lt
      rw [hget]
      exact Finset.mem_toList.mp ((hsort_perm Q).subset (List.getElem_mem ha_lt))
    · intro hK
      have hmem_sQ : K ∈ sortLen Q := (hsort_perm Q).symm.subset (Finset.mem_toList.mpr hK)
      obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem hmem_sQ
      have ha_c : a < ℐ.card := lt_trans ha hpQ_lt
      refine ⟨⟨a, ha_c⟩, Fin.lt_def.mpr ha, ?_⟩
      change Lall[a]'(hLall_len.symm ▸ ha_c) = K
      simp only [hsp]; rw [List.getElem_append_left ha]; exact hgeta
  have hexp_eq : exposedPart σ kI = setOfRuns ci.pts runs := by
    have hruns_set : setOfRuns ci.pts runs = g.setOfMask
        (Finset.univ.filter fun k : Fin g.numCells => s ≤ k.val ∧ k.val < t ∧
          uncov.getD k.val false = true) := by
      ext x
      rw [mem_setOfRuns, g.mem_setOfMask]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq, hx⟩
        have hqb := hbd_r q hq
        have hqm : q.2 < m := lt_of_le_of_lt hqb.2.2 htm
        rw [array_getD_eq_getElem ci.pts (lt_trans hqb.2.1 hqm),
          array_getD_eq_getElem ci.pts hqm] at hx
        have hx' : x ∈ g.setOfMask (g.maskOfIdx q.1 q.2) := by
          rw [g.setOfMask_maskOfIdx hqb.2.1 hqm]; exact hx
        obtain ⟨k, hk, hxk⟩ := g.mem_setOfMask.mp hx'
        obtain ⟨h1, h2⟩ := g.mem_maskOfIdx.mp hk
        exact ⟨k, (hiff_r k.val).mp ⟨q, hq, h1, h2⟩, hxk⟩
      · rintro ⟨k, hk_cond, hxk⟩
        obtain ⟨q, hq, h1, h2⟩ := (hiff_r k.val).mpr hk_cond
        have hqb := hbd_r q hq
        have hqm : q.2 < m := lt_of_le_of_lt hqb.2.2 htm
        have hx' : x ∈ (g.intervalOfIdx q.1 q.2 hqb.2.1 hqm).toSet := by
          rw [← g.setOfMask_maskOfIdx hqb.2.1 hqm]
          exact g.mem_setOfMask.mpr ⟨k, g.mem_maskOfIdx.mpr ⟨h1, h2⟩, hxk⟩
        refine ⟨q, hq, ?_⟩
        rw [array_getD_eq_getElem ci.pts (lt_trans hqb.2.1 hqm),
          array_getD_eq_getElem ci.pts hqm]
        exact hx'
    rw [hruns_set, exposedPart_eq, hσkI, hbef_kI]
    ext x
    rw [Set.mem_sdiff, g.mem_setOfMask]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxI, hnotQ⟩
      have hx_m : x ∈ g.setOfMask (g.maskOfIdx cI.l cI.r) := by
        rw [g.setOfMask_maskOfIdx cI.lt hcIr]; exact hxI
      obtain ⟨k, hk_m, hxk⟩ := g.mem_setOfMask.mp hx_m
      obtain ⟨hk1, hk2⟩ := g.mem_maskOfIdx.mp hk_m
      have hk_lt_m : k.val < m := by
        have := lt_of_lt_of_eq k.isLt (EndpointGrid.numCells_eq _)
        have hgl : g.pts.length = m := rfl; omega
      have hku : uncov.getD k.val false = true := by
        rw [huncov k.val hk_lt_m]
        refine ⟨hk1, hk2, ?_⟩
        rintro ⟨cK, hcK, h1, h2, h3, h4, h5⟩
        have hcKr := hbd cK hcK
        let K := g.intervalOfIdx cK.l cK.r cK.lt hcKr
        have hK_mem : K ∈ ℐ := (hmem K).mpr ⟨cK, hcK, hcKr, rfl, rfl⟩
        have hK_sub : IsProperSubinterval K I := (isProperSubinterval_iff K I).mpr
          ⟨g.getElem_le_getElem (lt_trans cI.lt hcIr) (lt_trans cK.lt hcKr) h1,
           g.getElem_le_getElem hcKr hcIr h2, fun heq => by
            have hl := g.getElem_inj (lt_trans cK.lt hcKr) (lt_trans cI.lt hcIr)
              (congrArg RealInterval.startPt heq)
            have hr := g.getElem_inj hcKr hcIr (congrArg RealInterval.endPt heq)
            omega⟩
        have hK_Q : K ∈ Q := Finset.mem_filter.mpr ⟨hK_mem, Or.inl hK_sub⟩
        have hxK : x ∈ K.toSet := by
          rw [← g.setOfMask_maskOfIdx cK.lt hcKr]
          exact g.mem_setOfMask.mpr ⟨k, g.mem_maskOfIdx.mpr ⟨h4, h5⟩, hxk⟩
        exact hnotQ (mem_coveredArea.mpr ⟨K, hK_Q, hxK⟩)
      have hnotL : x ∉ coveredArea PL := fun h => by
        obtain ⟨J, hJ, hxJ⟩ := mem_coveredArea.mp h
        exact hnotQ (mem_coveredArea.mpr ⟨J, Finset.mem_filter.mpr
          ⟨hPL_sub hJ, Or.inr ⟨J, Finset.mem_union_left _ hJ, Set.Subset.rfl⟩⟩, hxJ⟩)
      have hnotR : x ∉ coveredArea PR := fun h => by
        obtain ⟨J, hJ, hxJ⟩ := mem_coveredArea.mp h
        exact hnotQ (mem_coveredArea.mpr ⟨J, Finset.mem_filter.mpr
          ⟨hPR_sub hJ, Or.inr ⟨J, Finset.mem_union_right _ hJ, Set.Subset.rfl⟩⟩, hxJ⟩)
      have hxs : sRaw ≤ k.val := by
        by_contra hlt; push Not at hlt
        have hsR_lt : sRaw < m := by have := (huncov s (lt_trans hst htm)).mp hs_u; omega
        have hk1 : k.val + 1 < g.pts.length := by
          have := lt_of_lt_of_eq k.isLt (EndpointGrid.numCells_eq _)
          simp only [g, Array.length_toList] at this ⊢; omega
        have hx_lt : x < ci.pts[sRaw]'hsR_lt :=
          lt_of_lt_of_le hxk.2 (g.getElem_le_getElem (i := k.val + 1) hk1 hsR_lt (by omega))
        exact hnotL ((hPL_cov x hxI).mpr hx_lt)
      have hxt : k.val < tRaw := by
        by_contra hge; push Not at hge
        have htR_lt : tRaw < m := by
          rcases ht_clip with rfl | ⟨cR, _, _, hR2, _, rfl⟩
          · exact hcIr
          · exact lt_trans hR2 hcIr
        have hx_ge : ci.pts[tRaw]'htR_lt ≤ x :=
          le_trans (g.getElem_le_getElem htR_lt hk_lt_m (by omega)) hxk.1
        exact hnotR ((hPR_cov x hxI).mpr hx_ge)
      obtain ⟨hs_k, hk_t⟩ := hspan k.val hxs hxt hku
      exact ⟨k, ⟨hs_k, hk_t, hku⟩, hxk⟩
    · rintro ⟨k, ⟨hsk, hkt, hku⟩, hxk⟩
      have hk_lt_m : k.val < m := lt_trans hkt htm
      obtain ⟨hk1, hk2, hnotSub⟩ := (huncov k.val hk_lt_m).mp hku
      have hxI : x ∈ I.toSet := by
        rw [← g.setOfMask_maskOfIdx cI.lt hcIr]
        exact g.mem_setOfMask.mpr ⟨k, g.mem_maskOfIdx.mpr ⟨hk1, hk2⟩, hxk⟩
      refine ⟨hxI, fun hcov => ?_⟩
      obtain ⟨K, hKQ, hxK⟩ := mem_coveredArea.mp hcov
      obtain ⟨hK_ℐ, hK_disj⟩ := Finset.mem_filter.mp hKQ
      rcases hK_disj with hK_sub_I | ⟨J, hJ_u, hKJ⟩
      · obtain ⟨cK, hcK, hcKr, hKs, hKe⟩ := (hmem K).mp hK_ℐ
        obtain ⟨hl1, hl2, hne⟩ := (isProperSubinterval_iff K I).mp hK_sub_I
        have h1 : cI.l ≤ cK.l := by
          by_contra hlt; push Not at hlt
          have := g.getElem_lt_getElem (lt_trans cK.lt hcKr) (lt_trans cI.lt hcIr) hlt
          change ci.pts[cK.l]'(lt_trans cK.lt hcKr) < I.startPt at this
          rw [← hKs] at this; linarith
        have h2 : cK.r ≤ cI.r := by
          by_contra hlt; push Not at hlt
          have := g.getElem_lt_getElem hcIr hcKr hlt
          change I.endPt < ci.pts[cK.r]'hcKr at this
          rw [← hKe] at this; linarith
        have h3 : cI.l < cK.l ∨ cK.r < cI.r := by
          by_contra hno; push Not at hno
          have hl_eq : cK.l = cI.l := by omega
          have hr_eq : cK.r = cI.r := by omega
          exact hne (RealInterval.ext
            (by rw [hKs]; change ci.pts[cK.l]'_ = ci.pts[cI.l]'_; simp only [hl_eq])
            (by rw [hKe]; change ci.pts[cK.r]'_ = ci.pts[cI.r]'_; simp only [hr_eq]))
        have h4 : cK.l ≤ k.val := by
          by_contra hlt; push Not at hlt
          have hk1 : k.val + 1 < g.pts.length := by
            have := lt_of_lt_of_eq k.isLt (EndpointGrid.numCells_eq _)
            simp only [g, Array.length_toList] at this ⊢
            omega
          have := g.getElem_le_getElem (i := k.val + 1) hk1 (lt_trans cK.lt hcKr) (by omega)
          change (g.cellInterval k).endPt ≤ ci.pts[cK.l]'(lt_trans cK.lt hcKr) at this
          rw [← hKs] at this; linarith [hxk.2, hxK.1]
        have h5 : k.val < cK.r := by
          by_contra hge; push Not at hge
          have := g.getElem_le_getElem hcKr hk_lt_m (by omega)
          change ci.pts[cK.r]'hcKr ≤ (g.cellInterval k).startPt at this
          rw [← hKe] at this; linarith [hxk.1, hxK.2]
        exact hnotSub ⟨cK, hcK, h1, h2, h3, h4, h5⟩
      · have hxJ : x ∈ J.toSet := hKJ hxK
        rcases Finset.mem_union.mp hJ_u with hJL | hJR
        · have hx_lt := (hPL_cov x hxI).mp (mem_coveredArea.mpr ⟨J, hJL, hxJ⟩)
          have hsR_lt : sRaw < m := by have := (huncov s (lt_trans hst htm)).mp hs_u; omega
          have hge_s : ci.pts[sRaw]'hsR_lt ≤ x :=
            le_trans (g.getElem_le_getElem hsR_lt hk_lt_m (le_trans hsRaw_le hsk)) hxk.1
          linarith
        · have hx_ge := (hPR_cov x hxI).mp (mem_coveredArea.mpr ⟨J, hJR, hxJ⟩)
          have htR_lt : tRaw < m := by
            rcases ht_clip with rfl | ⟨cR, _, _, hR2, _, rfl⟩
            · exact hcIr
            · exact lt_trans hR2 hcIr
          have hk1 : k.val + 1 < g.pts.length := by
            have := lt_of_lt_of_eq k.isLt (EndpointGrid.numCells_eq _)
            simp only [g, Array.length_toList] at this ⊢
            omega
          have hlt_t : x < ci.pts[tRaw]'htR_lt :=
            lt_of_lt_of_le hxk.2 (g.getElem_le_getElem (i := k.val + 1) hk1 htR_lt (by omega))
          linarith
  have hE_ne : (setOfRuns ci.pts runs).Nonempty := by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne_r
    have hqb := hbd_r q hq
    have hqm : q.2 < m := lt_of_le_of_lt hqb.2.2 htm
    refine ⟨ci.pts[q.1]'(lt_trans hqb.2.1 hqm), mem_setOfRuns.mpr ⟨q, hq, ?_⟩⟩
    rw [array_getD_eq_getElem ci.pts (lt_trans hqb.2.1 hqm), array_getD_eq_getElem ci.pts hqm]
    exact ⟨le_refl _, g.getElem_lt_getElem (lt_trans hqb.2.1 hqm) hqm hqb.2.1⟩
  have hE_sup : setOfRuns ci.pts runs ∈ supAddExposedPartsFinset ℐ :=
    mem_supAddExposedPartsFinset.mpr ⟨hE_ne, σ, hσ_no, kI, hexp_eq⟩
  -- Bound `runs.length ≤ ℐ.card`: map `0 ↦ I`, `idx + 1 ↦ K ∈ ℐ` starting at `pts[runs[idx].2]`.
  have hruns_len : runs.length ≤ ℐ.card := by
    have hmap_ex : ∀ i : Fin runs.length, ∃ K ∈ ℐ,
        (i.val = 0 ∧ K = I) ∨
        (0 < i.val ∧ K.startPt = ci.pts[(runs[i.val - 1]'(by omega)).2]'(by
          have := hbd_r (runs[i.val - 1]'(by omega))
            (List.getElem_mem (l := runs) (n := i.val - 1) (by omega))
          exact lt_of_le_of_lt this.2.2 htm) ∧
          K.startPt ≠ I.startPt) := by
      intro i
      rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
      · exact ⟨I, hI_mem, Or.inl ⟨h0.symm, rfl⟩⟩
      · set qprev := runs[i.val - 1]'(by omega)
        have hqp_mem : qprev ∈ runs := List.getElem_mem (l := runs) (n := i.val - 1) (by omega)
        have hqp_bd := hbd_r qprev hqp_mem
        have hqcur_bd := hbd_r runs[i.val] (List.getElem_mem i.isLt)
        have hgap : qprev.2 < runs[i.val].1 :=
          (List.pairwise_iff_getElem.mp hpw_r) (i.val - 1) i.val (by omega) i.isLt (by omega)
        have hqp2_lt_t : qprev.2 < t := lt_trans hgap (lt_of_lt_of_le hqcur_bd.2.1 hqcur_bd.2.2)
        have hnot_u : uncov.getD qprev.2 false ≠ true := by
          intro hu2
          obtain ⟨q', hq', h1, h2⟩ := (hiff_r qprev.2).mpr ⟨by omega, hqp2_lt_t, hu2⟩
          obtain ⟨idx', hidx', rfl⟩ := List.getElem_of_mem hq'
          rcases lt_trichotomy idx' (i.val - 1) with hlt | heq | hgt
          · have hpw' := (List.pairwise_iff_getElem.mp hpw_r) idx' (i.val - 1) hidx' (by omega) hlt
            change (runs[idx']'hidx').2 < qprev.1 at hpw'
            omega
          · have : runs[idx']'hidx' = qprev := by dsimp only [qprev]; congr 1
            rw [this] at h2; omega
          · have hle_i : i.val ≤ idx' := by omega
            rcases eq_or_lt_of_le hle_i with rfl | hgt2
            · omega
            · have := (List.pairwise_iff_getElem.mp hpw_r) i.val idx' i.isLt hidx' hgt2
              omega
        have hqp2_m : qprev.2 < m := lt_trans hqp2_lt_t htm
        have hprev_in : uncov.getD (qprev.2 - 1) false = true :=
          ((hiff_r (qprev.2 - 1)).mp ⟨qprev, hqp_mem, by omega, by omega⟩).2.2
        have hprev_ab := (huncov (qprev.2 - 1) (by omega)).mp hprev_in
        have hqp2_ab : cI.l ≤ qprev.2 ∧ qprev.2 < cI.r := by
          have hnext_in : uncov.getD runs[i.val].1 false = true :=
            ((hiff_r runs[i.val].1).mp ⟨runs[i.val], List.getElem_mem i.isLt, le_refl _,
              hqcur_bd.2.1⟩).2.2
          have hnext_ab := (huncov runs[i.val].1 (lt_trans hqcur_bd.2.1
            (lt_of_le_of_lt hqcur_bd.2.2 htm))).mp hnext_in
          omega
        have hex_cK : ∃ cK ∈ ci.intervals, cI.l ≤ cK.l ∧ cK.r ≤ cI.r ∧
            (cI.l < cK.l ∨ cK.r < cI.r) ∧ cK.l ≤ qprev.2 ∧ qprev.2 < cK.r := by
          by_contra hno
          exact hnot_u ((huncov qprev.2 hqp2_m).mpr ⟨hqp2_ab.1, hqp2_ab.2, hno⟩)
        obtain ⟨cK, hcK, h1, h2, h3, h4, h5⟩ := hex_cK
        have hcl_eq : cK.l = qprev.2 := by
          by_contra hne_l
          have hlt_l : cK.l ≤ qprev.2 - 1 := by omega
          exact hprev_ab.2.2 ⟨cK, hcK, h1, h2, h3, hlt_l, by omega⟩
        have hcKr := hbd cK hcK
        let K := g.intervalOfIdx cK.l cK.r cK.lt hcKr
        have hK_mem : K ∈ ℐ := (hmem K).mpr ⟨cK, hcK, hcKr, rfl, rfl⟩
        have hKs : K.startPt = ci.pts[qprev.2]'hqp2_m := by
          change ci.pts[cK.l]'_ = ci.pts[qprev.2]'hqp2_m
          simp only [hcl_eq]
        have hne_start : K.startPt ≠ I.startPt := by
          rw [hKs]
          intro heq
          have := g.getElem_inj hqp2_m (lt_trans cI.lt hcIr) heq
          omega
        exact ⟨K, hK_mem, Or.inr ⟨hpos, hKs, hne_start⟩⟩
    let fMap : Fin runs.length → RealInterval := fun i => (hmap_ex i).choose
    have hf_mem : ∀ i : Fin runs.length, fMap i ∈ ℐ := fun i => (hmap_ex i).choose_spec.1
    have hf_inj : Function.Injective fMap := by
      intro a b hab
      dsimp only [fMap] at hab
      have ha := (hmap_ex a).choose_spec.2
      have hb := (hmap_ex b).choose_spec.2
      rcases ha with ⟨ha0, haI⟩ | ⟨ha_pos, ha_s, ha_ne⟩
      · rcases hb with ⟨hb0, _⟩ | ⟨_, _, hb_ne⟩
        · exact Fin.ext (by omega)
        · exfalso; exact hb_ne (by rw [← hab, haI])
      · rcases hb with ⟨_, hbI⟩ | ⟨hb_pos, hb_s, _⟩
        · exfalso; exact ha_ne (by rw [hab, hbI])
        · have ha_bd : (runs[a.val - 1]'(by omega)).2 < m := by
            have := hbd_r (runs[a.val - 1]'(by omega))
              (List.getElem_mem (l := runs) (n := a.val - 1) (by omega))
            exact lt_of_le_of_lt this.2.2 htm
          have hb_bd : (runs[b.val - 1]'(by omega)).2 < m := by
            have := hbd_r (runs[b.val - 1]'(by omega))
              (List.getElem_mem (l := runs) (n := b.val - 1) (by omega))
            exact lt_of_le_of_lt this.2.2 htm
          have hseq : ci.pts[(runs[a.val - 1]'(by omega)).2]'ha_bd =
              ci.pts[(runs[b.val - 1]'(by omega)).2]'hb_bd := by
            rw [← ha_s, ← hb_s, hab]
          have hidx_eq := g.getElem_inj ha_bd hb_bd hseq
          by_contra hne_ab
          have hne_sub : a.val - 1 ≠ b.val - 1 := fun h => hne_ab (Fin.ext (by omega))
          rcases lt_or_gt_of_ne hne_sub with hlt | hgt
          · have hpw1 := (List.pairwise_iff_getElem.mp hpw_r) (a.val - 1) (b.val - 1)
              (by omega) (by omega) hlt
            have hb2 := (hbd_r _ (List.getElem_mem (by omega : b.val - 1 < runs.length))).2.1
            omega
          · have hpw1 := (List.pairwise_iff_getElem.mp hpw_r) (b.val - 1) (a.val - 1)
              (by omega) (by omega) hgt
            have ha2 := (hbd_r _ (List.getElem_mem (by omega : a.val - 1 < runs.length))).2.1
            omega
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) fMap (fun i _ => hf_mem i)
      (fun a _ b _ h => hf_inj h)
    simpa using hcard
  exact ⟨hval_r, hruns_len, hE_sup, fun k _ => hiff_r k.val⟩

end Papers.arxiv_2604_24237
