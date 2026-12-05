module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.IncrementalFastPath

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Parent-Step and Layer-Sweep Preservation for Algorithm 1

Combines `incProcessParent_fastPath_preserves` and the two-phase `E` / `thisLevel[node]` slow path
to prove `incProcessParent_preserves` and `incSweepParents_preserves` for Algorithm 1 (`incBFS`).

## Main results

* `Papers.arxiv_2604_12370.incProcessParent_preserves`: processing one parent at `curIdx`
  advances `SweepInv` from `curIdx` to `curIdx + 1`.
* `Papers.arxiv_2604_12370.incSweepParents_preserves`: sweeping `count` consecutive parents
  advances `SweepInv` from `startIdx` to `startIdx + count`.
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section ProcessParent

variable {V : Type u} [Fintype V]

/-- Inner fold invariant during Phase 1 (`E`) and Phase 2 (`extra`) of `incProcessParent`'s
slow path at parent `node` (`curIdx`). -/
private structure ParentFoldInv (G : Digraph V) (r x y : V) (adjSucc : V → List V)
    (S₀ : BFSState V) (lx lvl start₀ end₀ curIdx : ℕ) (node : V) (E doneE doneX : List V)
    (st₀ st : IncLoopState V) : Prop where
  base : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st
  p_eq : st.p = st₀.p + doneE.length + doneX.length
  thisLevel_eq : st.thisLevel = st₀.thisLevel
  bfsLevel_eq : st.bfs.bfsLevel = st₀.bfs.bfsLevel
  revInt_lt : ∀ i < st₀.p, st.bfs.bfsRevInt[i]? = st₀.bfs.bfsRevInt[i]?
  pred_old : ∀ v, InPrefix st₀.bfs st₀.p v →
    st.bfs.pred v = st₀.bfs.pred v ∧ st.bfs.level v = st₀.bfs.level v ∧
    st.bfs.bfsInt v = st₀.bfs.bfsInt v
  inPrefix_iff : ∀ v, InPrefix st.bfs st.p v ↔
    InPrefix st₀.bfs st₀.p v ∨ v ∈ doneE ∨ v ∈ doneX
  emitted_consec : ∀ (k : ℕ) (hk : k < (doneE ++ doneX).length),
    st.bfs.bfsInt ((doneE ++ doneX)[k]) = some (st₀.p + k) ∧
    st.bfs.pred ((doneE ++ doneX)[k]) = some node
  succ_node_eq : st.bfs.succ node = E ++ doneX
  parentsVisited_eq : st.work.parentsVisited = st₀.work.parentsVisited + 1
  fastPathSkips_eq : st.work.fastPathSkips = st₀.work.fastPathSkips
  doneX_scanned : ∀ q ∈ doneX, q ∈ st.work.scannedVertices
  nl_scanned : ∀ q', (st.nextLevel.lookup q').isSome → q' ∈ st.work.scannedVertices
  excl_false : ∀ u iu, iu < st.p → st.bfs.bfsRevInt[iu]? = some u →
    u ∉ st.work.scannedVertices → st.exclude u = false

/-- Phase 1 fold of `incProcessParent`: emit existing children `E = st.bfs.succ node` with
`changelvl = false`. -/
private theorem incProcessParent_fold1 [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {node : V} {E extra : List V}
    {st : IncLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hcur_ge : start₀ ≤ curIdx) (hcur_le : curIdx ≤ end₀)
    (hp_ge : end₀ + 1 ≤ st.p)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (hE_nd : E.Nodup)
    (hE_mem : ∀ w, w ∈ E ↔ ¬ InPrefix st.bfs st.p w ∧ S₀.pred w = some node)
    (hE_ch : E.IsChain
      (fun a b ↦ ∃ ia ib, S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib))
    (hextra_eq : extra = (st.thisLevel.lookup node).getD [])
    (hextra_disj : ∀ pz ∈ extra, S₀.pred pz ≠ some node ∧ ¬ InPrefix st.bfs st.p pz) :
    ∀ (doneE remE : List V) (acc : IncLoopState V),
      doneE ++ remE = E →
      ParentFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx node E doneE [] st acc →
      ParentFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx node E E [] st
        (remE.foldl (fun a q ↦ incEmitVertex A.adjSucc lvl node false q a) acc) := by
  intro doneE remE
  induction remE generalizing doneE with
  | nil => intro acc hcat hF; rw [List.append_nil] at hcat; subst doneE; exact hF
  | cons q qs ih =>
    intro acc hcat hF
    simp only [List.foldl_cons]
    have hnode_acc : acc.bfs.bfsRevInt[curIdx]? = some node :=
      (hF.revInt_lt curIdx (by omega)).trans hnode
    have hq_E : q ∈ E := hcat ▸ (by simp)
    rcases (hE_mem q).mp hq_E with ⟨hq_not_pre0, hq_pred0⟩
    have hq_not_doneE : q ∉ doneE := by
      have hnd : (doneE ++ q :: qs).Nodup := hcat.symm ▸ hE_nd
      exact fun hmem ↦ (List.nodup_append.mp hnd).2.2 q hmem q (by simp) rfl
    have hq_not_pre : ¬ InPrefix acc.bfs acc.p q := by
      rw [hF.inPrefix_iff]; simp [hq_not_pre0, hq_not_doneE]
    have hq_do := child_dist_and_opt hS₀ hF.base hcur_ge hcur_le hnode_acc hq_not_pre hq_pred0
    have hchild_ord : acc.monitor q = false →
        ∀ w iw₀ iq₀, S₀.bfsInt w = some iw₀ → S₀.bfsInt q = some iq₀ → iw₀ < iq₀ →
          InPrefix acc.bfs acc.p w := by
      intro hmon_f w iw₀ iq₀ hiw0 hiq0 hlt0
      have hnode_not_scan : node ∉ acc.work.scannedVertices := by
        intro hns
        have hm := (hF.base.monitor_rem_complete node curIdx q le_rfl hcur_le hnode_acc hns
          hq_pred0 hq_not_pre hq_do.1 hq_do.2).1
        rw [hmon_f] at hm; cases hm
      have hnode_ex : acc.exclude node = false :=
        hF.excl_false node curIdx (by have := hF.base.p_ge; omega) hnode_acc hnode_not_scan
      refine unscanned_child_prior_inPrefix hS₀ hF.base hcur_ge hcur_le hnode_acc
        hnode_not_scan hnode_ex hq_pred0 ?_ w iw₀ iq₀ hiw0 hiq0 hlt0
      intro z iz₀ iq₀' hz_pred0 hiz0 hiq0' hz_lt
      have hq_eq_idx : iq₀' = iq₀ := Option.some.inj (hiq0'.symm.trans hiq0)
      by_cases hz0 : InPrefix st.bfs st.p z
      · exact (hF.inPrefix_iff z).mpr (Or.inl hz0)
      · have hz_E : z ∈ doneE ++ q :: qs := hcat.symm ▸ (hE_mem z).mpr ⟨hz0, hz_pred0⟩
        rcases List.mem_append.mp hz_E with hz_done | hz_rem
        · exact (hF.inPrefix_iff z).mpr (Or.inr (Or.inl hz_done))
        · exfalso
          have hch' : (doneE ++ q :: qs).IsChain
              (fun a b ↦ ∃ ia ib, S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib) :=
            hcat.symm ▸ hE_ch
          rcases List.mem_cons.mp hz_rem with rfl | hz_qs
          · have := Option.some.inj (hiz0.symm.trans hiq0); omega
          · rcases List.mem_iff_getElem.mp hz_qs with ⟨j, hj, rfl⟩
            have hlt_c := isChain_getElem_lt hch'
              (show doneE.length < (doneE ++ q :: qs).length by simp)
              (show doneE.length + j + 1 < (doneE ++ q :: qs).length by simp; omega)
              (by omega)
            rcases hlt_c with ⟨iq1, iz1, hiq1, hiz1, hlt1⟩
            have hq_el : (doneE ++ q :: qs)[doneE.length]'(by simp) = q := by simp
            have hz_el : (doneE ++ q :: qs)[doneE.length + j + 1]'(by simp; omega) = qs[j] := by
              rw [List.getElem_append_right (by omega)]
              simp [show doneE.length + j + 1 - doneE.length = j + 1 by omega]
            rw [hq_el, hiq0] at hiq1
            rw [hz_el, hiz0] at hiz1
            have := Option.some.inj hiq1; have := Option.some.inj hiz1; omega
    have hprev_scan : ∀ pz, InMapBucket acc.thisLevel node pz →
        InPrefix acc.bfs acc.p pz → pz ∈ acc.work.scannedVertices := by
      intro pz ⟨qs', hqs', hpz⟩ hpre
      rw [hF.thisLevel_eq] at hqs'
      have hpz_ex : pz ∈ extra := by simp [hextra_eq, hqs', hpz]
      rcases hextra_disj pz hpz_ex with ⟨hne_p, hnot0⟩
      rw [hF.inPrefix_iff] at hpre
      rcases hpre with h0 | hdone | hnil
      · exact (hnot0 h0).elim
      · exact (hne_p ((hE_mem pz).mp (hcat ▸ List.mem_append_left _ hdone)).2).elim
      · simp at hnil
    have hstep := incEmitVertex_preserves hS₀ hlx hF.base hcur_ge hcur_le hnode_acc hq_not_pre
      hq_do.1 hq_do.2 (Or.inl ⟨rfl, hq_pred0, hchild_ord⟩) hprev_scan hF.nl_scanned hF.excl_false
    rcases hstep with ⟨hI1, hp1, htl1, hbl1, hrev_self, hrev_lt1, hpred_old1, hq_pred1, _,
      hq_bi1, hsucc_n1, hpv1, hfps1, _, hnl1, _, hexcl1⟩
    set acc1 := incEmitVertex A.adjSucc lvl node false q acc
    have hF1 : ParentFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx node E
        (doneE ++ [q]) [] st acc1 :=
      { base := hI1
        p_eq := by rw [hp1, hF.p_eq]; simp; omega
        thisLevel_eq := htl1.trans hF.thisLevel_eq
        bfsLevel_eq := hbl1.trans hF.bfsLevel_eq
        revInt_lt := fun i hi ↦
          (hrev_lt1 i (by rw [hF.p_eq]; omega)).trans (hF.revInt_lt i hi)
        pred_old := fun v hv ↦ by
          have hv_acc : InPrefix acc.bfs acc.p v := (hF.inPrefix_iff v).mpr (Or.inl hv)
          rcases hpred_old1 v hv_acc with ⟨h1, h2, h3⟩
          rcases hF.pred_old v hv with ⟨h1', h2', h3'⟩
          exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
        inPrefix_iff := fun v ↦ by
          rw [hp1]
          have hpre' : InPrefix acc1.bfs (acc.p + 1) v ↔ InPrefix acc.bfs acc.p v ∨ v = q := by
            constructor
            · rintro ⟨i, hi, hget⟩
              by_cases hip : i < acc.p
              · exact Or.inl ⟨i, hip, (hrev_lt1 i hip).symm.trans hget⟩
              · have hie : i = acc.p := by omega
                subst hie; exact Or.inr (Option.some.inj (hget.symm.trans hrev_self))
            · rintro (⟨i, hi, hget⟩ | rfl)
              · exact ⟨i, by omega, (hrev_lt1 i hi).trans hget⟩
              · exact ⟨acc.p, by omega, hrev_self⟩
          rw [hpre', hF.inPrefix_iff]
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
          constructor
          · rintro ((h0 | hd) | rfl)
            · exact Or.inl h0
            · exact Or.inr (Or.inl hd)
            · exact Or.inr (Or.inr rfl)
          · rintro (h0 | hd | rfl)
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr hd)
            · exact Or.inr rfl
        emitted_consec := fun k hk ↦ by
          simp only [List.append_nil, List.length_append, List.length_singleton] at hk ⊢
          by_cases hkd : k < doneE.length
          · rw [List.getElem_append_left hkd]
            have hpre_a : InPrefix acc.bfs acc.p doneE[k] :=
              (hF.inPrefix_iff _).mpr (Or.inr (Or.inl (List.getElem_mem hkd)))
            rcases hpred_old1 _ hpre_a with ⟨hp_eq, _, hb_eq⟩
            have hc := hF.emitted_consec k (by simpa using hkd)
            simp only [List.append_nil] at hc
            exact ⟨hb_eq.trans hc.1, hp_eq.trans hc.2⟩
          · have hke : k = doneE.length := by omega
            subst hke
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            have hp_eq' : acc.p = st.p + doneE.length := by simpa using hF.p_eq
            exact ⟨hp_eq' ▸ hq_bi1, hq_pred1⟩
        succ_node_eq := by simpa [hF.succ_node_eq] using hsucc_n1
        parentsVisited_eq := hpv1.trans hF.parentsVisited_eq
        fastPathSkips_eq := hfps1.trans hF.fastPathSkips_eq
        doneX_scanned := fun _ h ↦ by simp at h
        nl_scanned := hnl1
        excl_false := hexcl1 }
    exact ih (doneE ++ [q]) acc1 (by simpa [List.append_assoc] using hcat) hF1

/-- Phase 2 fold of `incProcessParent`: emit newly promoted children `extra = thisLevel[node]`
with `changelvl = true`. -/
private theorem incProcessParent_fold2 [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {node : V} {E extra : List V}
    {st : IncLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hcur_ge : start₀ ≤ curIdx) (hcur_le : curIdx ≤ end₀)
    (hp_ge : end₀ + 1 ≤ st.p)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (hE_mem : ∀ w, w ∈ E ↔ ¬ InPrefix st.bfs st.p w ∧ S₀.pred w = some node)
    (hextra_eq : extra = (st.thisLevel.lookup node).getD [])
    (hextra_nd : extra.Nodup)
    (hextra_disj : ∀ pz ∈ extra, S₀.pred pz ≠ some node ∧ ¬ InPrefix st.bfs st.p pz) :
    ∀ (doneX remX : List V) (acc : IncLoopState V),
      doneX ++ remX = extra →
      ParentFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx node E E doneX st acc →
      ParentFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx node E E extra st
        (remX.foldl (fun a q ↦ incEmitVertex A.adjSucc lvl node true q a) acc) := by
  intro doneX remX
  induction remX generalizing doneX with
  | nil => intro acc hcat hF; rw [List.append_nil] at hcat; subst doneX; exact hF
  | cons q qs ih =>
    intro acc hcat hF
    simp only [List.foldl_cons]
    have hnode_acc : acc.bfs.bfsRevInt[curIdx]? = some node :=
      (hF.revInt_lt curIdx (by omega)).trans hnode
    have hq_ex : q ∈ extra := hcat ▸ (by simp)
    have htl_lu : ∃ qs₀, acc.thisLevel.lookup node = some qs₀ ∧ q ∈ qs₀ := by
      rw [hF.thisLevel_eq]
      cases hlu : st.thisLevel.lookup node with
      | none => simp [hextra_eq, hlu] at hq_ex
      | some qs₀ => exact ⟨qs₀, rfl, by simpa [hextra_eq, hlu] using hq_ex⟩
    rcases htl_lu with ⟨qs₀, hqs₀, hq_qs₀⟩
    rcases (hF.base.thisLevel_bucket_spec node qs₀ hqs₀).2 q hq_qs₀ with
      ⟨hq_dist, hq_opt, hq_ne_p, hq_mon, hq_excl, hq_sub_or⟩
    have hq_not_pre0 : ¬ InPrefix st.bfs st.p q := (hextra_disj q hq_ex).2
    have hq_not_E : q ∉ E := fun h ↦ hq_ne_p ((hE_mem q).mp h).2
    have hq_not_doneX : q ∉ doneX := by
      have hnd : (doneX ++ q :: qs).Nodup := hcat.symm ▸ hextra_nd
      exact fun hmem ↦ (List.nodup_append.mp hnd).2.2 q hmem q (by simp) rfl
    have hq_not_pre : ¬ InPrefix acc.bfs acc.p q := by
      rw [hF.inPrefix_iff]; simp [hq_not_pre0, hq_not_E, hq_not_doneX]
    have hprev_scan : ∀ pz, InMapBucket acc.thisLevel node pz →
        InPrefix acc.bfs acc.p pz → pz ∈ acc.work.scannedVertices := by
      intro pz ⟨qs', hqs', hpz⟩ hpre
      rw [hF.thisLevel_eq] at hqs'
      have hpz_ex : pz ∈ extra := by simp [hextra_eq, hqs', hpz]
      rcases hextra_disj pz hpz_ex with ⟨hne_p, hnot0⟩
      rw [hF.inPrefix_iff] at hpre
      rcases hpre with h0 | hE' | hdx
      · exact (hnot0 h0).elim
      · exact (hne_p ((hE_mem pz).mp hE').2).elim
      · exact hF.doneX_scanned pz hdx
    have hstep := incEmitVertex_preserves hS₀ hlx hF.base hcur_ge hcur_le hnode_acc hq_not_pre
      hq_dist hq_opt (Or.inr ⟨rfl, hq_ne_p, hq_mon, hq_excl, hq_sub_or⟩) hprev_scan
      hF.nl_scanned hF.excl_false
    rcases hstep with ⟨hI1, hp1, htl1, hbl1, hrev_self, hrev_lt1, hpred_old1, hq_pred1, _,
      hq_bi1, hsucc_n1, hpv1, hfps1, hsc1, hnl1, _, hexcl1⟩
    set acc1 := incEmitVertex A.adjSucc lvl node true q acc
    have hF1 : ParentFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx node E E
        (doneX ++ [q]) st acc1 :=
      { base := hI1
        p_eq := by rw [hp1, hF.p_eq]; simp; omega
        thisLevel_eq := htl1.trans hF.thisLevel_eq
        bfsLevel_eq := hbl1.trans hF.bfsLevel_eq
        revInt_lt := fun i hi ↦
          (hrev_lt1 i (by rw [hF.p_eq]; omega)).trans (hF.revInt_lt i hi)
        pred_old := fun v hv ↦ by
          have hv_acc : InPrefix acc.bfs acc.p v := (hF.inPrefix_iff v).mpr (Or.inl hv)
          rcases hpred_old1 v hv_acc with ⟨h1, h2, h3⟩
          rcases hF.pred_old v hv with ⟨h1', h2', h3'⟩
          exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
        inPrefix_iff := fun v ↦ by
          rw [hp1]
          have hpre' : InPrefix acc1.bfs (acc.p + 1) v ↔ InPrefix acc.bfs acc.p v ∨ v = q := by
            constructor
            · rintro ⟨i, hi, hget⟩
              by_cases hip : i < acc.p
              · exact Or.inl ⟨i, hip, (hrev_lt1 i hip).symm.trans hget⟩
              · have hie : i = acc.p := by omega
                subst hie; exact Or.inr (Option.some.inj (hget.symm.trans hrev_self))
            · rintro (⟨i, hi, hget⟩ | rfl)
              · exact ⟨i, by omega, (hrev_lt1 i hi).trans hget⟩
              · exact ⟨acc.p, by omega, hrev_self⟩
          rw [hpre', hF.inPrefix_iff]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h0 | hE' | hdx) | rfl)
            · exact Or.inl h0
            · exact Or.inr (Or.inl hE')
            · exact Or.inr (Or.inr (Or.inl hdx))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (h0 | hE' | hdx | rfl)
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr (Or.inl hE'))
            · exact Or.inl (Or.inr (Or.inr hdx))
            · exact Or.inr rfl
        emitted_consec := fun k hk ↦ by
          have hk' : k < ((E ++ doneX) ++ [q]).length := by simpa [List.append_assoc] using hk
          have heq_el : (E ++ (doneX ++ [q]))[k] = ((E ++ doneX) ++ [q])[k]'hk' := by
            simp [List.append_assoc]
          rw [heq_el]
          by_cases hkd : k < (E ++ doneX).length
          · rw [List.getElem_append_left hkd]
            have hmem : (E ++ doneX)[k] ∈ E ++ doneX := List.getElem_mem hkd
            have hpre_a : InPrefix acc.bfs acc.p (E ++ doneX)[k] := by
              rw [hF.inPrefix_iff]
              rcases List.mem_append.mp hmem with h1 | h2
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr h2)
            rcases hpred_old1 _ hpre_a with ⟨hp_eq, _, hb_eq⟩
            have hc := hF.emitted_consec k hkd
            exact ⟨hb_eq.trans hc.1, hp_eq.trans hc.2⟩
          · have hke : k = (E ++ doneX).length := by
              simp only [List.length_append, List.length_singleton] at hk' hkd ⊢; omega
            subst hke
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            have hp_eq' : acc.p = st.p + (E ++ doneX).length := by
              rw [hF.p_eq, List.length_append]; omega
            exact ⟨hp_eq' ▸ hq_bi1, hq_pred1⟩
        succ_node_eq := by
          rw [show E ++ (doneX ++ [q]) = (E ++ doneX) ++ [q] by rw [List.append_assoc]]
          simpa [hF.succ_node_eq] using hsucc_n1
        parentsVisited_eq := hpv1.trans hF.parentsVisited_eq
        fastPathSkips_eq := hfps1.trans hF.fastPathSkips_eq
        doneX_scanned := fun a ha ↦ by
          rw [hsc1]; simp only [Bool.true_or, ↓reduceIte, List.mem_append, List.mem_singleton]
          rcases List.mem_append.mp ha with ha0 | haq
          · exact Or.inl (hF.doneX_scanned a ha0)
          · exact Or.inr (List.mem_singleton.mp haq)
        nl_scanned := hnl1
        excl_false := hexcl1 }
    exact ih (doneX ++ [q]) acc1 (by simpa [List.append_assoc] using hcat) hF1

/-- Processing a single parent `curIdx ≤ end₀` via `incProcessParent` advances `SweepInv` from
`curIdx` to `curIdx + 1`. -/
theorem incProcessParent_preserves [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hSw : SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_le : curIdx ≤ end₀) :
    let st' := incProcessParent A.adjSucc lvl curIdx st
    SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ (curIdx + 1) st' ∧
    st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
    st.p ≤ st'.p ∧
    (∀ i < st.p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) ∧
    st'.thisLevel = st.thisLevel ∧
    st'.work.parentsVisited = st.work.parentsVisited + 1 := by
  let G' := addEdge G x y
  have hI := hSw.base
  have hcur_ge : start₀ ≤ curIdx := hI.range_valid.1
  have hcur_len : curIdx < st.bfs.bfsRevInt.length := by
    have := hI.p_ge; have := hI.p_le_revLen; omega
  set node := st.bfs.bfsRevInt[curIdx]
  have hnode : st.bfs.bfsRevInt[curIdx]? = some node := List.getElem?_eq_getElem hcur_len
  have hnode_bi : st.bfs.bfsInt node = some curIdx :=
    hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode
  have hnode_not_lt : ¬ ∃ iu < curIdx, iu < end₀ + 1 ∧ st.bfs.bfsRevInt[iu]? = some node := by
    rintro ⟨iu, hlt, _, hget⟩
    have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
      (by have := hI.p_ge; omega) (hget.trans hnode.symm)
    omega
  rcases hSw.succ_untouched node hnode_not_lt with ⟨hE_nd, hE_mem, hE_ch⟩
  set E := st.bfs.succ node
  dsimp only
  rw [incProcessParent_of_getElem?_some _ _ _ _ hnode]
  dsimp only
  split_ifs with hfp
  · have htl_isNone : (st.thisLevel.lookup node).isNone = true :=
      (Bool.and_eq_true _ _).mp hfp |>.1
    have htl_none : st.thisLevel.lookup node = none := Option.isNone_iff_eq_none.mp htl_isNone
    have hE_b := (Bool.and_eq_true _ _).mp hfp |>.2
    have hE_cond : match st.bfs.succ node with
        | [] => True
        | c₀ :: _ => st.bfs.bfsInt c₀ = some st.p := by
      cases hE_eq : st.bfs.succ node with
      | nil => trivial
      | cons c₀ rest =>
        rw [hE_eq] at hE_b
        exact beq_iff_eq.mp hE_b
    exact ⟨incProcessParent_fastPath_preserves hS₀ hSw hcur_le hnode htl_none hE_cond,
      rfl, by simp, fun _ _ ↦ rfl, rfl, rfl⟩
  · set st0 : IncLoopState V :=
      { st with work := { st.work with parentsVisited := st.work.parentsVisited + 1 } }
    set extra := (st.thisLevel.lookup node).getD []
    have hextra_nd : extra.Nodup := by
      cases hlu : st.thisLevel.lookup node with
      | none => simp [extra, hlu]
      | some qs =>
        simpa [extra, hlu] using (hI.thisLevel_bucket_spec node qs hlu).1
    have hextra_disj : ∀ q ∈ extra, S₀.pred q ≠ some node ∧ ¬ InPrefix st.bfs st.p q := by
      intro q hq
      cases hlu : st.thisLevel.lookup node with
      | none => simp [extra, hlu] at hq
      | some qs =>
        have hqqs : q ∈ qs := by simpa [extra, hlu] using hq
        rcases (hI.thisLevel_bucket_spec node qs hlu).2 q hqqs with ⟨h1, h2, h3, _, _, _⟩
        refine ⟨h3, fun ⟨iq, hiq, hq_get⟩ ↦ ?_⟩
        by_cases hiq_end : iq < end₀ + 1
        · rcases (hI.prefix_dist_lt q).mp ⟨iq, hiq_end, hq_get⟩ with ⟨d, hdlt, hdd⟩
          rw [h1] at hdd; have : lvl = d := Nat.cast_injective hdd; omega
        · rcases hSw.prefix_cur_lt iq q (by omega) hiq hq_get with
            ⟨u, pu_idx, hpu, hbiu, _, hpu_lt⟩
          have hadj : G'.Adj u q := (hI.pred_prefix_spec q u ⟨iq, hiq, hq_get⟩ hpu).1
          have hu_pre : InPrefix st.bfs (end₀ + 1) u :=
            (hI.pred_prefix_spec q u ⟨iq, hiq, hq_get⟩ hpu).2.1
          rcases h2.2.2 u hu_pre hadj with ⟨in_, iu', hin, hiu', hle⟩
          rw [hnode_bi] at hin; rw [hbiu] at hiu'
          have := Option.some.inj hin; have := Option.some.inj hiu'; omega
    have hinit : ParentFoldInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx node E [] []
        st st0 :=
      { base :=
          { lvl_ge := hI.lvl_ge, range_valid := hI.range_valid, p_ge := hI.p_ge,
            p_le_revLen := hI.p_le_revLen, revLen_eq := hI.revLen_eq, numDisc_eq := hI.numDisc_eq,
            prefix_nodup := hI.prefix_nodup, revInt_zero := hI.revInt_zero,
            bfsInt_prefix := hI.bfsInt_prefix, prefix_dist_lt := hI.prefix_dist_lt,
            prefix_cur_lvl := hI.prefix_cur_lvl, level_prefix := hI.level_prefix,
            level_root := hI.level_root, pred_root := hI.pred_root,
            pred_prefix_spec := hI.pred_prefix_spec, pred_prefix_isSome := hI.pred_prefix_isSome,
            bfsLevel_len_ge := hI.bfsLevel_len_ge, bfsLevel_zero := hI.bfsLevel_zero,
            bfsLevel_strictMono := hI.bfsLevel_strictMono, bfsLevel_prev := hI.bfsLevel_prev,
            start₀_eq := hI.start₀_eq, level_block_prev := hI.level_block_prev,
            opt_parent_prefix := hI.opt_parent_prefix,
            parent_mono_prefix := hI.parent_mono_prefix,
            done_parents_complete := hI.done_parents_complete, succ_done := hI.succ_done,
            succ_after := hI.succ_after, unfin_level := hI.unfin_level,
            unfin_pred := hI.unfin_pred, unfin_bfsInt := hI.unfin_bfsInt,
            revInt_suffix := hI.revInt_suffix, thisLevel_dom_lvl := hI.thisLevel_dom_lvl,
            thisLevel_bucket_spec := hI.thisLevel_bucket_spec,
            thisLevel_complete := hI.thisLevel_complete,
            nextLevel_nonempty_iff := hI.nextLevel_nonempty_iff,
            nextLevel_has_dist_succ := hI.nextLevel_has_dist_succ,
            nextLevel_dom_cur := hI.nextLevel_dom_cur,
            nextLevel_bucket_spec := hI.nextLevel_bucket_spec,
            nextLevel_covered := hI.nextLevel_covered,
            monitor_unfin_spec := hI.monitor_unfin_spec,
            monitor_rem_complete := hI.monitor_rem_complete,
            exclude_sound := hI.exclude_sound, unscanned_order := hI.unscanned_order,
            scanned_nodup := hI.scanned_nodup, scanned_in_prefix := hI.scanned_in_prefix,
            scanned_in_subtree := hI.scanned_in_subtree, edgesScanned_eq := hI.edgesScanned_eq,
            fastPathSkips_le := by
              change st.work.fastPathSkips ≤ st.work.parentsVisited + 1
              have := hI.fastPathSkips_le; omega
            verticesEmitted_le := hI.verticesEmitted_le }
        p_eq := by simp [st0]
        thisLevel_eq := rfl
        bfsLevel_eq := rfl
        revInt_lt := fun _ _ ↦ rfl
        pred_old := fun _ _ ↦ ⟨rfl, rfl, rfl⟩
        inPrefix_iff := fun v ↦ by simp [st0]
        emitted_consec := fun k hk ↦ by simp at hk
        succ_node_eq := by simp [st0, E]
        parentsVisited_eq := rfl
        fastPathSkips_eq := rfl
        doneX_scanned := fun _ h ↦ by simp at h
        nl_scanned := hSw.nextLevel_keys_scanned
        excl_false := hSw.prefix_excl_false }
    have hst1 := incProcessParent_fold1 hS₀ hlx hcur_ge hcur_le hI.p_ge hnode hE_nd hE_mem hE_ch
      rfl hextra_disj [] E st0 (by simp) hinit
    set st1 := E.foldl (fun acc q ↦ incEmitVertex A.adjSucc lvl node false q acc) st0
    have hFfin := incProcessParent_fold2 hS₀ hlx hcur_ge hcur_le hI.p_ge hnode hE_mem
      (show extra = (st.thisLevel.lookup node).getD [] from rfl)
      hextra_nd hextra_disj [] extra st1 (by simp) hst1
    set stF := extra.foldl (fun acc q ↦ incEmitVertex A.adjSucc lvl node true q acc) st1
    have hIF := hFfin.base
    have hnode_F : stF.bfs.bfsRevInt[curIdx]? = some node :=
      (hFfin.revInt_lt curIdx (by have := hI.p_ge; omega)).trans hnode
    have hno_old := no_old_child_of_cur hSw hcur_le hnode
    have hI_next : IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ (curIdx + 1) stF :=
      { lvl_ge := hIF.lvl_ge
        range_valid := ⟨by omega, by omega⟩
        p_ge := hIF.p_ge
        p_le_revLen := hIF.p_le_revLen
        revLen_eq := hIF.revLen_eq
        numDisc_eq := hIF.numDisc_eq
        prefix_nodup := hIF.prefix_nodup
        revInt_zero := hIF.revInt_zero
        bfsInt_prefix := hIF.bfsInt_prefix
        prefix_dist_lt := hIF.prefix_dist_lt
        prefix_cur_lvl := fun i v h1 h2 h3 ↦ by
          rcases hIF.prefix_cur_lvl i v h1 h2 h3 with ⟨a, b, u, pu, c, d, e, f⟩
          exact ⟨a, b, u, pu, c, d, e, by omega⟩
        level_prefix := hIF.level_prefix
        level_root := hIF.level_root
        pred_root := hIF.pred_root
        pred_prefix_spec := hIF.pred_prefix_spec
        pred_prefix_isSome := hIF.pred_prefix_isSome
        bfsLevel_len_ge := hIF.bfsLevel_len_ge
        bfsLevel_zero := hIF.bfsLevel_zero
        bfsLevel_strictMono := hIF.bfsLevel_strictMono
        bfsLevel_prev := hIF.bfsLevel_prev
        start₀_eq := hIF.start₀_eq
        level_block_prev := hIF.level_block_prev
        opt_parent_prefix := hIF.opt_parent_prefix
        parent_mono_prefix := hIF.parent_mono_prefix
        done_parents_complete := fun u iu v hiu hu hd hopt ↦ by
          by_cases hlt : iu < curIdx
          · exact hIF.done_parents_complete u iu v hlt hu hd hopt
          · have hie : iu = curIdx := by omega
            subst iu
            have hun : u = node := Option.some.inj (hu.symm.trans hnode_F)
            subst u
            by_cases hp0 : S₀.pred v = some node
            · by_cases hv0 : InPrefix st.bfs st.p v
              · exact (hFfin.inPrefix_iff v).mpr (Or.inl hv0)
              · exact (hFfin.inPrefix_iff v).mpr (Or.inr (Or.inl ((hE_mem v).mpr ⟨hv0, hp0⟩)))
            · rcases hIF.thisLevel_complete node curIdx v le_rfl hcur_le hnode_F hd hopt hp0 with
                ⟨qs, hqs, hvqs⟩
              rw [hFfin.thisLevel_eq] at hqs
              have hv_ex : v ∈ extra := by simp [extra, hqs, hvqs]
              exact (hFfin.inPrefix_iff v).mpr (Or.inr (Or.inr hv_ex))
        succ_done := fun u iu hiu hu ↦ by
          by_cases hlt : iu < curIdx
          · exact hIF.succ_done u iu hlt hu
          · have hie : iu = curIdx := by omega
            subst iu
            have hun : u = node := Option.some.inj (hu.symm.trans hnode_F)
            subst u
            rw [hFfin.succ_node_eq]
            refine ⟨List.nodup_append.mpr ⟨hE_nd, hextra_nd, fun a ha b hb hab ↦ ?_⟩,
              fun w ↦ ?_, isChain_of_consecutive fun k hk ↦ (hFfin.emitted_consec k hk).1⟩
            · exact (hextra_disj b hb).1 (hab ▸ ((hE_mem a).mp ha).2)
            · rw [List.mem_append, hFfin.inPrefix_iff]
              constructor
              · intro hw
                have hw' : w ∈ E ++ extra := List.mem_append.mpr hw
                rcases List.mem_iff_getElem.mp hw' with ⟨k, hk, rfl⟩
                exact ⟨Or.inr hw, (hFfin.emitted_consec k hk).2⟩
              · rintro ⟨hw0 | hwE | hwX, hpw⟩
                · rw [(hFfin.pred_old w hw0).1] at hpw
                  exact (hno_old w hw0 hpw).elim
                · exact Or.inl hwE
                · exact Or.inr hwX
        succ_after := fun u hnot ↦
          hIF.succ_after u (by rintro ⟨iu, h1, h2, h3⟩; exact hnot ⟨iu, by omega, h2, h3⟩)
        unfin_level := hIF.unfin_level
        unfin_pred := hIF.unfin_pred
        unfin_bfsInt := hIF.unfin_bfsInt
        revInt_suffix := hIF.revInt_suffix
        thisLevel_dom_lvl := hIF.thisLevel_dom_lvl
        thisLevel_bucket_spec := hIF.thisLevel_bucket_spec
        thisLevel_complete := fun u iu v h1 h2 h3 h4 h5 h6 ↦
          hIF.thisLevel_complete u iu v (by omega) h2 h3 h4 h5 h6
        nextLevel_nonempty_iff := hIF.nextLevel_nonempty_iff
        nextLevel_has_dist_succ := hIF.nextLevel_has_dist_succ
        nextLevel_dom_cur := hIF.nextLevel_dom_cur
        nextLevel_bucket_spec := hIF.nextLevel_bucket_spec
        nextLevel_covered := hIF.nextLevel_covered
        monitor_unfin_spec := fun z hz hmon ↦ by
          rcases hIF.monitor_unfin_spec z hz hmon with ⟨hex, hdisj⟩
          refine ⟨hex, ?_⟩
          rcases hdisj with ⟨hd, u, iu, h1, h2, h3, h4, h5, h6⟩ | h2
          · have hiu_ne : iu ≠ curIdx := by
              intro hie; subst iu
              have hun : u = node := Option.some.inj (h3.symm.trans hnode_F)
              subst u
              have hz0 : ¬ InPrefix st.bfs st.p z :=
                fun h ↦ hz ((hFfin.inPrefix_iff z).mpr (Or.inl h))
              exact hz ((hFfin.inPrefix_iff z).mpr (Or.inr (Or.inl ((hE_mem z).mpr ⟨hz0, h4⟩))))
            exact Or.inl ⟨hd, u, iu, by omega, h2, h3, h4, h5, h6⟩
          · exact Or.inr h2
        monitor_rem_complete := fun u iu v h1 h2 h3 h4 h5 h6 h7 h8 ↦
          hIF.monitor_rem_complete u iu v (by omega) h2 h3 h4 h5 h6 h7 h8
        exclude_sound := hIF.exclude_sound
        unscanned_order := hIF.unscanned_order
        scanned_nodup := hIF.scanned_nodup
        scanned_in_prefix := hIF.scanned_in_prefix
        scanned_in_subtree := hIF.scanned_in_subtree
        edgesScanned_eq := hIF.edgesScanned_eq
        fastPathSkips_le := hIF.fastPathSkips_le
        verticesEmitted_le := hIF.verticesEmitted_le }
    have hSw_next : SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ (curIdx + 1) stF :=
      { base := hI_next
        succ_untouched := fun u hnot ↦
          hIF.succ_after u (by rintro ⟨iu, h1, h2, h3⟩; exact hnot ⟨iu, by omega, h2, h3⟩)
        prefix_cur_lt := fun i v h1 h2 h3 ↦ by
          rcases hIF.prefix_cur_lvl i v h1 h2 h3 with ⟨_, _, u, pu, c, d, e, f⟩
          exact ⟨u, pu, c, d, e, by omega⟩
        nextLevel_keys_scanned := hFfin.nl_scanned
        prefix_excl_false := hFfin.excl_false }
    exact ⟨hSw_next, hFfin.bfsLevel_eq, by rw [hFfin.p_eq]; omega, hFfin.revInt_lt,
      hFfin.thisLevel_eq, hFfin.parentsVisited_eq⟩

/-- Sweeping `count` consecutive parent indices starting at `startIdx`
(`startIdx + count ≤ end₀ + 1`) advances `SweepInv` from `startIdx` to `startIdx + count`. -/
theorem incSweepParents_preserves [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ : ℕ}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx) :
    ∀ (count startIdx : ℕ) (st : IncLoopState V),
      SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ startIdx st →
      startIdx + count ≤ end₀ + 1 →
      let st' := incSweepParents A.adjSucc lvl count startIdx st
      SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ (startIdx + count) st' ∧
      st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
      st.p ≤ st'.p ∧
      (∀ i < st.p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) ∧
      st'.thisLevel = st.thisLevel ∧
      st'.work.parentsVisited = st.work.parentsVisited + count := by
  intro count
  induction count with
  | zero =>
    intro startIdx st hSw _
    rw [incSweepParents_zero, Nat.add_zero, Nat.add_zero]
    exact ⟨hSw, rfl, le_rfl, fun _ _ ↦ rfl, rfl, rfl⟩
  | succ m ih =>
    intro startIdx st hSw hle
    rw [incSweepParents_succ]
    rcases incProcessParent_preserves hS₀ hlx hSw (by omega) with
      ⟨hSw1, hbl1, hp1, hrev1, htl1, hpv1⟩
    rcases ih (startIdx + 1) _ hSw1 (by omega) with
      ⟨hSw2, hbl2, hp2, hrev2, htl2, hpv2⟩
    have hadd : startIdx + 1 + m = startIdx + (m + 1) := by omega
    refine ⟨hadd ▸ hSw2, hbl2.trans hbl1, le_trans hp1 hp2,
      fun i hi ↦ (hrev2 i (by omega)).trans (hrev1 i hi),
      htl2.trans htl1, by omega⟩

end ProcessParent

end Papers.arxiv_2604_12370
