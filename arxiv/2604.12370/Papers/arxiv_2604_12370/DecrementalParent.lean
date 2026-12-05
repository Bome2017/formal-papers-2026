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

public import Papers.arxiv_2604_12370.DecrementalSweep

/-!
# Decremental BFS Stage 2 Parent-Sweep Preservation

This file completes the Stage 2 parent-processing correctness proof for Algorithm 2
(`alg:dec-bfs-remove-edge`, `main.tex` lines 593–620): Fold 2 (`decEmitAdd`), single-parent
preservation (`decProcessParent_preserves`), and multi-parent sweep preservation
(`decSweepParents_preserves`).

## Main results

* `Papers.arxiv_2604_12370.decProcessParent_preserves`: processing one parent slot advances
  `DecSweepInv` from `curIdx` to `curIdx + 1`.
* `Papers.arxiv_2604_12370.decSweepParents_preserves`: sweeping `count` consecutive parent slots
  preserves `DecSweepInv` and increments `sweepParentsVisited` by `count`.
-/

namespace Papers.arxiv_2604_12370

public section

section DecParent

universe u
variable {V : Type u}

/-- Fold 2 (`extra.foldl (decEmitAdd lvl node) st1`) inside `decProcessParent`: processes every
candidate reattachment vertex `z ∈ addLevel[node]`, reparenting unplaced vertices under `node`
while preserving `DecSweepInv ... curIdx (curIdx + 1)` and `succ node` invariants. -/
private theorem decProcessParent_fold2 [DecidableEq V] {G : Digraph V} {r x y node : V}
    {S₀ : BFSState V} {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)}
    {lx lvl start₀ end₀ curIdx : ℕ} (hS₀ : ValidBFSState G r S₀)
    (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hPre_all : ∀ q, q ∈ pre.work.preScanVertices ↔ InSubtree S₀ y q)
    (hcur_lt : curIdx < end₀ + 1) :
    ∀ (extra : List V) (st : DecLoopState V),
      DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx (curIdx + 1) st →
      st.bfs.bfsRevInt[curIdx]? = some node →
      (∀ z ∈ extra, InMapBucket pre.addLevel node z) →
      (st.bfs.succ node).Nodup →
      (∀ w, w ∈ st.bfs.succ node ↔ InPrefix st.bfs st.p w ∧ st.bfs.pred w = some node) →
      (st.bfs.succ node).IsChain (fun a b ↦ ∃ ia ib,
        st.bfs.bfsInt a = some ia ∧ st.bfs.bfsInt b = some ib ∧ ia < ib) →
      (∀ w, st.bfs.pred w = some node → InPrefix st.bfs st.p w) →
      let st2 := extra.foldl (fun acc z ↦ decEmitAdd lvl node z acc) st
      DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx (curIdx + 1) st2 ∧
      st2.bfs.bfsRevInt[curIdx]? = some node ∧
      st2.bfs.bfsLevel = st.bfs.bfsLevel ∧
      st2.work.sweepParentsVisited = st.work.sweepParentsVisited ∧
      st.p ≤ st2.p ∧
      (st2.bfs.succ node).Nodup ∧
      (∀ w, w ∈ st2.bfs.succ node ↔ InPrefix st2.bfs st2.p w ∧ st2.bfs.pred w = some node) ∧
      (st2.bfs.succ node).IsChain (fun a b ↦ ∃ ia ib,
        st2.bfs.bfsInt a = some ia ∧ st2.bfs.bfsInt b = some ib ∧ ia < ib) ∧
      (∀ z ∈ extra, InPrefix st2.bfs st2.p z) ∧
      (∀ i < st.p, st2.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) := by
  intro extra
  induction extra with
  | nil =>
    intro st hI hnode _ hnd hmem hch _
    dsimp only [List.foldl]
    exact ⟨hI, hnode, rfl, rfl, le_rfl, hnd, hmem, hch, (fun _ h ↦ by cases h), fun _ _ ↦ rfl⟩
  | cons z extra ih =>
    intro st hI hnode hextra hnd hmem hch hno_unfin
    have hz_add : InMapBucket pre.addLevel node z := hextra z List.mem_cons_self
    rcases (hPre.addLevel_iff node z).mp hz_add with ⟨hz_vis, hz_adj, _, _⟩
    have hz_sub : InSubtree S₀ y z := (hPre_all z).mp hz_vis
    by_cases hexcl : st.exclude z = true
    · have hz_pre : InPrefix st.bfs st.p z := ((hI.exclude_iff z).mp hexcl).2
      have hstep : decEmitAdd lvl node z st = st := decEmitAdd_of_exclude_true lvl node z st hexcl
      rcases ih st hI hnode (fun w hw ↦ hextra w (List.mem_cons_of_mem z hw))
        hnd hmem hch hno_unfin with
        ⟨hI2, hnode2, hbl2, hpv2, hp2_ge, hnd2, hmem2, hch2, hex2, hrev2⟩
      simp only [List.foldl_cons, hstep]
      refine ⟨hI2, hnode2, hbl2, hpv2, hp2_ge, hnd2, hmem2, hch2, fun w hw ↦ ?_, hrev2⟩
      rcases List.mem_cons.mp hw with rfl | hwt
      · rcases hz_pre with ⟨i, hi, hget⟩
        exact ⟨i, by omega, (hrev2 i hi).trans hget⟩
      · exact hex2 w hwt
    · have hexcl_f : st.exclude z = false := Bool.eq_false_iff.mpr hexcl
      have hz_not : ¬ InPrefix st.bfs st.p z := fun h ↦ hexcl ((hI.exclude_iff z).mpr ⟨hz_sub, h⟩)
      have hz_S0_lvl : (S₀.level z).isSome = true := by
        have hG_adj : G.Adj node z := (delEdge_adj.mp hz_adj).1
        have hnode_S0 := hI.prefix_sub_S0 curIdx node (by have := hI.p_ge; omega) hnode
        exact (hS₀.reach_iff z).mpr (((hS₀.reach_iff node).mp hnode_S0).tail hG_adj)
      have hz_ne_r : z ≠ r := fun h ↦ hz_not ⟨0, by have := hI.p_ge; omega, h ▸ hI.revInt_zero⟩
      have hnz : node ≠ z := fun h ↦ hz_not ⟨curIdx, by have := hI.p_ge; omega, h ▸ hnode⟩
      have hp_lt : st.p < st.bfs.bfsRevInt.length := hI.p_lt_revLen_of_unfin hS₀ hz_S0_lvl hz_not
      have hdz : dist (delEdge G x y) r z = lvl :=
        dist_eq_lvl_of_curParent hI hcur_lt hnode hz_adj hz_not
      have hopt_z : IsOptParent (delEdge G x y) st.bfs (end₀ + 1) node z :=
        isOptParent_of_curParent hI hcur_lt hnode hz_adj hz_not
      have hnode_lvl : st.bfs.level node = some (lvl - 1) :=
        (hI.level_block_cur_parent curIdx node hcur_lt hnode).mpr ⟨hI.start_le_cur, by omega⟩
      have hz_pred_ne_node : st.bfs.pred z ≠ some node := fun h ↦ hz_not (hno_unfin z h)
      -- Any existing `oldp` of `z` is strictly untouched (`¬ ∃ iu < curIdx + 1, ...`).
      have holdp_untouched : ∀ oldp, st.bfs.pred z = some oldp →
          ¬ ∃ iu < curIdx + 1, st.bfs.bfsRevInt[iu]? = some oldp := by
        intro oldp holdp ⟨iu, hiu, hu_get⟩
        by_cases hiue : iu = curIdx
        · subst hiue; rw [hnode] at hu_get
          exact hz_pred_ne_node ((Option.some.inj hu_get).symm ▸ holdp)
        · have hiu_lt : iu < curIdx := by omega
          have hzy : z ≠ y := fun h ↦ by
            have := (hI.unfin_pred z hz_not).1 h; rw [holdp] at this; cases this
          have hS0p : S₀.pred z = some oldp := ((hI.unfin_pred z hz_not).2 hzy).symm.trans holdp
          have hadj_o : (delEdge G x y).Adj oldp z :=
            delEdge_adj.mpr ⟨(hS₀.invI1.pred_spec hS0p).1, fun ⟨_, h⟩ ↦ hzy h⟩
          rcases hopt_z.2.2 oldp ⟨iu, by omega, hu_get⟩ hadj_o with ⟨in1, io1, h1, h2, hle⟩
          rw [hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode] at h1
          rw [hI.bfsInt_prefix iu oldp (by have := hI.p_ge; omega) hu_get] at h2
          have := Option.some.inj h1; have := Option.some.inj h2; omega
      set st' := decEmitAdd lvl node z st
      have hst'_eq :
          st'.p = st.p + 1 ∧
          st'.bfs.pred = (fun u ↦ if u == z then some node else st.bfs.pred u) ∧
          st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
          st'.bfs.bfsRevInt = writeAt st.bfs.bfsRevInt st.p z ∧
          st'.bfs.bfsInt = (fun v ↦ if v == z then some st.p else st.bfs.bfsInt v) ∧
          st'.bfs.level = (fun v ↦ if v == z then some lvl else st.bfs.level v) ∧
          st'.addLevel = st.addLevel ∧
          st'.monitor = st.monitor ∧
          (∀ v, st'.exclude v = true ↔ v = z ∨ st.exclude v = true) ∧
          (∀ v, st'.unreachable v = true ↔ st.unreachable v = true ∧ v ≠ z) ∧
          st'.work = { st.work with sweepEmitted := st.work.sweepEmitted + 1 } ∧
          st'.bfs.succ node = st.bfs.succ node ++ [z] ∧
          (∀ u, u ≠ node → st'.bfs.succ u = match st.bfs.pred z with
            | none => st.bfs.succ u
            | some oldp => if u == oldp then (st.bfs.succ u).erase z else st.bfs.succ u) := by
        rw [show st' = _ from decEmitAdd_of_reparent lvl node z st hexcl_f hz_pred_ne_node]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun v ↦ by by_cases hvz : v = z <;> simp [hvz],
          fun v ↦ by by_cases hvz : v = z <;> simp [hvz], rfl, ?_,
          fun u hu ↦ by cases st.bfs.pred z <;> simp [hu]⟩
        cases hpz : st.bfs.pred z with
        | none => simp
        | some oldp =>
          have hno : node ≠ oldp := fun h ↦ hz_pred_ne_node (h ▸ hpz)
          simp [hno]
      rcases hst'_eq with ⟨hp', hpred', hbl', hrev', hbi', hlv', hal', hmon',
        hexcl', hunr', hwk', hsucc_node', hsucc_ne'⟩
      have hrevLen' : st'.bfs.bfsRevInt.length = st.bfs.bfsRevInt.length := by
        rw [hrev', writeAt_length _ z (by omega)]; omega
      have hrev_lt : ∀ i < st.p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]? := fun i hi ↦ by
        rw [hrev', writeAt_getElem?_of_lt _ z (by omega) hi]
      have hrev_self : st'.bfs.bfsRevInt[st.p]? = some z := by
        rw [hrev', writeAt_getElem?_self _ z (by omega)]
      have hpre_iff : ∀ v, InPrefix st'.bfs st'.p v ↔ InPrefix st.bfs st.p v ∨ v = z := by
        intro v; rw [hp']; constructor
        · rintro ⟨i, hi, hget⟩
          by_cases hilt : i < st.p
          · exact Or.inl ⟨i, hilt, by rwa [← hrev_lt i hilt]⟩
          · have hie : i = st.p := by omega
            subst hie; rw [hrev_self] at hget; exact Or.inr (Option.some.inj hget).symm
        · rintro (⟨i, hi, hget⟩ | rfl)
          · exact ⟨i, by omega, by rw [hrev_lt i hi]; exact hget⟩
          · exact ⟨st.p, by omega, hrev_self⟩
      have hpre_end_iff : ∀ v, InPrefix st'.bfs (end₀ + 1) v ↔ InPrefix st.bfs (end₀ + 1) v := by
        intro v; constructor <;> rintro ⟨i, hi, hget⟩
        · exact ⟨i, hi, by rwa [← hrev_lt i (by have := hI.p_ge; omega)]⟩
        · exact ⟨i, hi, by rw [hrev_lt i (by have := hI.p_ge; omega)]; exact hget⟩
      have hbi_of_ne : ∀ v, v ≠ z → st'.bfs.bfsInt v = st.bfs.bfsInt v := fun v hv ↦ by
        rw [hbi']; simp [hv]
      have hbi_z : st'.bfs.bfsInt z = some st.p := by rw [hbi']; simp
      have hlv_ne' : ∀ v, v ≠ z → st'.bfs.level v = st.bfs.level v := fun v hv ↦ by
        rw [hlv']; simp [hv]
      have hlv_z' : st'.bfs.level z = some lvl := by rw [hlv']; simp
      have hpred_ne' : ∀ v, v ≠ z → st'.bfs.pred v = st.bfs.pred v := fun v hv ↦ by
        rw [hpred']; simp [hv]
      have hpred_z' : st'.bfs.pred z = some node := by rw [hpred']; simp
      have hbi_prefix' : ∀ i v, i < st'.p → st'.bfs.bfsRevInt[i]? = some v →
          st'.bfs.bfsInt v = some i := by
        intro i v hi hget; rw [hp'] at hi
        by_cases hilt : i < st.p
        · rw [hrev_lt i hilt] at hget
          have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨i, hilt, hget⟩)
          rw [hbi_of_ne v hvz]; exact hI.bfsInt_prefix i v hilt hget
        · have hie : i = st.p := by omega
          subst hie; rw [hrev_self] at hget
          have hvz : v = z := (Option.some.inj hget).symm; subst hvz; exact hbi_z
      have hopt_congr : ∀ a b, IsOptParent (delEdge G x y) st'.bfs (end₀ + 1) a b ↔
          IsOptParent (delEdge G x y) st.bfs (end₀ + 1) a b := fun a b ↦
        isOptParent_congr (fun i hi ↦ hrev_lt i (by have := hI.p_ge; omega)) (fun v hv ↦ by
          rcases hv with ⟨i, hi, hget⟩
          have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨i, by have := hI.p_ge; omega, hget⟩)
          exact hbi_of_ne v hvz)
      have hI' : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx (curIdx + 1) st' :=
        { lvl_ge := hI.lvl_ge
          start_le_cur := hI.start_le_cur
          cur_le_maxP := hI.cur_le_maxP
          maxP_le_end := hI.maxP_le_end
          p_ge := by have := hI.p_ge; omega
          p_le_revLen := by omega
          revLen_eq := hrevLen'.trans hI.revLen_eq
          addLevel_eq := hal'.trans hI.addLevel_eq
          monitor_eq := hmon'.trans hI.monitor_eq
          prefix_nodup := fun i j hi hj heq ↦ by
            rw [hp'] at hi hj
            by_cases hi' : i < st.p <;> by_cases hj' : j < st.p
            · rw [hrev_lt i hi', hrev_lt j hj'] at heq; exact hI.prefix_nodup i j hi' hj' heq
            · have hje : j = st.p := by omega
              subst hje; rw [hrev_lt i hi', hrev_self] at heq; exact (hz_not ⟨i, hi', heq⟩).elim
            · have hie : i = st.p := by omega
              subst hie; rw [hrev_self, hrev_lt j hj'] at heq; exact (hz_not ⟨j, hj',
                heq.symm⟩).elim
            · omega
          prefix_sub_S0 := fun i v hi hget ↦ by
            rw [hp'] at hi
            by_cases hi' : i < st.p
            · rw [hrev_lt i hi'] at hget; exact hI.prefix_sub_S0 i v hi' hget
            · have hie : i = st.p := by omega
              subst hie; rw [hrev_self] at hget; exact Option.some.inj hget ▸ hz_S0_lvl
          revInt_zero := by rw [hrev_lt 0 (by have := hI.p_ge; omega)]; exact hI.revInt_zero
          bfsInt_prefix := hbi_prefix'
          prefix_dist_lt := fun v ↦ (hpre_end_iff v).trans (hI.prefix_dist_lt v)
          prefix_cur_lvl := fun i v hlo hi hget ↦ by
            rw [hp'] at hi
            by_cases hi' : i < st.p
            · rw [hrev_lt i hi'] at hget
              have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨i, hi', hget⟩)
              rcases hI.prefix_cur_lvl i v hlo hi' hget with ⟨hd, hl, u, iu, h1, h2, h3, h4⟩
              exact ⟨hd, (hlv_ne' v hvz).trans hl, u, iu, h1, h2,
                by rw [hrev_lt iu (by have := hI.p_ge; omega)]; exact h3,
                (hpred_ne' v hvz).trans h4⟩
            · have hie : i = st.p := by omega
              subst hie; rw [hrev_self] at hget
              have hvz : v = z := (Option.some.inj hget).symm; subst hvz
              exact ⟨hdz, hlv_z', node, curIdx, hI.start_le_cur, by omega,
                by rw [hrev_lt curIdx (by have := hI.p_ge; omega)]; exact hnode, hpred_z'⟩
          level_prefix := fun v d hv ↦ by
            rcases (hpre_iff v).mp hv with hpre | rfl
            · have hvz : v ≠ z := fun h ↦ hz_not (h ▸ hpre)
              rw [hlv_ne' v hvz]; exact hI.level_prefix v d hpre
            · rw [hlv_z', hdz]
              exact ⟨fun h ↦ by rw [Option.some.inj h], fun h ↦ by rw [Nat.cast_injective h]⟩
          level_root := (hlv_ne' r hz_ne_r.symm).trans hI.level_root
          pred_root := (hpred_ne' r hz_ne_r.symm).trans hI.pred_root
          pred_prefix_isSome := fun v hv hvne ↦ by
            rcases (hpre_iff v).mp hv with hpre | rfl
            · have hvz : v ≠ z := fun h ↦ hz_not (h ▸ hpre)
              rw [hpred_ne' v hvz]; exact hI.pred_prefix_isSome v hpre hvne
            · rw [hpred_z']; rfl
          pred_prefix_spec := fun v p hv hpv ↦ by
            rcases (hpre_iff v).mp hv with hpre | hvz
            · have hvz : v ≠ z := fun h ↦ hz_not (h ▸ hpre)
              rw [hpred_ne' v hvz] at hpv
              rcases hI.pred_prefix_spec v p hpre hpv with ⟨hadj, hppre, d, hdp, hdv⟩
              have hpz : p ≠ z := fun h ↦ hz_not (h ▸ hppre.mono hI.p_ge)
              exact ⟨hadj, (hpre_end_iff p).mpr hppre, d, (hlv_ne' p hpz).trans hdp,
                (hlv_ne' v hvz).trans hdv⟩
            · subst v
              rw [hpred_z'] at hpv
              have hpn : p = node := (Option.some.inj hpv).symm; subst p
              refine ⟨hz_adj, (hpre_end_iff node).mpr ⟨curIdx, hcur_lt, hnode⟩, lvl - 1,
                (hlv_ne' node hnz).trans hnode_lvl, ?_⟩
              have := hI.lvl_ge
              simpa [show lvl - 1 + 1 = lvl by omega] using hlv_z'
          order_pres := fun i j u v iu0 iv0 hi hj hu hv hu_not hS0_lvl hst_lvl hiu0 hiv0 hlt ↦ by
            rw [hp'] at hi hj
            by_cases hi' : i < st.p <;> by_cases hj' : j < st.p
            · rw [hrev_lt i hi'] at hu; rw [hrev_lt j hj'] at hv
              have huz : u ≠ z := fun h ↦ hz_not (h ▸ ⟨i, hi', hu⟩)
              have hvz : v ≠ z := fun h ↦ hz_not (h ▸ ⟨j, hj', hv⟩)
              rw [hlv_ne' u huz, hlv_ne' v hvz] at hst_lvl
              exact hI.order_pres i j u v iu0 iv0 hi' hj' hu hv hu_not hS0_lvl hst_lvl
                hiu0 hiv0 hlt
            · omega
            · exfalso
              have hie : i = st.p := by omega
              subst hie; rw [hrev_self] at hu
              have huz : u = z := (Option.some.inj hu).symm; subst u
              exact hu_not hz_sub
            · have hie : i = st.p := by omega
              have hje : j = st.p := by omega
              subst hie; subst hje
              rw [hu] at hv; have huv : u = v := Option.some.inj hv; subst u
              rw [hiu0] at hiv0; have := Option.some.inj hiv0; omega
          opt_parent_prefix := fun v p hv hpv ↦ by
            rw [hopt_congr p v]
            rcases (hpre_iff v).mp hv with hpre | hvz
            · have hvz : v ≠ z := fun h ↦ hz_not (h ▸ hpre)
              rw [hpred_ne' v hvz] at hpv
              exact hI.opt_parent_prefix v p hpre hpv
            · subst v; rw [hpred_z'] at hpv; exact (Option.some.inj hpv).symm ▸ hopt_z
          parent_mono_prefix := fun i j u v pu pv iu iv hij hj hu hv hpu hpv hiu hiv ↦ by
            rw [hp'] at hj
            by_cases hj' : j < st.p
            · rw [hrev_lt i (by omega)] at hu; rw [hrev_lt j hj'] at hv
              have hupre : InPrefix st.bfs st.p u := ⟨i, by omega, hu⟩
              have hvpre : InPrefix st.bfs st.p v := ⟨j, hj', hv⟩
              have huz : u ≠ z := fun h ↦ hz_not (h ▸ hupre)
              have hvz : v ≠ z := fun h ↦ hz_not (h ▸ hvpre)
              rw [hpred_ne' u huz] at hpu; rw [hpred_ne' v hvz] at hpv
              have hpuz : pu ≠ z := fun h ↦
                hz_not (h ▸ (hI.pred_prefix_spec u pu hupre hpu).2.1.mono hI.p_ge)
              have hpvz : pv ≠ z := fun h ↦
                hz_not (h ▸ (hI.pred_prefix_spec v pv hvpre hpv).2.1.mono hI.p_ge)
              rw [hbi_of_ne pu hpuz] at hiu; rw [hbi_of_ne pv hpvz] at hiv
              exact hI.parent_mono_prefix i j u v pu pv iu iv hij hj' hu hv hpu hpv hiu hiv
            · have hje : j = st.p := by omega
              subst hje; rw [hrev_lt i (by omega)] at hu; rw [hrev_self] at hv
              have hvz : v = z := (Option.some.inj hv).symm; subst v
              rw [hpred_z'] at hpv
              have hpvn : pv = node := (Option.some.inj hpv).symm; subst pv
              rw [hbi_of_ne node hnz,
                hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode] at hiv
              have hiv_eq : iv = curIdx := (Option.some.inj hiv).symm; subst hiv_eq
              have hupre : InPrefix st.bfs st.p u := ⟨i, by omega, hu⟩
              have huz : u ≠ z := fun h ↦ hz_not (h ▸ hupre)
              rw [hpred_ne' u huz] at hpu
              have hpuz : pu ≠ z := fun h ↦
                hz_not (h ▸ (hI.pred_prefix_spec u pu hupre hpu).2.1.mono hI.p_ge)
              rw [hbi_of_ne pu hpuz] at hiu
              by_cases hi_end : i < end₀ + 1
              · have := parent_idx_lt_start_of_lt_end hI hi_end hu hpu hiu
                have := hI.start_le_cur; omega
              · rcases hI.prefix_cur_lvl i u (by omega) (by omega) hu with
                  ⟨_, _, pu', ipu', _, hipu'_lt, hpu'_get, hpu'_eq⟩
                rw [hpu] at hpu'_eq
                have hpeq : pu = pu' := Option.some.inj hpu'_eq; subst hpeq
                rw [hI.bfsInt_prefix ipu' pu (by have := hI.p_ge; omega) hpu'_get] at hiu
                have : iu = ipu' := (Option.some.inj hiu).symm
                omega
          done_parents_complete := fun u iu v hiu hu hd hopt ↦ by
            rw [hrev_lt iu (by have := hI.p_ge; omega)] at hu
            rw [hopt_congr u v] at hopt
            exact (hpre_iff v).mpr (Or.inl (hI.done_parents_complete u iu v hiu hu hd hopt))
          bfsLevel_len_ge := hbl' ▸ hI.bfsLevel_len_ge
          bfsLevel_nonempty := hbl' ▸ hI.bfsLevel_nonempty
          bfsLevel_zero := hbl' ▸ hI.bfsLevel_zero
          bfsLevel_strictMono := hbl' ▸ hI.bfsLevel_strictMono
          start_eq_levelStart := by
            rw [hI.start_eq_levelStart]; exact levelStart_congr hbl'.symm (lvl - 1)
          level_block_prev := fun l hl hlt i hi hi_end ↦ by
            have hi' : i < st.bfs.bfsRevInt.length := hrevLen' ▸ hi
            have hget' : st'.bfs.bfsRevInt[i] = st.bfs.bfsRevInt[i]'hi' := Option.some.inj <| by
              rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi']
              exact hrev_lt i (by have := hI.p_ge; omega)
            have hne_z : st.bfs.bfsRevInt[i]'hi' ≠ z := fun h ↦
              hz_not ⟨i, by have := hI.p_ge; omega, by rw [List.getElem?_eq_getElem hi', h]⟩
            rw [hget', hlv_ne' _ hne_z, levelStart_congr hbl' l]
            simpa [hbl'] using hI.level_block_prev l (hbl' ▸ hl) hlt i hi' hi_end
          level_block_cur_parent := fun i v hi hget ↦ by
            rw [hrev_lt i (by have := hI.p_ge; omega)] at hget
            have hvz : v ≠ z := fun h ↦ hz_not ⟨i, by have := hI.p_ge; omega, h ▸ hget⟩
            rw [hlv_ne' v hvz]; exact hI.level_block_cur_parent i v hi hget
          exclude_iff := fun v ↦ by
            rw [hexcl', hI.exclude_iff, hpre_iff]
            constructor
            · rintro (rfl | ⟨hs, hp⟩)
              · exact ⟨hz_sub, Or.inr rfl⟩
              · exact ⟨hs, Or.inl hp⟩
            · rintro ⟨hs, hp | rfl⟩
              · exact Or.inr ⟨hs, hp⟩
              · exact Or.inl rfl
          unreachable_iff := fun v ↦ by rw [hunr', hI.unreachable_iff, hpre_iff]; tauto
          unfin_pred := fun v hnot ↦ by
            have hvz : v ≠ z := fun h ↦ hnot ((hpre_iff v).mpr (Or.inr h))
            have h := hI.unfin_pred v (fun h' ↦ hnot ((hpre_iff v).mpr (Or.inl h')))
            exact ⟨fun hvy ↦ (hpred_ne' v hvz).trans (h.1 hvy),
              fun hvy ↦ (hpred_ne' v hvz).trans (h.2 hvy)⟩
          unfin_level := fun v hnot ↦ by
            have hvz : v ≠ z := fun h ↦ hnot ((hpre_iff v).mpr (Or.inr h))
            rw [hlv_ne' v hvz]
            exact hI.unfin_level v (fun h ↦ hnot ((hpre_iff v).mpr (Or.inl h)))
          unfin_bfsInt := fun v hnot ↦ by
            have hvz : v ≠ z := fun h ↦ hnot ((hpre_iff v).mpr (Or.inr h))
            rw [hbi_of_ne v hvz]
            exact hI.unfin_bfsInt v (fun h ↦ hnot ((hpre_iff v).mpr (Or.inl h)))
          succ_done := fun u iu hiu hu ↦ by
            rw [hrev_lt iu (by have := hI.p_ge; omega)] at hu
            have hun : u ≠ node := fun h ↦ by
              have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
                (by have := hI.p_ge; omega) (hu.trans (h ▸ hnode).symm)
              omega
            have hsu : st'.bfs.succ u = st.bfs.succ u := by
              rw [hsucc_ne' u hun]
              cases hpz : st.bfs.pred z with
              | none => rfl
              | some oldp =>
                have huo : u ≠ oldp := fun h ↦ holdp_untouched oldp hpz ⟨iu, by omega, h ▸ hu⟩
                simp [huo]
            rcases hI.succ_done u iu hiu hu with ⟨hndu, hmemu, hchu⟩
            refine ⟨hsu ▸ hndu, fun w ↦ ?_, ?_⟩
            · rw [hsu, hmemu w, hpre_iff]
              constructor
              · intro ⟨h1, h2⟩
                have hwz : w ≠ z := fun h ↦ hz_not (h ▸ h1)
                exact ⟨Or.inl h1, (hpred_ne' w hwz).trans h2⟩
              · rintro ⟨h1 | hwz, h2⟩
                · have hwz : w ≠ z := fun h ↦ hz_not (h ▸ h1)
                  exact ⟨h1, (hpred_ne' w hwz).symm.trans h2⟩
                · subst w; rw [hpred_z'] at h2; exact (hun (Option.some.inj h2).symm).elim
            · rw [hsu]
              exact isChain_imp_of_mem hchu fun a ha b hb ⟨ia, ib, hia, hib, hlt⟩ ↦ by
                have haz : a ≠ z := fun h ↦ hz_not (h ▸ (hmemu a).mp ha |>.1)
                have hbz : b ≠ z := fun h ↦ hz_not (h ▸ (hmemu b).mp hb |>.1)
                exact ⟨ia, ib, (hbi_of_ne a haz).trans hia, (hbi_of_ne b hbz).trans hib, hlt⟩
          succ_untouched := fun u hnot ↦ by
            have hnot' : ¬ ∃ iu < curIdx + 1, st.bfs.bfsRevInt[iu]? = some u := fun ⟨iu, h1, h2⟩ ↦
              hnot ⟨iu, h1, by rw [hrev_lt iu (by have := hI.p_ge; omega)]; exact h2⟩
            have hun : u ≠ node := fun h ↦ hnot' ⟨curIdx, by omega, h ▸ hnode⟩
            rcases hI.succ_untouched u hnot' with ⟨hndu, hmemu, hchu⟩
            rw [hsucc_ne' u hun]
            cases hpz : st.bfs.pred z with
            | none =>
              refine ⟨hndu, fun w ↦ ?_, hchu⟩
              rw [hmemu w, hpre_iff]
              constructor
              · intro ⟨hn, hp⟩
                have hwz : w ≠ z := fun h ↦ by subst h; rw [hpz] at hp; cases hp
                exact ⟨fun h ↦ h.elim hn hwz, (hpred_ne' w hwz).trans hp⟩
              · intro ⟨hn, hp⟩
                have hwz : w ≠ z := fun h ↦ hn (Or.inr h)
                exact ⟨fun h ↦ hn (Or.inl h), (hpred_ne' w hwz).symm.trans hp⟩
            | some oldp =>
              by_cases huo : u = oldp
              · subst huo
                simp only [beq_self_eq_true, ↓reduceIte]
                refine ⟨hndu.erase z, fun w ↦ ?_, isChain_erase (fun _ _ _ ⟨i1, i2, h1, h2, hlt1⟩
                  ⟨i2', i3, h2', h3, hlt2⟩ ↦ by
                    rw [h2] at h2'; exact ⟨i1, i3, h1, h3, by have := Option.some.inj h2'; omega⟩)
                  z hchu⟩
                rw [hndu.mem_erase_iff, hmemu w, hpre_iff]
                constructor
                · intro ⟨hwz, hn, hp⟩
                  exact ⟨fun h ↦ h.elim hn hwz, (hpred_ne' w hwz).trans hp⟩
                · intro ⟨hn, hp⟩
                  have hwz : w ≠ z := fun h ↦ hn (Or.inr h)
                  exact ⟨hwz, fun h ↦ hn (Or.inl h), (hpred_ne' w hwz).symm.trans hp⟩
              · simp only [beq_iff_eq, huo, ↓reduceIte]
                refine ⟨hndu, fun w ↦ ?_, hchu⟩
                rw [hmemu w, hpre_iff]
                constructor
                · intro ⟨hn, hp⟩
                  have hwz : w ≠ z := fun h ↦ by
                    subst h; rw [hpz] at hp; exact huo (Option.some.inj hp).symm
                  exact ⟨fun h ↦ h.elim hn hwz, (hpred_ne' w hwz).trans hp⟩
                · intro ⟨hn, hp⟩
                  have hwz : w ≠ z := fun h ↦ hn (Or.inr h)
                  exact ⟨fun h ↦ hn (Or.inl h), (hpred_ne' w hwz).symm.trans hp⟩
          work_pre_eq := by rw [hwk']; exact hI.work_pre_eq
          emitted_le := by rw [hwk', hp']; dsimp only; have := hI.emitted_le; omega }
      have hnd' : (st'.bfs.succ node).Nodup := by
        rw [hsucc_node', List.nodup_append]
        refine ⟨hnd, List.nodup_singleton z, fun a ha b hb hab ↦ ?_⟩
        simp only [List.mem_singleton] at hb; subst b; subst a
        exact hz_not ((hmem z).mp ha).1
      have hmem' : ∀ w, w ∈ st'.bfs.succ node ↔
          InPrefix st'.bfs st'.p w ∧ st'.bfs.pred w = some node := by
        intro w
        rw [hsucc_node', List.mem_append, List.mem_singleton, hmem w, hpre_iff]
        constructor
        · rintro (⟨h1, h2⟩ | hwz)
          · have hwz : w ≠ z := fun h ↦ hz_not (h ▸ h1)
            exact ⟨Or.inl h1, (hpred_ne' w hwz).trans h2⟩
          · subst w; exact ⟨Or.inr rfl, hpred_z'⟩
        · rintro ⟨h1 | hwz, h2⟩
          · have hwz : w ≠ z := fun h ↦ hz_not (h ▸ h1)
            exact Or.inl ⟨h1, (hpred_ne' w hwz).symm.trans h2⟩
          · exact Or.inr hwz
      have hch' : (st'.bfs.succ node).IsChain (fun a b ↦ ∃ ia ib,
          st'.bfs.bfsInt a = some ia ∧ st'.bfs.bfsInt b = some ib ∧ ia < ib) := by
        rw [hsucc_node']
        refine isChain_append_singleton ?_ fun a ha ↦ ?_
        · exact isChain_imp_of_mem hch fun a ha b hb ⟨ia, ib, hia, hib, hlt⟩ ↦ by
            have haz : a ≠ z := fun h ↦ hz_not (h ▸ (hmem a).mp ha |>.1)
            have hbz : b ≠ z := fun h ↦ hz_not (h ▸ (hmem b).mp hb |>.1)
            exact ⟨ia, ib, (hbi_of_ne a haz).trans hia, (hbi_of_ne b hbz).trans hib, hlt⟩
        · rcases ((hmem a).mp ha).1 with ⟨ia, hia, hget_a⟩
          have haz : a ≠ z := fun h ↦ hz_not (h ▸ ⟨ia, hia, hget_a⟩)
          exact ⟨ia, st.p, (hbi_of_ne a haz).trans (hI.bfsInt_prefix ia a hia hget_a), hbi_z, hia⟩
      have hno_unfin' : ∀ w, st'.bfs.pred w = some node → InPrefix st'.bfs st'.p w := by
        intro w hpw
        by_cases hwz : w = z
        · subst w; exact (hpre_iff z).mpr (Or.inr rfl)
        · rw [hpred_ne' w hwz] at hpw
          exact (hpre_iff w).mpr (Or.inl (hno_unfin w hpw))
      have hnode' : st'.bfs.bfsRevInt[curIdx]? = some node := by
        rw [hrev_lt curIdx (by have := hI.p_ge; omega)]; exact hnode
      rcases ih st' hI' hnode' (fun w hw ↦ hextra w (List.mem_cons_of_mem z hw))
        hnd' hmem' hch' hno_unfin' with
        ⟨hI2, hnode2, hbl2, hpv2, hp2_ge, hnd2, hmem2, hch2, hex2, hrev2⟩
      simp only [List.foldl_cons]
      refine ⟨hI2, hnode2, hbl2.trans hbl', hpv2.trans (by rw [hwk']),
        le_trans (by omega) hp2_ge, hnd2, hmem2, hch2, fun w hw ↦ ?_,
        fun i hi ↦ (hrev2 i (by omega)).trans (hrev_lt i hi)⟩
      rcases List.mem_cons.mp hw with hwz | hwt
      · subst w
        exact ⟨st.p, Nat.lt_of_lt_of_le (by omega) hp2_ge,
          (hrev2 st.p (by omega)).trans hrev_self⟩
      · exact hex2 w hwt

/-- Processing one parent slot `curIdx` (`start₀ ≤ curIdx ≤ end₀`) advances `DecSweepInv` from
`(curIdx, curIdx)` to `(curIdx + 1, curIdx + 1)`. -/
theorem decProcessParent_preserves [DecidableEq V] {G : Digraph V} {r x y : V}
    {S₀ : BFSState V} {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)}
    {lx lvl start₀ end₀ curIdx : ℕ} {st : DecLoopState V}
    (hS₀ : ValidBFSState G r S₀)
    (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hPre_all : ∀ q, q ∈ pre.work.preScanVertices ↔ InSubtree S₀ y q)
    (hI : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx curIdx st)
    (hcur_lt : curIdx < end₀ + 1) :
    let st' := decProcessParent lvl curIdx st
    DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (curIdx + 1) (curIdx + 1) st' ∧
    st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
    st.p ≤ st'.p ∧
    st'.work.sweepParentsVisited = st.work.sweepParentsVisited + 1 ∧
    (∀ i < st.p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) := by
  have hcur_rev : curIdx < st.bfs.bfsRevInt.length := by
    have := hI.p_ge; have := hI.p_le_revLen; omega
  obtain ⟨node, hnode⟩ : ∃ node, st.bfs.bfsRevInt[curIdx]? = some node :=
    ⟨st.bfs.bfsRevInt[curIdx]'hcur_rev, List.getElem?_eq_getElem hcur_rev⟩
  have hnode_untouched : ¬ ∃ iu < curIdx, st.bfs.bfsRevInt[iu]? = some node := by
    rintro ⟨iu, hiu, hget⟩
    have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
      (by have := hI.p_ge; omega) (hget.trans hnode.symm)
    omega
  rcases hI.succ_untouched node hnode_untouched with ⟨hE_nd, hE_mem, hE_ch⟩
  let st0 : DecLoopState V :=
    { st with work := { st.work with sweepParentsVisited := st.work.sweepParentsVisited + 1 } }
  have hI0 := decSweepInv_enter_parent hI hcur_lt
  have hno_pre_node : ∀ w, InPrefix st0.bfs st0.p w → st0.bfs.pred w = some node → False := by
    intro w hw hpw
    rcases hI.pred_prefix_spec w node hw hpw with ⟨_, _, d, hdn, hdw⟩
    have hnlvl : st.bfs.level node = some (lvl - 1) :=
      (hI.level_block_cur_parent curIdx node hcur_lt hnode).mpr ⟨hI.start_le_cur, by omega⟩
    rw [hnlvl] at hdn
    have hd_eq : d = lvl - 1 := (Option.some.inj hdn).symm
    have hdw' : st.bfs.level w = some lvl := by
      have := hI.lvl_ge; simpa [hd_eq, show lvl - 1 + 1 = lvl by omega] using hdw
    have hwd : dist (delEdge G x y) r w = lvl := (hI.level_prefix w lvl hw).mp hdw'
    rcases hw with ⟨iw, hiw, hw_get⟩
    have hiw_ge := hI.idx_ge_of_dist_lvl hw_get hwd
    rcases hI.prefix_cur_lvl iw w hiw_ge hiw hw_get with ⟨_, _, u, iu, _, hiu_lt, hu_get, hpu⟩
    rw [hpw] at hpu
    have hun : u = node := (Option.some.inj hpu).symm
    have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
      (by have := hI.p_ge; omega) (hu_get.trans (hun ▸ hnode).symm)
    omega
  set st1 := (st0.bfs.succ node).foldl (fun acc z ↦ decEmitSucc lvl node z acc) st0
  rcases decProcessParent_fold1 hS₀ hPre hPre_all hcur_lt (st0.bfs.succ node) [] st0 hI0
    hnode rfl hE_nd hE_ch (fun w hw hpw ↦ (hno_pre_node w hw hpw).elim)
    (fun _ h ↦ by cases h) List.IsChain.nil (fun w hw ↦ (hE_mem w).mp hw) with
    ⟨hI1, hnode1, hbl1, hpred1, hsucc1, hpv1, hp1_ge, hmem1, hch1, hrev1⟩
  have hno_unfin1 : ∀ w, st1.bfs.pred w = some node → InPrefix st1.bfs st1.p w := by
    intro w hpw
    rw [hpred1] at hpw
    by_cases hw0 : InPrefix st0.bfs st0.p w
    · exact (hno_pre_node w hw0 hpw).elim
    · have hwE : w ∈ st1.bfs.succ node := by rw [hsucc1]; exact (hE_mem w).mpr ⟨hw0, hpw⟩
      exact ((hmem1 w).mp hwE).1
  let extra := (st1.addLevel.lookup node).getD []
  have hextra_in : ∀ z ∈ extra, InMapBucket pre.addLevel node z := by
    intro z hz
    dsimp only [extra] at hz
    rw [hI1.addLevel_eq] at hz
    cases hl : pre.addLevel.lookup node with
    | none => simp [hl] at hz
    | some qs => exact ⟨qs, hl, by simpa [hl] using hz⟩
  set st2 := extra.foldl (fun acc z ↦ decEmitAdd lvl node z acc) st1
  rcases decProcessParent_fold2 hS₀ hPre hPre_all hcur_lt extra st1 hI1 hnode1 hextra_in
    (hsucc1.symm ▸ hE_nd) hmem1 hch1 hno_unfin1 with
    ⟨hI2, hnode2, hbl2, hpv2, hp2_ge, hnd2, hmem2, hch2, hex2, hrev2⟩
  have hproc_eq : decProcessParent lvl curIdx st = st2 :=
    decProcessParent_of_getElem?_some lvl curIdx st hnode
  rw [hproc_eq]
  -- Prove `done_parents_complete` at `curIdx + 1`!
  have hdone2 : ∀ u iu v, iu < curIdx + 1 → st2.bfs.bfsRevInt[iu]? = some u →
      dist (delEdge G x y) r v = lvl →
      IsOptParent (delEdge G x y) st2.bfs (end₀ + 1) u v → InPrefix st2.bfs st2.p v := by
    intro u iu v hiu hu hdv hopt
    by_cases hiult : iu < curIdx
    · exact hI2.done_parents_complete u iu v hiult hu hdv hopt
    · have hiue : iu = curIdx := by omega
      subst iu
      rw [hnode2] at hu
      have hun : u = node := (Option.some.inj hu).symm; subst u
      by_cases hv_sub : InSubtree S₀ y v
      · have hv_ne : node ≠ v := by
          intro h; subst h
          have hnode_lvl : st2.bfs.level node = some (lvl - 1) :=
            (hI2.level_block_cur_parent curIdx node hcur_lt hnode2).mpr ⟨hI2.start_le_cur, by omega⟩
          have hndist := (hI2.level_prefix node (lvl - 1)
            ⟨curIdx, by have := hI2.p_ge; omega, hnode2⟩).mp hnode_lvl
          rw [hdv] at hndist
          have := Nat.cast_injective hndist; have := hI2.lvl_ge; omega
        have hnode_S0 : (S₀.level node).isSome :=
          hI2.prefix_sub_S0 curIdx node (by have := hI2.p_ge; omega) hnode2
        have hbuck : InMapBucket pre.addLevel node v :=
          (hPre.addLevel_iff node v).mpr ⟨(hPre_all v).mpr hv_sub, hopt.1, hnode_S0, hv_ne⟩
        rcases hbuck with ⟨qs, hqs, hvqs⟩
        have hv_extra : v ∈ extra := by
          dsimp only [extra]; rw [hI1.addLevel_eq, hqs]; exact hvqs
        exact hex2 v hv_extra
      · -- `¬ InSubtree S₀ y v`: prove `S₀.pred v = some node`, so `v` was emitted in Fold 1!
        by_contra hv_not
        have hv_reach' : Relation.ReflTransGen (delEdge G x y).Adj r v :=
          dist_ne_top_iff.mp (by rw [hdv]; exact ENat.natCast_ne_top lvl)
        have hv_reachG : Relation.ReflTransGen G.Adj r v := by
          have hlift : ∀ {a b}, Relation.ReflTransGen (delEdge G x y).Adj a b →
              Relation.ReflTransGen G.Adj a b := fun h ↦ by
            induction h with
            | refl => exact .refl
            | @tail c d _ hcd ih => exact ih.tail (delEdge_adj.mp hcd).1
          exact hlift hv_reach'
        rcases Option.isSome_iff_exists.mp ((hS₀.reach_iff v).mpr hv_reachG) with ⟨dv, hdv0⟩
        have hdv_eq : dv = lvl := by
          have h1 := dist_delEdge_eq_of_not_inSubtree (x := x) hS₀ dv v hv_sub hdv0
          rw [hdv] at h1; exact (Nat.cast_injective h1).symm
        subst dv
        have hv_ne_r : v ≠ r := by
          intro h; subst h; rw [hS₀.invI1.level_root] at hdv0
          have := Option.some.inj hdv0; have := hI2.lvl_ge; omega
        rcases Option.isSome_iff_exists.mp
          (hS₀.invI1.pred_isSome_of_ne_root (by rw [hdv0]; rfl) hv_ne_r) with ⟨p₀, hp₀⟩
        rcases hS₀.invI1.pred_spec hp₀ with ⟨hG_p0v, dp0, hlp0, hlv'⟩
        rw [hdv0] at hlv'
        have hdp0 : dp0 = lvl - 1 := by have := Option.some.inj hlv'; have := hI2.lvl_ge; omega
        subst hdp0
        have hv_ne_y : v ≠ y := fun h ↦ hv_sub (h ▸ Relation.ReflTransGen.refl)
        have hp0_not_sub : ¬ InSubtree S₀ y p₀ := fun h ↦
          hv_sub (h.tail ((BFSState.treeDigraph_adj S₀ p₀ v).mpr hp₀))
        have hp0_adj' : (delEdge G x y).Adj p₀ v :=
          delEdge_adj.mpr ⟨hG_p0v, fun ⟨_, h⟩ ↦ hv_ne_y h⟩
        have hp0_dist' : dist (delEdge G x y) r p₀ = ((lvl - 1 : ℕ) : ℕ∞) :=
          dist_delEdge_eq_of_not_inSubtree (x := x) hS₀ (lvl - 1) p₀ hp0_not_sub hlp0
        rcases (hI2.prefix_dist_lt p₀).mpr ⟨lvl - 1, by have := hI2.lvl_ge; omega, hp0_dist'⟩ with
          ⟨ip0, hip0, hp0_get⟩
        rcases hopt.2.2 p₀ ⟨ip0, hip0, hp0_get⟩ hp0_adj' with ⟨in2, ip2, h1, h2, hle_cur_ip0⟩
        rw [hI2.bfsInt_prefix curIdx node (by have := hI2.p_ge; omega) hnode2] at h1
        rw [hI2.bfsInt_prefix ip0 p₀ (by have := hI2.p_ge; omega) hp0_get] at h2
        have hcur_le_ip0 : curIdx ≤ ip0 := by
          have := Option.some.inj h1; have := Option.some.inj h2; omega
        -- On the other hand, `S₀.bfsInt p₀ ≤ S₀.bfsInt node` by `hS₀.invI3`!
        have hnode_S0 : (S₀.level node).isSome :=
          hI2.prefix_sub_S0 curIdx node (by have := hI2.p_ge; omega) hnode2
        rcases Option.isSome_iff_exists.mp hnode_S0 with ⟨dnode, hdnode⟩
        have hdnode_eq : dnode = lvl - 1 := by
          have hnode_lvl : st2.bfs.level node = some (lvl - 1) :=
            (hI2.level_block_cur_parent curIdx node hcur_lt hnode2).mpr ⟨hI2.start_le_cur, by omega⟩
          have hnode_dist' := (hI2.level_prefix node (lvl - 1)
            ⟨curIdx, by have := hI2.p_ge; omega, hnode2⟩).mp hnode_lvl
          have hle1 : dist G r node ≤ ((lvl - 1 : ℕ) : ℕ∞) :=
            (dist_le_delEdge G r x y node).trans (le_of_eq hnode_dist')
          have hle2 : dist G r v ≤ dist G r node + 1 :=
            dist_le_dist_add_one (delEdge_adj.mp hopt.1).1
          rw [(hS₀.level_eq_some_iff_dist node dnode).mp hdnode] at hle1 hle2
          rw [(hS₀.level_eq_some_iff_dist v lvl).mp hdv0] at hle2
          have h1' : dnode ≤ lvl - 1 := Nat.cast_le.mp hle1
          have h2' : lvl ≤ dnode + 1 := by exact_mod_cast hle2
          have := hI2.lvl_ge; omega
        subst hdnode_eq
        rcases hS₀.invI3.parent_min_bfsInt hp₀ hnode_S0 (delEdge_adj.mp hopt.1).1 with
          ⟨ip0_0, in0_0, hip0_0, hin0_0, hle_p0_node⟩
        have hp0_eq_node : p₀ = node := by
          by_contra hne
          have hlt_0 : ip0_0 < in0_0 := by
            have hne_i : ip0_0 ≠ in0_0 := fun heq ↦ hne <| Option.some.inj <|
              ((hS₀.bfsInt_iff_revInt p₀ ip0_0).mp hip0_0).symm.trans
                (heq ▸ (hS₀.bfsInt_iff_revInt node in0_0).mp hin0_0)
            omega
          have hp0_lvl2 : st2.bfs.level p₀ = some (lvl - 1) :=
            (hI2.level_prefix p₀ (lvl - 1) ⟨ip0, by have := hI2.p_ge; omega, hp0_get⟩).mpr hp0_dist'
          have hnode_lvl2 : st2.bfs.level node = some (lvl - 1) :=
            (hI2.level_block_cur_parent curIdx node hcur_lt hnode2).mpr ⟨hI2.start_le_cur, by omega⟩
          have hip0_lt := hI2.order_pres ip0 curIdx p₀ node ip0_0 in0_0
            (by have := hI2.p_ge; omega) (by have := hI2.p_ge; omega) hp0_get hnode2 hp0_not_sub
            (hlp0.trans hdnode.symm) (hp0_lvl2.trans hnode_lvl2.symm) hip0_0 hin0_0 hlt_0
          omega
        subst hp0_eq_node
        have hv_not1 : ¬ InPrefix st1.bfs st1.p v := fun ⟨i, hi, hget⟩ ↦
          hv_not ⟨i, lt_of_lt_of_le hi hp2_ge, (hrev2 i hi).trans hget⟩
        have hv_pred1 : st1.bfs.pred v = some p₀ := ((hI1.unfin_pred v hv_not1).2 hv_ne_y).trans hp₀
        exact hv_not1 (hno_unfin1 v hv_pred1)
  have hp1_le : st.p ≤ st1.p := hp1_ge
  have hp2_le : st1.p ≤ st2.p := hp2_ge
  refine ⟨?_, hbl2.trans hbl1, le_trans hp1_le hp2_le, hpv2.trans hpv1,
    fun i hi ↦ (hrev2 i (lt_of_lt_of_le hi hp1_le)).trans (hrev1 i hi)⟩
  exact
    { lvl_ge := hI2.lvl_ge
      start_le_cur := by have := hI2.start_le_cur; omega
      cur_le_maxP := le_rfl
      maxP_le_end := hI2.maxP_le_end
      p_ge := hI2.p_ge
      p_le_revLen := hI2.p_le_revLen
      revLen_eq := hI2.revLen_eq
      addLevel_eq := hI2.addLevel_eq
      monitor_eq := hI2.monitor_eq
      prefix_nodup := hI2.prefix_nodup
      prefix_sub_S0 := hI2.prefix_sub_S0
      revInt_zero := hI2.revInt_zero
      bfsInt_prefix := hI2.bfsInt_prefix
      prefix_dist_lt := hI2.prefix_dist_lt
      prefix_cur_lvl := hI2.prefix_cur_lvl
      level_prefix := hI2.level_prefix
      level_root := hI2.level_root
      pred_root := hI2.pred_root
      pred_prefix_isSome := hI2.pred_prefix_isSome
      pred_prefix_spec := hI2.pred_prefix_spec
      order_pres := hI2.order_pres
      opt_parent_prefix := hI2.opt_parent_prefix
      parent_mono_prefix := hI2.parent_mono_prefix
      done_parents_complete := hdone2
      bfsLevel_len_ge := hI2.bfsLevel_len_ge
      bfsLevel_nonempty := hI2.bfsLevel_nonempty
      bfsLevel_zero := hI2.bfsLevel_zero
      bfsLevel_strictMono := hI2.bfsLevel_strictMono
      start_eq_levelStart := hI2.start_eq_levelStart
      level_block_prev := hI2.level_block_prev
      level_block_cur_parent := hI2.level_block_cur_parent
      exclude_iff := hI2.exclude_iff
      unreachable_iff := hI2.unreachable_iff
      unfin_pred := hI2.unfin_pred
      unfin_level := hI2.unfin_level
      unfin_bfsInt := hI2.unfin_bfsInt
      succ_done := fun u iu hiu hu ↦ by
        by_cases hiult : iu < curIdx
        · exact hI2.succ_done u iu hiult hu
        · have hiue : iu = curIdx := by omega
          subst iu; rw [hnode2] at hu
          have hun : u = node := (Option.some.inj hu).symm; subst u
          exact ⟨hnd2, hmem2, hch2⟩
      succ_untouched := hI2.succ_untouched
      work_pre_eq := hI2.work_pre_eq
      emitted_le := hI2.emitted_le }

/-- Sweeping `count` consecutive parent slots preserves `DecSweepInv` and increments
`sweepParentsVisited` by `count`. -/
theorem decSweepParents_preserves [DecidableEq V] {G : Digraph V} {r x y : V}
    {S₀ : BFSState V} {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)}
    {lx lvl start₀ end₀ : ℕ} (hS₀ : ValidBFSState G r S₀)
    (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hPre_all : ∀ q, q ∈ pre.work.preScanVertices ↔ InSubtree S₀ y q) :
    ∀ (count curIdx : ℕ) (st : DecLoopState V),
      DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ curIdx curIdx st →
      curIdx + count ≤ end₀ + 1 →
      let st' := decSweepParents lvl count curIdx st
      DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (curIdx + count) (curIdx + count) st' ∧
      st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
      st.p ≤ st'.p ∧
      st'.work.sweepParentsVisited = st.work.sweepParentsVisited + count ∧
      (∀ i < st.p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) := by
  intro count
  induction count with
  | zero =>
    intro curIdx st hI _
    rw [decSweepParents_zero, Nat.add_zero]
    exact ⟨hI, rfl, le_rfl, rfl, fun _ _ ↦ rfl⟩
  | succ count ih =>
    intro curIdx st hI hle
    rcases decProcessParent_preserves hS₀ hPre hPre_all hI (by omega) with
      ⟨hI1, hbl1, hp1, hpv1, hrev1⟩
    rcases ih (curIdx + 1) (decProcessParent lvl curIdx st) hI1 (by omega) with
      ⟨hI2, hbl2, hp2, hpv2, hrev2⟩
    have heq : curIdx + 1 + count = curIdx + (count + 1) := by omega
    rw [decSweepParents_succ]
    refine ⟨heq ▸ hI2, hbl2.trans hbl1, by omega, by omega,
      fun i hi ↦ (hrev2 i (by omega)).trans (hrev1 i hi)⟩

end DecParent

end

end Papers.arxiv_2604_12370
