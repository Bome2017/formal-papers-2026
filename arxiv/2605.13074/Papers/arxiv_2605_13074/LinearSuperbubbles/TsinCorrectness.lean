module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinStep
import Mathlib.Tactic.Linarith

/-!
# Correctness of Tsin's 3-Edge-Connected Components Algorithm

Proves the reverse-preorder inductive invariant for `tsinRun` (`TsinSpec.lean`) on any DFS spanning
tree `T : DFSTree U` of a 2-edge-connected loopless multigraph `U : MultiGraph`, establishing both
3-edge-connectivity soundness of every `dsuParent` edge (`tsinRun_dsuParent_props`) and exact
characterization of 3-edge-connected components (`tsinRoot_eq_iff_threeEdgeConn`).

## Main results

* `Papers.«arxiv-2605.13074».tsinRun_dsuParent_props`: ancestor monotonicity and 3-edge-connectivity
  soundness of every parent pointer produced by `tsinRun`.
* `Papers.«arxiv-2605.13074».tsinRoot_eq_iff_threeEdgeConn`: exactness of Tsin's 3-ECC
  decomposition (`tsinRoot (tsinRun L).dsuParent U.n x = tsinRoot ... y ↔ U.ThreeEdgeConn x y`).
-/

public section

namespace Papers.arxiv_2605_13074

/-! ### Main reverse-preorder step theorem -/

theorem tsinInv_step {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) {st : TsinState U} {k : ℕ}
    (hinv : TsinInv T st (k + 1)) {w : Fin U.n} (hw : T.tin w = k) :
    TsinInv T (tsinProcessVertex L st w) k := by
  classical
  set deg0 := U.cutDeg {w}
  set low1 := (L.upBack w).foldl (tsinUpBackStep T) (T.tin w)
  set res2 := (L.children w).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
  set deg2 := res2.1
  set low2 := res2.2.1
  set P2 := res2.2.2.1
  set par2 := res2.2.2.2
  set res3 := (L.inBack w).foldl (tsinInBackStep T st w) (deg2, P2, par2)
  set deg3 := res3.1
  set P3 := res3.2.1
  set par3 := res3.2.2
  set st' : TsinState U := tsinProcessVertex L st w
  have hst'_curDeg : st'.curDeg = Function.update st.curDeg w deg3 := rfl
  have hst'_lowpt : st'.lowpt = Function.update st.lowpt w low2 := rfl
  have hst'_tail : st'.tail = Function.update st.tail w P3 := rfl
  have hst'_par : st'.dsuParent = par3 := rfl
  have hs3 : Step3Inv L st w (L.children w) deg2 low2 P2 par2 := step3_fold h2 L hinv hw
  -- Build initial `Step4Inv` from `hs3`
  have hs4_init : Step4Inv L st w [] (L.inBack w) deg2 P2 par2 := by
    have hblock : step3Block T w (L.children w) P2 = T.cutBlock w P2 := by
      cases P2 <;> simp [step3Block_nil, step3Block_cons, DFSTree.cutBlock_nil,
        DFSTree.cutBlock_cons, childRegion_all L w]
    refine ⟨?_, by rw [← hblock]; exact hs3.deg_eq, fun _ h => by simp at h,
      hs3.par_lt_or_eq, hs3.par_threeEdgeConn, hs3.par_unprocessed, ?_, ?_⟩
    · rcases hs3.P_source with hnil | ⟨c, hc, hP2eq, _⟩
      · exact Or.inl hnil
      · have hc_set := (L.mem_children_iff w c).mp hc
        obtain ⟨_, _, hc_ne_r, htwc⟩ := child_mem_subtree hc_set
        exact Or.inr ⟨c, hc_set, hP2eq ▸ subChainOK_of_active
          (hinv.curDeg_ge_two c (by omega) hc_ne_r) (hinv.tail_ok c (by omega)),
          fun v hv => hP2eq ▸ hv,
          fun v hv => hinv.active_no_cut c (by omega) v (hP2eq ▸ hv)⟩
    · exact fun x hx => hs3.par_outside x (fun c hc => hx c ((L.mem_children_iff w c).mp hc))
    · exact fun c hc => hs3.par_inside c ((L.mem_children_iff w c).mpr hc)
  have hs4 : Step4Inv L st w (L.inBack w) [] deg3 P3 par3 := step4_fold h2 L hinv hw hs4_init
  -- 1. `low2 = T.lowSpec w`
  have hlow2_eq : low2 = T.lowSpec w := by
    by_cases hwr : w = T.root
    · subst hwr; have hle := hs3.low_le_tin; rw [T.tin_root] at hle; rw [T.lowSpec_root]; omega
    · apply le_antisymm
      · obtain ⟨e, he, heq⟩ := T.exists_outBackEdge_eq_lowSpec h2 hwr
        obtain ⟨hnt, hlo, hhi⟩ := (T.mem_outBackEdges_iff w e).mp he
        rw [← heq]
        by_cases hlow : T.loEp e = w
        · exact hs3.low_le_upBack e ((L.mem_upBack_iff w e).mpr
            ((T.mem_upBackSet w e).mpr ⟨hnt, hlow⟩))
        · obtain ⟨c, hc, hlo_c⟩ := T.exists_unique_child_subtree hlo hlow
          have htwc := (child_mem_subtree hc).2.2.2
          have hec : e ∈ T.outBackEdges c := (T.mem_outBackEdges_iff c e).mpr ⟨hnt, hlo_c, by omega⟩
          exact le_trans (hs3.low_le_children c ((L.mem_children_iff w c).mpr hc))
            (T.lowSpec_le_of_mem_outBackEdges hec)
      · rcases hs3.low_witness with hlow_eq | ⟨e₀, hnt0, hlo0, hhi0⟩
        · rw [hlow_eq]; exact T.lowSpec_le_tin w
        · by_cases hlt : low2 < T.tin w
          · rw [childRegion_all L w] at hlo0
            have he0 : e₀ ∈ T.outBackEdges w := (T.mem_outBackEdges_iff w e₀).mpr
              ⟨hnt0, hlo0, hhi0.symm ▸ hlt⟩
            exact hhi0 ▸ T.lowSpec_le_of_mem_outBackEdges he0
          · have := hs3.low_le_tin; have := T.lowSpec_le_tin w; omega
  -- 2. `deg3 = U.cutDeg (T.cutBlock w P3)`
  have hdeg3_eq : deg3 = U.cutDeg (T.cutBlock w P3) := by
    have := hs4.deg_eq; rw [pendingIn_eq] at this
    simp only [List.filter_nil, List.length_nil, Nat.mul_zero, Nat.add_zero] at this; exact this
  -- 3. `ChainOK T st w P3` and `ChainOK T st' w P3`
  have hP3_gt : ∀ v ∈ P3, T.tin w < T.tin v := by
    intro v hv
    rcases hs4.P_sub with hnil | ⟨c, hc, hsub, _, _⟩
    · rw [hnil] at hv; simp at hv
    · have hv_c := (T.mem_subtree_iff c v).mp (subChainOK_mem hsub v hv).1
      have htwc := (child_mem_subtree hc).2.2.2; rw [DFSTree.inSubtree_iff] at hv_c; omega
  have hP3_chain_st : ChainOK T st w P3 := by
    cases hP3 : P3 with
    | nil => trivial
    | cons v₁ rest =>
      rcases hs4.P_sub with hnil | ⟨c, hc, hsub, _, _⟩
      · rw [hP3] at hnil; cases hnil
      · rw [hP3] at hsub
        obtain ⟨hv1_c, hv1_deg, hv1_out_c, hv1_tail, hv1_ch⟩ := hsub
        obtain ⟨hcw, _, _, htwc⟩ := child_mem_subtree hc
        have hv1_w : v₁ ∈ T.subtree w := T.subtree_subset_of_mem hcw hv1_c
        have hv1_ne_w : v₁ ≠ w := fun h => by
          have := hP3_gt v₁ (hP3 ▸ List.mem_cons_self); rw [h] at this; exact Nat.lt_irrefl _ this
        have hv1_out_w : T.outBackEdges v₁ ⊆ T.outBackEdges w := by
          intro e he
          rcases outBackEdges_child_sub hc (hv1_out_c he) with hew | hein
          · exact hew
          · exfalso
            have hlo_v1 := ((T.mem_outBackEdges_iff v₁ e).mp he).2.1
            exact hs4.done_not_in e ((L.mem_inBack_iff w e).mpr hein) v₁
              (hP3 ▸ List.mem_cons_self) hlo_v1
        exact ⟨hv1_w, hv1_ne_w, hv1_deg, hv1_out_w, hv1_tail, hv1_ch⟩
  have hP3_chain : ChainOK T st' w P3 :=
    chainOK_congr hP3_chain_st (fun v hv => by
      have hne : v ≠ w := fun h => by
        have := hP3_gt v hv; rw [h] at this; exact Nat.lt_irrefl _ this
      exact ⟨by rw [hst'_curDeg, Function.update_of_ne hne],
        by rw [hst'_tail, Function.update_of_ne hne]⟩)
  -- 4. `2 ≤ deg3` when `w ≠ T.root`
  have hdeg3_ge2 : w ≠ T.root → 2 ≤ deg3 := by
    intro hwr
    rw [hdeg3_eq]
    cases hP3 : P3 with
    | nil =>
      simp only [DFSTree.cutBlock_nil]
      rw [U.cutDeg_subtree T w]; simp only [hwr, ↓reduceIte]
      have := (T.outBackEdges_nonempty_of_twoEdgeConn h2 hwr).card_pos; omega
    | cons v₁ rest =>
      rw [hP3] at hP3_chain
      obtain ⟨hv1_w, hv1_ne, _, hv1_out, _, _⟩ := hP3_chain
      simp only [DFSTree.cutBlock_cons]
      rw [U.cutDeg_sdiff_subtree T hv1_w hv1_ne hv1_out]; simp only [hwr, ↓reduceIte]; omega
  -- 5. Active witness at `w` (both `z = w` and `z ≠ w`, plus `P3` witness for `z ≠ w`)
  have hwitness_ne : ∀ z ∈ T.subtree w, z ≠ w → ∀ t_cut ≤ T.tin w, 2 ≤ (T.outBackEdges z).card →
      (∀ e ∈ T.outBackEdges z, T.tin (T.hiEp e) < t_cut) →
      (∀ e ∈ T.outBackEdges w, e ∉ T.outBackEdges z → t_cut ≤ T.tin (T.hiEp e)) →
      ∃ y ∈ P3, y ∈ T.subtree z ∧ T.outBackEdges y = T.outBackEdges z := by
    intro z hzw hzw_ne t_cut ht_le hcard h1 h2_sep
    obtain ⟨c, hc, hzc⟩ := T.exists_unique_child_subtree hzw hzw_ne
    obtain ⟨hcw, _, hc_ne_r, htwc⟩ := child_mem_subtree hc
    have hkc : k + 1 ≤ T.tin c := by omega
    have hsep_c : ∀ e ∈ T.outBackEdges c, e ∉ T.outBackEdges z → t_cut ≤ T.tin (T.hiEp e) := by
      intro e hec hnez
      rcases outBackEdges_child_sub hc hec with hew | hein
      · exact h2_sep e hew hnez
      · rw [((T.mem_inBackSet w e).mp hein).2]; exact ht_le
    obtain ⟨y, hy_act, hy_z, hy_out⟩ :=
      hinv.active_witness c hkc z hzc t_cut (by omega) hcard h1 hsep_c
    -- Show `P2 = tsinActive st c` via `step3_unique_min`
    have hlow1_ge : t_cut ≤ low1 := by
      change t_cut ≤ (L.upBack w).foldl (tsinUpBackStep T) (T.tin w)
      rcases (upBack_fold_props L w).2.2 with heq | ⟨e, he, heq⟩
      · rw [heq]; exact ht_le
      · rw [← heq]
        obtain ⟨hnt, hlo⟩ := (T.mem_upBackSet w e).mp ((L.mem_upBack_iff w e).mp he)
        have hew : e ∈ T.outBackEdges w := (T.mem_outBackEdges_iff w e).mpr
          ⟨hnt, hlo ▸ T.self_mem_subtree w, by
            have := (T.hiEp_loEp_props e).1; rw [hlo] at this; exact this⟩
        have hnez : e ∉ T.outBackEdges z := fun h => by
          have hloz := ((T.mem_outBackEdges_iff z e).mp h).2.1
          rw [hlo] at hloz
          have h1' := (T.mem_subtree_iff w z).mp hzw
          have h2' := (T.mem_subtree_iff z w).mp hloz
          rw [DFSTree.inSubtree_iff] at h1' h2'
          exact hzw_ne (T.tin_inj (le_antisymm h2'.1 h1'.1))
        exact h2_sep e hew hnez
    have hlc_lt : st.lowpt c < t_cut := by
      rw [hinv.lowpt_eq c hkc]
      obtain ⟨ez, hez⟩ := Finset.card_pos.mp (by omega : 0 < (T.outBackEdges z).card)
      obtain ⟨hnt, hlo, hhi⟩ := (T.mem_outBackEdges_iff z ez).mp hez
      have hez_c : ez ∈ T.outBackEdges c := (T.mem_outBackEdges_iff c ez).mpr
        ⟨hnt, T.subtree_subset_of_mem hzc hlo, lt_of_lt_of_le (h1 ez hez) (by omega)⟩
      exact lt_of_le_of_lt (T.lowSpec_le_of_mem_outBackEdges hez_c) (h1 ez hez)
    have hothers_ge : ∀ c' ∈ L.children w, c' ≠ c → t_cut ≤ st.lowpt c' := by
      intro c' hc' hne
      have hc'_set := (L.mem_children_iff w c').mp hc'
      obtain ⟨hc'w, _, hc'_ne_r, htwc'⟩ := child_mem_subtree hc'_set
      rw [hinv.lowpt_eq c' (by omega)]
      obtain ⟨e', he', he'_eq⟩ := T.exists_outBackEdge_eq_lowSpec h2 hc'_ne_r
      rw [← he'_eq]
      rcases outBackEdges_child_sub hc'_set he' with he'w | he'in
      · have hnez : e' ∉ T.outBackEdges z := fun h => by
          have hloz := ((T.mem_outBackEdges_iff z e').mp h).2.1
          have hloc' := ((T.mem_outBackEdges_iff c' e').mp he').2.1
          exact Finset.disjoint_left.mp (T.disjoint_subtree_children hc'_set hc hne)
            hloc' (T.subtree_subset_of_mem hzc hloz)
        exact h2_sep e' he'w hnez
      · rw [((T.mem_inBackSet w e').mp he'in).2]; exact ht_le
    have hP2_eq : P2 = tsinActive st c :=
      (step3_unique_min (L.children_nodup w) ((L.mem_children_iff w c).mpr hc)
        hlow1_ge hlc_lt hothers_ge).2
    -- Show `y ∈ P3` via `step4_mem_preserved`
    have hsub_c := subChainOK_of_active (hinv.curDeg_ge_two c hkc hc_ne_r) (hinv.tail_ok c hkc)
    have hy_in_P3 : y ∈ P3 := by
      refine step4_mem_preserved (fun v hv => by
        rw [hP2_eq] at hv; have := (subChainOK_mem hsub_c v hv).2.1; omega)
        (hP2_eq ▸ hy_act) (fun e he hin => ?_)
      obtain ⟨hnt, hhi⟩ := (T.mem_inBackSet w e).mp ((L.mem_inBack_iff w e).mp he)
      have hy_c := (T.mem_subtree_iff c y).mp (T.subtree_subset_of_mem hzc hy_z)
      rw [DFSTree.inSubtree_iff] at hy_c
      have hey : e ∈ T.outBackEdges y := (T.mem_outBackEdges_iff y e).mpr
        ⟨hnt, (T.mem_subtree_iff y _).mpr hin, by rw [hhi]; omega⟩
      have hlt := h1 e (hy_out ▸ hey)
      rw [hhi] at hlt; omega
    exact ⟨y, hy_in_P3, hy_z, hy_out⟩
  have hwitness_w : ∀ z ∈ T.subtree w, ∀ t_cut ≤ T.tin w, 2 ≤ (T.outBackEdges z).card →
      (∀ e ∈ T.outBackEdges z, T.tin (T.hiEp e) < t_cut) →
      (∀ e ∈ T.outBackEdges w, e ∉ T.outBackEdges z → t_cut ≤ T.tin (T.hiEp e)) →
      ∃ y ∈ tsinActive st' w, y ∈ T.subtree z ∧ T.outBackEdges y = T.outBackEdges z := by
    intro z hzw t_cut ht_le hcard h1 h2_sep
    by_cases hzw_eq : z = w
    · subst hzw_eq
      have hwr : z ≠ T.root := fun hr => by
        subst hr
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (T.outBackEdges T.root).card)
        have hlt := ((T.mem_outBackEdges_iff T.root e).mp he).2.2
        rw [T.tin_root] at hlt; omega
      rw [tsinActive_eq]
      rw [hst'_curDeg, hst'_tail, Function.update_self, Function.update_self]
      split_ifs with hdeg2
      · cases hP3 : P3 with
        | nil =>
          rw [hP3] at hdeg3_eq; simp only [DFSTree.cutBlock_nil] at hdeg3_eq
          rw [U.cutDeg_subtree T z] at hdeg3_eq; simp only [hwr, ↓reduceIte] at hdeg3_eq; omega
        | cons v₁ rest =>
          rw [hP3] at hdeg3_eq hP3_chain
          simp only [DFSTree.cutBlock_cons] at hdeg3_eq
          obtain ⟨hv1_sub, hv1_ne, _, hv1_out, _, _⟩ := hP3_chain
          rw [U.cutDeg_sdiff_subtree T hv1_sub hv1_ne hv1_out] at hdeg3_eq
          simp only [hwr, ↓reduceIte] at hdeg3_eq
          have hcard_eq : (T.outBackEdges v₁).card = (T.outBackEdges z).card := by
            have := Finset.card_le_card hv1_out; omega
          exact ⟨v₁, List.mem_cons_self, hv1_sub, Finset.eq_of_subset_of_card_le hv1_out
            (le_of_eq hcard_eq.symm)⟩
      · exact ⟨z, List.mem_cons_self, T.self_mem_subtree z, rfl⟩
    · obtain ⟨y, hyP3, hyz, hyout⟩ := hwitness_ne z hzw hzw_eq t_cut ht_le hcard h1 h2_sep
      refine ⟨y, ?_, hyz, hyout⟩
      rw [tsinActive_eq]
      rw [hst'_curDeg, hst'_tail, Function.update_self, Function.update_self]
      split_ifs
      · exact hyP3
      · exact List.mem_cons_of_mem _ hyP3
  -- 6. `NoInnerCut T w v` for every `v ∈ tsinActive st' w`
  have hno_cut_w : ∀ v ∈ tsinActive st' w, NoInnerCut T w v := by
    intro v hv e₁ e₂ A hcut hrA hAw hvA
    have hv_in_act : (v = w ∧ 3 ≤ deg3) ∨ v ∈ P3 := by
      rw [tsinActive_eq] at hv
      rw [hst'_curDeg, hst'_tail, Function.update_self, Function.update_self] at hv
      split_ifs at hv with h2w
      · exact Or.inr hv
      · rcases List.mem_cons.mp hv with rfl | hv'
        · have hwr : v ≠ T.root := fun hr => hrA (hr ▸ hvA)
          have := hdeg3_ge2 hwr; exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr hv'
    have hcard_w_ge2 : w ≠ T.root → 2 ≤ (T.outBackEdges w).card := by
      intro hwr
      rcases hv_in_act with ⟨_, h3⟩ | hvP3
      · exact two_le_outBackEdges_of_three_le_curDeg h2 hwr
          (by
            rw [hst'_curDeg, hst'_tail, Function.update_self, Function.update_self]
            exact hdeg3_eq)
          (by rw [hst'_tail, Function.update_self]; exact hP3_chain)
          (by rw [hst'_curDeg, Function.update_self]; exact h3)
      · obtain ⟨hv_w, hv_ne, hv_deg3, hv_out⟩ := chainOK_mem_props hP3_chain v hvP3
        have hv_ne_r : v ≠ T.root := fun hr => hrA (hr ▸ hvA)
        have hvc : k + 1 ≤ T.tin v := by have := hP3_gt v hvP3; omega
        have hv_deg_eq : st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)) := hinv.curDeg_eq v hvc
        have hv_deg3_st : 3 ≤ st.curDeg v := by
          rw [hst'_curDeg, Function.update_of_ne hv_ne] at hv_deg3; exact hv_deg3
        have h2v := two_le_outBackEdges_of_three_le_curDeg h2 hv_ne_r hv_deg_eq
          (hinv.tail_ok v hvc) hv_deg3_st
        exact le_trans h2v (Finset.card_le_card hv_out)
    rcases twoEdgeCut_classification h2 T hcut hrA with
      ⟨u, hu_ne_r, b, _, hout_b, rfl⟩ | ⟨u, z, hu_ne_r, _, hzu, hzu_ne, _, hout_eq, rfl⟩
    · have hu_w : u ∈ T.subtree w := hAw (T.self_mem_subtree u)
      by_cases huw : u = w
      · subst huw
        have h2w := hcard_w_ge2 hu_ne_r
        have h1 : (T.outBackEdges u).card = 1 := by rw [hout_b, Finset.card_singleton]
        omega
      · obtain ⟨c, hc, huc⟩ := T.exists_unique_child_subtree hu_w huw
        have hv_c : v ∈ T.subtree c := T.subtree_subset_of_mem huc hvA
        have hv_ne_w : v ≠ w := fun h => by
          subst h; have h1 := (T.mem_subtree_iff c v).mp hv_c
          have h2' := (child_mem_subtree hc).2.2.2
          rw [DFSTree.inSubtree_iff] at h1; omega
        have hvP3 : v ∈ P3 := hv_in_act.resolve_left (fun h => hv_ne_w h.1)
        rcases hs4.P_sub with hnil | ⟨c₀, hc0, hsub0, _, hno0⟩
        · rw [hnil] at hvP3; simp at hvP3
        · have hv_c0 := (subChainOK_mem hsub0 v hvP3).1
          have hc_eq : c₀ = c := by
            by_contra hne
            exact Finset.disjoint_left.mp (T.disjoint_subtree_children hc0 hc hne) hv_c0 hv_c
          subst hc_eq
          exact hno0 v hvP3 e₁ e₂ (T.subtree u) hcut hrA (T.subtree_subset_of_mem huc) hvA
    · have hu_w : u ∈ T.subtree w := by
        refine hAw (Finset.mem_sdiff.mpr ⟨T.self_mem_subtree u, fun hm => ?_⟩)
        have h1 := (T.mem_subtree_iff u z).mp hzu; have h2' := (T.mem_subtree_iff z u).mp hm
        rw [DFSTree.inSubtree_iff] at h1 h2'
        exact hzu_ne (T.tin_inj (le_antisymm h2'.1 h1.1))
      by_cases huw : u = w
      · subst huw
        have hcard_z : 2 ≤ (T.outBackEdges z).card := by rw [← hout_eq]; exact hcard_w_ge2 hu_ne_r
        obtain ⟨y, hyP3, hyz, hyout⟩ := hwitness_ne z hzu hzu_ne (T.tin u) le_rfl hcard_z
          (fun e he => ((T.mem_outBackEdges_iff u e).mp (hout_eq.symm ▸ he)).2.2)
          (fun e he hnez => absurd (hout_eq ▸ he) hnez)
        have hdeg3_two : deg3 = 2 := by
          cases hP3 : P3 with
          | nil => rw [hP3] at hyP3; simp at hyP3
          | cons v₁ rest =>
            rw [hP3] at hdeg3_eq hP3_chain hyP3
            obtain ⟨hv1_sub, hv1_ne, _, hv1_out, _, hrest⟩ := hP3_chain
            have hy_v1 : T.outBackEdges y ⊆ T.outBackEdges v₁ := by
              rcases List.mem_cons.mp hyP3 with rfl | hy'
              · exact Finset.Subset.refl _
              · exact (chainOK_mem_props hrest y hy').2.2.2
            have hle1 := Finset.card_le_card hy_v1
            have hle2 := Finset.card_le_card hv1_out
            rw [hyout, ← hout_eq] at hle1
            simp only [DFSTree.cutBlock_cons] at hdeg3_eq
            rw [U.cutDeg_sdiff_subtree T hv1_sub hv1_ne hv1_out] at hdeg3_eq
            simp only [hu_ne_r, ↓reduceIte] at hdeg3_eq; omega
        have hvP3 : v ∈ P3 := hv_in_act.resolve_left (fun h => by omega)
        obtain ⟨hv_u, hv_not_z⟩ := Finset.mem_sdiff.mp hvA
        rcases chainOK_mem_pair_order hP3_chain_st hvP3 hyP3 with rfl | hv_after | hy_after
        · exact hv_not_z hyz
        · have hy_gt := hP3_gt y hyP3
          have hv_y := (chainOK_mem_props (hinv.tail_ok y (by omega)) v hv_after).1
          exact hv_not_z (T.subtree_subset_of_mem hyz hv_y)
        · have hv_gt := hP3_gt v hvP3
          have hv_ne_r : v ≠ T.root := fun hr => hrA (hr ▸ hvA)
          have hv_deg3 := (chainOK_mem_props hP3_chain_st v hvP3).2.2.1
          have hstrict := chainOK_card_strict_of_mem_tail hv_ne_r
            (hinv.curDeg_eq v (by omega)) (hinv.tail_ok v (by omega)) hv_deg3 hy_after
          have hv_out := (chainOK_mem_props hP3_chain_st v hvP3).2.2.2
          have hle := Finset.card_le_card hv_out
          rw [hyout, ← hout_eq] at hstrict; omega
      · obtain ⟨c, hc, huc⟩ := T.exists_unique_child_subtree hu_w huw
        have hv_c : v ∈ T.subtree c := T.subtree_subset_of_mem huc (Finset.mem_sdiff.mp hvA).1
        have hv_ne_w : v ≠ w := fun h => by
          subst h; have h1 := (T.mem_subtree_iff c v).mp hv_c
          have h2' := (child_mem_subtree hc).2.2.2
          rw [DFSTree.inSubtree_iff] at h1; omega
        have hvP3 : v ∈ P3 := hv_in_act.resolve_left (fun h => hv_ne_w h.1)
        rcases hs4.P_sub with hnil | ⟨c₀, hc0, hsub0, _, hno0⟩
        · rw [hnil] at hvP3; simp at hvP3
        · have hv_c0 := (subChainOK_mem hsub0 v hvP3).1
          have hc_eq : c₀ = c := by
            by_contra hne
            exact Finset.disjoint_left.mp (T.disjoint_subtree_children hc0 hc hne) hv_c0 hv_c
          subst hc_eq
          exact hno0 v hvP3 e₁ e₂ (T.subtree u \ T.subtree z) hcut hrA
            (Finset.Subset.trans Finset.sdiff_subset (T.subtree_subset_of_mem huc)) hvA
  -- 7. Assemble `TsinInv T st' k`
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs4.par_lt_or_eq, hs4.par_threeEdgeConn,
    fun x hx => hs4.par_unprocessed x (by omega), ?_⟩
  · intro u hu
    by_cases huw : u = w
    · subst huw; rw [hst'_lowpt, Function.update_self]; exact hlow2_eq
    · rw [hst'_lowpt, Function.update_of_ne huw]
      have hne_t : T.tin u ≠ k := fun h => huw (T.tin_inj (h.trans hw.symm))
      exact hinv.lowpt_eq u (by omega)
  · intro u hu
    by_cases huw : u = w
    · subst huw; rw [hst'_curDeg, hst'_tail, Function.update_self, Function.update_self]
      exact hdeg3_eq
    · rw [hst'_curDeg, hst'_tail, Function.update_of_ne huw, Function.update_of_ne huw]
      have hne_t : T.tin u ≠ k := fun h => huw (T.tin_inj (h.trans hw.symm))
      exact hinv.curDeg_eq u (by omega)
  · intro u hu hur
    by_cases huw : u = w
    · subst huw; rw [hst'_curDeg, Function.update_self]; exact hdeg3_ge2 hur
    · rw [hst'_curDeg, Function.update_of_ne huw]
      have hne_t : T.tin u ≠ k := fun h => huw (T.tin_inj (h.trans hw.symm))
      exact hinv.curDeg_ge_two u (by omega) hur
  · intro u hu
    by_cases huw : u = w
    · subst huw; rw [hst'_tail, Function.update_self]; exact hP3_chain
    · rw [hst'_tail, Function.update_of_ne huw]
      have hne_t : T.tin u ≠ k := fun h => huw (T.tin_inj (h.trans hw.symm))
      exact chainOK_congr (hinv.tail_ok u (by omega)) (fun v hv => by
        have hv_u :=
          (T.mem_subtree_iff u v).mp (chainOK_mem_props (hinv.tail_ok u (by omega)) v hv).1
        rw [DFSTree.inSubtree_iff] at hv_u
        have hvw : v ≠ w := fun h => by rw [h, hw] at hv_u; omega
        exact ⟨by rw [hst'_curDeg, Function.update_of_ne hvw],
          by rw [hst'_tail, Function.update_of_ne hvw]⟩)
  · intro u hu
    by_cases huw : u = w
    · subst huw; exact hno_cut_w
    · have hne_t : T.tin u ≠ k := fun h => huw (T.tin_inj (h.trans hw.symm))
      have hact : tsinActive st' u = tsinActive st u := by
        simp only [tsinActive_eq, hst'_curDeg, hst'_tail, Function.update_of_ne huw]
      rw [hact]; exact hinv.active_no_cut u (by omega)
  · intro u hu z hzu t_cut ht_le hcard h1 h2_sep
    by_cases huw : u = w
    · subst huw; exact hwitness_w z hzu t_cut ht_le hcard h1 h2_sep
    · have hne_t : T.tin u ≠ k := fun h => huw (T.tin_inj (h.trans hw.symm))
      have hact : tsinActive st' u = tsinActive st u := by
        simp only [tsinActive_eq, hst'_curDeg, hst'_tail, Function.update_of_ne huw]
      rw [hact]; exact hinv.active_witness u (by omega) z hzu t_cut ht_le hcard h1 h2_sep
  · intro x hx hpar_x hdeg_x
    by_cases hxw : x = w
    · subst hxw
      refine ⟨x, hx, ?_, ?_⟩
      · by_cases hxr : x = T.root
        · exact Or.inl hxr
        · right; have := (T.parent_props x hxr).1; omega
      · rw [tsinActive_eq]
        rw [hst'_curDeg, hst'_tail, Function.update_self, Function.update_self]
        rw [hst'_curDeg, Function.update_self] at hdeg_x
        have hne2 : deg3 ≠ 2 := by omega
        simp only [hne2, ↓reduceIte]; exact List.mem_cons_self
    · have hne_t : T.tin x ≠ k := fun h => hxw (T.tin_inj (h.trans hw.symm))
      rw [hst'_curDeg, Function.update_of_ne hxw] at hdeg_x
      rw [hst'_par] at hpar_x
      by_cases hin_child : ∃ c ∈ T.childrenSet w, x ∈ tsinActive st c
      · obtain ⟨c, hc, hxc⟩ := hin_child
        have hxP3 : x ∈ P3 :=
          (hs4.par_inside c hc x hxc).resolve_left (fun h => hxw (hpar_x.symm.trans h))
        refine ⟨w, by omega, ?_, ?_⟩
        · by_cases hwr : w = T.root
          · exact Or.inl hwr
          · right; have := (T.parent_props w hwr).1; omega
        · rw [tsinActive_eq]
          rw [hst'_curDeg, hst'_tail, Function.update_self, Function.update_self]
          split_ifs
          · exact hxP3
          · exact List.mem_cons_of_mem _ hxP3
      · push Not at hin_child
        have hpar_old : st.dsuParent x = x := (hs4.par_outside x hin_child).symm.trans hpar_x
        obtain ⟨u, hu_k, hu_top, hxu⟩ := hinv.open_in_active x (by omega) hpar_old hdeg_x
        have huw : u ≠ w := fun h => by rw [h, hw] at hu_k; omega
        have hact_u : tsinActive st' u = tsinActive st u := by
          simp only [tsinActive_eq, hst'_curDeg, hst'_tail, Function.update_of_ne huw]
        refine ⟨u, by omega, ?_, hact_u ▸ hxu⟩
        rcases hu_top with rfl | hpu
        · exact Or.inl rfl
        · right
          by_cases hpu_eq : T.tin (T.parent u) = k
          · exfalso
            have hpu_w : T.parent u = w := T.tin_inj (hpu_eq.trans hw.symm)
            have hur : u ≠ T.root := fun hr => by subst hr; rw [T.tin_root] at hu_k; omega
            exact hin_child u ((T.mem_childrenSet w u).mpr ⟨hur, hpu_w⟩) hxu
          · omega

/-! ### Full pass correctness and `tsinRoot_eq_iff_threeEdgeConn` -/

private theorem tsinRun_inv {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) :
    TsinInv T (tsinRun L) 0 := by
  have hfold : ∀ j ≤ U.n,
      TsinInv T ((L.order.reverse.take j).foldl (tsinProcessVertex L) (tsinInit U)) (U.n - j) := by
    intro j
    induction j with
    | zero => intro _; simpa using tsinInv_init T
    | succ j ih =>
      intro hj
      have hlen : L.order.reverse.length = U.n := by rw [List.length_reverse, L.order_length]
      have htake : L.order.reverse.take (j + 1) =
          L.order.reverse.take j ++ [L.order.reverse[j]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      have hidx : U.n - j = (U.n - (j + 1)) + 1 := by omega
      rw [hidx] at hprev
      have htin : T.tin (L.order.reverse[j]'(by omega)) = U.n - (j + 1) := by
        rw [List.getElem_reverse]
        have hlt : L.order.length - 1 - j < L.order.length := by rw [L.order_length]; omega
        rw [L.tin_order (L.order.length - 1 - j) hlt, L.order_length]; omega
      exact tsinInv_step h2 L hprev htin
  have hfinal := hfold U.n le_rfl
  have htake_all : L.order.reverse.take U.n = L.order.reverse :=
    List.take_of_length_le (by rw [List.length_reverse, L.order_length])
  rw [htake_all, Nat.sub_self] at hfinal
  exact hfinal

/-- Ancestor monotonicity and 3-edge-connectivity soundness of `tsinRun L`. -/
theorem tsinRun_dsuParent_props {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) (x : Fin U.n) :
    ((tsinRun L).dsuParent x = x ∨ T.tin ((tsinRun L).dsuParent x) < T.tin x) ∧
    U.ThreeEdgeConn x ((tsinRun L).dsuParent x) := by
  have hinv := tsinRun_inv h2 L
  exact ⟨hinv.dsuParent_lt_or_eq x, hinv.dsuParent_threeEdgeConn x⟩

private theorem tsinRoot_fixed_and_conn {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) (x : Fin U.n) :
    let par := (tsinRun L).dsuParent
    par (tsinRoot par U.n x) = tsinRoot par U.n x ∧
    U.ThreeEdgeConn x (tsinRoot par U.n x) := by
  have hinv := tsinRun_inv h2 L
  set par := (tsinRun L).dsuParent
  have hconn : ∀ s (y : Fin U.n), U.ThreeEdgeConn y (par^[s] y) := by
    intro s
    induction s with
    | zero => intro y; exact U.threeEdgeConn_refl y
    | succ s ih =>
      intro y
      rw [Function.iterate_succ_apply]
      exact U.threeEdgeConn_trans (hinv.dsuParent_threeEdgeConn y) (ih (par y))
  have hfix : ∀ s (y : Fin U.n), T.tin y ≤ s → par (par^[s] y) = par^[s] y := by
    intro s
    induction s with
    | zero =>
      intro y hy
      rcases hinv.dsuParent_lt_or_eq y with h | hlt
      · simpa [par] using h
      · omega
    | succ s ih =>
      intro y hy
      rw [Function.iterate_succ_apply]
      rcases hinv.dsuParent_lt_or_eq y with h | hlt
      · change par y = y at h
        rw [h]
        have hstep : ∀ t, par^[t] y = y := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply, h, iht]
        rw [hstep s, h]
      · change T.tin (par y) < T.tin y at hlt
        exact ih (par y) (by omega)
  exact ⟨hfix U.n x (Nat.le_of_lt (T.tin_lt x)), hconn U.n x⟩

/-- **Exact correctness of Tsin's 3-ECC algorithm**: two vertices receive the same canonical
`tsinRoot` representative iff they are 3-edge-connected in `U`. -/
theorem tsinRoot_eq_iff_threeEdgeConn {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) (x y : Fin U.n) :
    tsinRoot (tsinRun L).dsuParent U.n x = tsinRoot (tsinRun L).dsuParent U.n y ↔
      U.ThreeEdgeConn x y := by
  have hinv := tsinRun_inv h2 L
  set st := tsinRun L
  set par := st.dsuParent
  obtain ⟨hfx, hcx⟩ := tsinRoot_fixed_and_conn h2 L x
  obtain ⟨hfy, hcy⟩ := tsinRoot_fixed_and_conn h2 L y
  constructor
  · intro heq
    rw [heq] at hcx
    exact U.threeEdgeConn_trans hcx (U.threeEdgeConn_symm hcy)
  · intro hxy
    have h3 : U.ThreeEdgeConn (tsinRoot par U.n x) (tsinRoot par U.n y) :=
      U.threeEdgeConn_trans (U.threeEdgeConn_symm hcx) (U.threeEdgeConn_trans hxy hcy)
    by_contra hne
    -- Every non-root fixed point `r` of `par` has `st.curDeg r = 2`!
    have hroot_tail : st.tail T.root = [] := by
      cases htr : st.tail T.root with
      | nil => rfl
      | cons v rest =>
        have hch := hinv.tail_ok T.root (Nat.zero_le _)
        rw [htr] at hch
        obtain ⟨_, hv_ne_r, _, hv_out, _, _⟩ := hch
        obtain ⟨e, he⟩ := T.outBackEdges_nonempty_of_twoEdgeConn h2 hv_ne_r
        have he_r := hv_out he
        have hlt := ((T.mem_outBackEdges_iff T.root e).mp he_r).2.2
        rw [T.tin_root] at hlt; omega
    have hfixed_deg2 : ∀ r : Fin U.n, r ≠ T.root → par r = r → st.curDeg r = 2 := by
      intro r hr hpr
      have hge2 := hinv.curDeg_ge_two r (Nat.zero_le _) hr
      by_contra hne2
      have hge3 : 3 ≤ st.curDeg r := by omega
      obtain ⟨u, _, hu_top, hru⟩ := hinv.open_in_active r (Nat.zero_le _) hpr hge3
      have hur : u = T.root := hu_top.resolve_right (fun h => by omega)
      subst hur
      rw [tsinActive_eq] at hru
      rw [hroot_tail] at hru
      split_ifs at hru
      · simp at hru
      · simp only [List.mem_singleton] at hru; exact hr hru
    -- Separate `rx` and `rz` by the 2-edge-cut side of whichever has larger `tin`!
    have hsep : ∀ a b : Fin U.n, par a = a → T.tin b < T.tin a → ¬U.ThreeEdgeConn a b := by
      intro a b hpa hlt h3ab
      have har : a ≠ T.root := fun hr => by rw [hr, T.tin_root] at hlt; omega
      have hdeg2 := hfixed_deg2 a har hpa
      have hcut_deg : U.cutDeg (T.cutBlock a (st.tail a)) = 2 :=
        (hinv.curDeg_eq a (Nat.zero_le _)).symm.trans hdeg2
      have ha_in : a ∈ T.cutBlock a (st.tail a) := by
        cases hta : st.tail a with
        | nil => exact T.self_mem_subtree a
        | cons v rest =>
          have hch := hinv.tail_ok a (Nat.zero_le _); rw [hta] at hch
          refine Finset.mem_sdiff.mpr ⟨T.self_mem_subtree a, fun hm => ?_⟩
          have h1 := (T.mem_subtree_iff a v).mp hch.1
          have h2' := (T.mem_subtree_iff v a).mp hm
          rw [DFSTree.inSubtree_iff] at h1 h2'
          exact hch.2.1 (T.tin_inj (le_antisymm h2'.1 h1.1))
      have hb_not : b ∉ T.cutBlock a (st.tail a) := by
        intro hm
        have hb_sub : b ∈ T.subtree a := by
          cases hta : st.tail a with
          | nil => rw [hta] at hm; exact hm
          | cons v rest => rw [hta] at hm; exact (Finset.mem_sdiff.mp hm).1
        have hb' := (T.mem_subtree_iff a b).mp hb_sub; rw [DFSTree.inSubtree_iff] at hb'; omega
      obtain ⟨e₁, e₂, hcut⟩ := U.exists_isTwoEdgeCut_of_cutDeg_eq_two ⟨a, ha_in⟩
        (fun huniv => hb_not (huniv ▸ Finset.mem_univ b)) hcut_deg
      exact hb_not (((threeEdgeConn_iff_forall_cut h2 a b).mp h3ab e₁ e₂ _ hcut).mp ha_in)
    have htin_ne : T.tin (tsinRoot par U.n x) ≠ T.tin (tsinRoot par U.n y) :=
      fun h => hne (T.tin_inj h)
    rcases lt_or_gt_of_ne htin_ne with hlt | hgt
    · exact hsep _ _ hfy hlt (U.threeEdgeConn_symm h3)
    · exact hsep _ _ hfx hgt h3

end Papers.arxiv_2605_13074

