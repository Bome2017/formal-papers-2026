module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.SuffixTreeSubroutines

/-!
# Dynamic Suffix-Tree Insert and Delete Operation Specifications (Section 4.2)

This module proves the exact invariant-preservation and lower-call cost bounds for the dynamic
suffix-tree insertion (`stDynamic_insertLeaf_spec`) and deletion (`stDynamic_deleteLeaf_spec`)
operations in `stDynamicMethods`, together with the unified cost lemma `stDynamicMethods_cost_le`.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section STDynamicOps

variable {α : Type} [DecidableEq α]

/-- Inserting a fresh leaf `u ++ [c]` makes `u ++ [c]` a leaf of `T.insertLeaf u c hu`, so
`backwardStr (u ++ [c])` is unmarked by every `b : α` in `T'`. -/
private theorem st_insertLeaf_new_unmarked {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) (b : α) :
    some b :: backwardStr (u ++ [c]) ∉ (T.insertLeaf u c hu).stNodes := by
  set T' := T.insertLeaf u c hu
  have hleaf : T'.IsLeaf (u ++ [c]) := by
    refine ⟨Finset.mem_insert_self _ _, List.append_ne_nil_of_right_ne_nil _ (by simp),
      fun d hd ↦ ?_⟩
    rcases Finset.mem_insert.mp hd with heq | hin
    · have := congrArg List.length heq; simp at this
    · exact hfresh (T.prefix_closed (List.prefix_append (u ++ [c]) [d]) hin)
  have hnotmk := T'.stLeaf_not_marked hleaf b
  intro hmem
  exact hnotmk ⟨T'.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨u ++ [c], hleaf.1, rfl⟩), hmem⟩

/-- `backwardStr (u ++ [c])` is never a prefix of any node in `T.stNodes` when
`u ++ [c] ∉ T.nodes`. -/
private theorem st_insertLeaf_not_prefix_old {T : Trie α} {u : List α} {c : α}
    (hfresh : u ++ [c] ∉ T.nodes) :
    ∀ q ∈ T.stNodes, ¬ backwardStr (u ++ [c]) <+: q := by
  intro q hq hp
  obtain ⟨x, hx, hqx⟩ := T.exists_leaf_prefix_of_mem_stNodes hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  exact hfresh ((backwardStr_prefix_iff.mp (hp.trans hqx)) ▸ hw)

/-- Uniform per-operation lower-call cost bound predicate for `STLowerSpec` programs. -/
abbrev STLowerCostBound (s : (STLowerSpec α).State) (prog : (STLowerSpec α).Client Unit)
    (a b c d : ℕ) : Prop :=
  ∀ ch (cpCost lcaCost dictCost : ℕ),
    (∀ st op, ch st (.inl (.inl (.inl op))) ≤ cpCost) →
    (∀ st op, ch st (.inl (.inl (.inr op))) ≤ lcaCost) →
    (∀ st op, ch st (.inl (.inr op)) ≤ dictCost) →
    (∀ st op, ch st (.inr op) ≤ 1) →
    (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s prog) ≤
      a * cpCost + b * lcaCost + c * dictCost + d

/-- Exact specification of `stInsertWithAnc x' winZ Y X c` for Cases B1 and B2
(`≤ 8 * cpCost + 2 * lcaCost + 4 * dictCost + 29`). -/
private theorem stInsertWithAnc_spec {T : Trie α} {s : (STLowerSpec α).State} (hr : STRep T s)
    {u : List α} {c : α} (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes)
    {x' winZ : List (Option α)} (hx'_mem : x' ∈ T.stNodes)
    (hx'_pref : x' <+: backwardStr u)
    (hx'_max : ∀ z ∈ T.stNodes, T.stIsMarked z c → lcp (backwardStr u) z <+: x')
    (hwin : ¬ T.stIsMarked x' c →
      ∃ z_top ∈ T.stNodes, winZ = z_top ∧ x' <+: z_top ∧ T.stIsMarked z_top c ∧
        ∀ z ∈ T.stNodes, x' <+: z → T.stIsMarked z c → z_top <+: z) :
    let X := backwardStr u
    let Y := backwardStr (u ++ [c])
    let prog := stInsertWithAnc x' winZ Y X c
    (STLowerSpec α).ValidHistory s ((STLowerSpec α).clientHistory s prog) ∧
    STRep (T.insertLeaf u c hu) ((STLowerSpec α).clientState s prog) ∧
    STLowerCostBound s prog 8 2 4 29 := by
  intro X Y prog
  rcases s with ⟨⟨⟨cp, lca⟩, dict⟩, tbl⟩
  have hdict_orig : ∀ v b, dict v b = stWeinerMap T v b := hr.dict_eq
  have hlca_par_orig : ∀ q ∈ T.stNodes, lca.parent q = T.stParent q := hr.lca_parent
  have hcc_orig : ∀ v ∈ T.stNodes, tbl (.childCountKey v) = .cnt (T.stChildren v).card :=
    hr.childCount_eq
  have hY_eq : Y = some c :: X := backwardStr_append_singleton u c
  have hX_mem : X ∈ T.stNodes := T.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  by_cases hmk : T.stIsMarked x' c
  · have hstep_lu : edgeDictStepFn dict (.lookup x' c) = (dict, some (some c :: x')) := by
      rw [edgeDictStepFn_lookup, hdict_orig x' c, stWeinerMap_of_marked hmk]
    obtain ⟨hY_not, hnodes', hpar_Y, hpar_old⟩ :=
      stNodes_insertLeaf_marked_existing hu hfresh hx'_pref hmk hx'_max
    have hE_after : STEulerRep (T.insertLeaf u c hu)
        (insertAfterList (some (Y, false)) (Y, true)
          (insertAfterList (some (some c :: x', false)) (Y, false) cp.elems)) :=
      stEulerRep_insertLeaf hr.euler hmk.2 hY_not hnodes'
        (hY_eq ▸ List.cons_prefix_cons.mpr ⟨rfl, hx'_pref⟩)
        (fun q hq hqY ↦ (longestStrictPrefixIn_eq_some_iff.mp hpar_Y).2.2.2 q
          (hnodes' ▸ Finset.mem_insert_of_mem hq) hqY (fun h ↦ hY_not (h ▸ hq)))
        (st_insertLeaf_not_prefix_old hfresh)
    have hatt := stAttachLeaf_spec (T' := T.insertLeaf u c hu) (cp := cp) (lca := lca)
      (dict := dict) (tbl := tbl) (S := T.stNodes) (par := some c :: x') (Y := Y) (X := X) (c := c)
      hmk.2 hY_not hX_mem hY_eq hnodes' (st_insertLeaf_new_unmarked hu hfresh) hpar_Y
      (fun q hq ↦ (hpar_old q hq).trans (hlca_par_orig q hq).symm) hr.lca_nodes hr.lca_root
      hE_after hr.euler.mem_iff hr.colors_eq
      (fun v b ↦ by rw [hdict_orig v b]; rfl)
      (fun v hv ↦ by
        rw [hcc_orig v hv]; congr 2
        ext q; simp only [Trie.stChildren_eq_filter, Finset.mem_filter]
        exact ⟨fun ⟨hq, hp⟩ ↦ ⟨hq, (hlca_par_orig q hq).trans hp⟩,
          fun ⟨hq, hp⟩ ↦ ⟨hq, (hlca_par_orig q hq).symm.trans hp⟩⟩)
      hr.dll hr.nodes_eq
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [prog]; rw [stInsertWithAnc_eq_liftBind]
      rw [st_vh_dict hstep_lu]; exact hatt.1
    · dsimp only [prog]; rw [stInsertWithAnc_eq_liftBind]
      rw [st_st_dict hstep_lu]; exact hatt.2.1
    · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
      dsimp only [prog]; rw [stInsertWithAnc_eq_liftBind]
      rw [st_cost_dict ch hstep_lu]
      refine le_trans (add_le_add (hdictC _ _)
        (hatt.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC)) (by omega)
  · have hstep_lu1 : edgeDictStepFn dict (.lookup x' c) = (dict, none) := by
      rw [edgeDictStepFn_lookup, hdict_orig x' c, stWeinerMap_of_not_marked hmk]
    obtain ⟨z_top, hzt_mem, hwin_eq, hzt_pref, hzt_mk, hzt_min⟩ := hwin hmk
    have hdict_zt : dict z_top c = some (some c :: z_top) := by
      rw [hdict_orig z_top c, stWeinerMap_of_marked hzt_mk]
    have hstep_lu2 : edgeDictStepFn dict (.lookup winZ c) = (dict, some (some c :: z_top)) := by
      rw [hwin_eq, edgeDictStepFn_lookup, hdict_zt]
    obtain ⟨hY_not, hy'_not, hY_ne_y', hw_mem, hw_ne, hnodes', hpar_Y, hpar_w, hpar_y',
      hpar_old⟩ := stNodes_insertLeaf_split hu hfresh hx'_mem hx'_pref hmk hx'_max hzt_mem
      hzt_pref hzt_mk hzt_min
    have hy'_w : some c :: x' <+: some c :: z_top := List.cons_prefix_cons.mpr ⟨rfl, hzt_pref⟩
    have hy'_Y : some c :: x' <+: Y := hY_eq ▸ List.cons_prefix_cons.mpr ⟨rfl, hx'_pref⟩
    have hspl := stSplitAndAttach_spec (T' := T.insertLeaf u c hu) hr hw_mem hw_ne hx'_mem hX_mem
      rfl hY_eq hy'_not hY_not hY_ne_y' hy'_w hy'_Y hnodes'
      (st_insertLeaf_new_unmarked hu hfresh) hpar_Y hpar_w hpar_y' hpar_old
      (fun q hq ↦ by
        refine ⟨⟨fun hqy' ↦ ⟨hqy'.trans hy'_w, fun h ↦ by
            subst h
            have heq := hy'_w.eq_of_length (le_antisymm hy'_w.length_le hqy'.length_le)
            exact hy'_not (heq ▸ hw_mem)⟩,
          fun ⟨hqw, hqne⟩ ↦ (longestStrictPrefixIn_eq_some_iff.mp hpar_w).2.2.2 q
            (hnodes' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)) hqw hqne⟩,
          ⟨fun hy'q ↦ ?_, fun hwq ↦ hy'_w.trans hwq⟩⟩
        cases q with
        | nil => simp at hy'q
        | cons a rest =>
          rcases List.cons_prefix_cons.mp hy'q with ⟨rfl, hrest⟩
          have hr_mem := T.tail_mem_stNodes_of_cons hq
          exact List.cons_prefix_cons.mpr ⟨rfl, hzt_min rest hr_mem hrest ⟨hr_mem, hq⟩⟩)
      (fun q hq hqY ↦ (longestStrictPrefixIn_eq_some_iff.mp hpar_Y).2.2.2 q
        (hnodes' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)) hqY
        (fun h ↦ hY_not (h ▸ hq)))
      (st_insertLeaf_not_prefix_old hfresh)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [prog]; rw [stInsertWithAnc_eq_liftBind]
      rw [st_vh_dict hstep_lu1, st_vh_dict hstep_lu2]; exact hspl.1
    · dsimp only [prog]; rw [stInsertWithAnc_eq_liftBind]
      rw [st_st_dict hstep_lu1, st_st_dict hstep_lu2]; exact hspl.2.1
    · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
      dsimp only [prog]; rw [stInsertWithAnc_eq_liftBind]
      rw [st_cost_dict ch hstep_lu1, st_cost_dict ch hstep_lu2]
      refine le_trans (add_le_add (hdictC _ _) (add_le_add (hdictC _ _)
        (hspl.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC))) (by omega)

/-- Full specification of `stDynamicMethods (.insertLeaf u c)` (`Cases A, B1, B2`,
`≤ 10 * cpCost + 4 * lcaCost + 4 * dictCost + 29`). -/
theorem stDynamic_insertLeaf_spec {T : Trie α} {s : (STLowerSpec α).State} (hr : STRep T s)
    {u : List α} {c : α} (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) :
    let prog := stDynamicMethods (.insertLeaf u c)
    (STLowerSpec α).ValidHistory s ((STLowerSpec α).clientHistory s prog) ∧
    STRep (T.insertLeaf u c hu) ((STLowerSpec α).clientState s prog) ∧
    STLowerCostBound s prog 10 4 4 29 := by
  rcases s with ⟨⟨⟨cp, lca⟩, dict⟩, tbl⟩
  have hdict_orig : ∀ v b, dict v b = stWeinerMap T v b := hr.dict_eq
  have hlca_par_orig : ∀ q ∈ T.stNodes, lca.parent q = T.stParent q := hr.lca_parent
  have hcc_orig : ∀ v ∈ T.stNodes, tbl (.childCountKey v) = .cnt (T.stChildren v).card :=
    hr.childCount_eq
  set X := backwardStr u
  set Y := backwardStr (u ++ [c])
  have hY_eq : Y = some c :: X := backwardStr_append_singleton u c
  have hX_mem : X ∈ T.stNodes := T.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  have hXf_in : (X, false) ∈ cp.elems := (hr.euler.mem_iff _).mpr hX_mem
  have hstep_p : coloredPredStepFn cp (.pred (X, false) c) =
      (cp, listPred cp.elems cp.colors (X, false) c) := rfl
  have hstep_s : coloredPredStepFn cp (.succ (X, false) c) =
      (cp, listSucc cp.elems cp.colors (X, false) c) := rfl
  have hins := stEuler_pred_succ_insertion_point hr.euler hr.colors_eq hu hfresh
  cases hp : listPred cp.elems cp.colors (X, false) c with
  | none =>
    cases hs : listSucc cp.elems cp.colors (X, false) c with
    | none =>
      have hno : ∀ z ∈ T.stNodes, ¬ T.stIsMarked z c := hins.1.mp ⟨hp, hs⟩
      obtain ⟨hY_not, hnodes', hpar_Y, hpar_old⟩ := stNodes_insertLeaf_unmarked hu hfresh hno
      have hE_after : STEulerRep (T.insertLeaf u c hu)
          (insertAfterList (some (Y, false)) (Y, true)
            (insertAfterList (some ([], false)) (Y, false) cp.elems)) :=
        stEulerRep_insertLeaf hr.euler T.nil_mem_stNodes hY_not hnodes' List.nil_prefix
          (fun q hq hqY ↦ (longestStrictPrefixIn_eq_some_iff.mp hpar_Y).2.2.2 q
            (hnodes' ▸ Finset.mem_insert_of_mem hq) hqY (fun h ↦ hY_not (h ▸ hq)))
          (st_insertLeaf_not_prefix_old hfresh)
      have hatt := stAttachLeaf_spec (T' := T.insertLeaf u c hu) (cp := cp) (lca := lca)
        (dict := dict) (tbl := tbl) (S := T.stNodes) (par := []) (Y := Y) (X := X) (c := c)
        T.nil_mem_stNodes hY_not hX_mem hY_eq hnodes' (st_insertLeaf_new_unmarked hu hfresh) hpar_Y
        (fun q hq ↦ (hpar_old q hq).trans (hlca_par_orig q hq).symm) hr.lca_nodes hr.lca_root
        hE_after hr.euler.mem_iff hr.colors_eq (fun v b ↦ by rw [hdict_orig v b]; rfl)
        (fun v hv ↦ by
          rw [hcc_orig v hv]; congr 2
          ext q; simp only [Trie.stChildren_eq_filter, Finset.mem_filter]
          exact ⟨fun ⟨hq, hqp⟩ ↦ ⟨hq, (hlca_par_orig q hq).trans hqp⟩,
            fun ⟨hq, hqp⟩ ↦ ⟨hq, (hlca_par_orig q hq).symm.trans hqp⟩⟩)
        hr.dll hr.nodes_eq
      refine ⟨?_, ?_, ?_⟩
      · rw [stDynamicMethods_insertLeaf]
        rw [st_vh_cp hstep_p]; refine ⟨hXf_in, ?_⟩
        rw [st_vh_cp hstep_s]; refine ⟨hXf_in, ?_⟩
        dsimp only; rw [hp, hs]; exact hatt.1
      · rw [stDynamicMethods_insertLeaf]
        rw [st_st_cp hstep_p, st_st_cp hstep_s]; dsimp only; rw [hp, hs]; exact hatt.2.1
      · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
        rw [stDynamicMethods_insertLeaf]
        rw [st_cost_cp ch hstep_p, st_cost_cp ch hstep_s]; dsimp only; rw [hp, hs]
        refine le_trans (add_le_add (hcpC _ _) (add_le_add (hcpC _ _)
          (hatt.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC))) (by omega)
    | some t₂ =>
      have hex : ∃ z ∈ T.stNodes, T.stIsMarked z c := by
        by_contra hno; push Not at hno
        have h := hins.1.mpr hno; rw [hs] at h; cases h.2
      obtain ⟨x', hx'_mem, hx'_pref, hx'_ne, hx'_ex, hx'_max, hx'_zt⟩ :=
        st_insertLeaf_split_witness hu hfresh hex
      have hmt := hins.2 x' hx'_mem hx'_pref hx'_ne hx'_ex hx'_max
      rw [hp, hs] at hmt
      have ht₂_mem : t₂.1 ∈ T.stNodes :=
        (hr.euler.mem_iff t₂).mp
          ((listSucc_eq_some_iff_beforeIn hr.euler.nodup hXf_in cp.colors c t₂).mp hs).1
      have hlca_eq : lca.lca X t₂.1 = x' :=
        (stRootedTree_lca_eq_lcp hr.lca_nodes hlca_par_orig hX_mem ht₂_mem).trans hmt.1
      have hstep_lca : dynamicLCAStepFn lca (.lca X t₂.1) = (lca, x') := by
        rw [dynamicLCAStepFn_lca, hlca_eq]
      have hanc := stInsertWithAnc_spec hr hu hfresh hx'_mem hx'_pref hx'_max (fun hnotmk ↦ by
        obtain ⟨z_top, hzt_mem, hzt_pref, hzt_mk, hzt_min⟩ := hx'_zt hnotmk
        exact ⟨z_top, hzt_mem, hmt.2 z_top hzt_mem hzt_pref hzt_mk hzt_min hnotmk,
          hzt_pref, hzt_mk, hzt_min⟩)
      refine ⟨?_, ?_, ?_⟩
      · rw [stDynamicMethods_insertLeaf]
        rw [st_vh_cp hstep_p]; refine ⟨hXf_in, ?_⟩
        rw [st_vh_cp hstep_s]; refine ⟨hXf_in, ?_⟩
        dsimp only; rw [hp, hs]; rw [st_vh_lca hstep_lca]
        exact ⟨⟨hr.lca_nodes ▸ hX_mem, hr.lca_nodes ▸ ht₂_mem⟩, hanc.1⟩
      · rw [stDynamicMethods_insertLeaf]
        rw [st_st_cp hstep_p, st_st_cp hstep_s]; dsimp only; rw [hp, hs]
        rw [st_st_lca hstep_lca]; exact hanc.2.1
      · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
        rw [stDynamicMethods_insertLeaf]
        rw [st_cost_cp ch hstep_p, st_cost_cp ch hstep_s]; dsimp only; rw [hp, hs]
        rw [st_cost_lca ch hstep_lca]
        refine le_trans (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hlcaC _ _)
          (hanc.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC)))) (by omega)
  | some t₁ =>
    cases hs : listSucc cp.elems cp.colors (X, false) c with
    | none =>
      have hex : ∃ z ∈ T.stNodes, T.stIsMarked z c := by
        by_contra hno; push Not at hno
        have h := hins.1.mpr hno; rw [hp] at h; cases h.1
      obtain ⟨x', hx'_mem, hx'_pref, hx'_ne, hx'_ex, hx'_max, hx'_zt⟩ :=
        st_insertLeaf_split_witness hu hfresh hex
      have hmt := hins.2 x' hx'_mem hx'_pref hx'_ne hx'_ex hx'_max
      rw [hp, hs] at hmt
      have ht₁_mem : t₁.1 ∈ T.stNodes :=
        (hr.euler.mem_iff t₁).mp
          ((listPred_eq_some_iff_beforeIn hr.euler.nodup hXf_in cp.colors c t₁).mp hp).1
      have hlca_eq : lca.lca X t₁.1 = x' :=
        (stRootedTree_lca_eq_lcp hr.lca_nodes hlca_par_orig hX_mem ht₁_mem).trans hmt.1
      have hstep_lca : dynamicLCAStepFn lca (.lca X t₁.1) = (lca, x') := by
        rw [dynamicLCAStepFn_lca, hlca_eq]
      have hanc := stInsertWithAnc_spec hr hu hfresh hx'_mem hx'_pref hx'_max (fun hnotmk ↦ by
        obtain ⟨z_top, hzt_mem, hzt_pref, hzt_mk, hzt_min⟩ := hx'_zt hnotmk
        exact ⟨z_top, hzt_mem, hmt.2 z_top hzt_mem hzt_pref hzt_mk hzt_min hnotmk,
          hzt_pref, hzt_mk, hzt_min⟩)
      refine ⟨?_, ?_, ?_⟩
      · rw [stDynamicMethods_insertLeaf]
        rw [st_vh_cp hstep_p]; refine ⟨hXf_in, ?_⟩
        rw [st_vh_cp hstep_s]; refine ⟨hXf_in, ?_⟩
        dsimp only; rw [hp, hs]; rw [st_vh_lca hstep_lca]
        exact ⟨⟨hr.lca_nodes ▸ hX_mem, hr.lca_nodes ▸ ht₁_mem⟩, hanc.1⟩
      · rw [stDynamicMethods_insertLeaf]
        rw [st_st_cp hstep_p, st_st_cp hstep_s]; dsimp only; rw [hp, hs]
        rw [st_st_lca hstep_lca]; exact hanc.2.1
      · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
        rw [stDynamicMethods_insertLeaf]
        rw [st_cost_cp ch hstep_p, st_cost_cp ch hstep_s]; dsimp only; rw [hp, hs]
        rw [st_cost_lca ch hstep_lca]
        refine le_trans (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hlcaC _ _)
          (hanc.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC)))) (by omega)
    | some t₂ =>
      have hex : ∃ z ∈ T.stNodes, T.stIsMarked z c := by
        by_contra hno; push Not at hno
        have h := hins.1.mpr hno; rw [hp] at h; cases h.1
      obtain ⟨x', hx'_mem, hx'_pref, hx'_ne, hx'_ex, hx'_max, hx'_zt⟩ :=
        st_insertLeaf_split_witness hu hfresh hex
      have hmt := hins.2 x' hx'_mem hx'_pref hx'_ne hx'_ex hx'_max
      rw [hp, hs] at hmt
      have ht₁_mem : t₁.1 ∈ T.stNodes :=
        (hr.euler.mem_iff t₁).mp
          ((listPred_eq_some_iff_beforeIn hr.euler.nodup hXf_in cp.colors c t₁).mp hp).1
      have ht₂_mem : t₂.1 ∈ T.stNodes :=
        (hr.euler.mem_iff t₂).mp
          ((listSucc_eq_some_iff_beforeIn hr.euler.nodup hXf_in cp.colors c t₂).mp hs).1
      have hlca₁ : lca.lca X t₁.1 = lcp X t₁.1 :=
        stRootedTree_lca_eq_lcp hr.lca_nodes hlca_par_orig hX_mem ht₁_mem
      have hlca₂ : lca.lca X t₂.1 = lcp X t₂.1 :=
        stRootedTree_lca_eq_lcp hr.lca_nodes hlca_par_orig hX_mem ht₂_mem
      have hstep_l1 : dynamicLCAStepFn lca (.lca X t₁.1) = (lca, lcp X t₁.1) := by
        rw [dynamicLCAStepFn_lca, hlca₁]
      have hstep_l2 : dynamicLCAStepFn lca (.lca X t₂.1) = (lca, lcp X t₂.1) := by
        rw [dynamicLCAStepFn_lca, hlca₂]
      by_cases hle : (lcp (backwardStr u) t₂.1).length ≤ (lcp (backwardStr u) t₁.1).length
      · have hax : lcp (backwardStr u) t₁.1 = x' := by simpa [hle] using hmt.1
        have hanc := stInsertWithAnc_spec hr hu hfresh hx'_mem hx'_pref hx'_max (fun hnotmk ↦ by
          obtain ⟨z_top, hzt_mem, hzt_pref, hzt_mk, hzt_min⟩ := hx'_zt hnotmk
          have hw := hmt.2 z_top hzt_mem hzt_pref hzt_mk hzt_min hnotmk
          exact ⟨z_top, hzt_mem, by simpa [hle] using hw, hzt_pref, hzt_mk, hzt_min⟩)
        refine ⟨?_, ?_, ?_⟩
        · rw [stDynamicMethods_insertLeaf]
          rw [st_vh_cp hstep_p]; refine ⟨hXf_in, ?_⟩
          rw [st_vh_cp hstep_s]; refine ⟨hXf_in, ?_⟩
          dsimp only; rw [hp, hs]; rw [st_vh_lca hstep_l1]
          refine ⟨⟨hr.lca_nodes ▸ hX_mem, hr.lca_nodes ▸ ht₁_mem⟩, ?_⟩
          rw [st_vh_lca hstep_l2]
          refine ⟨⟨hr.lca_nodes ▸ hX_mem, hr.lca_nodes ▸ ht₂_mem⟩, ?_⟩
          dsimp only [X]; rw [ite_eq_left hle, hax]; exact hanc.1
        · rw [stDynamicMethods_insertLeaf]
          rw [st_st_cp hstep_p, st_st_cp hstep_s]; dsimp only; rw [hp, hs]
          rw [st_st_lca hstep_l1, st_st_lca hstep_l2]; dsimp only [X]
          rw [ite_eq_left hle, hax]; exact hanc.2.1
        · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
          rw [stDynamicMethods_insertLeaf]
          rw [st_cost_cp ch hstep_p, st_cost_cp ch hstep_s]; dsimp only; rw [hp, hs]
          rw [st_cost_lca ch hstep_l1, st_cost_lca ch hstep_l2]; dsimp only [X]
          rw [ite_eq_left hle, hax]
          refine le_trans (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hlcaC _ _)
            (add_le_add (hlcaC _ _)
              (hanc.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC))))) (by omega)
      · have hax : lcp (backwardStr u) t₂.1 = x' := by simpa [hle] using hmt.1
        have hanc := stInsertWithAnc_spec hr hu hfresh hx'_mem hx'_pref hx'_max (fun hnotmk ↦ by
          obtain ⟨z_top, hzt_mem, hzt_pref, hzt_mk, hzt_min⟩ := hx'_zt hnotmk
          have hw := hmt.2 z_top hzt_mem hzt_pref hzt_mk hzt_min hnotmk
          exact ⟨z_top, hzt_mem, by simpa [hle] using hw, hzt_pref, hzt_mk, hzt_min⟩)
        refine ⟨?_, ?_, ?_⟩
        · rw [stDynamicMethods_insertLeaf]
          rw [st_vh_cp hstep_p]; refine ⟨hXf_in, ?_⟩
          rw [st_vh_cp hstep_s]; refine ⟨hXf_in, ?_⟩
          dsimp only; rw [hp, hs]; rw [st_vh_lca hstep_l1]
          refine ⟨⟨hr.lca_nodes ▸ hX_mem, hr.lca_nodes ▸ ht₁_mem⟩, ?_⟩
          rw [st_vh_lca hstep_l2]
          refine ⟨⟨hr.lca_nodes ▸ hX_mem, hr.lca_nodes ▸ ht₂_mem⟩, ?_⟩
          dsimp only [X]; rw [ite_eq_right hle, hax]; exact hanc.1
        · rw [stDynamicMethods_insertLeaf]
          rw [st_st_cp hstep_p, st_st_cp hstep_s]; dsimp only; rw [hp, hs]
          rw [st_st_lca hstep_l1, st_st_lca hstep_l2]; dsimp only [X]
          rw [ite_eq_right hle, hax]; exact hanc.2.1
        · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
          rw [stDynamicMethods_insertLeaf]
          rw [st_cost_cp ch hstep_p, st_cost_cp ch hstep_s]; dsimp only; rw [hp, hs]
          rw [st_cost_lca ch hstep_l1, st_cost_lca ch hstep_l2]; dsimp only [X]
          rw [ite_eq_right hle, hax]
          refine le_trans (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hlcaC _ _)
            (add_le_add (hlcaC _ _)
              (hanc.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC))))) (by omega)

/-- Phase-2 contraction subroutine specification for `stDynamic_deleteLeaf_spec`: contracts
`y' = some c' :: x'` after leaf `Y = backwardStr v` has already been removed
(`≤ 4 * cpCost + lcaCost + dictCost + 10`). -/
private theorem stDeleteContract_spec {T : Trie α} {v : List α} (hv : T.IsLeaf v)
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α}
    {c' : α} {x' w : List (Option α)}
    (hy'_par : T.stParent (backwardStr v) = some (some c' :: x'))
    (hcard2 : (T.stChildren (some c' :: x')).card = 2)
    (hnodes' : (T.deleteLeaf v hv).stNodes =
      (T.stNodes.erase (backwardStr v)).erase (some c' :: x'))
    (hw_ch : w ∈ T.stChildren (some c' :: x')) (hw_neY : w ≠ backwardStr v)
    (hpar_w' : (T.deleteLeaf v hv).stParent w = T.stParent (some c' :: x'))
    (hpar_old' : ∀ q ∈ (T.deleteLeaf v hv).stNodes, q ≠ w →
      (T.deleteLeaf v hv).stParent q = T.stParent q)
    (hE_after : STEulerRep (T.deleteLeaf v hv)
      ((cp.elems.erase (some c' :: x', false)).erase (some c' :: x', true)))
    (hcp_mem : ∀ t, t ∈ cp.elems ↔ t.1 ∈ T.stNodes.erase (backwardStr v))
    (hcp_cols : ∀ t ∈ cp.elems, ∀ b,
      b ∈ cp.colors t ↔ t.1 ∈ T.stNodes.erase (backwardStr v) ∧
        some b :: t.1 ∈ T.stNodes.erase (backwardStr v))
    (hlca_root : lca.root = [])
    (hlca_nodes : lca.nodes = T.stNodes.erase (backwardStr v))
    (hlca_par : ∀ q ∈ T.stNodes.erase (backwardStr v), lca.parent q = T.stParent q)
    (hdict : ∀ q b, dict q b =
      if q ∈ T.stNodes.erase (backwardStr v) ∧ some b :: q ∈ T.stNodes.erase (backwardStr v)
      then some (some b :: q) else none)
    (hcc : ∀ q ∈ (T.deleteLeaf v hv).stNodes, tbl (.childCountKey q) = .cnt (T.stChildren q).card)
    (hD : DLLRep cp.elems (fun t ↦ stDecodeTok (tbl (.prevTokKey t)))
      (fun t ↦ stDecodeTok (tbl (.nextTokKey t))))
    (hnd : tbl .nodesKey = .nodeset (T.stNodes.erase (backwardStr v))) :
    let y' : List (Option α) := some c' :: x'
    let prog : (STLowerSpec α).Client Unit :=
      .liftBind (.inl (.inl (.inr (.contractNode y')))) fun _ ↦
        (stDllDelete (y', false)).bind fun _ ↦
          (stDllDelete (y', true)).bind fun _ ↦
            .liftBind (.inl (.inl (.inl (.uncolor (x', false) c')))) fun _ ↦
              .liftBind (.inl (.inl (.inl (.uncolor (x', true) c')))) fun _ ↦
                .liftBind (.inl (.inr (.delete x' c'))) fun _ ↦
                  .liftBind (.inr (.get .nodesKey)) fun mvS2 ↦
                    (STLowerSpec α).call
                      (.inr (.set .nodesKey (.nodeset ((stDecodeNodeSet mvS2).erase y'))))
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) prog) ∧
    STRep (T.deleteLeaf v hv) ((STLowerSpec α).clientState (((cp, lca), dict), tbl) prog) ∧
    STLowerCostBound (((cp, lca), dict), tbl) prog 4 1 1 10 := by
  intro y' prog
  set Y := backwardStr v
  have hY_mem : Y ∈ T.stNodes := T.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨v, hv.1, rfl⟩)
  have hy'_mem : y' ∈ T.stNodes := (longestStrictPrefixIn_eq_some_iff.mp hy'_par).1
  have hy'_ne_Y : y' ≠ Y := (longestStrictPrefixIn_eq_some_iff.mp hy'_par).2.2.1
  have hy'_erY : y' ∈ T.stNodes.erase Y := Finset.mem_erase.mpr ⟨hy'_ne_Y, hy'_mem⟩
  have hx'_mem : x' ∈ T.stNodes := T.tail_mem_stNodes_of_cons hy'_mem
  have hx'_ne_Y : x' ≠ Y := fun h ↦ by
    have hlt : y'.length < Y.length := length_lt_of_strict_prefix
      (longestStrictPrefixIn_eq_some_iff.mp hy'_par).2.1 hy'_ne_Y
    have hlen : x'.length + 1 = y'.length := rfl
    rw [h] at hlen; omega
  have hx'_ne_y' : x' ≠ y' := fun h ↦ by have := congrArg List.length h; simp [y'] at this
  have hy'_in_lca : y' ∈ lca.nodes := hlca_nodes ▸ hy'_erY
  have hy'_ne_root : y' ≠ lca.root := by rw [hlca_root]; simp [y']
  have hstep_con : dynamicLCAStepFn lca (.contractNode y') =
      (lca.contractNode y' hy'_in_lca hy'_ne_root, ()) := by
    rw [dynamicLCAStepFn_contractNode, dite_eq_left (⟨hy'_in_lca, hy'_ne_root⟩ :
      y' ∈ lca.nodes ∧ y' ≠ lca.root)]
  set lca₂ := lca.contractNode y' hy'_in_lca hy'_ne_root
  have hy'f_in : (y', false) ∈ cp.elems := (hcp_mem _).mpr hy'_erY
  have hdll3 := stDllDelete_spec (cp := cp) (lca := lca₂) (dict := dict) (tbl := tbl) hy'f_in hD
  set s₃ := (STLowerSpec α).clientState (((cp, lca₂), dict), tbl) (stDllDelete (y', false))
  set cp₅ := (coloredPredStepFn cp (.delete (y', false))).1
  have hs₃_eq : s₃ = (((cp₅, lca₂), dict), s₃.2) := Prod.ext hdll3.2.1 rfl
  have hy't_in₅ : (y', true) ∈ cp₅.elems := by
    rw [hdll3.2.2.1, List.Nodup.mem_erase_iff cp.nodup]
    exact ⟨by simp, (hcp_mem _).mpr hy'_erY⟩
  have hdll4 := stDllDelete_spec (cp := cp₅) (lca := lca₂) (dict := dict) (tbl := s₃.2)
    hy't_in₅ hdll3.2.2.2.2.1
  set s₄ := (STLowerSpec α).clientState (((cp₅, lca₂), dict), s₃.2) (stDllDelete (y', true))
  set cp₆ := (coloredPredStepFn cp₅ (.delete (y', true))).1
  have hs₄_eq : s₄ = (((cp₆, lca₂), dict), s₄.2) := Prod.ext hdll4.2.1 rfl
  have hcp₆_elems : cp₆.elems = (cp.elems.erase (y', false)).erase (y', true) := by
    rw [hdll4.2.2.1, hdll3.2.2.1]
  have hE₆ : STEulerRep (T.deleteLeaf v hv) cp₆.elems := hcp₆_elems.symm ▸ hE_after
  have hx'f_in₆ : (x', false) ∈ cp₆.elems :=
    (hE₆.mem_iff _).mpr (hnodes' ▸ Finset.mem_erase.mpr
      ⟨hx'_ne_y', Finset.mem_erase.mpr ⟨hx'_ne_Y, hx'_mem⟩⟩)
  have hx't_in₆ : (x', true) ∈ cp₆.elems :=
    (hE₆.mem_iff _).mpr (hnodes' ▸ Finset.mem_erase.mpr
      ⟨hx'_ne_y', Finset.mem_erase.mpr ⟨hx'_ne_Y, hx'_mem⟩⟩)
  have hstep_uc3 : coloredPredStepFn cp₆ (.uncolor (x', false) c') =
      ((coloredPredStepFn cp₆ (.uncolor (x', false) c')).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₇ := (coloredPredStepFn cp₆ (.uncolor (x', false) c')).1
  have hcp₇_elems : cp₇.elems = cp₆.elems := by simp [cp₇]
  have hcp₇_cols : cp₇.colors =
      Function.update cp₆.colors (x', false) ((cp₆.colors (x', false)).erase c') := by
    simp [cp₇]
  have hx't_in₇ : (x', true) ∈ cp₇.elems := hcp₇_elems ▸ hx't_in₆
  have hstep_uc4 : coloredPredStepFn cp₇ (.uncolor (x', true) c') =
      ((coloredPredStepFn cp₇ (.uncolor (x', true) c')).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₈ := (coloredPredStepFn cp₇ (.uncolor (x', true) c')).1
  have hcp₈_elems : cp₈.elems = cp₆.elems := by
    rw [← hcp₇_elems]; simp [cp₈]
  have hstep_dict2 : edgeDictStepFn dict (.delete x' c') =
      (Function.update dict x' (Function.update (dict x') c' none), ()) := rfl
  have hnd_s₄ : s₄.2 .nodesKey = .nodeset (T.stNodes.erase Y) := by
    rw [hdll4.2.2.2.2.2.2.1, hdll3.2.2.2.2.2.2.1, hnd]
  have hw_mem : w ∈ T.stNodes := (Finset.mem_filter.mp hw_ch).1
  have hw_parT : T.stParent w = some y' := (Finset.mem_filter.mp hw_ch).2
  have hw_ney' : w ≠ y' := fun h ↦ (longestStrictPrefixIn_eq_some_iff.mp hw_parT).2.2.1 h.symm
  have hw_in' : w ∈ (T.deleteLeaf v hv).stNodes :=
    hnodes' ▸ Finset.mem_erase.mpr ⟨hw_ney', Finset.mem_erase.mpr ⟨hw_neY, hw_mem⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [prog]
    rw [st_vh_lca hstep_con]; refine ⟨⟨hy'_in_lca, hy'_ne_root⟩, ?_⟩
    rw [(st_bind_spec _ _ _).1]; refine ⟨hdll3.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₃ ((STLowerSpec α).clientHistory s₃ _)
    rw [hs₃_eq, (st_bind_spec _ _ _).1]; refine ⟨hdll4.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₄ ((STLowerSpec α).clientHistory s₄ _)
    rw [hs₄_eq, st_vh_cp hstep_uc3]; refine ⟨hx'f_in₆, ?_⟩
    rw [st_vh_cp hstep_uc4]; refine ⟨hx't_in₇, ?_⟩
    rw [st_vh_dict hstep_dict2, st_vh_get hnd_s₄]
    exact st_vh_call_set _ _ _
  · dsimp only [prog]
    rw [st_st_lca hstep_con, (st_bind_spec _ _ _).2.2.1]
    change STRep _ ((STLowerSpec α).clientState s₃ _)
    rw [hs₃_eq, (st_bind_spec _ _ _).2.2.1]
    change STRep _ ((STLowerSpec α).clientState s₄ _)
    rw [hs₄_eq, st_st_cp hstep_uc3, st_st_cp hstep_uc4, st_st_dict hstep_dict2,
      st_st_get hnd_s₄, st_st_call_set]
    change STRep (T.deleteLeaf v hv) (((cp₈, lca₂), _), _)
    refine
      { euler := hcp₈_elems.symm ▸ hE₆
        colors_eq := fun t ht b ↦ by
          dsimp only
          have ht_in' : t.1 ∈ (T.stNodes.erase Y).erase y' :=
            hnodes' ▸ (hE₆.mem_iff t).mp (hcp₈_elems ▸ ht)
          obtain ⟨ht_ney', ht_erY⟩ := Finset.mem_erase.mp ht_in'
          have ht_cp : t ∈ cp.elems := (hcp_mem t).mpr ht_erY
          have hcp₆_t : cp₆.colors t = cp.colors t := by
            rw [hdll4.2.2.2.1, hdll3.2.2.2.1,
              Function.update_of_ne (fun h ↦ ht_ney' (congrArg Prod.fst h)),
              Function.update_of_ne (fun h ↦ ht_ney' (congrArg Prod.fst h))]
          have hcp₈_eq : cp₈.colors =
              Function.update cp₇.colors (x', true) ((cp₇.colors (x', true)).erase c') := by
            simp [cp₈]
          rw [hcp₈_eq]
          by_cases htx' : t.1 = x'
          · have hcol :
                (Function.update cp₇.colors (x', true) ((cp₇.colors (x', true)).erase c')) t =
                (cp.colors t).erase c' := by
              rcases t with ⟨q, flag⟩; dsimp only at htx'; subst htx'
              cases flag
              · rw [Function.update_of_ne (by simp), hcp₇_cols, Function.update_self, hcp₆_t]
              · rw [Function.update_self, hcp₇_cols, Function.update_of_ne (by simp), hcp₆_t]
            rw [hcol, Finset.mem_erase, hcp_cols t ht_cp b, htx']
            simp only [Trie.stIsMarked_iff, hnodes', Finset.mem_erase]
            constructor
            · rintro ⟨hbc, ⟨hxY, hxT⟩, hmem⟩
              exact ⟨⟨hx'_ne_y', hxY, hxT⟩,
                fun h ↦ hbc (Option.some.inj (List.cons.inj h).1), hmem⟩
            · rintro ⟨_, hney', hmem⟩
              exact ⟨fun h ↦ hney' (by rw [h]), ⟨hx'_ne_Y, hx'_mem⟩, hmem⟩
          · have hne1 : t ≠ (x', false) := fun h ↦ htx' (congrArg Prod.fst h)
            have hne2 : t ≠ (x', true) := fun h ↦ htx' (congrArg Prod.fst h)
            rw [Function.update_of_ne hne2, hcp₇_cols, Function.update_of_ne hne1, hcp₆_t,
              hcp_cols t ht_cp b]
            have hney' : some b :: t.1 ≠ y' := fun h ↦ htx' (List.cons.inj h).2
            simp only [Trie.stIsMarked_iff, hnodes', Finset.mem_erase]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨ht_ney', h1⟩, hney', h2⟩,
              fun ⟨⟨_, h1⟩, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        lca_root := hlca_root
        lca_nodes := by simp [lca₂, hlca_nodes, hnodes', y']
        lca_parent := fun q hq ↦ by
          obtain ⟨hq_ney', hq_erY⟩ := Finset.mem_erase.mp (hnodes' ▸ hq)
          obtain ⟨hq_neY, hqT⟩ := Finset.mem_erase.mp hq_erY
          by_cases hqw : q = w
          · subst hqw
            dsimp only [lca₂]
            rw [RootedTree.contractNode_parent, ite_eq_right hq_ney', hlca_par q hq_erY,
              hw_parT, ite_eq_left rfl, hlca_par y' hy'_erY]
            exact hpar_w'.symm
          · have hq_par_ne : T.stParent q ≠ some y' := fun hpq ↦ by
              have h1 : ((T.stChildren y').erase Y).card = 1 := by
                rw [Finset.card_erase_of_mem
                  (show Y ∈ T.stChildren y' from Finset.mem_filter.mpr ⟨hY_mem, hy'_par⟩), hcard2]
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
              have hzw : w = z := Finset.mem_singleton.mp
                (hz ▸ Finset.mem_erase.mpr ⟨hw_neY, hw_ch⟩)
              have hzq : q = z := Finset.mem_singleton.mp
                (hz ▸ Finset.mem_erase.mpr ⟨hq_neY, Finset.mem_filter.mpr ⟨hqT, hpq⟩⟩)
              exact hqw (hzq.trans hzw.symm)
            dsimp only [lca₂]
            rw [RootedTree.contractNode_parent, ite_eq_right hq_ney', hlca_par q hq_erY,
              ite_eq_right hq_par_ne]
            exact (hpar_old' q hq hqw).symm
        dict_eq := fun q b ↦ by
          dsimp only; rw [stWeinerMap_eq_ite]
          by_cases hqx' : q = x'
          · rw [hqx', Function.update_self]
            by_cases hbc : b = c'
            · rw [hbc, Function.update_self, ite_eq_right]
              simp [Trie.stIsMarked_iff, hnodes']
            · rw [Function.update_of_ne hbc, hdict x' b]
              have hney' : some b :: x' ≠ some c' :: x' :=
                fun h ↦ hbc (Option.some.inj (List.cons.inj h).1)
              have hiff : (x' ∈ T.stNodes.erase (backwardStr v) ∧
                  some b :: x' ∈ T.stNodes.erase (backwardStr v)) ↔
                  (T.deleteLeaf v hv).stIsMarked x' b := by
                rw [Trie.stIsMarked_iff, hnodes']
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Finset.mem_erase.mpr ⟨hx'_ne_y', h1⟩,
                    Finset.mem_erase.mpr ⟨hney', h2⟩⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨(Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h2).2⟩⟩
              by_cases hm : (T.deleteLeaf v hv).stIsMarked x' b
              · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
              · rw [ite_eq_right (fun h ↦ hm (hiff.mp h)), ite_eq_right hm]
          · rw [Function.update_of_ne hqx', hdict q b]
            by_cases hqy' : q = some c' :: x'
            · rw [hqy']
              have hnotmk := T.stContract_not_marked hv hy'_par hcard2 b
              rw [Trie.stIsMarked_iff] at hnotmk
              have hnot1 : ¬ (some c' :: x' ∈ T.stNodes.erase (backwardStr v) ∧
                  some b :: some c' :: x' ∈ T.stNodes.erase (backwardStr v)) :=
                fun ⟨h1, h2⟩ ↦ hnotmk ⟨(Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h2).2⟩
              have hnot2 : ¬ (T.deleteLeaf v hv).stIsMarked (some c' :: x') b := by
                rw [Trie.stIsMarked_iff, hnodes']; simp
              rw [ite_eq_right hnot1, ite_eq_right hnot2]
            · have hney' : some b :: q ≠ some c' :: x' := fun h ↦ hqx' (List.cons.inj h).2
              have hiff : (q ∈ T.stNodes.erase (backwardStr v) ∧
                  some b :: q ∈ T.stNodes.erase (backwardStr v)) ↔
                  (T.deleteLeaf v hv).stIsMarked q b := by
                rw [Trie.stIsMarked_iff, hnodes']
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Finset.mem_erase.mpr ⟨hqy', h1⟩,
                    Finset.mem_erase.mpr ⟨hney', h2⟩⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨(Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h2).2⟩⟩
              by_cases hm : (T.deleteLeaf v hv).stIsMarked q b
              · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
              · rw [ite_eq_right (fun h ↦ hm (hiff.mp h)), ite_eq_right hm]
        childCount_eq := fun q hq ↦ by
          dsimp only
          obtain ⟨hq_ney', hq_erY⟩ := Finset.mem_erase.mp (hnodes' ▸ hq)
          rw [Function.update_of_ne (by intro h; cases h), hdll4.2.2.2.2.2.1, hdll3.2.2.2.2.2.1,
            hcc q hq]
          congr 1
          by_cases hpy' : T.stParent y' = some q
          · have hch : (T.deleteLeaf v hv).stChildren q = insert w ((T.stChildren q).erase y') := by
              ext r
              simp only [Trie.stChildren_eq_filter, Finset.mem_filter, Finset.mem_insert,
                Finset.mem_erase]
              constructor
              · rintro ⟨hr', hpr⟩
                by_cases hrw : r = w
                · exact Or.inl hrw
                · obtain ⟨hr_ney', hr_erY⟩ := Finset.mem_erase.mp (hnodes' ▸ hr')
                  exact Or.inr ⟨hr_ney', (Finset.mem_erase.mp hr_erY).2,
                    (hpar_old' r hr' hrw).symm.trans hpr⟩
              · rintro (rfl | ⟨hr_ney', hrT, hpr⟩)
                · exact ⟨hw_in', hpar_w'.trans hpy'⟩
                · have hr_neY : r ≠ Y := fun h ↦ by
                    rw [h, hy'_par] at hpr; exact hq_ney' (Option.some.inj hpr).symm
                  have hr' : r ∈ (T.deleteLeaf v hv).stNodes :=
                    hnodes' ▸ Finset.mem_erase.mpr ⟨hr_ney', Finset.mem_erase.mpr ⟨hr_neY, hrT⟩⟩
                  have hr_new : r ≠ w := fun h ↦ by
                    rw [h, hw_parT] at hpr; exact hq_ney' (Option.some.inj hpr).symm
                  exact ⟨hr', (hpar_old' r hr' hr_new).trans hpr⟩
            have hw_not_ch : w ∉ (T.stChildren q).erase y' := fun h ↦ by
              have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
              rw [hw_parT] at h1; exact hq_ney' (Option.some.inj h1).symm
            have hy'_in_ch : y' ∈ T.stChildren q := Finset.mem_filter.mpr ⟨hy'_mem, hpy'⟩
            have hpos : 0 < (T.stChildren q).card := Finset.card_pos.mpr ⟨y', hy'_in_ch⟩
            rw [hch, Finset.card_insert_of_notMem hw_not_ch, Finset.card_erase_of_mem hy'_in_ch]
            omega
          · have hch : (T.deleteLeaf v hv).stChildren q = T.stChildren q := by
              ext r
              simp only [Trie.stChildren_eq_filter, Finset.mem_filter]
              constructor
              · rintro ⟨hr', hpr⟩
                by_cases hrw : r = w
                · subst hrw; rw [hpar_w'] at hpr; exact absurd hpr hpy'
                · exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hnodes' ▸ hr')).2).2,
                    (hpar_old' r hr' hrw).symm.trans hpr⟩
              · rintro ⟨hrT, hpr⟩
                have hr_neY : r ≠ Y := fun h ↦ by
                  rw [h, hy'_par] at hpr; exact hq_ney' (Option.some.inj hpr).symm
                have hr_ney' : r ≠ y' := fun h ↦ hpy' (h ▸ hpr)
                have hr' : r ∈ (T.deleteLeaf v hv).stNodes :=
                  hnodes' ▸ Finset.mem_erase.mpr ⟨hr_ney', Finset.mem_erase.mpr ⟨hr_neY, hrT⟩⟩
                have hr_new : r ≠ w := fun h ↦ by
                  rw [h, hw_parT] at hpr; exact hq_ney' (Option.some.inj hpr).symm
                exact ⟨hr', (hpar_old' r hr' hr_new).trans hpr⟩
            rw [hch]
        dll := by
          simp only [stDecodeNodeSet_nodeset]
          have hpeq : (fun t ↦ stDecodeTok ((Function.update s₄.2 .nodesKey
              (.nodeset ((T.stNodes.erase Y).erase y'))) (.prevTokKey t))) =
              fun t ↦ stDecodeTok (s₄.2 (.prevTokKey t)) := by
            funext t; rw [Function.update_of_ne (by intro h; cases h)]
          have hneq : (fun t ↦ stDecodeTok ((Function.update s₄.2 .nodesKey
              (.nodeset ((T.stNodes.erase Y).erase y'))) (.nextTokKey t))) =
              fun t ↦ stDecodeTok (s₄.2 (.nextTokKey t)) := by
            funext t; rw [Function.update_of_ne (by intro h; cases h)]
          rw [hcp₈_elems, hpeq, hneq]; exact hdll4.2.2.2.2.1
        nodes_eq := by
          simp only [stDecodeNodeSet_nodeset, Function.update_self, hnodes']; rfl }
  · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
    dsimp only [prog]
    rw [st_cost_lca ch hstep_con, (st_bind_spec _ _ _).2.2.2 ch]
    change _ + (_ + (STLowerSpec α).totalCost ch s₃ ((STLowerSpec α).clientHistory s₃ _)) ≤ _
    rw [hs₃_eq, (st_bind_spec _ _ _).2.2.2 ch]
    change _ + (_ + (_ +
      (STLowerSpec α).totalCost ch s₄ ((STLowerSpec α).clientHistory s₄ _))) ≤ _
    rw [hs₄_eq, st_cost_cp ch hstep_uc3, st_cost_cp ch hstep_uc4, st_cost_dict ch hstep_dict2,
      st_cost_get ch hnd_s₄, st_cost_call_set]
    refine le_trans ?_
      (by omega : lcaCost + ((cpCost + 4) + ((cpCost + 4) + (cpCost + (cpCost +
        (dictCost + (1 + 1)))))) ≤ 4 * cpCost + 1 * lcaCost + 1 * dictCost + 10)
    exact add_le_add (hlcaC _ _) (add_le_add (hdll3.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
      (add_le_add (hdll4.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
        (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hdictC _ _)
          (add_le_add (hstC _ _) (hstC _ _)))))))

/-- Full specification of `stDynamicMethods (.deleteLeaf v)` (both keep-`y'` and contract-`y'`
branches, `≤ 8 * cpCost + 3 * lcaCost + 2 * dictCost + 22`). -/
theorem stDynamic_deleteLeaf_spec {T : Trie α} {s : (STLowerSpec α).State} (hr : STRep T s)
    {v : List α} (hv : T.IsLeaf v) :
    let prog := stDynamicMethods (.deleteLeaf v)
    (STLowerSpec α).ValidHistory s ((STLowerSpec α).clientHistory s prog) ∧
    STRep (T.deleteLeaf v hv) ((STLowerSpec α).clientState s prog) ∧
    STLowerCostBound s prog 8 3 2 22 := by
  rcases s with ⟨⟨⟨cp, lca⟩, dict⟩, tbl⟩
  have hlca_nodes_orig : lca.nodes = T.stNodes := hr.lca_nodes
  have hlca_par_orig : ∀ q ∈ T.stNodes, lca.parent q = T.stParent q := hr.lca_parent
  have hdict_orig : ∀ u b, dict u b = stWeinerMap T u b := hr.dict_eq
  have hcc_orig : ∀ q ∈ T.stNodes, tbl (.childCountKey q) = .cnt (T.stChildren q).card :=
    hr.childCount_eq
  obtain ⟨u, c, rfl⟩ : ∃ u c, v = u ++ [c] := by
    rcases List.eq_nil_or_concat v with rfl | ⟨u, c, rfl⟩
    · exact absurd rfl hv.2.1
    · exact ⟨u, c, by simp⟩
  set X := backwardStr u
  set Y := backwardStr (u ++ [c])
  have hY_eq : Y = some c :: X := backwardStr_append_singleton u c
  have hY_leaf : Y ∈ T.stLeaves := Finset.mem_image.mpr ⟨u ++ [c], hv.1, rfl⟩
  have hY_mem : Y ∈ T.stNodes := T.stLeaves_subset_stNodes hY_leaf
  have hu_mem : u ∈ T.nodes := T.prefix_closed (List.prefix_append u [c]) hv.1
  have hX_mem : X ∈ T.stNodes := T.stLeaves_subset_stNodes (Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩)
  have hX_ne_Y : X ≠ Y := fun h ↦ by have := congrArg List.length h; simp [hY_eq] at this
  obtain ⟨y', hy'_par⟩ := T.exists_stParent (u := Y) (by simp [hY_eq])
  have hy'_mem : y' ∈ T.stNodes := (longestStrictPrefixIn_eq_some_iff.mp hy'_par).1
  have hy'_ne_Y : y' ≠ Y := (longestStrictPrefixIn_eq_some_iff.mp hy'_par).2.2.1
  have hdel := stNodes_deleteLeaf hv hy'_par
  have hlca_parY : lca.parent Y = some y' := (hlca_par_orig Y hY_mem).trans hy'_par
  have hstep_par : dynamicLCAStepFn lca (.parent Y) = (lca, some y') := by
    rw [dynamicLCAStepFn_parent, hlca_parY]
  have hY_lca_leaf : lca.IsLeaf Y := by
    refine ⟨hlca_nodes_orig ▸ hY_mem, by rw [hr.lca_root, hY_eq]; simp, fun q hq hpq ↦ ?_⟩
    have hqT : q ∈ T.stNodes := hlca_nodes_orig ▸ hq
    exact T.stParent_not_mem_stLeaves hqT ((hlca_par_orig q hqT).symm.trans hpq) hY_leaf
  have hstep_del : dynamicLCAStepFn lca (.deleteLeaf Y) = (lca.deleteLeaf Y hY_lca_leaf, ()) := by
    rw [dynamicLCAStepFn_deleteLeaf, dite_eq_left hY_lca_leaf]
  set lca₁ := lca.deleteLeaf Y hY_lca_leaf
  have hYf_in : (Y, false) ∈ cp.elems := (hr.euler.mem_iff _).mpr hY_mem
  have hdll1 := stDllDelete_spec (lca := lca₁) (dict := dict) hYf_in hr.dll
  set s₁ := (STLowerSpec α).clientState (((cp, lca₁), dict), tbl) (stDllDelete (Y, false))
  set cp₁ := (coloredPredStepFn cp (.delete (Y, false))).1
  have hs₁_eq : s₁ = (((cp₁, lca₁), dict), s₁.2) := Prod.ext hdll1.2.1 rfl
  have hYt_in₁ : (Y, true) ∈ cp₁.elems := by
    rw [hdll1.2.2.1, List.Nodup.mem_erase_iff hr.euler.nodup]
    exact ⟨by simp, (hr.euler.mem_iff _).mpr hY_mem⟩
  have hdll2 := stDllDelete_spec (cp := cp₁) (lca := lca₁) (dict := dict) (tbl := s₁.2)
    hYt_in₁ hdll1.2.2.2.2.1
  set s₂ := (STLowerSpec α).clientState (((cp₁, lca₁), dict), s₁.2) (stDllDelete (Y, true))
  set cp₂ := (coloredPredStepFn cp₁ (.delete (Y, true))).1
  have hs₂_eq : s₂ = (((cp₂, lca₁), dict), s₂.2) := Prod.ext hdll2.2.1 rfl
  have hcp₂_elems : cp₂.elems = (cp.elems.erase (Y, false)).erase (Y, true) := by
    rw [hdll2.2.2.1, hdll1.2.2.1]
  have hcp₂_mem : ∀ t, t ∈ cp₂.elems ↔ t.1 ∈ T.stNodes.erase Y := fun t ↦ by
    rw [hcp₂_elems, List.Nodup.mem_erase_iff (hr.euler.nodup.erase _),
      List.Nodup.mem_erase_iff hr.euler.nodup, hr.euler.mem_iff, Finset.mem_erase]
    rcases t with ⟨q, flag⟩; cases flag <;> simp
  have hXf_in₂ : (X, false) ∈ cp₂.elems :=
    (hcp₂_mem _).mpr (Finset.mem_erase.mpr ⟨hX_ne_Y, hX_mem⟩)
  have hXt_in₂ : (X, true) ∈ cp₂.elems :=
    (hcp₂_mem _).mpr (Finset.mem_erase.mpr ⟨hX_ne_Y, hX_mem⟩)
  have hstep_uc1 : coloredPredStepFn cp₂ (.uncolor (X, false) c) =
      ((coloredPredStepFn cp₂ (.uncolor (X, false) c)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₃ := (coloredPredStepFn cp₂ (.uncolor (X, false) c)).1
  have hcp₃_elems : cp₃.elems = cp₂.elems := by simp [cp₃]
  have hcp₃_cols : cp₃.colors =
      Function.update cp₂.colors (X, false) ((cp₂.colors (X, false)).erase c) := by
    simp [cp₃]
  have hXt_in₃ : (X, true) ∈ cp₃.elems := hcp₃_elems ▸ hXt_in₂
  have hstep_uc2 : coloredPredStepFn cp₃ (.uncolor (X, true) c) =
      ((coloredPredStepFn cp₃ (.uncolor (X, true) c)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₄ := (coloredPredStepFn cp₃ (.uncolor (X, true) c)).1
  have hcp₄_elems : cp₄.elems = cp₂.elems := by
    rw [← hcp₃_elems]; simp [cp₄]
  have hcp₄_cols : ∀ t ∈ cp₄.elems, ∀ b,
      b ∈ cp₄.colors t ↔ t.1 ∈ T.stNodes.erase Y ∧ some b :: t.1 ∈ T.stNodes.erase Y := by
    intro t ht b
    have ht_er : t.1 ∈ T.stNodes.erase Y := (hcp₂_mem t).mp (hcp₄_elems ▸ ht)
    obtain ⟨ht_neY, ht_T⟩ := Finset.mem_erase.mp ht_er
    have htcp : t ∈ cp.elems := (hr.euler.mem_iff t).mpr ht_T
    have hcp₂_t : cp₂.colors t = cp.colors t := by
      rw [hdll2.2.2.2.1, hdll1.2.2.2.1,
        Function.update_of_ne (fun h ↦ ht_neY (congrArg Prod.fst h)),
        Function.update_of_ne (fun h ↦ ht_neY (congrArg Prod.fst h))]
    have hcp₄_eq : cp₄.colors =
        Function.update cp₃.colors (X, true) ((cp₃.colors (X, true)).erase c) := by
      simp [cp₄]
    rw [hcp₄_eq]
    by_cases htX : t.1 = X
    · have hcol : (Function.update cp₃.colors (X, true) ((cp₃.colors (X, true)).erase c)) t =
          (cp.colors t).erase c := by
        rcases t with ⟨q, flag⟩; dsimp only at htX; subst htX
        cases flag
        · rw [Function.update_of_ne (by simp), hcp₃_cols, Function.update_self, hcp₂_t]
        · rw [Function.update_self, hcp₃_cols, Function.update_of_ne (by simp), hcp₂_t]
      rw [hcol, Finset.mem_erase, hr.colors_eq t htcp b, htX]
      simp only [Trie.stIsMarked_iff, Finset.mem_erase]
      constructor
      · rintro ⟨hbc, _, hmem⟩
        exact ⟨⟨hX_ne_Y, hX_mem⟩,
          fun h ↦ hbc (Option.some.inj (List.cons.inj (h.trans hY_eq)).1), hmem⟩
      · rintro ⟨_, hne, hmem⟩
        exact ⟨fun h ↦ hne (by rw [h, hY_eq]), hX_mem, hmem⟩
    · have hne1 : t ≠ (X, false) := fun h ↦ htX (congrArg Prod.fst h)
      have hne2 : t ≠ (X, true) := fun h ↦ htX (congrArg Prod.fst h)
      rw [Function.update_of_ne hne2, hcp₃_cols, Function.update_of_ne hne1, hcp₂_t,
        hr.colors_eq t htcp b]
      have hneY : some b :: t.1 ≠ Y := fun h ↦ htX (List.cons.inj (h.trans hY_eq)).2
      simp [Trie.stIsMarked_iff, ht_neY, ht_T, hneY]
  have hstep_dict : edgeDictStepFn dict (.delete X c) =
      (Function.update dict X (Function.update (dict X) c none), ()) := rfl
  set dict₁ := Function.update dict X (Function.update (dict X) c none)
  have hdict₁_eq : ∀ q b, dict₁ q b =
      if q ∈ T.stNodes.erase Y ∧ some b :: q ∈ T.stNodes.erase Y
      then some (some b :: q) else none := by
    intro q b
    dsimp only [dict₁]
    by_cases hqX : q = X
    · subst hqX
      rw [Function.update_self]
      by_cases hbc : b = c
      · subst hbc; rw [Function.update_self]; simp [hY_eq]
      · rw [Function.update_of_ne hbc, hdict_orig X b, stWeinerMap_eq_ite]
        simp only [Trie.stIsMarked_iff]
        have hneY : some b :: X ≠ Y :=
          fun h ↦ hbc (Option.some.inj (List.cons.inj (h.trans hY_eq)).1)
        by_cases hm : X ∈ T.stNodes ∧ some b :: X ∈ T.stNodes <;>
          simp [hm, hX_ne_Y, hX_mem, hneY]
    · rw [Function.update_of_ne hqX, hdict_orig q b, stWeinerMap_eq_ite]
      simp only [Trie.stIsMarked_iff]
      by_cases hqY : q = Y
      · subst hqY
        have hnotmk : ¬ (Y ∈ T.stNodes ∧ some b :: Y ∈ T.stNodes) := T.stLeaf_not_marked hv b
        simp [hnotmk]
      · have hneY : some b :: q ≠ Y := fun h ↦ hqX (List.cons.inj (h.trans hY_eq)).2
        by_cases hm : q ∈ T.stNodes ∧ some b :: q ∈ T.stNodes <;>
          simp [hm, hqY, hneY]
  have hcc_y' : s₂.2 (.childCountKey y') = .cnt (T.stChildren y').card := by
    rw [hdll2.2.2.2.2.2.1, hdll1.2.2.2.2.2.1]; exact hcc_orig y' hy'_mem
  have hnd_s₂ : s₂.2 .nodesKey = .nodeset T.stNodes := by
    rw [hdll2.2.2.2.2.2.2.1, hdll1.2.2.2.2.2.2.1, hr.nodes_eq]
  have hnd_upd : Function.update s₂.2 (.childCountKey y') (.cnt ((T.stChildren y').card - 1))
      .nodesKey = .nodeset T.stNodes := by
    rw [Function.update_of_ne (by intro h; cases h), hnd_s₂]
  set tbl₁ := Function.update (Function.update s₂.2 (.childCountKey y')
    (.cnt ((T.stChildren y').card - 1))) .nodesKey (.nodeset (T.stNodes.erase Y))
  have hdll_tbl₁ : DLLRep cp₄.elems (fun t ↦ stDecodeTok (tbl₁ (.prevTokKey t)))
      (fun t ↦ stDecodeTok (tbl₁ (.nextTokKey t))) := by
    have hpeq : (fun t ↦ stDecodeTok (tbl₁ (.prevTokKey t))) =
        fun t ↦ stDecodeTok (s₂.2 (.prevTokKey t)) := by
      funext t; dsimp only [tbl₁]
      rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h)]
    have hneq : (fun t ↦ stDecodeTok (tbl₁ (.nextTokKey t))) =
        fun t ↦ stDecodeTok (s₂.2 (.nextTokKey t)) := by
      funext t; dsimp only [tbl₁]
      rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h)]
    rw [hcp₄_elems, hpeq, hneq]; exact hdll2.2.2.2.2.1
  let contFn : List (Option α) → ℕ → (STLowerSpec α).Client Unit := fun qy' cc ↦
    if qy' ≠ [] ∧ cc = 2 then
      match qy' with
      | some c' :: x' =>
        .liftBind (.inl (.inl (.inr (.contractNode (some c' :: x'))))) fun _ ↦
          (stDllDelete (some c' :: x', false)).bind fun _ ↦
            (stDllDelete (some c' :: x', true)).bind fun _ ↦
              .liftBind (.inl (.inl (.inl (.uncolor (x', false) c')))) fun _ ↦
                .liftBind (.inl (.inl (.inl (.uncolor (x', true) c')))) fun _ ↦
                  .liftBind (.inl (.inr (.delete x' c'))) fun _ ↦
                    .liftBind (.inr (.get .nodesKey)) fun mvS2 ↦
                      (STLowerSpec α).call (.inr (.set .nodesKey
                        (.nodeset ((stDecodeNodeSet mvS2).erase (some c' :: x')))))
      | _ => .pure ()
    else .pure ()
  let cont : (STLowerSpec α).Client Unit := contFn y' (T.stChildren y').card
  have hprog_eq : stDynamicMethods (.deleteLeaf (u ++ [c])) =
      .liftBind (.inl (.inl (.inr (.parent Y)))) fun oy' ↦
        match oy' with
        | none => .pure ()
        | some qy' =>
          .liftBind (.inl (.inl (.inr (.deleteLeaf Y)))) fun _ ↦
            (stDllDelete (Y, false)).bind fun _ ↦
              (stDllDelete (Y, true)).bind fun _ ↦
                .liftBind (.inl (.inl (.inl (.uncolor (X, false) c)))) fun _ ↦
                  .liftBind (.inl (.inl (.inl (.uncolor (X, true) c)))) fun _ ↦
                    .liftBind (.inl (.inr (.delete X c))) fun _ ↦
                      .liftBind (.inr (.get (.childCountKey qy'))) fun mvCC ↦
                        let cc := stDecodeCnt mvCC
                        .liftBind (.inr (.set (.childCountKey qy') (.cnt (cc - 1)))) fun _ ↦
                          .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                            .liftBind (.inr (.set .nodesKey
                              (.nodeset ((stDecodeNodeSet mvS).erase Y)))) fun _ ↦
                              contFn qy' cc := by
    rw [stDynamicMethods_deleteLeaf]
    change (match Y with | some c :: X => _ | _ => _) = _
    rw [hY_eq]; dsimp only
    congr 1; funext oy'; cases oy' with
    | none => rfl
    | some qy' =>
      dsimp only
      congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
      congr 1; funext _; congr 1; funext _; congr 1; funext mvCC; congr 1; funext _
      congr 1; funext mvS; congr 1; funext _
      dsimp only [contFn]
      split_ifs
      · cases qy' with
        | nil => rfl
        | cons a tl => cases a <;> rfl
      · rfl
  have hcont :
      (STLowerSpec α).ValidHistory (((cp₄, lca₁), dict₁), tbl₁)
        ((STLowerSpec α).clientHistory (((cp₄, lca₁), dict₁), tbl₁) cont) ∧
      STRep (T.deleteLeaf (u ++ [c]) hv)
        ((STLowerSpec α).clientState (((cp₄, lca₁), dict₁), tbl₁) cont) ∧
      STLowerCostBound (((cp₄, lca₁), dict₁), tbl₁) cont 4 1 1 10 := by
    by_cases hcon : y' ≠ [] ∧ (T.stChildren y').card = 2
    · obtain ⟨hy'_ne_nil, hcard2⟩ := hcon
      obtain ⟨hnodes', w, hw_ch, hw_neY, hpar_w', hpar_old'⟩ := hdel.2.2 ⟨hy'_ne_nil, hcard2⟩
      have hy'_pref_Y : y' <+: some c :: X :=
        hY_eq ▸ (longestStrictPrefixIn_eq_some_iff.mp hy'_par).2.1
      cases hy'_eq : y' with
      | nil => exact absurd hy'_eq hy'_ne_nil
      | cons a x' =>
        rw [hy'_eq] at hy'_pref_Y
        rcases List.cons_prefix_cons.mp hy'_pref_Y with ⟨rfl, _⟩
        have hcont_eq : cont =
            .liftBind (.inl (.inl (.inr (.contractNode (some c :: x'))))) fun _ ↦
              (stDllDelete (some c :: x', false)).bind fun _ ↦
                (stDllDelete (some c :: x', true)).bind fun _ ↦
                  .liftBind (.inl (.inl (.inl (.uncolor (x', false) c)))) fun _ ↦
                    .liftBind (.inl (.inl (.inl (.uncolor (x', true) c)))) fun _ ↦
                      .liftBind (.inl (.inr (.delete x' c))) fun _ ↦
                        .liftBind (.inr (.get .nodesKey)) fun mvS2 ↦
                          (STLowerSpec α).call (.inr (.set .nodesKey
                            (.nodeset ((stDecodeNodeSet mvS2).erase (some c :: x'))))) := by
          dsimp only [cont, contFn]
          rw [ite_eq_left ⟨hy'_ne_nil, hcard2⟩]
          simp only [hy'_eq]
        rw [hcont_eq]
        exact stDeleteContract_spec hv (hy'_eq ▸ hy'_par) (hy'_eq ▸ hcard2) (hy'_eq ▸ hnodes')
          (hy'_eq ▸ hw_ch) hw_neY (hy'_eq ▸ hpar_w') hpar_old'
          (by rw [hcp₄_elems, hcp₂_elems]
              exact stEulerRep_deleteAndContract hr.euler (hy'_eq ▸ hnodes'))
          (fun t ↦ by rw [hcp₄_elems]; exact hcp₂_mem t)
          hcp₄_cols hr.lca_root
          (by simp [lca₁, hlca_nodes_orig, Y])
          (fun q hq ↦ by
            obtain ⟨hqY, hqT⟩ := Finset.mem_erase.mp hq
            change (lca.deleteLeaf Y hY_lca_leaf).parent q = T.stParent q
            rw [RootedTree.deleteLeaf_parent, Function.update_of_ne hqY, hlca_par_orig q hqT])
          hdict₁_eq
          (fun q hq ↦ by
            obtain ⟨hq_ney', hq_erY⟩ := Finset.mem_erase.mp (hnodes' ▸ hq)
            obtain ⟨_, hqT⟩ := Finset.mem_erase.mp hq_erY
            dsimp only [tbl₁]
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ hq_ney' (STMetaKey.childCountKey.inj h)),
              hdll2.2.2.2.2.2.1, hdll1.2.2.2.2.2.1]
            exact hcc_orig q hqT)
          hdll_tbl₁ (by dsimp only [tbl₁]; rw [Function.update_self])
    · have hkeep : y' = [] ∨ 3 ≤ (T.stChildren y').card := by
        by_cases hy0 : y' = []
        · exact Or.inl hy0
        · right
          have h2 := T.two_le_card_stChildren_of_internal hy'_mem hy0
            (T.stParent_not_mem_stLeaves hY_mem hy'_par)
          have hne2 : (T.stChildren y').card ≠ 2 := fun h ↦ hcon ⟨hy0, h⟩
          omega
      obtain ⟨hnodes', hpar_old'⟩ := hdel.2.1 hkeep
      have hcont_eq : cont = .pure () := by dsimp only [cont, contFn]; rw [ite_eq_right hcon]
      rw [hcont_eq]
      refine ⟨trivial, ?_, fun _ _ _ _ _ _ _ _ ↦ Nat.zero_le _⟩
      rw [st_st_pure]
      refine
        { euler := by rw [hcp₄_elems, hcp₂_elems]; exact stEulerRep_erase_node hr.euler hnodes'
          colors_eq := fun t ht b ↦ by
            dsimp only; rw [hcp₄_cols t ht b]; simp [Trie.stIsMarked_iff, hnodes', Y]
          lca_root := hr.lca_root
          lca_nodes := by simp [lca₁, hlca_nodes_orig, hnodes', Y]
          lca_parent := fun q hq ↦ by
            obtain ⟨hq_neY, hqT⟩ := Finset.mem_erase.mp (hnodes' ▸ hq)
            change (lca.deleteLeaf Y hY_lca_leaf).parent q = _
            rw [RootedTree.deleteLeaf_parent, Function.update_of_ne hq_neY, hlca_par_orig q hqT,
              hpar_old' q hq]
          dict_eq := fun q b ↦ by
            rw [stWeinerMap_eq_ite]; simp only [Trie.stIsMarked_iff]
            rw [hdict₁_eq q b]
            by_cases hm : q ∈ T.stNodes.erase Y ∧ some b :: q ∈ T.stNodes.erase Y <;>
              simp [hm, hnodes', Y]
          childCount_eq := fun q hq ↦ by
            dsimp only [tbl₁]
            obtain ⟨hq_neY, hqT⟩ := Finset.mem_erase.mp (hnodes' ▸ hq)
            rw [Function.update_of_ne (by intro h; cases h)]
            by_cases hqy' : q = y'
            · subst hqy'
              rw [Function.update_self]
              have hch : (T.deleteLeaf (u ++ [c]) hv).stChildren q = (T.stChildren q).erase Y := by
                ext r
                simp only [Trie.stChildren_eq_filter, hnodes', Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨hrY, hrT⟩, hpr⟩
                  exact ⟨hrY, hrT,
                    (hpar_old' r (hnodes' ▸ Finset.mem_erase.mpr ⟨hrY, hrT⟩)).symm.trans hpr⟩
                · rintro ⟨hrY, hrT, hpr⟩
                  exact ⟨⟨hrY, hrT⟩,
                    (hpar_old' r (hnodes' ▸ Finset.mem_erase.mpr ⟨hrY, hrT⟩)).trans hpr⟩
              rw [hch, Finset.card_erase_of_mem
                (show Y ∈ T.stChildren q from Finset.mem_filter.mpr ⟨hY_mem, hy'_par⟩)]
            · rw [Function.update_of_ne (fun h ↦ hqy' (STMetaKey.childCountKey.inj h)),
                hdll2.2.2.2.2.2.1, hdll1.2.2.2.2.2.1]
              have hch : (T.deleteLeaf (u ++ [c]) hv).stChildren q = T.stChildren q := by
                ext r
                simp only [Trie.stChildren_eq_filter, hnodes', Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨hrY, hrT⟩, hpr⟩
                  exact ⟨hrT,
                    (hpar_old' r (hnodes' ▸ Finset.mem_erase.mpr ⟨hrY, hrT⟩)).symm.trans hpr⟩
                · rintro ⟨hrT, hpr⟩
                  have hrY : r ≠ Y := fun h ↦ by
                    rw [h, hy'_par] at hpr; exact hqy' (Option.some.inj hpr).symm
                  exact ⟨⟨hrY, hrT⟩,
                    (hpar_old' r (hnodes' ▸ Finset.mem_erase.mpr ⟨hrY, hrT⟩)).trans hpr⟩
              rw [hch]; exact hcc_orig q hqT
          dll := hdll_tbl₁
          nodes_eq := by dsimp only [tbl₁]; rw [Function.update_self, hnodes'] }
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [hprog_eq]
    rw [st_vh_lca hstep_par]; refine ⟨by change Y ∈ lca.nodes; rw [hlca_nodes_orig]; exact hY_mem,
      ?_⟩
    rw [st_vh_lca hstep_del]; refine ⟨hY_lca_leaf, ?_⟩
    rw [(st_bind_spec _ _ _).1]; refine ⟨hdll1.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₁ ((STLowerSpec α).clientHistory s₁ _)
    rw [hs₁_eq, (st_bind_spec _ _ _).1]; refine ⟨hdll2.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₂ ((STLowerSpec α).clientHistory s₂ _)
    rw [hs₂_eq, st_vh_cp hstep_uc1]; refine ⟨hXf_in₂, ?_⟩
    rw [st_vh_cp hstep_uc2]; refine ⟨hXt_in₃, ?_⟩
    rw [st_vh_dict hstep_dict, st_vh_get hcc_y']; simp only [stDecodeCnt_cnt]
    rw [st_vh_set, st_vh_get hnd_upd]; simp only [stDecodeNodeSet_nodeset]
    rw [st_vh_set]; exact hcont.1
  · dsimp only; rw [hprog_eq]
    rw [st_st_lca hstep_par, st_st_lca hstep_del, (st_bind_spec _ _ _).2.2.1]
    change STRep _ ((STLowerSpec α).clientState s₁ _)
    rw [hs₁_eq, (st_bind_spec _ _ _).2.2.1]
    change STRep _ ((STLowerSpec α).clientState s₂ _)
    rw [hs₂_eq, st_st_cp hstep_uc1, st_st_cp hstep_uc2, st_st_dict hstep_dict,
      st_st_get hcc_y']; simp only [stDecodeCnt_cnt]
    rw [st_st_set, st_st_get hnd_upd]; simp only [stDecodeNodeSet_nodeset]
    rw [st_st_set]; exact hcont.2.1
  · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
    dsimp only; rw [hprog_eq]
    rw [st_cost_lca ch hstep_par, st_cost_lca ch hstep_del, (st_bind_spec _ _ _).2.2.2 ch]
    change _ + (_ + (_ +
      (STLowerSpec α).totalCost ch s₁ ((STLowerSpec α).clientHistory s₁ _))) ≤ _
    rw [hs₁_eq, (st_bind_spec _ _ _).2.2.2 ch]
    change _ + (_ + (_ + (_ +
      (STLowerSpec α).totalCost ch s₂ ((STLowerSpec α).clientHistory s₂ _)))) ≤ _
    rw [hs₂_eq, st_cost_cp ch hstep_uc1, st_cost_cp ch hstep_uc2, st_cost_dict ch hstep_dict,
      st_cost_get ch hcc_y']; simp only [stDecodeCnt_cnt]
    rw [st_cost_set, st_cost_get ch hnd_upd]; simp only [stDecodeNodeSet_nodeset]
    rw [st_cost_set]
    refine le_trans ?_
      (by omega : lcaCost + (lcaCost + ((cpCost + 4) + ((cpCost + 4) + (cpCost + (cpCost +
        (dictCost + (1 + (1 + (1 + (1 + (4 * cpCost + 1 * lcaCost + 1 * dictCost + 10))))))))))) ≤
        8 * cpCost + 3 * lcaCost + 2 * dictCost + 22)
    exact add_le_add (hlcaC _ _) (add_le_add (hlcaC _ _)
      (add_le_add (hdll1.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
        (add_le_add (hdll2.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
          (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hdictC _ _)
            (add_le_add (hstC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _)
              (add_le_add (hstC _ _)
                (hcont.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC)))))))))))

/-- Unified lower-cost bound for any valid operation of `stDynamicMethods`. -/
theorem stDynamicMethods_cost_le
    (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    (cpCost lcaCost dictCost : ℕ)
    (hcpC : ∀ st op, ch st (.inl (.inl (.inl op))) ≤ cpCost)
    (hlcaC : ∀ st op, ch st (.inl (.inl (.inr op))) ≤ lcaCost)
    (hdictC : ∀ st op, ch st (.inl (.inr op)) ≤ dictCost)
    (hstC : ∀ st op, ch st (.inr op) ≤ 1)
    {T : Trie α} {s : (STLowerSpec α).State} (hr : STRep T s)
    (o : DynamicSuffixTreeOp α) (hv : dynamicSuffixTreeValid T o) :
    (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s (stDynamicMethods o)) ≤
      10 * cpCost + 4 * lcaCost + 4 * dictCost + 29 := by
  cases o with
  | insertLeaf u c =>
    exact (stDynamic_insertLeaf_spec hr hv.1 hv.2).2.2 ch cpCost lcaCost dictCost
      hcpC hlcaC hdictC hstC
  | deleteLeaf v =>
    have h := (stDynamic_deleteLeaf_spec hr hv).2.2 ch cpCost lcaCost dictCost
      hcpC hlcaC hdictC hstC
    omega
  | queryNodes =>
    rw [stDynamicMethods_queryNodes]
    change ch s (.inr (.get .nodesKey)) + 0 ≤ _
    have h1 := hstC s (.get .nodesKey); omega
  | queryParent x =>
    rw [stDynamicMethods_queryParent]
    change ch s (.inl (.inl (.inr (.parent x)))) + 0 ≤ _
    have h1 := hlcaC s (.parent x); omega
  | queryLca x y =>
    rw [stDynamicMethods_queryLca]
    change ch s (.inl (.inl (.inr (.lca x y)))) + 0 ≤ _
    have h1 := hlcaC s (.lca x y); omega

end STDynamicOps

end Papers.arxiv_2601_16485
