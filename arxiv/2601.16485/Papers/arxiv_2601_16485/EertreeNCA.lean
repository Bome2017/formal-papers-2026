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

public import Papers.arxiv_2601_16485.EertreeNCACore
public import Papers.arxiv_2601_16485.EertreeQuickLink
public import Papers.arxiv_2601_16485.EertreePersistent

/-!
# Online EERTREE via Direct Links and Semi-Dynamic NCA (Section 4.1.3 & 4.1.4)

This module proves the semantic modules, complexity transport theorems, unconditional AVL
instantiations, and non-vacuity witness for **Algorithm 3** (*Colored Ancestor* method) of
`arXiv:2601.16485`:

- **Exact Corollary 5 Bullet 3 (`cor:dpal_deletion`, `main.tex:1138-1141`)**:
  `eertreeDynamicNCAModule`, `cor5_bullet3_dlink_nca_deletion`,
  `cor5_bullet3_dlink_nca_deletion_cp` — fully dynamic insert-leaf + delete-leaf EERTREE
  maintenance in `O(CP(D, σ))` per operation and `O(N)` space (`EertreeNCARep.space_bounds`).
- **Exact Theorem 4 & Corollary 4 (`thm:eertree_online_dlink_nca`,
  `cor:eertree_online_dlink_nca`, `main.tex:1079-1084`)**:
  `eertreeIncrNCAModule`, `thm_eertree_online_dlink_nca`, `cor_eertree_online_dlink_nca` —
  incremental online EERTREE and distinct-palindrome maintenance in `O(CP_incr(D, σ))` per
  operation (`O(N * CP_incr(D, σ))` total) and `O(N)` space.
- **Unconditional AVL instantiations** (`avlEertreeDynamicNCAImpl`, `avlEertreeDynamicNCA_bound`,
  `avlEertreeIncrNCAImpl`, `avlEertreeIncrNCA_bound`) under standard Lean axioms and a concrete
  **Section 4.1 non-vacuity witness** (`section4_eertree_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section EertreeNCAModuleProofs

variable {α : Type} [DecidableEq α]

/-- Bundled validity, exact representation preservation, and uniform lower-call cost bound for
`EertreeNCALowerSpec` client programs. -/
private abbrev EertreeNCASpec (s : (EertreeNCALowerSpec α).State) (T' : Trie α)
    (prog : (EertreeNCALowerSpec α).Client Unit) (n a b c : ℕ) : Prop :=
  (EertreeNCALowerSpec α).ValidHistory s ((EertreeNCALowerSpec α).clientHistory s prog) ∧
  (EertreeNCALowerSpec α).clientResult s prog = () ∧
  EertreeNCARep T' ((EertreeNCALowerSpec α).clientState s prog) ∧
  ∀ (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    (ncaCost : ℕ → ℕ) (edgeCost : ℕ),
    (∀ st op, ch st (.inl (.inl op)) ≤ ncaCost st.1.1.nodes.card) →
    (∀ st op, ch st (.inl (.inr op)) ≤ edgeCost) →
    (∀ st op, ch st (.inr op) ≤ 1) →
    (EertreeNCALowerSpec α).totalCost ch s ((EertreeNCALowerSpec α).clientHistory s prog) ≤
      a * ncaCost n + b * edgeCost + c

/-- Specification of `eertreeNCAFinish` on a fresh palindrome `wrap c par = lps (u++[c])` with
suffix link `sl = lps (wrap c par).tail`. -/
private theorem eertreeNCAFinish_spec {T : Trie α} {nca : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    (hr : EertreeNCARep T ((nca, ed), tbl)) {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) {par : EertreeNode α}
    (hpar_mem : par ∈ T.eertreeNodes) (hpar_wrap : EertreeNode.wrap c par = lps (u ++ [c]))
    (hnew_not : EertreeNode.wrap c par ∉ T.distinctPalindromes)
    {sl : List α} (hsl_eq : sl = lps (EertreeNode.wrap c par).tail)
    (hsl_mem : sl ∈ T.distinctPalindromes) :
    EertreeNCASpec ((nca, ed), tbl) (T.insertLeaf u c hu) (eertreeNCAFinish u c par sl)
      T.distinctPalindromes.card 1 1 9 := by
  have hnew_pal : (EertreeNode.wrap c par).Palindrome := hpar_wrap ▸ palindrome_lps (u ++ [c])
  have hnew_ne : EertreeNode.wrap c par ≠ [] :=
    fun h0 ↦ hnew_not (h0 ▸ T.nil_mem_distinctPalindromes)
  have hsl_lt : sl.length < (EertreeNode.wrap c par).length := by
    cases hnp : EertreeNode.wrap c par with
    | nil => exact absurd hnp hnew_ne
    | cons a rest =>
      have := (lps_isSuffix rest).length_le
      simp only [hsl_eq, hnp, List.tail_cons, List.length_cons]; omega
  have hcol_eq : precChar (u ++ [c]) (u ++ [c]).length sl.length =
      slinkPrecChar (some (EertreeNode.wrap c par)) := by
    rw [precChar_of_suffix (hpar_wrap ▸ lps_isSuffix (u ++ [c])) hsl_lt]
    cases hnp : EertreeNode.wrap c par with
    | nil => exact absurd hnp hnew_ne
    | cons a rest => simp [hsl_eq, hnp]
  obtain ⟨colB, hcolB⟩ := slinkPrecChar_isSome hnew_ne
  have hcol_getD : (precChar (u ++ [c]) (u ++ [c]).length sl.length).getD c = colB := by
    rw [hcol_eq, hcolB]; rfl
  have hsl_nca : sl ∈ nca.nodes := hr.nca_nodes ▸ hsl_mem
  have hnew_not_nca : EertreeNode.wrap c par ∉ nca.nodes := hr.nca_nodes ▸ hnew_not
  have hstep_ins_ed :
      edgeDictStepFn ed (.insert ⟨par⟩ c ⟨some (EertreeNode.wrap c par)⟩) =
        (Function.update ed ⟨par⟩
          (Function.update (ed ⟨par⟩) c (some ⟨some (EertreeNode.wrap c par)⟩)), ()) := rfl
  have hstep_ins_nca :
      semiDynamicNCAStepFn nca (.insertLeaf sl (EertreeNode.wrap c par) colB) =
        (nca.insertLeaf sl (EertreeNode.wrap c par) colB hsl_nca hnew_not_nca, ()) := by
    simp [dite_eq_left (And.intro hsl_nca hnew_not_nca)]
  have hdp_ins : (T.insertLeaf u c hu).distinctPalindromes =
      insert (EertreeNode.wrap c par) T.distinctPalindromes := by
    rw [T.distinctPalindromes_insertLeaf hu, hpar_wrap]
  have hen_ins : (T.insertLeaf u c hu).eertreeNodes =
      insert (some (EertreeNode.wrap c par)) T.eertreeNodes := by
    simp only [Trie.eertreeNodes_eq_insert_image, hdp_ins, Finset.image_insert]
    exact Finset.insert_comm none (some (EertreeNode.wrap c par)) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eertreeNCAFinish_eq_liftBind]; dsimp only
    rw [hcol_getD, eertreeNCA_vh_ed hstep_ins_ed, eertreeNCA_vh_nca hstep_ins_nca]
    refine ⟨⟨hsl_nca, hnew_not_nca⟩, ?_⟩
    rw [eertreeNCA_vh_set, eertreeNCA_vh_set, eertreeNCA_vh_set, eertreeNCA_vh_get,
      eertreeNCA_vh_set, eertreeNCA_vh_set, eertreeNCA_vh_set, eertreeNCA_vh_get]
    exact eertreeNCA_vh_call_set _ _ _
  · exact Subsingleton.elim _ _
  · rw [eertreeNCAFinish_eq_liftBind]; dsimp only
    rw [hcol_getD, eertreeNCA_st_ed hstep_ins_ed, eertreeNCA_st_nca hstep_ins_nca,
      eertreeNCA_st_set, eertreeNCA_st_set, eertreeNCA_st_set, eertreeNCA_st_get,
      eertreeNCA_st_set, eertreeNCA_st_set, eertreeNCA_st_set, eertreeNCA_st_get]
    have hcc_get :
        (Function.update
          (Function.update
            (Function.update tbl (.lpsKey (u ++ [c])) (.pal (EertreeNode.wrap c par)))
            (.slinkKey (EertreeNode.wrap c par)) (.pal sl))
          (.inCountKey (EertreeNode.wrap c par)) (.cnt 1)) (.childCountKey par) =
        .cnt (T.distinctPalindromes.filter fun q ↦ isEertreeChildOf par q = true).card := by
      rw [Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h)]
      exact hr.childCount_eq par hpar_mem
    dsimp only; rw [hcc_get]
    have hpals_get :
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update tbl (.lpsKey (u ++ [c])) (.pal (EertreeNode.wrap c par)))
                  (.slinkKey (EertreeNode.wrap c par)) (.pal sl))
                (.inCountKey (EertreeNode.wrap c par)) (.cnt 1))
              (.childCountKey par)
              (.cnt (decodeCnt (α := α) (.cnt (T.distinctPalindromes.filter
                fun q ↦ isEertreeChildOf par q = true).card) + 1)))
            (.childCountKey (some (EertreeNode.wrap c par))) (.cnt 0))
          (.parentEdgeKey (EertreeNode.wrap c par)) (.pedge (some (par, c)))) .palsKey =
        .palset T.distinctPalindromes := by
      rw [Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h)]
      exact hr.pals_eq
    rw [hpals_get]
    change EertreeNCARep (T.insertLeaf u c hu)
      ((nca.insertLeaf sl (EertreeNode.wrap c par) colB hsl_nca hnew_not_nca, _), _)
    have hnd : nca.nodes = T.distinctPalindromes := hr.nca_nodes
    refine
      { nca_root := hr.nca_root
        nca_nodes := by simp [hnd, hdp_ins]
        nca_parent := fun q hq hqne ↦ by
          rw [hdp_ins, Finset.mem_insert] at hq
          rcases hq with rfl | hqT
          · simp [hsl_eq]
          · have hq_ne : q ≠ EertreeNode.wrap c par := fun h ↦ hnew_not (h ▸ hqT)
            simp only [ColoredTree.insertLeaf_parent, Function.update_of_ne hq_ne]
            exact hr.nca_parent q hqT hqne
        nca_color := fun q hq ↦ by
          rw [hdp_ins, Finset.mem_insert] at hq
          rcases hq with rfl | hqT
          · simp [hcolB]
          · have hq_ne : q ≠ EertreeNode.wrap c par := fun h ↦ hnew_not (h ▸ hqT)
            simp only [ColoredTree.insertLeaf_color, Function.update_of_ne hq_ne]
            exact hr.nca_color q hqT
        edges_eq := fun k b ↦ by
          by_cases hkb : k = ⟨par⟩ ∧ b = c
          · rcases hkb with ⟨rfl, rfl⟩
            simp [eertreeKeyEdgeMap_eq_ite, hdp_ins, hen_ins, hpar_mem]
          · have hupd :
                Function.update ed ⟨par⟩
                  (Function.update (ed ⟨par⟩) c (some ⟨some (EertreeNode.wrap c par)⟩))
                  k b = ed k b := by
              by_cases hk : k = ⟨par⟩
              · subst hk; simp [Function.update_of_ne (fun h ↦ hkb ⟨rfl, h⟩)]
              · simp [Function.update_of_ne hk]
            have hed_kb : ed k b = eertreeKeyEdgeMap T k b := hr.edges_eq k b
            change Function.update ed ⟨par⟩ _ k b = _
            rw [hupd, hed_kb, eertreeKeyEdgeMap_eq_ite, eertreeKeyEdgeMap_eq_ite]
            have hne_wrap : EertreeNode.wrap b k.node ≠ EertreeNode.wrap c par := fun h ↦ by
              obtain ⟨hx, hc⟩ := eertreeNode_wrap_injective h
              exact hkb ⟨EertreeKey.ext hx, hc⟩
            have hmem_dp :
                EertreeNode.wrap b k.node ∈ (T.insertLeaf u c hu).distinctPalindromes ↔
                  EertreeNode.wrap b k.node ∈ T.distinctPalindromes := by
              rw [hdp_ins, Finset.mem_insert]; exact ⟨fun h ↦ h.resolve_left hne_wrap, Or.inr⟩
            have hiff :
                (k.node ∈ (T.insertLeaf u c hu).eertreeNodes ∧
                  EertreeNode.wrap b k.node ∈ (T.insertLeaf u c hu).distinctPalindromes) ↔
                (k.node ∈ T.eertreeNodes ∧
                  EertreeNode.wrap b k.node ∈ T.distinctPalindromes) := by
              rw [hen_ins, Finset.mem_insert, hmem_dp]
              constructor
              · rintro ⟨heq | hkT, hwT⟩
                · rw [heq] at hwT; exact absurd hwT (wrap_not_mem_of_not_mem hnew_not b)
                · exact ⟨hkT, hwT⟩
              · rintro ⟨hkT, hwT⟩; exact ⟨Or.inr hkT, hwT⟩
            by_cases hcnd : k.node ∈ T.eertreeNodes ∧
                EertreeNode.wrap b k.node ∈ T.distinctPalindromes
            · rw [ite_eq_left (hiff.mpr hcnd), ite_eq_left hcnd]
            · rw [ite_eq_right (fun h ↦ hcnd (hiff.mp h)), ite_eq_right hcnd]
        lps_eq := fun w hw ↦ by
          dsimp only
          rw [Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h)]
          simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hw
          rcases hw with rfl | hwT
          · simp [hpar_wrap]
          · have hne : w ≠ u ++ [c] := fun h ↦ hfresh (h ▸ hwT)
            rw [Function.update_of_ne (fun h ↦ hne (EertreeMetaKey.lpsKey.inj h))]
            exact hr.lps_eq w hwT
        slink_eq := fun q hq hqne ↦ by
          dsimp only
          rw [Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h)]
          rw [hdp_ins, Finset.mem_insert] at hq
          rcases hq with rfl | hqT
          · simp [hsl_eq]
          · have hq_ne : q ≠ EertreeNode.wrap c par := fun h ↦ hnew_not (h ▸ hqT)
            rw [Function.update_of_ne (fun h ↦ hq_ne (EertreeMetaKey.slinkKey.inj h)),
              Function.update_of_ne (by intro h; cases h)]
            exact hr.slink_eq q hqT hqne
        inCount_eq := fun q hq ↦ by
          dsimp only
          rw [card_filter_lps_insertLeaf hu hfresh q, ← hpar_wrap]
          rw [Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
          rw [hdp_ins, Finset.mem_insert] at hq
          rcases hq with rfl | hqT
          · have hzero : (T.nodes.filter fun w ↦ lps w = EertreeNode.wrap c par).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w hw hlw
              exact hnew_not (hlw ▸ Trie.mem_distinctPalindromes_iff_suffix.mpr
                ⟨palindrome_lps w, w, hw, lps_isSuffix w⟩)
            simp [hzero]
          · have hq_ne : q ≠ EertreeNode.wrap c par := fun h ↦ hnew_not (h ▸ hqT)
            rw [Function.update_of_ne (fun h ↦ hq_ne (EertreeMetaKey.inCountKey.inj h)),
              Function.update_of_ne (by intro h; cases h),
                Function.update_of_ne (by intro h; cases h),
              ite_eq_right hq_ne]
            exact hr.inCount_eq q hqT
        childCount_eq := fun x hx ↦ by
          dsimp only
          rw [Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (by intro h; cases h), hdp_ins]
          by_cases hxn : x = some (EertreeNode.wrap c par)
          · subst hxn
            rw [Function.update_self]
            congr 1; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro q hq hch
            rw [Finset.mem_insert] at hq
            rcases hq with rfl | hqT
            · obtain ⟨b, hb⟩ := (isEertreeChildOf_eq_true_iff hnew_pal).mp hch
              have hlen := congrArg List.length hb
              simp only [EertreeNode.length_wrap] at hlen; omega
            · have hq_pal := (Trie.mem_distinctPalindromes_iff_suffix.mp hqT).1
              obtain ⟨b, rfl⟩ := (isEertreeChildOf_eq_true_iff hq_pal).mp hch
              exact wrap_not_mem_of_not_mem hnew_not b hqT
          · rw [Function.update_of_ne (fun h ↦ hxn (EertreeMetaKey.childCountKey.inj h))]
            by_cases hxp : x = par
            · subst hxp
              rw [Function.update_self]
              have hch_new : isEertreeChildOf x (EertreeNode.wrap c x) = true :=
                (isEertreeChildOf_eq_true_iff hnew_pal).mpr ⟨c, rfl⟩
              have hfilt :
                  ((insert (EertreeNode.wrap c x) T.distinctPalindromes).filter
                    fun q ↦ isEertreeChildOf x q = true) =
                  insert (EertreeNode.wrap c x) (T.distinctPalindromes.filter
                    fun q ↦ isEertreeChildOf x q = true) := by
                rw [Finset.filter_insert, ite_eq_left hch_new]
              rw [hfilt, Finset.card_insert_of_notMem
                (fun h ↦ hnew_not (Finset.mem_filter.mp h).1)]
              rfl
            · rw [Function.update_of_ne (fun h ↦ hxp (EertreeMetaKey.childCountKey.inj h)),
                Function.update_of_ne (by intro h; cases h),
                  Function.update_of_ne (by intro h; cases h),
                Function.update_of_ne (by intro h; cases h)]
              have hxT : x ∈ T.eertreeNodes := by
                rw [hen_ins, Finset.mem_insert] at hx; exact hx.resolve_left hxn
              have hno : ¬ isEertreeChildOf x (EertreeNode.wrap c par) = true := by
                intro hch
                obtain ⟨b, hb⟩ := (isEertreeChildOf_eq_true_iff hnew_pal).mp hch
                exact hxp (eertreeNode_wrap_injective hb).1
              rw [Finset.filter_insert, ite_eq_right hno]
              exact hr.childCount_eq x hxT
        parentEdge_eq := fun q hq hqne ↦ by
          dsimp only
          rw [Function.update_of_ne (by intro h; cases h)]
          rw [hdp_ins, Finset.mem_insert] at hq
          rcases hq with rfl | hqT
          · exact ⟨par, c, by simp, hen_ins ▸ Finset.mem_insert_of_mem hpar_mem, rfl⟩
          · have hq_ne : q ≠ EertreeNode.wrap c par := fun h ↦ hnew_not (h ▸ hqT)
            rw [Function.update_of_ne (fun h ↦ hq_ne (EertreeMetaKey.parentEdgeKey.inj h)),
              Function.update_of_ne (by intro h; cases h),
                Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
                Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
            obtain ⟨p0, c0, hpe, hp0, hwr⟩ := hr.parentEdge_eq q hqT hqne
            exact ⟨p0, c0, hpe, hen_ins ▸ Finset.mem_insert_of_mem hp0, hwr⟩
        pals_eq := by simp [hdp_ins] }
  · intro ch ncaCost edgeCost hncaCost hedCost hstCost
    rw [eertreeNCAFinish_eq_liftBind]; dsimp only
    rw [hcol_getD, eertreeNCA_cost_ed ch hstep_ins_ed, eertreeNCA_cost_nca ch hstep_ins_nca,
      eertreeNCA_cost_set, eertreeNCA_cost_set, eertreeNCA_cost_set, eertreeNCA_cost_get,
      eertreeNCA_cost_set, eertreeNCA_cost_set, eertreeNCA_cost_set, eertreeNCA_cost_get,
      eertreeNCA_cost_call_set]
    have hnd : nca.nodes = T.distinctPalindromes := hr.nca_nodes
    calc _ ≤ edgeCost + (ncaCost T.distinctPalindromes.card +
        (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) := by
          refine Nat.add_le_add (hedCost _ _) (Nat.add_le_add ?_ ?_)
          · have h := hncaCost ((nca, Function.update ed ⟨par⟩ (Function.update (ed ⟨par⟩) c
                (some ⟨some (EertreeNode.wrap c par)⟩))), tbl)
              (.insertLeaf sl (EertreeNode.wrap c par) colB)
            dsimp only at h; rwa [hnd] at h
          · repeat' (first | exact hstCost _ _ | apply Nat.add_le_add)
      _ ≤ _ := by omega

/-- Specification of `eertreeNCAInsertCont` once `par` has been determined. -/
private theorem eertreeNCAInsertCont_spec {T : Trie α} {nca : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    (hr : EertreeNCARep T ((nca, ed), tbl)) {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) {par : EertreeNode α}
    (hpar_mem : par ∈ T.eertreeNodes) (hpar_wrap : EertreeNode.wrap c par = lps (u ++ [c])) :
    EertreeNCASpec ((nca, ed), tbl) (T.insertLeaf u c hu) (eertreeNCAInsertCont u c par)
      T.distinctPalindromes.card 2 3 10 := by
  have hed_par : ed ⟨par⟩ c =
      if lps (u ++ [c]) ∈ T.distinctPalindromes then some ⟨some (lps (u ++ [c]))⟩ else none := by
    have h0 : ed ⟨par⟩ c = eertreeKeyEdgeMap T ⟨par⟩ c := hr.edges_eq ⟨par⟩ c
    rw [h0, eertreeKeyEdgeMap_eq_ite, hpar_wrap]; simp [hpar_mem]
  by_cases hold : lps (u ++ [c]) ∈ T.distinctPalindromes
  · have hstep_ed : edgeDictStepFn ed (.lookup ⟨par⟩ c) = (ed, some ⟨some (lps (u ++ [c]))⟩) := by
      simp [hed_par, hold]
    have hsame := insertLeaf_old_pal hu hold
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_vh_ed hstep_ed, eertreeNCA_vh_set,
        eertreeNCA_vh_get]
      exact eertreeNCA_vh_call_set _ _ _
    · exact Subsingleton.elim _ _
    · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_st_ed hstep_ed, eertreeNCA_st_set,
        eertreeNCA_st_get]
      have hgetK : Function.update tbl (.lpsKey (u ++ [c])) (.pal (lps (u ++ [c])))
          (.inCountKey (lps (u ++ [c]))) =
          .cnt (T.nodes.filter fun w ↦ lps w = lps (u ++ [c])).card := by
        rw [Function.update_of_ne (by intro h; cases h)]
        exact hr.inCount_eq (lps (u ++ [c])) hold
      dsimp only; rw [hgetK]
      change EertreeNCARep (T.insertLeaf u c hu) ((nca, ed), _)
      refine
        { nca_root := hr.nca_root
          nca_nodes := by rw [hr.nca_nodes, hsame.1]
          nca_parent := fun q hq ↦ hr.nca_parent q (hsame.1 ▸ hq)
          nca_color := fun q hq ↦ hr.nca_color q (hsame.1 ▸ hq)
          edges_eq := fun k b ↦ by
            have h0 : ed k b = eertreeKeyEdgeMap T k b := hr.edges_eq k b
            change ed k b = _; rw [h0]; simp [eertreeKeyEdgeMap_eq_ite, hsame.1, hsame.2]
          lps_eq := fun w hw ↦ by
            dsimp only; rw [Function.update_of_ne (by intro h; cases h)]
            simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hw
            rcases hw with rfl | hwT
            · simp
            · have hne : w ≠ u ++ [c] := fun h ↦ hfresh (h ▸ hwT)
              rw [Function.update_of_ne (fun h ↦ hne (EertreeMetaKey.lpsKey.inj h))]
              exact hr.lps_eq w hwT
          slink_eq := fun q hq hne ↦ by
            dsimp only
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
            exact hr.slink_eq q (hsame.1 ▸ hq) hne
          inCount_eq := fun q hq ↦ by
            dsimp only; rw [card_filter_lps_insertLeaf hu hfresh q]
            by_cases hqp : q = lps (u ++ [c])
            · subst hqp; simp
            · rw [Function.update_of_ne (fun h ↦ hqp (EertreeMetaKey.inCountKey.inj h)),
                Function.update_of_ne (by intro h; cases h), ite_eq_right hqp]
              exact hr.inCount_eq q (hsame.1 ▸ hq)
          childCount_eq := fun x hx ↦ by
            dsimp only
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h), hsame.1]
            rw [hsame.2.1] at hx
            exact hr.childCount_eq x hx
          parentEdge_eq := fun q hq hne ↦ by
            dsimp only
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
            obtain ⟨p0, c0, hpe, hp0, hwr⟩ := hr.parentEdge_eq q (hsame.1 ▸ hq) hne
            exact ⟨p0, c0, hpe, hsame.2.1.symm ▸ hp0, hwr⟩
          pals_eq := by
            dsimp only
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h), hsame.1]
            exact hr.pals_eq }
    · intro ch ncaCost edgeCost _ hedCost hstCost
      rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_cost_ed ch hstep_ed, eertreeNCA_cost_set,
        eertreeNCA_cost_get, eertreeNCA_cost_call_set]
      refine (Nat.add_le_add (hedCost _ _) (Nat.add_le_add (hstCost _ _)
        (Nat.add_le_add (hstCost _ _) (hstCost _ _)))).trans (by omega)
  · have hstep_ed : edgeDictStepFn ed (.lookup ⟨par⟩ c) = (ed, none) := by
      simp [hed_par, hold]
    have hnew_not : EertreeNode.wrap c par ∉ T.distinctPalindromes := hpar_wrap.symm ▸ hold
    cases par with
    | none =>
      have hsl_eq : ([] : List α) = lps (EertreeNode.wrap c none).tail := by simp
      have hfin := eertreeNCAFinish_spec hr hu hfresh hpar_mem hpar_wrap hnew_not hsl_eq
        T.nil_mem_distinctPalindromes
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_vh_ed hstep_ed]; exact hfin.1
      · exact Subsingleton.elim _ _
      · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_st_ed hstep_ed]; exact hfin.2.2.1
      · intro ch ncaCost edgeCost hncaCost hedCost hstCost
        rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_cost_ed ch hstep_ed]; dsimp only
        have h1 := hedCost ((nca, ed), tbl) (.lookup ⟨none⟩ c)
        have h2 := hfin.2.2.2 ch ncaCost edgeCost hncaCost hedCost hstCost
        omega
    | some q =>
      have hq_dp : q ∈ T.distinctPalindromes := Trie.some_mem_eertreeNodes_iff.mp hpar_mem
      have hq_nca : q ∈ nca.nodes := hr.nca_nodes ▸ hq_dp
      have hq_pal := (Trie.mem_distinctPalindromes_iff_suffix.mp hq_dp).1
      have hw := (wrap_suffix_append_iff (x := some q)).mp (hpar_wrap ▸ lps_isSuffix (u ++ [c]))
      obtain ⟨hsl_mem, hs_eq⟩ := eertreeSlink_wrap_mem hu hq_pal hw.1 hw.2
      set sl := lps (EertreeNode.wrap c (some q)).tail
      have hsl_wrap : EertreeNode.wrap c (eertreeDlink (some q) c) = sl := by
        have h2 := hs_eq
        simp only [EertreeNode.wrap_some, eertreeSlink_some_cons, Option.some.injEq] at h2
        exact h2.symm
      have hdl_mem : eertreeDlink (some q) c ∈ T.eertreeNodes := by
        have hd := eertreeDlink_spec q.length q rfl hq_pal c
        cases hdl : eertreeDlink (some q) c with
        | none => exact Finset.mem_insert_self _ _
        | some r =>
          rw [hdl] at hd
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
            (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨hd.1, u, hu, hd.2.1.trans hw.1⟩))
      have hed_dl : ed ⟨eertreeDlink (some q) c⟩ c = some ⟨some sl⟩ := by
        have h0 :
            ed ⟨eertreeDlink (some q) c⟩ c = eertreeKeyEdgeMap T ⟨eertreeDlink (some q) c⟩ c :=
          hr.edges_eq ⟨eertreeDlink (some q) c⟩ c
        rw [h0, eertreeKeyEdgeMap_eq_ite, hsl_wrap]; simp [hdl_mem, hsl_mem]
      have hfin := eertreeNCAFinish_spec hr hu hfresh hpar_mem hpar_wrap hnew_not (sl := sl) rfl
        hsl_mem
      have hstep_nca_q : semiDynamicNCAStepFn nca (.nca q c) = (nca, nca.inclusiveNCA q c) := rfl
      have hdl_q := eertreeNCA_dlink_resolve hr hq_dp c
      have hnd : nca.nodes = T.distinctPalindromes := hr.nca_nodes
      cases hinc : nca.inclusiveNCA q c with
      | none =>
        rw [hinc] at hdl_q hstep_nca_q
        have hstep_ed2 : edgeDictStepFn ed (.lookup ⟨none⟩ c) = (ed, some ⟨some sl⟩) := by
          simp [hdl_q, hed_dl]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_vh_ed hstep_ed,
            eertreeNCA_vh_nca hstep_nca_q]
          exact ⟨hq_nca, (eertreeNCA_vh_ed hstep_ed2 _).mpr hfin.1⟩
        · exact Subsingleton.elim _ _
        · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_st_ed hstep_ed,
            eertreeNCA_st_nca hstep_nca_q, eertreeNCA_st_ed hstep_ed2]; exact hfin.2.2.1
        · intro ch ncaCost edgeCost hncaCost hedCost hstCost
          rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_cost_ed ch hstep_ed,
            eertreeNCA_cost_nca ch hstep_nca_q, eertreeNCA_cost_ed ch hstep_ed2]; dsimp only
          have h1 := hedCost ((nca, ed), tbl) (.lookup ⟨some q⟩ c)
          have h2 := hncaCost ((nca, ed), tbl) (.nca q c); dsimp only at h2; rw [hnd] at h2
          have h3 := hedCost ((nca, ed), tbl) (.lookup ⟨none⟩ c)
          have h4 := hfin.2.2.2 ch ncaCost edgeCost hncaCost hedCost hstCost
          omega
      | some y =>
        rw [hinc] at hdl_q hstep_nca_q
        have hstep_ed2 :
            edgeDictStepFn ed (.lookup ⟨some (decodePal (tbl (.slinkKey y)))⟩ c) =
              (ed, some ⟨some sl⟩) := by
          simp [hdl_q, hed_dl]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_vh_ed hstep_ed,
            eertreeNCA_vh_nca hstep_nca_q]
          refine ⟨hq_nca, ?_⟩; rw [eertreeNCA_vh_get, eertreeNCA_vh_ed hstep_ed2]; exact hfin.1
        · exact Subsingleton.elim _ _
        · rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_st_ed hstep_ed,
            eertreeNCA_st_nca hstep_nca_q, eertreeNCA_st_get, eertreeNCA_st_ed hstep_ed2]
          exact hfin.2.2.1
        · intro ch ncaCost edgeCost hncaCost hedCost hstCost
          rw [eertreeNCAInsertCont_eq_liftBind, eertreeNCA_cost_ed ch hstep_ed,
            eertreeNCA_cost_nca ch hstep_nca_q, eertreeNCA_cost_get,
            eertreeNCA_cost_ed ch hstep_ed2]; dsimp only
          have h1 := hedCost ((nca, ed), tbl) (.lookup ⟨some q⟩ c)
          have h2 := hncaCost ((nca, ed), tbl) (.nca q c); dsimp only at h2; rw [hnd] at h2
          have h3 := hstCost ((nca, ed), tbl) (.get (.slinkKey y))
          have h4 := hedCost ((nca, ed), tbl) (.lookup ⟨some (decodePal (tbl (.slinkKey y)))⟩ c)
          have h5 := hfin.2.2.2 ch ncaCost edgeCost hncaCost hedCost hstCost
          omega

/-- Bundled validity, exact semantic correctness, and per-operation lower-call cost bound for
`eertreeDynamicNCAMethods` on `.insertLeaf u c`. -/
private theorem eertreeDynamicNCA_insertLeaf_spec {T : Trie α}
    {nca : ColoredTree (List α) α} {ed : EertreeKey α → α → Option (EertreeKey α)}
    {tbl : EertreeMetaKey α → EertreeMetaVal α}
    (hr : EertreeNCARep T ((nca, ed), tbl)) {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) :
    EertreeNCASpec ((nca, ed), tbl) (T.insertLeaf u c hu)
      (eertreeDynamicNCAMethods (α := α) (.insertLeaf u c))
      T.distinctPalindromes.card 3 3 12 := by
  have hp_dp : lps u ∈ T.distinctPalindromes :=
    Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps u, u, hu, lps_isSuffix u⟩
  have hp_nca : lps u ∈ nca.nodes := hr.nca_nodes ▸ hp_dp
  have hnd : nca.nodes = T.distinctPalindromes := hr.nca_nodes
  set par : EertreeNode α :=
    if precChar u u.length (lps u).length = some c then some (lps u)
    else eertreeDlink (some (lps u)) c
  have hpar_wrap : EertreeNode.wrap c par = lps (u ++ [c]) := by
    rw [lps_append_eq_wrap u c]; dsimp only [par]; split_ifs <;> rfl
  have hpar_mem : par ∈ T.eertreeNodes := by
    dsimp only [par]; split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hp_dp)
    · have hd := eertreeDlink_spec (lps u).length (lps u) rfl (palindrome_lps u) c
      cases hdl : eertreeDlink (some (lps u)) c with
      | none => exact Finset.mem_insert_self _ _
      | some q =>
        rw [hdl] at hd
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Trie.mem_distinctPalindromes_iff_suffix.mpr
            ⟨hd.1, u, hu, hd.2.1.trans (lps_isSuffix u)⟩))
  have hcont := eertreeNCAInsertCont_spec hr hu hfresh hpar_mem hpar_wrap
  have hlps_u : tbl (.lpsKey u) = .pal (lps u) := hr.lps_eq u hu
  by_cases hpc : precChar u u.length (lps u).length = some c
  · have hpar_eq : some (lps u) = par := by dsimp only [par]; rw [ite_eq_left hpc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_vh_get_eq hlps_u]
      simp only [decodePal_pal, hpc, ↓reduceIte, hpar_eq]
      exact hcont.1
    · exact Subsingleton.elim _ _
    · rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_st_get_eq hlps_u]
      simp only [decodePal_pal, hpc, ↓reduceIte, hpar_eq]
      exact hcont.2.2.1
    · intro ch ncaCost edgeCost hncaCost hedCost hstCost
      rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_cost_get_eq ch hlps_u]
      simp only [decodePal_pal, hpc, ↓reduceIte, hpar_eq]
      have h1 := hstCost ((nca, ed), tbl) (.get (.lpsKey u))
      have h2 := hcont.2.2.2 ch ncaCost edgeCost hncaCost hedCost hstCost
      omega
  · have hpar_eq : eertreeDlink (some (lps u)) c = par := by dsimp only [par]; rw [ite_eq_right hpc]
    have hstep_nca : semiDynamicNCAStepFn nca (.nca (lps u) c) =
      (nca, nca.inclusiveNCA (lps u) c) :=
      rfl
    have hdl_p := eertreeNCA_dlink_resolve hr hp_dp c
    cases hinc : nca.inclusiveNCA (lps u) c with
    | none =>
      rw [hinc] at hdl_p hstep_nca
      have hpar_none : none = par := hdl_p.trans hpar_eq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_vh_get_eq hlps_u]
        simp only [decodePal_pal, hpc, ↓reduceIte]
        rw [eertreeNCA_vh_nca hstep_nca]
        refine ⟨hp_nca, ?_⟩; dsimp only; rw [hpar_none]; exact hcont.1
      · exact Subsingleton.elim _ _
      · rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_st_get_eq hlps_u]
        simp only [decodePal_pal, hpc, ↓reduceIte]
        rw [eertreeNCA_st_nca hstep_nca]; dsimp only; rw [hpar_none]; exact hcont.2.2.1
      · intro ch ncaCost edgeCost hncaCost hedCost hstCost
        rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_cost_get_eq ch hlps_u]
        simp only [decodePal_pal, hpc, ↓reduceIte]
        rw [eertreeNCA_cost_nca ch hstep_nca]; dsimp only; rw [hpar_none]
        have h1 := hstCost ((nca, ed), tbl) (.get (.lpsKey u))
        have h2 := hncaCost ((nca, ed), tbl) (.nca (lps u) c); dsimp only at h2; rw [hnd] at h2
        have h3 := hcont.2.2.2 ch ncaCost edgeCost hncaCost hedCost hstCost
        omega
    | some y =>
      rw [hinc] at hdl_p hstep_nca
      have hpar_some : some (decodePal (tbl (.slinkKey y))) = par := hdl_p.trans hpar_eq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_vh_get_eq hlps_u]
        simp only [decodePal_pal, hpc, ↓reduceIte]
        rw [eertreeNCA_vh_nca hstep_nca]
        refine ⟨hp_nca, ?_⟩
        rw [eertreeNCA_vh_get]; dsimp only; rw [hpar_some]; exact hcont.1
      · exact Subsingleton.elim _ _
      · rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_st_get_eq hlps_u]
        simp only [decodePal_pal, hpc, ↓reduceIte]
        rw [eertreeNCA_st_nca hstep_nca, eertreeNCA_st_get]
        dsimp only; rw [hpar_some]; exact hcont.2.2.1
      · intro ch ncaCost edgeCost hncaCost hedCost hstCost
        rw [eertreeDynamicNCAMethods_insertLeaf, eertreeNCA_cost_get_eq ch hlps_u]
        simp only [decodePal_pal, hpc, ↓reduceIte]
        rw [eertreeNCA_cost_nca ch hstep_nca, eertreeNCA_cost_get]
        dsimp only; rw [hpar_some]
        have h1 := hstCost ((nca, ed), tbl) (.get (.lpsKey u))
        have h2 := hncaCost ((nca, ed), tbl) (.nca (lps u) c); dsimp only at h2; rw [hnd] at h2
        have h3 := hstCost ((nca, ed), tbl) (.get (.slinkKey y))
        have h4 := hcont.2.2.2 ch ncaCost edgeCost hncaCost hedCost hstCost
        omega

/-- Bundled validity, exact semantic correctness, and per-operation lower-call cost bound for
`eertreeDynamicNCAMethods` on `.deleteLeaf v`. -/
private theorem eertreeDynamicNCA_deleteLeaf_spec {T : Trie α}
    {nca : ColoredTree (List α) α} {ed : EertreeKey α → α → Option (EertreeKey α)}
    {tbl : EertreeMetaKey α → EertreeMetaVal α}
    (hr : EertreeNCARep T ((nca, ed), tbl)) {v : List α} (hv : T.IsLeaf v) :
    EertreeNCASpec ((nca, ed), tbl) (T.deleteLeaf v hv)
      (eertreeDynamicNCAMethods (α := α) (.deleteLeaf v))
      T.distinctPalindromes.card 1 1 9 := by
  have hp_dp : lps v ∈ T.distinctPalindromes :=
    Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps v, v, hv.1, lps_isSuffix v⟩
  have hp_en : some (lps v) ∈ T.eertreeNodes :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hp_dp)
  have hlps_v : tbl (.lpsKey v) = .pal (lps v) := hr.lps_eq v hv.1
  have hinc_p : tbl (.inCountKey (lps v)) = .cnt (T.nodes.filter fun u ↦ lps u = lps v).card :=
    hr.inCount_eq (lps v) hp_dp
  have hcc_p : tbl (.childCountKey (some (lps v))) =
      .cnt (T.distinctPalindromes.filter fun q ↦ isEertreeChildOf (some (lps v)) q = true).card :=
    hr.childCount_eq (some (lps v)) hp_en
  have hiff_del := shouldDeletePal_iff_child_counts hv
  have hnd : nca.nodes = T.distinctPalindromes := hr.nca_nodes
  by_cases hdel : T.ShouldDeletePal v
  · have hcond := hiff_del.mp hdel
    obtain ⟨hp_ne, hslink_ne⟩ := T.eertreeSlink_ne_of_shouldDelete hv hdel
    obtain ⟨par, c, hpe_tbl0, hpar_en, hpar_wrap⟩ := hr.parentEdge_eq (lps v) hp_dp hp_ne
    have hpe_tbl : tbl (.parentEdgeKey (lps v)) = .pedge (some (par, c)) := hpe_tbl0
    have hnca_leaf : nca.IsLeaf (lps v) := by
      refine ⟨hr.nca_nodes ▸ hp_dp, hr.nca_root.symm ▸ hp_ne, fun q hq hpar_q ↦ ?_⟩
      have hq_dp : q ∈ T.distinctPalindromes := hr.nca_nodes ▸ hq
      by_cases hq_nil : q = []
      · subst hq_nil; rw [← hr.nca_root, nca.parent_root] at hpar_q; cases hpar_q
      · have hq_p : q ≠ lps v := fun heq ↦ by
          have hqp := hr.nca_parent q hq_dp hq_nil
          rw [hqp] at hpar_q
          have h1 := Option.some.inj hpar_q
          rw [heq] at h1
          cases hlv : lps v with
          | nil => exact hp_ne hlv
          | cons a rest =>
            rw [hlv] at h1
            have h2 := (lps_isSuffix rest).length_le
            have h3 := congrArg List.length h1
            simp only [List.tail_cons, List.length_cons] at h3; omega
        rw [hr.nca_parent q hq_dp hq_nil] at hpar_q
        cases q with
        | nil => exact absurd rfl hq_nil
        | cons a rest => exact hslink_ne (a :: rest) hq_dp hq_p hpar_q
    have hstep_ed : edgeDictStepFn ed (.delete ⟨par⟩ c) =
        (Function.update ed ⟨par⟩ (Function.update (ed ⟨par⟩) c none), ()) := rfl
    have hstep_nca : semiDynamicNCAStepFn nca (.deleteLeaf (lps v)) =
        (nca.deleteLeaf (lps v) hnca_leaf, ()) := by
      simp [dite_eq_left hnca_leaf]
    have hdp_del : (T.deleteLeaf v hv).distinctPalindromes =
      T.distinctPalindromes.erase (lps v) := by
      have hd := T.distinctPalindromes_deleteLeaf_iff hv
      ext q
      rw [Finset.mem_erase]
      by_cases hqp : q = lps v
      · subst hqp; simp [hd.1.mpr hdel]
      · simp [hqp, hd.2 q hqp]
    have hen_del : (T.deleteLeaf v hv).eertreeNodes = T.eertreeNodes.erase (some (lps v)) := by
      ext x
      rw [Finset.mem_erase, Trie.eertreeNodes_eq_insert_image, Trie.eertreeNodes_eq_insert_image,
        Finset.mem_insert, Finset.mem_insert, Finset.mem_image, Finset.mem_image]
      cases x with
      | none => simp
      | some q =>
        simp only [Option.some.injEq, hdp_del, Finset.mem_erase, reduceCtorEq, false_or]
        constructor
        · rintro ⟨q', ⟨hne, hq'⟩, rfl⟩; exact ⟨mt Option.some.inj hne, ⟨q', hq', rfl⟩⟩
        · rintro ⟨hne, ⟨q', hq', rfl⟩⟩; exact ⟨q', ⟨fun h ↦ hne (congrArg some h), hq'⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eertreeDynamicNCAMethods_deleteLeaf, eertreeNCA_vh_get_eq hlps_v]
      simp only [decodePal_pal]
      rw [eertreeNCA_vh_get_eq hinc_p]; dsimp only
      rw [eertreeNCA_vh_get_eq hcc_p]; simp only [decodeCnt_cnt, hcond, and_self, ↓reduceIte]
      rw [eertreeNCA_vh_get_eq hpe_tbl]; simp only [decodePEdge_pedge]
      rw [eertreeNCA_vh_ed hstep_ed, eertreeNCA_vh_nca hstep_nca]
      refine ⟨hnca_leaf, ?_⟩
      rw [eertreeNCA_vh_set, eertreeNCA_vh_get, eertreeNCA_vh_set, eertreeNCA_vh_get]
      exact eertreeNCA_vh_call_set _ _ _
    · exact Subsingleton.elim _ _
    · rw [eertreeDynamicNCAMethods_deleteLeaf, eertreeNCA_st_get_eq hlps_v]
      simp only [decodePal_pal]
      rw [eertreeNCA_st_get_eq hinc_p]; dsimp only
      rw [eertreeNCA_st_get_eq hcc_p]; simp only [decodeCnt_cnt, hcond, and_self, ↓reduceIte]
      rw [eertreeNCA_st_get_eq hpe_tbl]; simp only [decodePEdge_pedge]
      rw [eertreeNCA_st_ed hstep_ed, eertreeNCA_st_nca hstep_nca,
        eertreeNCA_st_set, eertreeNCA_st_get, eertreeNCA_st_set, eertreeNCA_st_get]
      have hpcc_get :
          (Function.update tbl (.inCountKey (lps v)) (.cnt 0)) (.childCountKey par) =
            .cnt (T.distinctPalindromes.filter fun q ↦ isEertreeChildOf par q = true).card := by
        rw [Function.update_of_ne (by intro h; cases h)]; exact hr.childCount_eq par hpar_en
      dsimp only; rw [hpcc_get, decodeCnt_cnt]
      have hpals_get :
          (Function.update
            (Function.update tbl (.inCountKey (lps v)) (.cnt 0))
            (.childCountKey par)
            (.cnt ((T.distinctPalindromes.filter
              fun q ↦ isEertreeChildOf par q = true).card - 1))) .palsKey =
            .palset T.distinctPalindromes := by
        rw [Function.update_of_ne (by intro h; cases h),
          Function.update_of_ne (by intro h; cases h)]; exact hr.pals_eq
      rw [hpals_get]
      change EertreeNCARep (T.deleteLeaf v hv) ((nca.deleteLeaf (lps v) hnca_leaf, _), _)
      refine
        { nca_root := hr.nca_root
          nca_nodes := by
            change nca.nodes.erase (lps v) = _
            rw [hr.nca_nodes, hdp_del]
          nca_parent := fun q hq hqne ↦ by
            rw [hdp_del, Finset.mem_erase] at hq
            exact hr.nca_parent q hq.2 hqne
          nca_color := fun q hq ↦ by
            rw [hdp_del, Finset.mem_erase] at hq
            exact hr.nca_color q hq.2
          edges_eq := fun k b ↦ by
            by_cases hkb : k = ⟨par⟩ ∧ b = c
            · rcases hkb with ⟨rfl, rfl⟩
              simp [eertreeKeyEdgeMap_eq_ite, hdp_del, hpar_wrap]
            · have hupd :
                  Function.update ed ⟨par⟩ (Function.update (ed ⟨par⟩) c none) k b = ed k b := by
                by_cases hk : k = ⟨par⟩
                · subst hk; simp [Function.update_of_ne (fun h ↦ hkb ⟨rfl, h⟩)]
                · simp [Function.update_of_ne hk]
              have hed_kb : ed k b = eertreeKeyEdgeMap T k b := hr.edges_eq k b
              change Function.update ed ⟨par⟩ _ k b = _
              rw [hupd, hed_kb, eertreeKeyEdgeMap_eq_ite, eertreeKeyEdgeMap_eq_ite]
              have hne_wrap : EertreeNode.wrap b k.node ≠ lps v := fun h ↦ by
                rw [← hpar_wrap] at h
                obtain ⟨hx, hc⟩ := eertreeNode_wrap_injective h
                exact hkb ⟨EertreeKey.ext hx, hc⟩
              have hiff :
                  (k.node ∈ (T.deleteLeaf v hv).eertreeNodes ∧
                    EertreeNode.wrap b k.node ∈ (T.deleteLeaf v hv).distinctPalindromes) ↔
                  (k.node ∈ T.eertreeNodes ∧
                    EertreeNode.wrap b k.node ∈ T.distinctPalindromes) := by
                rw [hen_del, hdp_del, Finset.mem_erase, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, hkT⟩, ⟨_, hwT⟩⟩; exact ⟨hkT, hwT⟩
                · rintro ⟨hkT, hwT⟩
                  refine ⟨⟨fun hkp ↦ hdel.1 b (hkp ▸ hwT), hkT⟩, ⟨hne_wrap, hwT⟩⟩
              by_cases hcnd : k.node ∈ T.eertreeNodes ∧
                  EertreeNode.wrap b k.node ∈ T.distinctPalindromes
              · rw [ite_eq_left (hiff.mpr hcnd), ite_eq_left hcnd]
              · rw [ite_eq_right (fun h ↦ hcnd (hiff.mp h)), ite_eq_right hcnd]
          lps_eq := fun u hu ↦ by
            dsimp only
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
            exact hr.lps_eq u (Finset.mem_of_mem_erase hu)
          slink_eq := fun q hq hqne ↦ by
            dsimp only
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
            rw [hdp_del, Finset.mem_erase] at hq
            exact hr.slink_eq q hq.2 hqne
          inCount_eq := fun q hq ↦ by
            dsimp only
            rw [hdp_del, Finset.mem_erase] at hq
            rw [card_filter_lps_deleteLeaf hv q, ite_eq_right hq.1]
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ hq.1 (EertreeMetaKey.inCountKey.inj h))]
            exact hr.inCount_eq q hq.2
          childCount_eq := fun x hx ↦ by
            dsimp only
            rw [Function.update_of_ne (by intro h; cases h), hdp_del]
            have hxT : x ∈ T.eertreeNodes := by
              rw [hen_del, Finset.mem_erase] at hx; exact hx.2
            by_cases hxp : x = par
            · subst hxp
              rw [Function.update_self]
              have hp_in : lps v ∈ T.distinctPalindromes.filter
                  fun q ↦ isEertreeChildOf x q = true :=
                Finset.mem_filter.mpr ⟨hp_dp,
                  (isEertreeChildOf_eq_true_iff (palindrome_lps v)).mpr ⟨c, hpar_wrap⟩⟩
              have hfilt :
                  (T.distinctPalindromes.erase (lps v)).filter
                    (fun q ↦ isEertreeChildOf x q = true) =
                  (T.distinctPalindromes.filter
                    (fun q ↦ isEertreeChildOf x q = true)).erase (lps v) := by
                ext q; simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
              rw [hfilt, Finset.card_erase_of_mem hp_in]
            · rw [Function.update_of_ne (fun h ↦ hxp (EertreeMetaKey.childCountKey.inj h)),
                Function.update_of_ne (by intro h; cases h)]
              have hfilt :
                  (T.distinctPalindromes.erase (lps v)).filter
                    (fun q ↦ isEertreeChildOf x q = true) =
                  T.distinctPalindromes.filter (fun q ↦ isEertreeChildOf x q = true) := by
                ext q; simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, hq⟩, h⟩; exact ⟨hq, h⟩
                · rintro ⟨hq, hch⟩
                  refine ⟨⟨fun heq ↦ ?_, hq⟩, hch⟩
                  subst heq
                  obtain ⟨b, hb⟩ := (isEertreeChildOf_eq_true_iff (palindrome_lps v)).mp hch
                  rw [← hpar_wrap] at hb
                  exact hxp (eertreeNode_wrap_injective hb).1
              rw [hfilt]
              exact hr.childCount_eq x hxT
          parentEdge_eq := fun q hq hqne ↦ by
            dsimp only
            rw [hdp_del, Finset.mem_erase] at hq
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
            obtain ⟨p0, c0, hpe, hp0, hwr⟩ := hr.parentEdge_eq q hq.2 hqne
            have hp0_ne : p0 ≠ some (lps v) := fun h ↦ by
              subst h; exact hdel.1 c0 (hwr ▸ hq.2)
            exact ⟨p0, c0, hpe, hen_del ▸ Finset.mem_erase.mpr ⟨hp0_ne, hp0⟩, hwr⟩
          pals_eq := by simp [hdp_del] }
    · intro ch ncaCost edgeCost hncaCost hedCost hstCost
      rw [eertreeDynamicNCAMethods_deleteLeaf, eertreeNCA_cost_get_eq ch hlps_v]
      simp only [decodePal_pal]
      rw [eertreeNCA_cost_get_eq ch hinc_p]; dsimp only
      rw [eertreeNCA_cost_get_eq ch hcc_p]; simp only [decodeCnt_cnt, hcond, and_self, ↓reduceIte]
      rw [eertreeNCA_cost_get_eq ch hpe_tbl]; simp only [decodePEdge_pedge]
      rw [eertreeNCA_cost_ed ch hstep_ed, eertreeNCA_cost_nca ch hstep_nca,
        eertreeNCA_cost_set, eertreeNCA_cost_get, eertreeNCA_cost_set, eertreeNCA_cost_get,
        eertreeNCA_cost_call_set]
      calc _ ≤ 1 + (1 + (1 + (1 + (edgeCost + (ncaCost T.distinctPalindromes.card +
          (1 + (1 + (1 + (1 + 1))))))))) := by
            refine Nat.add_le_add (hstCost _ _) (Nat.add_le_add (hstCost _ _)
              (Nat.add_le_add (hstCost _ _) (Nat.add_le_add (hstCost _ _)
                (Nat.add_le_add (hedCost _ _) (Nat.add_le_add ?_ ?_)))))
            · have h := hncaCost ((nca, Function.update ed ⟨par⟩ (Function.update (ed ⟨par⟩) c
                none)), tbl) (.deleteLeaf (lps v))
              dsimp only at h; rwa [hnd] at h
            · repeat' (first | exact hstCost _ _ | apply Nat.add_le_add)
        _ ≤ _ := by omega
  · have hcond : ¬ ((T.nodes.filter fun u ↦ lps u = lps v).card = 1 ∧
        (T.distinctPalindromes.filter fun q ↦
          isEertreeChildOf (some (lps v)) q = true).card = 0) :=
      fun h ↦ hdel (hiff_del.mpr h)
    have hdp_same : (T.deleteLeaf v hv).distinctPalindromes = T.distinctPalindromes := by
      have hd := T.distinctPalindromes_deleteLeaf_iff hv
      ext q
      by_cases hqp : q = lps v
      · subst hqp
        have hp_in : lps v ∈ (T.deleteLeaf v hv).distinctPalindromes := by
          by_contra hnot; exact hdel (hd.1.mp hnot)
        simp [hp_in, hp_dp]
      · exact hd.2 q hqp
    have hen_same : (T.deleteLeaf v hv).eertreeNodes = T.eertreeNodes := by
      simp [Trie.eertreeNodes_eq_insert_image, hdp_same]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eertreeDynamicNCAMethods_deleteLeaf, eertreeNCA_vh_get_eq hlps_v]
      simp only [decodePal_pal]
      rw [eertreeNCA_vh_get_eq hinc_p]; dsimp only
      rw [eertreeNCA_vh_get_eq hcc_p]; simp only [decodeCnt_cnt, hcond, ↓reduceIte]
      exact eertreeNCA_vh_call_set _ _ _
    · exact Subsingleton.elim _ _
    · rw [eertreeDynamicNCAMethods_deleteLeaf, eertreeNCA_st_get_eq hlps_v]
      simp only [decodePal_pal]
      rw [eertreeNCA_st_get_eq hinc_p]; dsimp only
      rw [eertreeNCA_st_get_eq hcc_p]; simp only [decodeCnt_cnt, hcond, ↓reduceIte]
      change EertreeNCARep (T.deleteLeaf v hv) ((nca, ed), _)
      refine
        { nca_root := hr.nca_root
          nca_nodes := by rw [hr.nca_nodes, hdp_same]
          nca_parent := fun q hq ↦ hr.nca_parent q (hdp_same ▸ hq)
          nca_color := fun q hq ↦ hr.nca_color q (hdp_same ▸ hq)
          edges_eq := fun k b ↦ by
            have h0 : ed k b = eertreeKeyEdgeMap T k b := hr.edges_eq k b
            change ed k b = _; rw [h0]; simp [eertreeKeyEdgeMap_eq_ite, hdp_same, hen_same]
          lps_eq := fun u hu ↦ by
            dsimp only; rw [Function.update_of_ne (by intro h; cases h)]
            exact hr.lps_eq u (Finset.mem_of_mem_erase hu)
          slink_eq := fun q hq hqne ↦ by
            dsimp only; rw [Function.update_of_ne (by intro h; cases h)]
            exact hr.slink_eq q (hdp_same ▸ hq) hqne
          inCount_eq := fun q hq ↦ by
            dsimp only; rw [card_filter_lps_deleteLeaf hv q]
            by_cases hqp : q = lps v
            · subst hqp; simp
            · rw [Function.update_of_ne (fun h ↦ hqp (EertreeMetaKey.inCountKey.inj h)),
                ite_eq_right hqp]
              exact hr.inCount_eq q (hdp_same ▸ hq)
          childCount_eq := fun x hx ↦ by
            dsimp only; rw [Function.update_of_ne (by intro h; cases h), hdp_same]
            exact hr.childCount_eq x (hen_same ▸ hx)
          parentEdge_eq := fun q hq hqne ↦ by
            dsimp only; rw [Function.update_of_ne (by intro h; cases h)]
            obtain ⟨p0, c0, hpe, hp0, hwr⟩ := hr.parentEdge_eq q (hdp_same ▸ hq) hqne
            exact ⟨p0, c0, hpe, hen_same ▸ hp0, hwr⟩
          pals_eq := by
            dsimp only; rw [Function.update_of_ne (by intro h; cases h),
              hdp_same]; exact hr.pals_eq }
    · intro ch ncaCost edgeCost _ _ hstCost
      rw [eertreeDynamicNCAMethods_deleteLeaf, eertreeNCA_cost_get_eq ch hlps_v]
      simp only [decodePal_pal]
      rw [eertreeNCA_cost_get_eq ch hinc_p]; dsimp only
      rw [eertreeNCA_cost_get_eq ch hcc_p]; simp only [decodeCnt_cnt, hcond, ↓reduceIte]
      rw [eertreeNCA_cost_call_set]
      refine (Nat.add_le_add (hstCost _ _) (Nat.add_le_add (hstCost _ _)
        (Nat.add_le_add (hstCost _ _) (hstCost _ _)))).trans (by omega)

/-- **Algorithm 3 — Fully Dynamic Semantic Module** (`main.tex:989-1085, 1114-1143`):
reduces `dynamicEertreeSpec α` to `EertreeNCALowerSpec α`. -/
@[expose] def eertreeDynamicNCAModule :
    Module (dynamicEertreeSpec α) (EertreeNCALowerSpec α) :=
  Module.ofFn eertreeDynamicNCAMethods EertreeNCARep
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨nca, ed⟩, tbl⟩
      cases o with
      | insertLeaf u c => exact (eertreeDynamicNCA_insertLeaf_spec hr hv.1 hv.2).1
      | deleteLeaf v => exact (eertreeDynamicNCA_deleteLeaf_spec hr hv).1
      | queryEertree => exact ⟨trivial, trivial⟩
      | queryDistinctPals => exact ⟨trivial, trivial⟩
      | queryLps v => exact ⟨trivial, trivial⟩)
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨⟨nca, ed⟩, tbl⟩
      cases o with
      | insertLeaf u c =>
        have hs := eertreeDynamicNCA_insertLeaf_spec hr hv.1 hv.2
        refine ⟨rfl, ?_⟩
        change EertreeNCARep (if hu : u ∈ T.nodes then (T.insertLeaf u c hu, ()) else (T, ())).1 _
        rw [dite_eq_left hv.1]; exact hs.2.2.1
      | deleteLeaf v =>
        have hv' : T.IsLeaf v := hv
        have hs := eertreeDynamicNCA_deleteLeaf_spec hr hv'
        refine ⟨rfl, ?_⟩
        change EertreeNCARep (if h : T.IsLeaf v then (T.deleteLeaf v h, ()) else (T, ())).1 _
        rw [dite_eq_left hv']; exact hs.2.2.1
      | queryEertree =>
        rw [eertreeDynamicNCAMethods_queryEertree, eertreeNCA_res_get, eertreeNCA_st_get]
        dsimp only
        have hp : tbl .palsKey = .palset T.distinctPalindromes := hr.pals_eq
        rw [hp]; exact ⟨rfl, hr⟩
      | queryDistinctPals =>
        rw [eertreeDynamicNCAMethods_queryDistinctPals, eertreeNCA_res_get, eertreeNCA_st_get]
        dsimp only
        have hp : tbl .palsKey = .palset T.distinctPalindromes := hr.pals_eq
        rw [hp]; exact ⟨rfl, hr⟩
      | queryLps v =>
        rw [eertreeDynamicNCAMethods_queryLps, eertreeNCA_res_get, eertreeNCA_st_get]
        dsimp only
        have hl : tbl (.lpsKey v) = .pal (lps v) := hr.lps_eq v hv
        rw [hl]; exact ⟨rfl, hr⟩)

/-- Per-operation lower-call cost lemma for `eertreeDynamicNCAMethods`. -/
private theorem eertreeDynamicNCAMethods_cost_le
    (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    (ncaCost : ℕ → ℕ) (edgeCost : ℕ)
    (hnca : ∀ st op, ch st (.inl (.inl op)) ≤ ncaCost st.1.1.nodes.card)
    (hed : ∀ st op, ch st (.inl (.inr op)) ≤ edgeCost)
    (hst : ∀ st op, ch st (.inr op) ≤ 1)
    {T : Trie α} {e : (EertreeNCALowerSpec α).State} (hr : EertreeNCARep T e)
    (o : DynamicEertreeOp α) (hv : dynamicEertreeValid T o) :
    (EertreeNCALowerSpec α).totalCost ch e
      ((EertreeNCALowerSpec α).clientHistory e (eertreeDynamicNCAMethods o)) ≤
      3 * ncaCost T.distinctPalindromes.card + 3 * edgeCost + 12 := by
  rcases e with ⟨⟨nca, ed⟩, tbl⟩
  cases o with
  | insertLeaf u c =>
    exact (eertreeDynamicNCA_insertLeaf_spec hr hv.1 hv.2).2.2.2 ch ncaCost edgeCost hnca hed hst
  | deleteLeaf v =>
    have h := (eertreeDynamicNCA_deleteLeaf_spec hr hv).2.2.2 ch ncaCost edgeCost hnca hed hst
    omega
  | queryEertree =>
    rw [eertreeDynamicNCAMethods_queryEertree, eertreeNCA_cost_get]
    change ch _ (.inr (.get .palsKey)) + 0 ≤ _
    have := hst ((nca, ed), tbl) (.get .palsKey); omega
  | queryDistinctPals =>
    rw [eertreeDynamicNCAMethods_queryDistinctPals, eertreeNCA_cost_get]
    change ch _ (.inr (.get .palsKey)) + 0 ≤ _
    have := hst ((nca, ed), tbl) (.get .palsKey); omega
  | queryLps v =>
    rw [eertreeDynamicNCAMethods_queryLps, eertreeNCA_cost_get]
    change ch _ (.inr (.get (.lpsKey v))) + 0 ≤ _
    have := hst ((nca, ed), tbl) (.get (.lpsKey v)); omega

/-- **Exact Corollary 5 Bullet 3 (`cor:dpal_deletion`, `main.tex:1138-1141`) — Parametric NCA
Transport**: lifting ANY semi-dynamic NCA realization `R_nca` (bounded by `ncaCost m`) and ANY
dynamic edge-dictionary realization `R_ed` (bounded by `edgeCost`) gives fully dynamic online
EERTREE and distinct-palindrome maintenance in `≤ 3 * ncaCost D + 3 * edgeCost + 12` per
operation and `O(N)` space (`EertreeNCARep.space_bounds`). -/
theorem cor5_bullet3_dlink_nca_deletion
    {C₁ τ₁ C₂ τ₂ : Type}
    {exec₁ : Execution (semiDynamicNCASpec (List α) α) C₁ τ₁}
    {exec₂ : Execution (edgeDictSpec (EertreeKey α) α) C₂ τ₂}
    (R_nca : StateTransitionImpl (semiDynamicNCASpec (List α) α) exec₁)
    (R_ed : StateTransitionImpl (edgeDictSpec (EertreeKey α) α) exec₂)
    {w₁ : τ₁ → ℕ} {ch₁ : ColoredTree (List α) α → SemiDynamicNCAOp (List α) α → ℕ}
    {w₂ : τ₂ → ℕ}
    {ch₂ : (EertreeKey α → α → Option (EertreeKey α)) → EdgeDictOp (EertreeKey α) α → ℕ}
    (B_nca : Bound R_nca w₁ ch₁) (B_ed : Bound R_ed w₂ ch₂)
    (ncaCost : ℕ → ℕ) (edgeCost : ℕ)
    (hnca : ∀ T op, ch₁ T op ≤ ncaCost T.nodes.card)
    (hed : ∀ ed op, ch₂ ed op ≤ edgeCost) :
    Bound ((eertreeDynamicNCAModule (α := α)).realize
        (withStoreImpl (pairImpl R_nca R_ed) (EertreeMetaKey α) (EertreeMetaVal α)))
      (total fun t ↦ match t with | .inl tr => Sum.elim w₁ w₂ tr | .inr () => 1)
      (fun T _ ↦ 3 * ncaCost T.distinctPalindromes.card + 3 * edgeCost + 12) := by
  intro T c o a c' tr hr hv he
  have hle := (eertreeDynamicNCAModule (α := α)).bound
    (withStoreImpl (pairImpl R_nca R_ed) (EertreeMetaKey α) (EertreeMetaVal α))
    (withStore_bound (pair_bound B_nca B_ed) (EertreeMetaKey α) (EertreeMetaVal α))
    (fun T _ ↦ 3 * ncaCost T.distinctPalindromes.card + 3 * edgeCost + 12)
    (fun {T e} o hr hv ↦ eertreeDynamicNCAMethods_cost_le _ ncaCost edgeCost
      (fun st op ↦ hnca st.1.1 op) (fun st op ↦ hed st.1.2 op) (fun _ _ ↦ le_refl 1) hr o hv)
    hr hv he
  refine le_trans (le_of_eq ?_) hle
  congr 1; funext t; rcases t with tr | ⟨⟩ <;> rfl

/-- **Exact Corollary 5 Bullet 3 (`cor:dpal_deletion`, `main.tex:1138-1141`) — Composed with
Lemma 6**: lifting ANY dynamic colored predecessor realization `R_cp` (cost `≤ cpCost m` on
`≤ 1`-color states) and ANY dynamic edge-dictionary realization `R_ed` (cost `≤ edgeCost`) gives
fully dynamic maintenance in `≤ 15 * cpCost (4 * (D + 1)) + 3 * edgeCost + 18` per operation
(`= O(CP(D, σ))` whenever `edgeCost ≤ cpCost (4 * (D + 1))`, as in `main.tex:1074`). -/
theorem cor5_bullet3_dlink_nca_deletion_cp
    {C_cp τ_cp C_ed τ_ed : Type}
    {exec_cp : Execution (coloredPredecessorSpec (EulerTok (List α)) α) C_cp τ_cp}
    {exec_ed : Execution (edgeDictSpec (EertreeKey α) α) C_ed τ_ed}
    (R_cp : StateTransitionImpl (coloredPredecessorSpec (EulerTok (List α)) α) exec_cp)
    (R_ed : StateTransitionImpl (edgeDictSpec (EertreeKey α) α) exec_ed)
    {w_cp : τ_cp → ℕ}
    {ch_cp : ColoredListState (EulerTok (List α)) α → ColoredPredOp (EulerTok (List α)) α → ℕ}
    {w_ed : τ_ed → ℕ}
    {ch_ed : (EertreeKey α → α → Option (EertreeKey α)) → EdgeDictOp (EertreeKey α) α → ℕ}
    (B_cp : Bound R_cp w_cp ch_cp) (B_ed : Bound R_ed w_ed ch_ed)
    (cpCost : ℕ → ℕ) (hmono : Monotone cpCost) (edgeCost : ℕ)
    (hcp : ∀ s o, (∀ x, (s.colors x).card ≤ 1) → ch_cp s o ≤ cpCost s.totalSize)
    (hed : ∀ ed op, ch_ed ed op ≤ edgeCost) :
    Bound ((eertreeDynamicNCAModule (α := α)).realize
        (withStoreImpl
          (pairImpl ((semiDynamicNCAModule (ν := List α) (σ := α)).realize
            (withStoreImpl R_cp (List α) (Option α × Option (List α)))) R_ed)
          (EertreeMetaKey α) (EertreeMetaVal α)))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with | .inl tr' => w_cp tr' | .inr () => 1) w_ed tr
        | .inr () => 1)
      (fun T _ ↦ 15 * cpCost (4 * (T.distinctPalindromes.card + 1)) + 3 * edgeCost + 18) := by
  intro T c o a c' tr hr hv he
  have hle := cor5_bullet3_dlink_nca_deletion
    ((semiDynamicNCAModule (ν := List α) (σ := α)).realize
      (withStoreImpl R_cp (List α) (Option α × Option (List α))))
    R_ed
    (lemma6_semi_dynamic_nca_bound R_cp B_cp cpCost hmono hcp)
    B_ed
    (fun m ↦ 5 * cpCost (4 * (m + 1)) + 2) edgeCost
    (fun _ _ ↦ le_refl _) hed hr hv he
  refine le_trans (le_of_eq ?_) (hle.trans (by dsimp only; omega))
  congr 1; funext t; rcases t with tr | ⟨⟩ <;> rfl

/-! ### Incremental Module (Theorem 4 & Corollary 4) -/

/-- Lift an `EertreeIncrNCALowerSpec` client to `EertreeNCALowerSpec`. -/
@[expose] def embedIncrEertreeClient {β : Type} :
    (EertreeIncrNCALowerSpec α).Client β → (EertreeNCALowerSpec α).Client β
  | .pure a => .pure a
  | .liftBind (.inl (.inl o)) k =>
    .liftBind (.inl (.inl o.toFull)) (fun r ↦ embedIncrEertreeClient (k r))
  | .liftBind (.inl (.inr o)) k =>
    .liftBind (.inl (.inr o.toFull)) (fun r ↦ embedIncrEertreeClient (k r))
  | .liftBind (.inr o) k =>
    .liftBind (.inr o) (fun r ↦ embedIncrEertreeClient (k r))

private theorem embedIncrEertreeClient_run {β : Type} (e : (EertreeIncrNCALowerSpec α).State)
    (p : (EertreeIncrNCALowerSpec α).Client β) :
    (EertreeIncrNCALowerSpec α).clientResult e p =
      (EertreeNCALowerSpec α).clientResult e (embedIncrEertreeClient p) ∧
    (EertreeIncrNCALowerSpec α).clientState e p =
      (EertreeNCALowerSpec α).clientState e (embedIncrEertreeClient p) ∧
    ((EertreeIncrNCALowerSpec α).ValidHistory e ((EertreeIncrNCALowerSpec α).clientHistory e p) ↔
      (EertreeNCALowerSpec α).ValidHistory e
        ((EertreeNCALowerSpec α).clientHistory e (embedIncrEertreeClient p))) ∧
    ∀ (chFull : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ),
      (EertreeIncrNCALowerSpec α).totalCost
          (fun st o ↦ match o with
            | .inl (.inl io) => chFull st (.inl (.inl io.toFull))
            | .inl (.inr ie) => chFull st (.inl (.inr ie.toFull))
            | .inr s => chFull st (.inr s))
          e ((EertreeIncrNCALowerSpec α).clientHistory e p) =
        (EertreeNCALowerSpec α).totalCost chFull e
          ((EertreeNCALowerSpec α).clientHistory e (embedIncrEertreeClient p)) := by
  induction p generalizing e with
  | pure a => exact ⟨rfl, rfl, Iff.rfl, fun _ ↦ rfl⟩
  | liftBind o k ih =>
    cases o with
    | inl po =>
      cases po with
      | inl io =>
        have hih := ih ((EertreeIncrNCALowerSpec α).stepFn e (.inl (.inl io))).2
          ((EertreeIncrNCALowerSpec α).stepFn e (.inl (.inl io))).1
        exact ⟨hih.1, hih.2.1, and_congr Iff.rfl hih.2.2.1,
          fun chFull ↦ congrArg (_ + ·) (hih.2.2.2 chFull)⟩
      | inr ie =>
        have hih := ih ((EertreeIncrNCALowerSpec α).stepFn e (.inl (.inr ie))).2
          ((EertreeIncrNCALowerSpec α).stepFn e (.inl (.inr ie))).1
        exact ⟨hih.1, hih.2.1, and_congr Iff.rfl hih.2.2.1,
          fun chFull ↦ congrArg (_ + ·) (hih.2.2.2 chFull)⟩
    | inr so =>
      cases so with
      | get key =>
        have hih := ih (e.2 key) e
        exact ⟨hih.1, hih.2.1, and_congr Iff.rfl hih.2.2.1,
          fun chFull ↦ congrArg (_ + ·) (hih.2.2.2 chFull)⟩
      | set key val =>
        have hih := ih () (e.1, Function.update e.2 key val)
        exact ⟨hih.1, hih.2.1, and_congr Iff.rfl hih.2.2.1,
          fun chFull ↦ congrArg (_ + ·) (hih.2.2.2 chFull)⟩

private theorem embed_eertreeIncrInsertCont (u : List α) (c : α) (par : EertreeNode α) :
    embedIncrEertreeClient (eertreeIncrNCAInsertCont u c par) = eertreeNCAInsertCont u c par := by
  rw [eertreeIncrNCAInsertCont_eq_liftBind, eertreeNCAInsertCont_eq_liftBind]
  simp only [embedIncrEertreeClient, IncrEdgeDictOp.toFull_lookup]
  congr 1; funext oe
  rcases oe with _ | ⟨⟨_ | newPal⟩⟩
  · cases par with
    | none => rfl
    | some q =>
      simp only [embedIncrEertreeClient, IncrSemiDynamicNCAOp.toFull_nca]
      congr 1; funext oy
      cases oy with
      | none => rfl
      | some y => rfl
  · cases par with
    | none => rfl
    | some q =>
      simp only [embedIncrEertreeClient, IncrSemiDynamicNCAOp.toFull_nca]
      congr 1; funext oy
      cases oy with
      | none => rfl
      | some y => rfl
  · rfl

private theorem embed_incrEertreeMethods (o : IncrEertreeOp α) :
    embedIncrEertreeClient (eertreeIncrNCAMethods o) = eertreeDynamicNCAMethods o.toFull := by
  cases o with
  | insertLeaf u c =>
    change embedIncrEertreeClient (eertreeIncrNCAMethods (.insertLeaf u c)) =
      eertreeDynamicNCAMethods (.insertLeaf u c)
    rw [eertreeIncrNCAMethods_insertLeaf, eertreeDynamicNCAMethods_insertLeaf]
    simp only [embedIncrEertreeClient]
    congr 1; funext mvP
    split_ifs
    · exact embed_eertreeIncrInsertCont u c (some (decodePal mvP))
    · simp only [embedIncrEertreeClient, IncrSemiDynamicNCAOp.toFull_nca]
      congr 1; funext oy
      cases oy with
      | none => exact embed_eertreeIncrInsertCont u c none
      | some y =>
        simp only [embedIncrEertreeClient]
        congr 1; funext mvS
        exact embed_eertreeIncrInsertCont u c (some (decodePal mvS))
  | queryEertree => rfl
  | queryDistinctPals => rfl
  | queryLps v => rfl

/-- **Theorem 4 & Corollary 4 (`thm:eertree_online_dlink_nca`, `cor:eertree_online_dlink_nca`,
`main.tex:1079-1084`) — Incremental Semantic Module**: reduces `incrEertreeSpec α` to
`EertreeIncrNCALowerSpec α`. -/
@[expose] def eertreeIncrNCAModule :
    Module (incrEertreeSpec α) (EertreeIncrNCALowerSpec α) :=
  Module.ofFn eertreeIncrNCAMethods EertreeNCARep
    (fun {T e} o hr hv ↦ by
      rw [(embedIncrEertreeClient_run e (eertreeIncrNCAMethods o)).2.2.1, embed_incrEertreeMethods]
      exact ((EertreeNCALowerSpec α).demonicValid_iff_validHistory_runClient e _).mp
        ((eertreeDynamicNCAModule (α := α)).valid o.toFull hr hv))
    (fun {T e} o hr hv ↦ by
      have hrun := embedIncrEertreeClient_run e (eertreeIncrNCAMethods o)
      rw [hrun.1, hrun.2.1, embed_incrEertreeMethods]
      have hval := ((EertreeNCALowerSpec α).demonicValid_iff_validHistory_runClient e _).mp
        ((eertreeDynamicNCAModule (α := α)).valid o.toFull hr hv)
      have hcr := ((EertreeNCALowerSpec α).clientRun_iff_runClient e _ _ _ _).mpr
        ⟨hval, rfl, rfl, rfl⟩
      obtain ⟨T', hstep, hr'⟩ := (eertreeDynamicNCAModule (α := α)).correct o.toFull hr hv hcr
      have heq := ((dynamicEertreeSpec α).step_iff_stepFn T o.toFull T' _).mp hstep
      rcases Prod.mk.inj heq with ⟨rfl, hans⟩
      exact ⟨hans, hr'⟩)

/-- **Exact Theorem 4 & Corollary 4 (`thm:eertree_online_dlink_nca`,
`cor:eertree_online_dlink_nca`, `main.tex:1079-1084`)**:
lifting ANY incremental colored predecessor realization `R_cp` (cost `≤ cpIncrCost m` on
`≤ 1`-color states) via Lemma 6 (`incrSemiDynamicNCAModule`) and ANY incremental edge-dictionary
realization `R_ed` (cost `≤ edgeCost`) maintains the EERTREE and all distinct palindromes online
in `≤ 15 * cpIncrCost (4 * (D + 1)) + 3 * edgeCost + 18` per operation (`= O(CP_incr(D, σ))` when
`P_incr(σ) ≤ CP_incr(D, σ)` as in `main.tex:1074`, hence `O(N * CP_incr(D, σ))` total over `N`
insertions) and `O(N)` space (`EertreeNCARep.space_bounds`). -/
theorem thm_eertree_online_dlink_nca
    {C_cp τ_cp C_ed τ_ed : Type}
    {exec_cp : Execution (incrColoredPredecessorSpec (EulerTok (List α)) α) C_cp τ_cp}
    {exec_ed : Execution (incrEdgeDictSpec (EertreeKey α) α) C_ed τ_ed}
    (R_cp : StateTransitionImpl (incrColoredPredecessorSpec (EulerTok (List α)) α) exec_cp)
    (R_ed : StateTransitionImpl (incrEdgeDictSpec (EertreeKey α) α) exec_ed)
    {w_cp : τ_cp → ℕ}
    {ch_cp : ColoredListState (EulerTok (List α)) α → IncrColoredPredOp (EulerTok (List α)) α → ℕ}
    {w_ed : τ_ed → ℕ}
    {ch_ed : (EertreeKey α → α → Option (EertreeKey α)) → IncrEdgeDictOp (EertreeKey α) α → ℕ}
    (B_cp : Bound R_cp w_cp ch_cp) (B_ed : Bound R_ed w_ed ch_ed)
    (cpIncrCost : ℕ → ℕ) (hmono : Monotone cpIncrCost) (edgeCost : ℕ)
    (hcp : ∀ s o, (∀ x, (s.colors x).card ≤ 1) → ch_cp s o ≤ cpIncrCost s.totalSize)
    (hed : ∀ ed op, ch_ed ed op ≤ edgeCost) :
    Bound ((eertreeIncrNCAModule (α := α)).realize
        (withStoreImpl
          (pairImpl ((incrSemiDynamicNCAModule (ν := List α) (σ := α)).realize
            (withStoreImpl R_cp (List α) (Option α × Option (List α)))) R_ed)
          (EertreeMetaKey α) (EertreeMetaVal α)))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with | .inl tr' => w_cp tr' | .inr () => 1) w_ed tr
        | .inr () => 1)
      (fun T _ ↦ 15 * cpIncrCost (4 * (T.distinctPalindromes.card + 1)) + 3 * edgeCost + 18) := by
  intro T c o a c' tr hr hv he
  have hle_out := (eertreeIncrNCAModule (α := α)).bound
    (withStoreImpl
      (pairImpl ((incrSemiDynamicNCAModule (ν := List α) (σ := α)).realize
        (withStoreImpl R_cp (List α) (Option α × Option (List α)))) R_ed)
      (EertreeMetaKey α) (EertreeMetaVal α))
    (withStore_bound
      (pair_bound (lemma6_incr_semi_dynamic_nca_bound R_cp B_cp cpIncrCost hmono hcp) B_ed)
      (EertreeMetaKey α) (EertreeMetaVal α))
    (fun T _ ↦ 15 * cpIncrCost (4 * (T.distinctPalindromes.card + 1)) + 3 * edgeCost + 18)
    (fun {T e} o hr hv ↦ by
      let chFull : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ := fun st op ↦
        match op with
        | .inl (.inl _) => 5 * cpIncrCost (4 * (st.1.1.nodes.card + 1)) + 2
        | .inl (.inr (.lookup u c)) => ch_ed st.1.2 (.lookup u c)
        | .inl (.inr (.insert u c v)) => ch_ed st.1.2 (.insert u c v)
        | .inl (.inr (.delete _ _)) => 0
        | .inr _ => 1
      have hle := eertreeDynamicNCAMethods_cost_le chFull (fun m ↦ 5 * cpIncrCost (4 * (m + 1)) + 2)
        edgeCost
        (fun _ _ ↦ le_refl _)
        (fun st op ↦ by
          cases op with
          | lookup u c => exact hed st.1.2 (.lookup u c)
          | insert u c v => exact hed st.1.2 (.insert u c v)
          | delete _ _ => exact Nat.zero_le _)
        (fun _ _ ↦ le_refl 1) hr o.toFull hv
      refine le_trans (le_of_eq ?_) (hle.trans (by omega))
      change (EertreeIncrNCALowerSpec α).totalCost _ e
        ((EertreeIncrNCALowerSpec α).clientHistory e (eertreeIncrNCAMethods o)) = _
      rw [← embed_incrEertreeMethods,
        ← (embedIncrEertreeClient_run e (eertreeIncrNCAMethods o)).2.2.2 chFull]
      congr 1; funext st op
      cases op with
      | inl po => cases po with | inl io => cases io <;> rfl | inr ie => cases ie <;> rfl
      | inr so => rfl) hr hv he
  refine le_trans (le_of_eq ?_) hle_out
  congr 1; funext t; rcases t with tr | ⟨⟩
  · cases tr with
    | inl tr1 => rfl
    | inr tr2 => rfl
  · rfl

/-- **Exact Corollary 4 (`cor:eertree_online_dlink_nca`, `main.tex:1082-1084`)**:
all distinct palindromes of a trie can be maintained online via the NCA-based EERTREE in
`≤ 18 * cpIncrCost (4 * (D + 1)) + 18 = O(CP_incr(D, σ))` per operation (hence
`O(N * CP_incr(D, σ))` total) and `O(N)` space whenever `edgeCost ≤ cpIncrCost (4 * (D + 1))`. -/
theorem cor_eertree_online_dlink_nca
    {C_cp τ_cp C_ed τ_ed : Type}
    {exec_cp : Execution (incrColoredPredecessorSpec (EulerTok (List α)) α) C_cp τ_cp}
    {exec_ed : Execution (incrEdgeDictSpec (EertreeKey α) α) C_ed τ_ed}
    (R_cp : StateTransitionImpl (incrColoredPredecessorSpec (EulerTok (List α)) α) exec_cp)
    (R_ed : StateTransitionImpl (incrEdgeDictSpec (EertreeKey α) α) exec_ed)
    {w_cp : τ_cp → ℕ}
    {ch_cp : ColoredListState (EulerTok (List α)) α → IncrColoredPredOp (EulerTok (List α)) α → ℕ}
    {w_ed : τ_ed → ℕ}
    {ch_ed : (EertreeKey α → α → Option (EertreeKey α)) → IncrEdgeDictOp (EertreeKey α) α → ℕ}
    (B_cp : Bound R_cp w_cp ch_cp) (B_ed : Bound R_ed w_ed ch_ed)
    (cpIncrCost : ℕ → ℕ) (hmono : Monotone cpIncrCost) (edgeCost : ℕ)
    (hcp : ∀ s o, (∀ x, (s.colors x).card ≤ 1) → ch_cp s o ≤ cpIncrCost s.totalSize)
    (hed : ∀ ed op, ch_ed ed op ≤ edgeCost)
    (hdom : ∀ m, edgeCost ≤ cpIncrCost (4 * (m + 1))) :
    Bound ((eertreeIncrNCAModule (α := α)).realize
        (withStoreImpl
          (pairImpl ((incrSemiDynamicNCAModule (ν := List α) (σ := α)).realize
            (withStoreImpl R_cp (List α) (Option α × Option (List α)))) R_ed)
          (EertreeMetaKey α) (EertreeMetaVal α)))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with | .inl tr' => w_cp tr' | .inr () => 1) w_ed tr
        | .inr () => 1)
      (fun T _ ↦ 18 * cpIncrCost (4 * (T.distinctPalindromes.card + 1)) + 18) := by
  intro T c o a c' tr hr hv he
  have hle := thm_eertree_online_dlink_nca R_cp R_ed B_cp B_ed cpIncrCost hmono edgeCost hcp hed
    hr hv he
  have hd := hdom T.distinctPalindromes.card
  dsimp only at hle ⊢
  omega

end EertreeNCAModuleProofs

section EertreeNCAAVLAndWitness

variable {α : Type} [LinearOrder α]

/-- Unconditional concrete AVL realization of fully dynamic Algorithm 3 (Lemma 5(3) + Lemma 6 +
`avlEdgeDictImpl`). -/
abbrev avlEertreeDynamicNCAImpl :=
  (eertreeDynamicNCAModule (α := α)).realize
    (withStoreImpl
      (pairImpl (avlSemiDynamicNCAImpl (ν := List α) (σ := α))
        (avlEdgeDictImpl (ν := EertreeKey α) (α := α)))
      (EertreeMetaKey α) (EertreeMetaVal α))

/-- Unconditional `O(log D + log σ)` worst-case bound for `avlEertreeDynamicNCAImpl` under
standard Lean axioms. -/
theorem avlEertreeDynamicNCA_bound [Fintype α] :
    Bound (avlEertreeDynamicNCAImpl (α := α))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim (total (Sum.elim id (fun _ ↦ 1))) id tr
        | .inr () => 1)
      (fun T _ ↦ 240 * Nat.log 2 (4 * (T.distinctPalindromes.card + 1) + 1) +
        18 * Nat.log 2 (Fintype.card α + 1) + 18) := by
  intro T c o a c' tr hr hv he
  have hle := cor5_bullet3_dlink_nca_deletion
    (avlSemiDynamicNCAImpl (ν := List α) (σ := α))
    (avlEdgeDictImpl (ν := EertreeKey α) (α := α))
    (lemma6_avl_semi_dynamic_nca_bound (ν := List α) (σ := α))
    (avlEdgeDict_bound (ν := EertreeKey α) (α := α))
    (fun m ↦ 5 * (16 * Nat.log 2 (4 * (m + 1) + 1)) + 2)
    (6 * Nat.log 2 (Fintype.card α + 1))
    (fun _ _ ↦ le_refl _) (fun _ _ ↦ le_refl _) hr hv he
  refine le_trans (le_of_eq ?_) (hle.trans (by dsimp only; omega))
  congr 1; funext t; rcases t with tr | ⟨⟩ <;> rfl

/-- Unconditional concrete AVL realization of incremental Algorithm 3 (Theorem 4 & Corollary 4). -/
abbrev avlEertreeIncrNCAImpl :=
  (eertreeIncrNCAModule (α := α)).realize
    (withStoreImpl
      (pairImpl (avlIncrSemiDynamicNCAImpl (ν := List α) (σ := α))
        (avlIncrEdgeDictImpl (ν := EertreeKey α) (α := α)))
      (EertreeMetaKey α) (EertreeMetaVal α))

/-- Unconditional `O(log D + log σ)` worst-case bound for `avlEertreeIncrNCAImpl` under standard
Lean axioms. -/
theorem avlEertreeIncrNCA_bound [Fintype α] :
    Bound (avlEertreeIncrNCAImpl (α := α))
      (total fun t ↦ match t with
        | .inl tr => Sum.elim
            (total fun t' ↦ match t' with | .inl tr' => tr' | .inr () => 1) id tr
        | .inr () => 1)
      (fun T _ ↦ 120 * Nat.log 2 (4 * (T.distinctPalindromes.card + 1) + 1) +
        18 * Nat.log 2 (Fintype.card α + 1) + 18) := by
  intro T c o a c' tr hr hv he
  have hle := thm_eertree_online_dlink_nca
    (avlIncrColoredPredImpl (ι := EulerTok (List α)) (σ := α))
    (avlIncrEdgeDictImpl (ν := EertreeKey α) (α := α))
    (lemma5_part3_incr_bound (ι := EulerTok (List α)) (σ := α))
    (avlIncrEdgeDict_bound (ν := EertreeKey α) (α := α))
    (fun m ↦ 8 * Nat.log 2 (m + 1))
    (fun _ _ hle ↦ Nat.mul_le_mul_left 8 (Nat.log_mono_right (Nat.add_le_add_right hle 1)))
    (6 * Nat.log 2 (Fintype.card α + 1))
    (fun _ _ _ ↦ le_refl _) (fun _ _ ↦ le_refl _) hr hv he
  refine le_trans (le_of_eq ?_) (hle.trans (by dsimp only; omega))
  congr 1; funext t; rcases t with tr | ⟨⟩
  · cases tr with
    | inl tr1 =>
      simp only [Sum.elim_inl]
      congr 1; funext t'; rcases t' with _ | ⟨⟩ <;> rfl
    | inr tr2 => rfl
  · rfl

/-- **Section 4.1 Non-Vacuity Witness**: builds the palindrome `aba` over `Fin 3` (`0 = a`,
`1 = b`, `2 = c`), verifies `EertreeNCARep`, `QlinkEertreeRep`, `PersistentEertreeRep`,
`ShouldDeletePal` on deleting the leaf `aba`, and the exact distinct-palindrome counts before and
after deletion (`4 → 3`). -/
theorem section4_eertree_nonvacuity_witness :
    let T0 : Trie (Fin 3) := Trie.rootOnly
    let s1 := (dynamicEertreeSpec (Fin 3)).stepFn T0 (.insertLeaf [] 0)
    let s2 := (dynamicEertreeSpec (Fin 3)).stepFn s1.1 (.insertLeaf [0] 1)
    let s3 := (dynamicEertreeSpec (Fin 3)).stepFn s2.1 (.insertLeaf [0, 1] 0)
    let s4 := (dynamicEertreeSpec (Fin 3)).stepFn s3.1 (.deleteLeaf [0, 1, 0])
    EertreeNCARep T0 (eertreeNCALowerInit (Fin 3)) ∧
    QlinkEertreeRep T0 QlinkEertreeState.init ∧
    PersistentEertreeRep T0 PersistentEertreeState.init ∧
    s3.1.distinctPalindromes.card = 4 ∧
    s4.1.distinctPalindromes.card = 3 ∧
    lps ([0, 1, 0] : List (Fin 3)) = [0, 1, 0] ∧
    lps ([0, 1, 0, 2, 0, 1, 0, 1] : List (Fin 3)) = [1, 0, 1] := by
  refine ⟨eertreeNCARep_init (Fin 3), qlinkEertreeRep_init, persistentEertreeRep_init,
    ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end EertreeNCAAVLAndWitness

end Papers.arxiv_2601_16485
