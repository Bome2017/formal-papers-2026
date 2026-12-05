module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.EdgeInsertionNet
public import Papers.arxiv_2609_04979.RootSplit

/-!
# Canonical Root Split of `mergeInsertNet` and Subnetwork Recovery

Constructs `mergeRootSplit` on `mergeInsertNet A_src A_tgt eL b tc`, characterizes its
`tgtSet`, `srcSet`, `crossEdge`, `isCaseT`, and `isCaseR`, and proves the canonical
subnetwork recovery isomorphisms `mergeRootSplit_tgtNetworkIso` and
`mergeRootSplit_srcNetworkIso` for Section 3 of Yu and Zhang (`arXiv:2609.04979`).
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation
open BinaryPhylogeneticNetwork (isReticEdge_iff isTreeEdge_iff relabel_digraph relabel_leafOf)

theorem reflTransGen_rootChild_of_ne {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) {v : V} (hv : v ≠ N.root) :
    ReflTransGen N.digraph.Adj (rootChild N) v := by
  rcases reflTransGen_iff_eq_or_transGen.mp (N.reflTransGen_root v) with rfl | h
  · exact (hv rfl).elim
  · obtain ⟨w, hrw, hwv⟩ := TransGen.head'_iff.mp h; rwa [adj_root_iff.mp hrw] at hwv

section MergeRootSplit
variable {V₁ L₁ V₂ L₂ L : Type*} [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
variable [DecidableEq V₁] [DecidableEq V₂]

/-- Canonical root split of `mergeInsertNet A_src A_tgt eL b tc` separating source and target. -/
noncomputable def mergeRootSplit (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    RootSplit (mergeInsertNet A_src A_tgt eL b tc) where
  target := mergeTarget A_src A_tgt tc
  source := mergeSource A_src A_tgt b
  adj_target := by simp [mergeInsertNet_digraph, mergeInsertDigraph_adj_w_iff]
  adj_source := by simp [mergeInsertNet_digraph, mergeInsertDigraph_adj_w_iff]
  target_ne_source := mergeTarget_ne_mergeSource A_src A_tgt b tc
  not_isRetic_source := by
    rw [mergeInsertNet_isReticNode_iff, mergeSource_def]
    cases b.buckets (rootTreeEdge A_src) with
    | nil =>
      rintro (⟨_, h, hr⟩ | ⟨_, h, _⟩ | ⟨_, h⟩) <;> cases h
      exact A_src.not_isReticNode_of_adj_root (adj_rootChild A_src) hr
    | cons _ _ => rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩) <;> cases h

section RootSplitAPI
variable (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
  (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ} (b : BucketPartition (TreeEdges A_src) c)
  (tc : TargetChoice (FreeTreeNodes A_tgt) c)

@[simp] theorem mergeRootSplit_target :
    (mergeRootSplit A_src A_tgt eL b tc).target = mergeTarget A_src A_tgt tc := by rfl
@[simp] theorem mergeRootSplit_source :
    (mergeRootSplit A_src A_tgt eL b tc).source = mergeSource A_src A_tgt b := by rfl

theorem mergeRootSplit_isCaseR_iff :
    (mergeRootSplit A_src A_tgt eL b tc).isCaseR ↔ ∃ s, tc = Sum.inr s := by
  rw [RootSplit.isCaseR_iff, mergeRootSplit_target, mergeInsertNet_isReticNode_iff,
    ← exists_tcTargetEdge_root_iff A_tgt tc, mergeTarget_def]
  split_ifs with h
  · exact iff_of_true (.inr (.inr ⟨_, rfl⟩)) h
  · refine iff_of_false ?_ h
    rintro (⟨_, heq, _⟩ | ⟨_, heq, hr⟩ | ⟨_, heq⟩) <;> cases heq
    exact not_isReticNode_rootChild A_tgt hr

theorem mergeRootSplit_isCaseT_iff :
    (mergeRootSplit A_src A_tgt eL b tc).isCaseT ↔ ∃ s, tc = Sum.inl s := by
  rw [RootSplit.isCaseT_iff_not_isCaseR, mergeRootSplit_isCaseR_iff]; cases tc <;> simp

private lemma merge_reflTransGen_toMergeTgt {u v : V₂} (h : ReflTransGen A_tgt.digraph.Adj u v) :
    ReflTransGen (mergeInsertDigraph A_src A_tgt b tc).Adj
      (toMergeTgt A_src A_tgt c u) (toMergeTgt A_src A_tgt c v) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    refine ih.trans ?_; by_cases hex : ∃ r : Fin c, tcTargetEdge A_tgt tc r = (x, y)
    · obtain ⟨r, hr⟩ := hex
      exact (ReflTransGen.single ((mergeInsertDigraph_adj_toMergeTgt_subTgt ..).mpr
        (congrArg Prod.fst hr))).tail
        ((mergeInsertDigraph_adj_subTgt_toMergeTgt ..).mpr (congrArg Prod.snd hr))
    · exact ReflTransGen.single ((mergeInsertDigraph_adj_toMergeTgt_toMergeTgt ..).mpr
        ⟨hxy, fun r h ↦ hex ⟨r, h.symm⟩⟩)

private lemma merge_reflTransGen_toMergeSrc {u v : V₁} (h : ReflTransGen A_src.digraph.Adj u v) :
    ReflTransGen (mergeInsertDigraph A_src A_tgt b tc).Adj
      (toMergeSrc A_src A_tgt c u) (toMergeSrc A_src A_tgt c v) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    refine ih.trans ?_; by_cases hr : A_src.IsReticNode y
    · exact ReflTransGen.single ((mergeInsertDigraph_adj_toMergeSrc_toMergeSrc ..).mpr
        (.inl (isReticEdge_iff.mpr ⟨hxy, hr⟩)))
    · exact ReflTransGen.mono (fun _ _ ha ↦ (mergeInsertDigraph_adj_def ..).mpr
        (.inr (.inr (.inl ⟨⟨(x, y), isTreeEdge_iff.mpr ⟨hxy, hr⟩⟩, ha⟩)))) _ _
        (InChain_reflTransGen_end (.inl rfl))

theorem mergeRootSplit_tgtSet_iff (x) :
    x ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet ↔
      (∃ v, x = .tgt v) ∨ (∃ r, x = .subTgt r) := by
  rw [RootSplit.mem_tgtSet_iff, mergeInsertNet_digraph, mergeRootSplit_target]
  constructor
  · intro hx
    have h0 : (∃ v, mergeTarget A_src A_tgt tc = .tgt v) ∨
        (∃ r, mergeTarget A_src A_tgt tc = .subTgt r) := by
      rw [mergeTarget_def]; split_ifs <;> [exact .inr ⟨_, rfl⟩; exact .inl ⟨_, rfl⟩]
    induction hx with
    | refl => exact h0
    | @tail y z _ hyz ih =>
      rcases ih with ⟨v, rfl⟩ | ⟨r, rfl⟩ <;> cases z with
      | root | w | src _ | subSrc _ => simp at hyz
      | tgt w => exact .inl ⟨w, rfl⟩ | subTgt r' => exact .inr ⟨r', rfl⟩
  · have hrc : ReflTransGen (mergeInsertDigraph A_src A_tgt b tc).Adj
        (mergeTarget A_src A_tgt tc) (toMergeTgt A_src A_tgt c (rootChild A_tgt)) := by
      rw [mergeTarget_def]; split_ifs with h
      · exact ReflTransGen.single ((mergeInsertDigraph_adj_subTgt_toMergeTgt ..).mpr
          (by rw [tcTargetEdge_snd_eq, Classical.choose_spec h, tcTargetChild_root]))
      · rw [toMergeTgt_of_ne _ _ _ (rootChild_ne_root A_tgt)]
    have hreach : ∀ v : V₂, v ≠ A_tgt.root → ReflTransGen
        (mergeInsertDigraph A_src A_tgt b tc).Adj (mergeTarget A_src A_tgt tc)
        (toMergeTgt A_src A_tgt c v) := fun v hv ↦
      hrc.trans (merge_reflTransGen_toMergeTgt A_src A_tgt b tc
        (reflTransGen_rootChild_of_ne A_tgt hv))
    rintro (⟨v, rfl⟩ | ⟨r, rfl⟩)
    · simpa [toMergeTgt_of_ne _ _ _ v.2] using hreach v.1 v.2
    · by_cases hrt : (tcTargetEdge A_tgt tc r).1 = A_tgt.root
      · have hex : ∃ r' : Fin c, (tcTargetEdge A_tgt tc r').1 = A_tgt.root := ⟨r, hrt⟩
        have hch := tcTargetEdge_fst_inj A_tgt tc ((Classical.choose_spec hex).trans hrt.symm)
        have hmt : mergeTarget A_src A_tgt tc = .subTgt r := by
          rw [mergeTarget_def]; simp [hex, hch]
        rw [hmt]
      · exact (hreach _ hrt).tail (by simp)

theorem mergeRootSplit_srcSet_iff (x) :
    x ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet ↔
      (∃ v, x = .src v) ∨ (∃ r, x = .subSrc r) := by
  let rs := mergeRootSplit A_src A_tgt eL b tc; constructor
  · intro hx; cases x with
    | root => exact (rs.root_notMem_srcSet (mergeInsertNet_root A_src A_tgt eL b tc ▸ hx)).elim
    | w => exact (rs.rootChild_notMem_srcSet
        (mergeInsertNet_rootChild A_src A_tgt eL b tc ▸ hx)).elim
    | tgt v => exact ((RootSplit.mem_srcSet_iff.mp hx).2
        ((mergeRootSplit_tgtSet_iff A_src A_tgt eL b tc _).mpr (.inl ⟨v, rfl⟩))).elim
    | subTgt r => exact ((RootSplit.mem_srcSet_iff.mp hx).2
        ((mergeRootSplit_tgtSet_iff A_src A_tgt eL b tc _).mpr (.inr ⟨r, rfl⟩))).elim
    | src v => exact .inl ⟨v, rfl⟩ | subSrc r => exact .inr ⟨r, rfl⟩
  · have htgt : ∀ y, ((∃ v, y = .src v) ∨ (∃ r, y = .subSrc r)) → y ∉ rs.tgtSet := by
      rintro y (⟨_, rfl⟩ | ⟨_, rfl⟩) ht <;> rw [mergeRootSplit_tgtSet_iff] at ht <;>
        rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have hms_rc : ReflTransGen (mergeInsertDigraph A_src A_tgt b tc).Adj
        (mergeSource A_src A_tgt b) (toMergeSrc A_src A_tgt c (rootChild A_src)) := by
      rw [mergeSource_def]; cases hbk : b.buckets (rootTreeEdge A_src) with
      | nil => rw [toMergeSrc_of_ne _ _ _ (rootChild_ne_root A_src)]
      | cons r ms =>
        refine ReflTransGen.mono (fun _ _ ha ↦
          (mergeInsertDigraph_adj_def ..).mpr (.inr (.inr (.inl ⟨rootTreeEdge A_src, ?_⟩)))) _ _
          (InChain_reflTransGen_end (u := .w) (v := toMergeSrc A_src A_tgt c (rootChild A_src))
            (ms := .subSrc r :: ms.map .subSrc) (.inr List.mem_cons_self))
        simpa [hbk, toMergeSrc_root] using ha
    have hreach : ∀ v : {x : V₁ // x ≠ A_src.root}, ReflTransGen
        (mergeInsertDigraph A_src A_tgt b tc).Adj (mergeSource A_src A_tgt b) (.src v) :=
      fun v ↦ (toMergeSrc_of_ne A_src A_tgt c v.2) ▸ hms_rc.trans
        (merge_reflTransGen_toMergeSrc A_src A_tgt b tc (reflTransGen_rootChild_of_ne A_src v.2))
    rintro (⟨v, rfl⟩ | ⟨r, rfl⟩)
    · rw [RootSplit.mem_srcSet_iff, mergeInsertNet_digraph, mergeRootSplit_source]
      exact ⟨hreach v, htgt _ (.inl ⟨v, rfl⟩)⟩
    · rw [RootSplit.mem_srcSet_iff, mergeInsertNet_digraph, mergeRootSplit_source]
      refine ⟨?_, htgt _ (.inr ⟨r, rfl⟩)⟩
      obtain ⟨e, he⟩ := b.exists_mem r
      by_cases hrt : e.1.1 = A_src.root
      · obtain rfl : e = rootTreeEdge A_src :=
          Subtype.ext (by rw [rootTreeEdge_val]; exact Prod.ext hrt (rootChild_eq
            (hrt ▸ (isTreeEdge_iff.mp e.2).1)))
        cases hbk : b.buckets (rootTreeEdge A_src) with
        | nil => rw [hbk] at he; cases he
        | cons r₀ ms =>
          rw [show mergeSource A_src A_tgt b = .subSrc r₀ by simp [mergeSource_def, hbk]]
          rcases List.mem_cons.mp (hbk ▸ he) with rfl | hr_ms
          · exact .refl
          · refine ReflTransGen.mono (fun _ _ ha ↦
              (mergeInsertDigraph_adj_def ..).mpr (.inr (.inr (.inl ⟨rootTreeEdge A_src, ?_⟩))))
              _ _ (InChain_reflTransGen_start (u := .subSrc r₀)
                (v := toMergeSrc A_src A_tgt c (rootChild A_src))
                (.inr (List.mem_map_of_mem hr_ms)))
            simpa [hbk, toMergeSrc_root] using (InChain_cons ..).mpr (.inr ha)
      · exact (hreach ⟨e.1.1, hrt⟩).trans (by
          rw [← toMergeSrc_of_ne A_src A_tgt c hrt]
          exact ReflTransGen.mono (fun _ _ ha ↦
            (mergeInsertDigraph_adj_def ..).mpr (.inr (.inr (.inl ⟨e, ha⟩)))) _ _
            (InChain_reflTransGen_start (.inr (List.mem_map_of_mem he))))

theorem mergeRootSplit_crossEdge_iff (e) :
    e ∈ (mergeRootSplit A_src A_tgt eL b tc).crossEdge ↔
      ∃ r : Fin c, e = (.subSrc r, .subTgt r) := by
  rw [RootSplit.mem_crossEdge_iff, mergeInsertNet_digraph, mergeRootSplit_srcSet_iff,
    mergeRootSplit_tgtSet_iff]
  refine ⟨fun ⟨hadj, h1, h2⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ ⟨by simp, .inr ⟨r, rfl⟩, .inr ⟨r, rfl⟩⟩⟩
  rcases h1 with ⟨u, h1⟩ | ⟨r₁, h1⟩ <;> rcases h2 with ⟨v, h2⟩ | ⟨r₂, h2⟩ <;>
    rw [h1, h2] at hadj
  · simp at hadj
  · simp at hadj
  · simp at hadj
  · rw [mergeInsertDigraph_adj_subSrc_subTgt] at hadj
    exact ⟨r₂, Prod.ext (h1.trans (congrArg MergeVert.subSrc hadj)) h2⟩

theorem mergeRootSplit_crossCount :
    (mergeRootSplit A_src A_tgt eL b tc).crossCount = c := by
  classical
  rw [RootSplit.crossCount_def, show (@Finset.filter _
      (fun e ↦ e ∈ (mergeRootSplit A_src A_tgt eL b tc).crossEdge) (Classical.decPred _)
      Finset.univ) = Finset.univ.map ⟨fun r : Fin c ↦ (MergeVert.subSrc r, MergeVert.subTgt r),
        fun _ _ h ↦ MergeVert.subSrc.inj (congrArg Prod.fst h)⟩ from by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        mergeRootSplit_crossEdge_iff]
      exact ⟨fun ⟨r, h⟩ ↦ ⟨r, h.symm⟩, fun ⟨r, h⟩ ↦ ⟨r, h.symm⟩⟩,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma not_leafOf_inl_mem_tgtSet {a₁ : L₁} {a : L} (h : eL.symm a = .inl a₁)
    (ha : (mergeInsertNet A_src A_tgt eL b tc).leafOf a ∈
      (mergeRootSplit A_src A_tgt eL b tc).tgtSet) : False := by
  rw [← eL.apply_symm_apply a, h, mergeInsertNet_leafOf_inl, mergeRootSplit_tgtSet_iff] at ha
  rcases ha with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'

private lemma not_leafOf_inr_mem_srcSet {a₂ : L₂} {a : L} (h : eL.symm a = .inr a₂)
    (ha : (mergeInsertNet A_src A_tgt eL b tc).leafOf a ∈
      (mergeRootSplit A_src A_tgt eL b tc).srcSet) : False := by
  rw [← eL.apply_symm_apply a, h, mergeInsertNet_leafOf_inr, mergeRootSplit_srcSet_iff] at ha
  rcases ha with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'

/-- Equivalence between target-side taxa `{a : L // N.leafOf a ∈ tgtSet}` and `L₂`. -/
def mergeTgtTaxaEquiv :
    {a : L // (mergeInsertNet A_src A_tgt eL b tc).leafOf a ∈
      (mergeRootSplit A_src A_tgt eL b tc).tgtSet} ≃ L₂ where
  toFun a := match h : eL.symm a.1 with
    | .inl _ => False.elim (not_leafOf_inl_mem_tgtSet A_src A_tgt eL b tc h a.2) | .inr a₂ => a₂
  invFun a₂ := ⟨eL (.inr a₂),
    by rw [mergeInsertNet_leafOf_inr, mergeRootSplit_tgtSet_iff]; exact .inl ⟨_, rfl⟩⟩
  left_inv a := Subtype.ext (by
    dsimp only; split
    · exact False.elim (not_leafOf_inl_mem_tgtSet A_src A_tgt eL b tc ‹_› a.2)
    · next h => exact h ▸ eL.apply_symm_apply a.1)
  right_inv a₂ := by dsimp only; split <;> (rename_i h; simp at h); exact h.symm

/-- Equivalence between source-side taxa `{a : L // N.leafOf a ∈ srcSet}` and `L₁`. -/
def mergeSrcTaxaEquiv :
    {a : L // (mergeInsertNet A_src A_tgt eL b tc).leafOf a ∈
      (mergeRootSplit A_src A_tgt eL b tc).srcSet} ≃ L₁ where
  toFun a := match h : eL.symm a.1 with
    | .inl a₁ => a₁ | .inr _ => False.elim (not_leafOf_inr_mem_srcSet A_src A_tgt eL b tc h a.2)
  invFun a₁ := ⟨eL (.inl a₁),
    by rw [mergeInsertNet_leafOf_inl, mergeRootSplit_srcSet_iff]; exact .inl ⟨_, rfl⟩⟩
  left_inv a := Subtype.ext (by
    dsimp only; split
    · next h => exact h ▸ eL.apply_symm_apply a.1
    · exact False.elim (not_leafOf_inr_mem_srcSet A_src A_tgt eL b tc ‹_› a.2))
  right_inv a₁ := by dsimp only; split <;> (rename_i h; simp at h); exact h.symm

@[simp] theorem mergeTgtTaxaEquiv_symm_val (a₂ : L₂) :
    ((mergeTgtTaxaEquiv A_src A_tgt eL b tc).symm a₂).1 = eL (.inr a₂) := by rfl

@[simp] theorem mergeSrcTaxaEquiv_symm_val (a₁ : L₁) :
    ((mergeSrcTaxaEquiv A_src A_tgt eL b tc).symm a₁).1 = eL (.inl a₁) := by rfl

@[simp] theorem eL_inr_mergeTgtTaxaEquiv (a) :
    eL (.inr (mergeTgtTaxaEquiv A_src A_tgt eL b tc a)) = a.1 :=
  congrArg Subtype.val ((mergeTgtTaxaEquiv A_src A_tgt eL b tc).symm_apply_apply a)

@[simp] theorem eL_inl_mergeSrcTaxaEquiv (a) :
    eL (.inl (mergeSrcTaxaEquiv A_src A_tgt eL b tc a)) = a.1 :=
  congrArg Subtype.val ((mergeSrcTaxaEquiv A_src A_tgt eL b tc).symm_apply_apply a)

theorem not_tgtSupp_tgt (v : {x : V₂ // x ≠ A_tgt.root})
    (hv : MergeVert.tgt v ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet) :
    ¬ (mergeRootSplit A_src A_tgt eL b tc).tgtSupp (some ⟨.tgt v, hv⟩) := by
  rw [RootSplit.tgtSupp_some]; rintro ⟨_, u, hu⟩
  cases congrArg Prod.snd ((mergeRootSplit_crossEdge_iff A_src A_tgt eL b tc _).mp hu).choose_spec

theorem tgtSupp_subTgt (r : Fin c)
    (hr : MergeVert.subTgt r ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet) :
    (mergeRootSplit A_src A_tgt eL b tc).tgtSupp (some ⟨.subTgt r, hr⟩) := by
  rw [RootSplit.tgtSupp_some, mergeInsertNet_isReticNode_iff]
  exact ⟨.inr (.inr ⟨r, rfl⟩), .subSrc r, (mergeRootSplit_crossEdge_iff ..).mpr ⟨r, rfl⟩⟩

theorem not_srcSupp_src (v : {x : V₁ // x ≠ A_src.root})
    (hv : MergeVert.src v ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet) :
    ¬ (mergeRootSplit A_src A_tgt eL b tc).srcSupp (some ⟨.src v, hv⟩) := by
  rw [RootSplit.srcSupp_some]; rintro ⟨_, _, hw⟩
  cases congrArg Prod.fst ((mergeRootSplit_crossEdge_iff A_src A_tgt eL b tc _).mp hw).choose_spec

theorem srcSupp_subSrc (r : Fin c)
    (hr : MergeVert.subSrc r ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet) :
    (mergeRootSplit A_src A_tgt eL b tc).srcSupp (some ⟨.subSrc r, hr⟩) := by
  rw [RootSplit.srcSupp_some, mergeInsertNet_isTreeNode_iff]
  exact ⟨.inr (.inr (.inr ⟨r, rfl⟩)), .subTgt r, (mergeRootSplit_crossEdge_iff ..).mpr ⟨r, rfl⟩⟩

private def tgtVertEquiv :
    {z : Option {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet} //
      ¬ (mergeRootSplit A_src A_tgt eL b tc).tgtSupp z} ≃ V₂ where
  toFun
    | ⟨none, _⟩ => A_tgt.root
    | ⟨some ⟨.tgt v, _⟩, _⟩ => v.1
    | ⟨some ⟨.subTgt r, hr⟩, hns⟩ => False.elim (hns (tgtSupp_subTgt A_src A_tgt eL b tc r hr))
    | ⟨some ⟨.root, hx⟩, _⟩ | ⟨some ⟨.w, hx⟩, _⟩ | ⟨some ⟨.src _, hx⟩, _⟩ |
      ⟨some ⟨.subSrc _, hx⟩, _⟩ => False.elim (by
        rw [mergeRootSplit_tgtSet_iff] at hx; rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  invFun u := if hu : u = A_tgt.root then ⟨none, RootSplit.tgtSupp_none _⟩ else
    let hv := (mergeRootSplit_tgtSet_iff A_src A_tgt eL b tc (.tgt ⟨u, hu⟩)).mpr (.inl ⟨_, rfl⟩)
    ⟨some ⟨.tgt ⟨u, hu⟩, hv⟩, not_tgtSupp_tgt A_src A_tgt eL b tc ⟨u, hu⟩ hv⟩
  left_inv := fun ⟨z, hz⟩ ↦ by
    cases z with
    | none => simp
    | some a =>
      rcases a with ⟨x, hx⟩; cases x with
      | tgt v => simp [v.2]
      | subTgt r => exact (hz (tgtSupp_subTgt A_src A_tgt eL b tc r hx)).elim
      | root | w | src _ | subSrc _ =>
        rw [mergeRootSplit_tgtSet_iff] at hx; rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  right_inv u := by by_cases hu : u = A_tgt.root <;> simp [hu]

private lemma tgtVertEquiv_eq_some {b' : {z : Option
    {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet} //
    ¬ (mergeRootSplit A_src A_tgt eL b tc).tgtSupp z}} {u : V₂} (hu : u ≠ A_tgt.root)
    (heq : tgtVertEquiv A_src A_tgt eL b tc b' = u)
    (hm : MergeVert.tgt ⟨u, hu⟩ ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet) :
    b'.1 = some ⟨.tgt ⟨u, hu⟩, hm⟩ := by
  simpa [tgtVertEquiv, hu] using
    congrArg Subtype.val ((tgtVertEquiv A_src A_tgt eL b tc).eq_symm_apply.mpr heq)

private lemma suppressChain_tgt_iff (w : {x : V₂ // x ≠ A_tgt.root})
    (hw : MergeVert.tgt w ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet)
    (b' : {z : Option {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet} //
      ¬ (mergeRootSplit A_src A_tgt eL b tc).tgtSupp z}) :
    suppressChain (mergeRootSplit A_src A_tgt eL b tc).PTgtDigraph
        (mergeRootSplit A_src A_tgt eL b tc).tgtSupp (some ⟨.tgt w, hw⟩) b'.1 ↔
      tgtVertEquiv A_src A_tgt eL b tc b' = w.1 :=
  ⟨fun h ↦ by
    rw [show b' = ⟨some ⟨.tgt w, hw⟩, not_tgtSupp_tgt A_src A_tgt eL b tc w hw⟩ from
      Subtype.ext (suppressChain_of_not_supp (not_tgtSupp_tgt A_src A_tgt eL b tc w hw) h).symm]
    rfl,
   fun h ↦ by
    rw [tgtVertEquiv_eq_some A_src A_tgt eL b tc w.2 h hw]; exact suppressChain_refl _ _ _⟩

private lemma tgt_suppressChain_subTgt (r : Fin c)
    (hr : MergeVert.subTgt r ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet)
    (b' : {z : Option {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet} //
      ¬ (mergeRootSplit A_src A_tgt eL b tc).tgtSupp z}) :
    suppressChain (mergeRootSplit A_src A_tgt eL b tc).PTgtDigraph
        (mergeRootSplit A_src A_tgt eL b tc).tgtSupp (some ⟨.subTgt r, hr⟩) b'.1 ↔
      tgtVertEquiv A_src A_tgt eL b tc b' = (tcTargetEdge A_tgt tc r).2 := by
  constructor
  · intro hch; rw [suppressChain_iff] at hch
    rcases ReflTransGen.cases_head hch with heq | ⟨y, hstep, hyb⟩
    · exact (b'.2 (heq ▸ tgtSupp_subTgt A_src A_tgt eL b tc r hr)).elim
    · rcases suppressStep_iff.mp hstep with ⟨_, hadj⟩; cases y with
      | none => simp at hadj
      | some y' =>
        rcases y' with ⟨yx, hyx⟩
        rw [RootSplit.PTgtDigraph_adj_some_some, mergeInsertNet_digraph] at hadj; cases yx with
        | root | w | src _ | subSrc _ | subTgt _ => simp at hadj
        | tgt w =>
          rw [mergeInsertDigraph_adj_subTgt_tgt] at hadj
          exact hadj ▸ (suppressChain_tgt_iff ..).mp (suppressChain_iff.mpr hyb)
  · intro hveq
    have hm := (mergeRootSplit_tgtSet_iff A_src A_tgt eL b tc
      (.tgt ⟨(tcTargetEdge A_tgt tc r).2,
        ne_root_of_adj_tgt A_tgt (tcTargetEdge_adj A_tgt tc r)⟩)).mpr (.inl ⟨_, rfl⟩)
    rw [tgtVertEquiv_eq_some A_src A_tgt eL b tc _ hveq hm]
    exact suppressChain.head (tgtSupp_subTgt ..) (by simp [mergeInsertNet_digraph])
      (suppressChain_refl _ _ _)

/-- Recovery isomorphism `rs.tgtNetwork ≃ A_tgt.relabel (mergeTgtTaxaEquiv ...).symm`. -/
noncomputable def mergeRootSplit_tgtNetworkIso
    (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild) :
    ((mergeRootSplit A_src A_tgt eL b tc).tgtNetwork
      (mergeInsertNet_isTreeChild A_src A_tgt eL b tc hTC₁ hTC₂)
      (mergeInsertNet_two_le_card_taxa A_src A_tgt eL)).Iso
      (A_tgt.relabel (mergeTgtTaxaEquiv A_src A_tgt eL b tc).symm) where
  toDigraphIso :=
    { toEquiv := tgtVertEquiv A_src A_tgt eL b tc
      map_rel_iff' := fun {a b'} ↦ by
        rw [relabel_digraph, RootSplit.tgtNetwork_digraph, suppressDigraph_adj_iff]
        let rs := mergeRootSplit A_src A_tgt eL b tc
        have hmemT : ∀ v, MergeVert.tgt v ∈ rs.tgtSet :=
          fun v ↦ (mergeRootSplit_tgtSet_iff A_src A_tgt eL b tc _).mpr (.inl ⟨v, rfl⟩)
        have hmemST : ∀ r, MergeVert.subTgt r ∈ rs.tgtSet :=
          fun r ↦ (mergeRootSplit_tgtSet_iff A_src A_tgt eL b tc _).mpr (.inr ⟨r, rfl⟩)
        rcases a with ⟨za, hza⟩; cases za with
        | none =>
          change A_tgt.digraph.Adj A_tgt.root (tgtVertEquiv A_src A_tgt eL b tc b') ↔ _
          rw [adj_root_iff]; constructor
          · intro hrc; by_cases h : ∃ r : Fin c, (tcTargetEdge A_tgt tc r).1 = A_tgt.root
            · exact ⟨some ⟨_, hmemST (Classical.choose h)⟩, by simp [mergeTarget_def, h],
                (tgt_suppressChain_subTgt ..).mpr
                  (by rw [hrc, tcTargetEdge_snd_eq, Classical.choose_spec h, tcTargetChild_root])⟩
            · exact ⟨some ⟨_, hmemT ⟨rootChild A_tgt, rootChild_ne_root A_tgt⟩⟩,
                by simp [mergeTarget_def, h], (suppressChain_tgt_iff ..).mpr hrc⟩
          · rintro ⟨(_ | ⟨ux, hux⟩), hau, hub⟩
            · simp at hau
            · rw [RootSplit.PTgtDigraph_adj_none_some, mergeRootSplit_target,
                mergeTarget_def] at hau
              split_ifs at hau with h
              · rw [(Subtype.ext hau : (⟨ux, hux⟩ : {x // x ∈ rs.tgtSet}) =
                    ⟨_, hmemST (Classical.choose h)⟩), tgt_suppressChain_subTgt] at hub
                rw [hub, tcTargetEdge_snd_eq, Classical.choose_spec h, tcTargetChild_root]
              · subst hau; exact (suppressChain_tgt_iff ..).mp hub
        | some xa => rcases xa with ⟨xa, hxa⟩; cases xa with
          | root | w | src _ | subSrc _ =>
            rw [mergeRootSplit_tgtSet_iff] at hxa; rcases hxa with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | subTgt r => exact (hza (tgtSupp_subTgt A_src A_tgt eL b tc r hxa)).elim
          | tgt u =>
            change A_tgt.digraph.Adj u.1 (tgtVertEquiv A_src A_tgt eL b tc b') ↔ _; constructor
            · intro hadj; have hne := ne_root_of_adj_tgt A_tgt hadj
              let v : {x : V₂ // x ≠ A_tgt.root} := ⟨tgtVertEquiv A_src A_tgt eL b tc b', hne⟩
              by_cases hex : ∃ r : Fin c, tcTargetEdge A_tgt tc r = (u.1, v.1)
              · obtain ⟨r, hr⟩ := hex
                exact ⟨some ⟨_, hmemST r⟩, by simp [congrArg Prod.fst hr],
                  (tgt_suppressChain_subTgt ..).mpr (congrArg Prod.snd hr).symm⟩
              · refine ⟨some ⟨_, hmemT v⟩, ?_, (suppressChain_tgt_iff ..).mpr rfl⟩
                rw [RootSplit.PTgtDigraph_adj_some_some, mergeInsertNet_digraph,
                  mergeInsertDigraph_adj_tgt_tgt]
                exact ⟨hadj, fun r h ↦ hex ⟨r, h.symm⟩⟩
            · rintro ⟨(_ | ⟨zx, hzx⟩), haz, hzb⟩
              · simp at haz
              · rw [RootSplit.PTgtDigraph_adj_some_some, mergeInsertNet_digraph] at haz
                cases zx with
                | root | w | src _ | subSrc _ => simp at haz
                | tgt w =>
                  rw [mergeInsertDigraph_adj_tgt_tgt] at haz; rw [suppressChain_tgt_iff] at hzb
                  exact hzb ▸ haz.1
                | subTgt r =>
                  rw [mergeInsertDigraph_adj_tgt_subTgt] at haz
                  rw [tgt_suppressChain_subTgt] at hzb
                  rw [← haz, hzb]; exact tcTargetEdge_adj A_tgt tc r }
  map_leafOf a := by
    rw [RootSplit.tgtNetwork_leafOf, relabel_leafOf, Equiv.symm_symm]
    have hleaf : (mergeInsertNet A_src A_tgt eL b tc).leafOf a.1 =
        .tgt ⟨A_tgt.leafOf (mergeTgtTaxaEquiv A_src A_tgt eL b tc a),
          A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf _)⟩ := by
      rw [← eL_inr_mergeTgtTaxaEquiv A_src A_tgt eL b tc a, mergeInsertNet_leafOf_inr]
    change tgtVertEquiv A_src A_tgt eL b tc
      ⟨some ⟨(mergeInsertNet A_src A_tgt eL b tc).leafOf a.1, a.2⟩, _⟩ =
      A_tgt.leafOf (mergeTgtTaxaEquiv A_src A_tgt eL b tc a)
    simp_rw [hleaf]; rfl

theorem mergeRootSplit_tgtNetworkIso_tgt (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild)
    (v : {x : V₂ // x ≠ A_tgt.root})
    (hv : MergeVert.tgt v ∈ (mergeRootSplit A_src A_tgt eL b tc).tgtSet)
    (hns : ¬ (mergeRootSplit A_src A_tgt eL b tc).tgtSupp (some ⟨.tgt v, hv⟩)) :
    mergeRootSplit_tgtNetworkIso A_src A_tgt eL b tc hTC₁ hTC₂ ⟨some ⟨.tgt v, hv⟩, hns⟩ =
      v.1 := by
  rw [← BinaryPhylogeneticNetwork.Iso.coe_toDigraphIso]; rfl

private def srcVertEquiv :
    {z : Option {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet} //
      ¬ (mergeRootSplit A_src A_tgt eL b tc).srcSupp z} ≃ V₁ where
  toFun
    | ⟨none, _⟩ => A_src.root
    | ⟨some ⟨.src v, _⟩, _⟩ => v.1
    | ⟨some ⟨.subSrc r, hr⟩, hns⟩ => False.elim (hns (srcSupp_subSrc A_src A_tgt eL b tc r hr))
    | ⟨some ⟨.root, hx⟩, _⟩ | ⟨some ⟨.w, hx⟩, _⟩ | ⟨some ⟨.tgt _, hx⟩, _⟩ |
      ⟨some ⟨.subTgt _, hx⟩, _⟩ => False.elim (by
        rw [mergeRootSplit_srcSet_iff] at hx; rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  invFun u := if hu : u = A_src.root then ⟨none, RootSplit.srcSupp_none _⟩ else
    let hv := (mergeRootSplit_srcSet_iff A_src A_tgt eL b tc (.src ⟨u, hu⟩)).mpr (.inl ⟨_, rfl⟩)
    ⟨some ⟨.src ⟨u, hu⟩, hv⟩, not_srcSupp_src A_src A_tgt eL b tc ⟨u, hu⟩ hv⟩
  left_inv := fun ⟨z, hz⟩ ↦ by
    cases z with
    | none => simp
    | some a =>
      rcases a with ⟨x, hx⟩; cases x with
      | src v => simp [v.2]
      | subSrc r => exact (hz (srcSupp_subSrc A_src A_tgt eL b tc r hx)).elim
      | root | w | tgt _ | subTgt _ =>
        rw [mergeRootSplit_srcSet_iff] at hx; rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  right_inv u := by by_cases hu : u = A_src.root <;> simp [hu]

private lemma srcVertEquiv_eq_some {b' : {z : Option
    {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet} //
    ¬ (mergeRootSplit A_src A_tgt eL b tc).srcSupp z}} {u : V₁} (hu : u ≠ A_src.root)
    (heq : srcVertEquiv A_src A_tgt eL b tc b' = u)
    (hm : MergeVert.src ⟨u, hu⟩ ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet) :
    b'.1 = some ⟨.src ⟨u, hu⟩, hm⟩ := by
  simpa [srcVertEquiv, hu] using
    congrArg Subtype.val ((srcVertEquiv A_src A_tgt eL b tc).eq_symm_apply.mpr heq)

private lemma suppressChain_src_iff (w : {x : V₁ // x ≠ A_src.root})
    (hw : MergeVert.src w ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet)
    (b' : {z : Option {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet} //
      ¬ (mergeRootSplit A_src A_tgt eL b tc).srcSupp z}) :
    suppressChain (mergeRootSplit A_src A_tgt eL b tc).PSrcDigraph
        (mergeRootSplit A_src A_tgt eL b tc).srcSupp (some ⟨.src w, hw⟩) b'.1 ↔
      srcVertEquiv A_src A_tgt eL b tc b' = w.1 :=
  ⟨fun h ↦ by
    rw [show b' = ⟨some ⟨.src w, hw⟩, not_srcSupp_src A_src A_tgt eL b tc w hw⟩ from
      Subtype.ext (suppressChain_of_not_supp (not_srcSupp_src A_src A_tgt eL b tc w hw) h).symm]
    rfl,
   fun h ↦ by
    rw [srcVertEquiv_eq_some A_src A_tgt eL b tc w.2 h hw]; exact suppressChain_refl _ _ _⟩

private lemma src_suppressChain_subSrc {e₀ : TreeEdges A_src} {r : Fin c}
    (he₀ : r ∈ b.buckets e₀)
    (hr : MergeVert.subSrc r ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet)
    (b' : {z : Option {x // x ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet} //
      ¬ (mergeRootSplit A_src A_tgt eL b tc).srcSupp z}) :
    suppressChain (mergeRootSplit A_src A_tgt eL b tc).PSrcDigraph
        (mergeRootSplit A_src A_tgt eL b tc).srcSupp (some ⟨.subSrc r, hr⟩) b'.1 ↔
      srcVertEquiv A_src A_tgt eL b tc b' = e₀.1.2 := by
  constructor
  · intro hch; rw [suppressChain_iff] at hch
    have key : ∀ x, ReflTransGen (suppressStep (mergeRootSplit A_src A_tgt eL b tc).PSrcDigraph
        (mergeRootSplit A_src A_tgt eL b tc).srcSupp) x b'.1 →
        (∃ r' ∈ b.buckets e₀, ∃ hr', x = some ⟨.subSrc r', hr'⟩) →
        srcVertEquiv A_src A_tgt eL b tc b' = e₀.1.2 := fun x hx ↦ by
      induction hx using ReflTransGen.head_induction_on with
      | refl => rintro ⟨r', _, hr', heq⟩; exact (b'.2 (heq ▸ srcSupp_subSrc ..)).elim
      | @head a z haz hzb ih =>
        rintro ⟨r', hr', _, rfl⟩; rcases suppressStep_iff.mp haz with ⟨_, hadj⟩; cases z with
        | none => simp at hadj
        | some z' =>
          rcases z' with ⟨zx, hzx⟩
          rw [RootSplit.PSrcDigraph_adj_some_some, mergeInsertNet_digraph] at hadj; cases zx with
          | root | w | tgt _ => simp at hadj
          | subTgt _ =>
            rw [mergeRootSplit_srcSet_iff] at hzx; rcases hzx with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | src w =>
            rw [mergeInsertDigraph_adj_subSrc_src] at hadj; obtain ⟨e, he, hgl⟩ := hadj
            obtain rfl := b.eq_of_mem (List.mem_of_getLast? hgl) hr'
            exact he ▸ (suppressChain_src_iff ..).mp (suppressChain_iff.mpr hzb)
          | subSrc r'' =>
            rw [mergeInsertDigraph_adj_subSrc_subSrc] at hadj; obtain ⟨e, _, _, hbk⟩ := hadj
            obtain rfl := b.eq_of_mem (by rw [hbk]; simp) hr'
            exact ih ⟨r'', by rw [hbk]; simp, hzx, rfl⟩
    exact key _ hch ⟨r, he₀, hr, rfl⟩
  · intro hveq
    have hne := ne_root_of_adj_src A_src (isTreeEdge_iff.mp e₀.2).1
    have hvm := (mergeRootSplit_srcSet_iff A_src A_tgt eL b tc (.src ⟨e₀.1.2, hne⟩)).mpr
      (.inl ⟨_, rfl⟩)
    rw [srcVertEquiv_eq_some A_src A_tgt eL b tc hne hveq hvm]
    obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp he₀; clear hveq he₀
    induction l₂ generalizing r l₁ with
    | nil =>
      exact suppressChain.head (srcSupp_subSrc ..)
        (by rw [RootSplit.PSrcDigraph_adj_some_some, mergeInsertNet_digraph,
              mergeInsertDigraph_adj_subSrc_src]; exact ⟨e₀, rfl, by simp [hl]⟩)
        (suppressChain_refl _ _ _)
    | cons r' l₂ ih =>
      have hr' := (mergeRootSplit_srcSet_iff A_src A_tgt eL b tc (.subSrc r')).mpr (.inr ⟨_, rfl⟩)
      exact suppressChain.head (srcSupp_subSrc ..)
        (by rw [RootSplit.PSrcDigraph_adj_some_some, mergeInsertNet_digraph,
              mergeInsertDigraph_adj_subSrc_subSrc]; exact ⟨e₀, l₁, l₂, hl⟩)
        (ih hr' (l₁ ++ [r]) (by simpa [List.append_assoc] using hl))

/-- Recovery isomorphism `rs.srcNetwork ≃ A_src.relabel (mergeSrcTaxaEquiv ...).symm`. -/
noncomputable def mergeRootSplit_srcNetworkIso
    (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild) :
    ((mergeRootSplit A_src A_tgt eL b tc).srcNetwork
      (mergeInsertNet_isTreeChild A_src A_tgt eL b tc hTC₁ hTC₂)
      (mergeInsertNet_two_le_card_taxa A_src A_tgt eL)).Iso
      (A_src.relabel (mergeSrcTaxaEquiv A_src A_tgt eL b tc).symm) where
  toDigraphIso :=
    { toEquiv := srcVertEquiv A_src A_tgt eL b tc
      map_rel_iff' := fun {a b'} ↦ by
        rw [relabel_digraph, RootSplit.srcNetwork_digraph, suppressDigraph_adj_iff]
        let rs := mergeRootSplit A_src A_tgt eL b tc
        have hmemS : ∀ v, MergeVert.src v ∈ rs.srcSet :=
          fun v ↦ (mergeRootSplit_srcSet_iff A_src A_tgt eL b tc _).mpr (.inl ⟨v, rfl⟩)
        have hmemSS : ∀ r, MergeVert.subSrc r ∈ rs.srcSet :=
          fun r ↦ (mergeRootSplit_srcSet_iff A_src A_tgt eL b tc _).mpr (.inr ⟨r, rfl⟩)
        rcases a with ⟨za, hza⟩; cases za with
        | none =>
          change A_src.digraph.Adj A_src.root (srcVertEquiv A_src A_tgt eL b tc b') ↔ _
          rw [adj_root_iff]; constructor
          · intro hrc; cases hbk : b.buckets (rootTreeEdge A_src) with
            | nil =>
              exact ⟨some ⟨_, hmemS ⟨rootChild A_src, rootChild_ne_root A_src⟩⟩,
                by simp [mergeSource_def, hbk], (suppressChain_src_iff ..).mpr hrc⟩
            | cons r _ =>
              exact ⟨some ⟨_, hmemSS r⟩, by simp [mergeSource_def, hbk],
                (src_suppressChain_subSrc A_src A_tgt eL b tc (hbk ▸ List.mem_cons_self)
                  (hmemSS r) b').mpr (by simpa [rootTreeEdge_val] using hrc)⟩
          · rintro ⟨(_ | ⟨ux, hux⟩), hau, hub⟩
            · simp at hau
            · rw [RootSplit.PSrcDigraph_adj_none_some, mergeRootSplit_source,
                mergeSource_def] at hau
              cases hbk : b.buckets (rootTreeEdge A_src) with
              | nil => rw [hbk] at hau; dsimp only at hau; subst hau
                       exact (suppressChain_src_iff ..).mp hub
              | cons r _ =>
                rw [hbk] at hau; dsimp only at hau
                rw [(Subtype.ext hau : (⟨ux, hux⟩ : {x // x ∈ rs.srcSet}) =
                  ⟨_, hmemSS r⟩)] at hub
                exact ((src_suppressChain_subSrc A_src A_tgt eL b tc
                  (hbk ▸ List.mem_cons_self) (hmemSS r) b').mp hub).trans
                  (congrArg Prod.snd (rootTreeEdge_val A_src))
        | some xa => rcases xa with ⟨xa, hxa⟩; cases xa with
          | root | w | tgt _ | subTgt _ =>
            rw [mergeRootSplit_srcSet_iff] at hxa; rcases hxa with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | subSrc r => exact (hza (srcSupp_subSrc A_src A_tgt eL b tc r hxa)).elim
          | src u =>
            change A_src.digraph.Adj u.1 (srcVertEquiv A_src A_tgt eL b tc b') ↔ _; constructor
            · intro hadj; have hne := ne_root_of_adj_src A_src hadj
              let v : {x : V₁ // x ≠ A_src.root} := ⟨srcVertEquiv A_src A_tgt eL b tc b', hne⟩
              by_cases hr : A_src.IsReticNode v.1
              · refine ⟨some ⟨_, hmemS v⟩, ?_, (suppressChain_src_iff ..).mpr rfl⟩
                rw [RootSplit.PSrcDigraph_adj_some_some, mergeInsertNet_digraph,
                  mergeInsertDigraph_adj_src_src]; exact .inl (isReticEdge_iff.mpr ⟨hadj, hr⟩)
              · let e : TreeEdges A_src := ⟨(u.1, v.1), isTreeEdge_iff.mpr ⟨hadj, hr⟩⟩
                cases hbk : b.buckets e with
                | nil =>
                  refine ⟨some ⟨_, hmemS v⟩, ?_, (suppressChain_src_iff ..).mpr rfl⟩
                  rw [RootSplit.PSrcDigraph_adj_some_some, mergeInsertNet_digraph,
                    mergeInsertDigraph_adj_src_src]; exact .inr ⟨e, rfl, hbk⟩
                | cons r _ =>
                  refine ⟨some ⟨_, hmemSS r⟩, ?_, (src_suppressChain_subSrc A_src A_tgt eL b tc
                    (hbk ▸ List.mem_cons_self) (hmemSS r) b').mpr rfl⟩
                  rw [RootSplit.PSrcDigraph_adj_some_some, mergeInsertNet_digraph,
                    mergeInsertDigraph_adj_src_subSrc]; exact ⟨e, rfl, by simp [hbk]⟩
            · rintro ⟨(_ | ⟨zx, hzx⟩), haz, hzb⟩
              · simp at haz
              · rw [RootSplit.PSrcDigraph_adj_some_some, mergeInsertNet_digraph] at haz
                cases zx with
                | root | w | tgt _ | subTgt _ => simp at haz
                | src w =>
                  rw [mergeInsertDigraph_adj_src_src] at haz; rw [suppressChain_src_iff] at hzb
                  rw [hzb]; exact haz.elim (fun hr ↦ (isReticEdge_iff.mp hr).1)
                    fun ⟨e, he, _⟩ ↦ by have h := (isTreeEdge_iff.mp e.2).1; rw [he] at h; exact h
                | subSrc r =>
                  rw [mergeInsertDigraph_adj_src_subSrc] at haz; obtain ⟨e, he, hhd⟩ := haz
                  rw [src_suppressChain_subSrc A_src A_tgt eL b tc
                    (List.mem_of_head? hhd) hzx b'] at hzb
                  rw [← he, hzb]; exact (isTreeEdge_iff.mp e.2).1 }
  map_leafOf a := by
    rw [RootSplit.srcNetwork_leafOf, relabel_leafOf, Equiv.symm_symm]
    have hleaf : (mergeInsertNet A_src A_tgt eL b tc).leafOf a.1 =
        .src ⟨A_src.leafOf (mergeSrcTaxaEquiv A_src A_tgt eL b tc a),
          A_src.root_ne_of_isLeaf (A_src.isLeaf_leafOf _)⟩ := by
      rw [← eL_inl_mergeSrcTaxaEquiv A_src A_tgt eL b tc a, mergeInsertNet_leafOf_inl]
    change srcVertEquiv A_src A_tgt eL b tc
      ⟨some ⟨(mergeInsertNet A_src A_tgt eL b tc).leafOf a.1, a.2⟩, _⟩ =
      A_src.leafOf (mergeSrcTaxaEquiv A_src A_tgt eL b tc a)
    simp_rw [hleaf]; rfl

theorem mergeRootSplit_srcNetworkIso_src (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild)
    (v : {x : V₁ // x ≠ A_src.root})
    (hv : MergeVert.src v ∈ (mergeRootSplit A_src A_tgt eL b tc).srcSet)
    (hns : ¬ (mergeRootSplit A_src A_tgt eL b tc).srcSupp (some ⟨.src v, hv⟩)) :
    mergeRootSplit_srcNetworkIso A_src A_tgt eL b tc hTC₁ hTC₂ ⟨some ⟨.src v, hv⟩, hns⟩ =
      v.1 := by
  rw [← BinaryPhylogeneticNetwork.Iso.coe_toDigraphIso]; rfl
end RootSplitAPI
end MergeRootSplit

end Papers.arxiv_2609_04979
