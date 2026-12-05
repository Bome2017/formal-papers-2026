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

public import Papers.arxiv_2609_04979.RootSplitRecurrence
public import Papers.arxiv_2609_04979.LeafCounting

/-!
# Leaf Freeness under Cross-Edge Insertion and Relabeling Sums

Auxiliary lemmas for Section 5 (Proposition `prop:forcing` / `eq:forcing`) of Yu and Zhang
(`arXiv:2609.04979`), characterizing free leaves in `mergeInsertNet` and computing weighted sums
over `BucketPartition` and `TargetChoice`.

## Main declarations

- `leafIncomingTreeEdge`: the unique incoming tree edge of a leaf in a binary phylogenetic
  network.
- `isFreeLeaf_mergeInsertNet_inl`, `isFreeLeaf_mergeInsertNet_inr`: characterization of free
  leaves in `mergeInsertNet A_src A_tgt eL b tc`.
- `card_bucketPartition_ne_nil`, `weighted_sum_mem_tcNodes`, `weighted_sum_all_tc`: weighted
  combinatorial sums over `BucketPartition` and `TargetChoice`.
- `sum_tcNonFreeLeafCount_relabel`, `sum_sub_tcNonFreeLeafCount_relabel`: relabeling invariance
  for non-free leaf sums over `TCNetwork`.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Relation BinaryPhylogeneticNetwork

/-! ### 1. Leaf Freeness under Cross-Edge Insertion -/

/-- The unique incoming tree edge of leaf `a₁` in a binary phylogenetic network. -/
noncomputable def leafIncomingTreeEdge {V₁ L₁ : Type*} [Fintype V₁] [Fintype L₁]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (a₁ : L₁) : TreeEdges A_src :=
  let h := A_src.existsUnique_parent_of_isLeaf a₁
  ⟨(Classical.choose h, A_src.leafOf a₁), isTreeEdge_iff.mpr
    ⟨(Classical.choose_spec h).1, fun hr ↦ by
      have h1 : A_src.digraph.inDegree (A_src.leafOf a₁) = 1 :=
        A_src.isLeaf_inDegree_eq (A_src.isLeaf_leafOf a₁)
      have h2 : A_src.digraph.inDegree (A_src.leafOf a₁) = 2 := (isReticNode_iff.mp hr).1
      omega⟩⟩

private theorem unique_parent_eq {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (a : L) {p₁ p₂ : V}
    (h₁ : N.digraph.Adj p₁ (N.leafOf a)) (h₂ : N.digraph.Adj p₂ (N.leafOf a)) : p₁ = p₂ :=
  (N.existsUnique_parent_of_isLeaf a).unique h₁ h₂

/-- A source-side leaf `eL (.inl a₁)` in `mergeInsertNet A_src A_tgt eL b tc` is free if and only
if `a₁` is free in `A_src` and the bucket on its incoming tree edge is empty. -/
theorem isFreeLeaf_mergeInsertNet_inl {V₁ L₁ V₂ L₂ L : Type*}
    [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
    [DecidableEq V₁] [DecidableEq V₂]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ} (b : BucketPartition (TreeEdges A_src) c)
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) (a₁ : L₁) :
    (mergeInsertNet A_src A_tgt eL b tc).IsFreeLeaf (eL (.inl a₁)) ↔
      A_src.IsFreeLeaf a₁ ∧ b.buckets (leafIncomingTreeEdge A_src a₁) = [] := by
  set N := mergeInsertNet A_src A_tgt eL b tc
  set e₁ := leafIncomingTreeEdge A_src a₁
  set p₁ := e₁.1.1
  set ℓ₁ := A_src.leafOf a₁
  have hne₁ : ℓ₁ ≠ A_src.root := A_src.root_ne_of_isLeaf (A_src.isLeaf_leafOf a₁)
  have hp₁_adj : A_src.digraph.Adj p₁ ℓ₁ :=
    (Classical.choose_spec (A_src.existsUnique_parent_of_isLeaf a₁)).1
  have hp₁_uniq : ∀ p', A_src.digraph.Adj p' ℓ₁ → p' = p₁ :=
    (Classical.choose_spec (A_src.existsUnique_parent_of_isLeaf a₁)).2
  have hleaf_eq : N.leafOf (eL (.inl a₁)) = .src ⟨ℓ₁, hne₁⟩ :=
    mergeInsertNet_leafOf_inl A_src A_tgt eL b tc a₁
  have hadj_nil : b.buckets e₁ = [] →
      N.digraph.Adj (toMergeSrc A_src A_tgt c p₁) (.src ⟨ℓ₁, hne₁⟩) := fun hbk ↦ by
    rw [mergeInsertNet_digraph, mergeInsertDigraph_adj_def]
    refine .inr (.inr (.inl ⟨e₁, ?_⟩))
    change InChain (toMergeSrc A_src A_tgt c p₁) (toMergeSrc A_src A_tgt c ℓ₁)
      ((b.buckets e₁).map MergeVert.subSrc) (toMergeSrc A_src A_tgt c p₁) (.src ⟨ℓ₁, hne₁⟩)
    rw [hbk, List.map_nil, InChain_nil, toMergeSrc_of_ne A_src A_tgt c hne₁]
    exact ⟨rfl, rfl⟩
  have hadj_concat : ∀ ms r, b.buckets e₁ = ms ++ [r] →
      N.digraph.Adj (.subSrc r) (.src ⟨ℓ₁, hne₁⟩) := fun ms r hbk ↦ by
    rw [mergeInsertNet_digraph, mergeInsertDigraph_adj_def]
    refine .inr (.inr (.inl ⟨e₁, ?_⟩))
    change InChain (toMergeSrc A_src A_tgt c p₁) (toMergeSrc A_src A_tgt c ℓ₁)
      ((b.buckets e₁).map MergeVert.subSrc) (.subSrc r) (.src ⟨ℓ₁, hne₁⟩)
    rw [hbk, List.map_append, List.map_singleton, toMergeSrc_of_ne A_src A_tgt c hne₁]
    exact (InChain_append_mid (ms.map MergeVert.subSrc) [] ..).mpr
      (.inr ((InChain_nil ..).mpr ⟨rfl, rfl⟩))
  constructor
  · intro hf
    obtain ⟨q, hq_adj, hq_free⟩ := isFreeLeaf_iff_parent_isFreeNode.mp hf
    have hbk : b.buckets e₁ = [] := by
      rcases List.eq_nil_or_concat (b.buckets e₁) with hnil | ⟨ms, r, hcat⟩
      · exact hnil
      · rw [List.concat_eq_append] at hcat
        have hsub_adj : N.digraph.Adj (.subSrc r) (N.leafOf (eL (.inl a₁))) :=
          hleaf_eq ▸ hadj_concat ms r hcat
        obtain rfl : q = .subSrc r := unique_parent_eq N (eL (.inl a₁)) hq_adj hsub_adj
        rw [mergeInsertNet_isFreeNode_iff] at hq_free
        simp at hq_free
    have hq_eq : q = toMergeSrc A_src A_tgt c p₁ :=
      unique_parent_eq N (eL (.inl a₁)) hq_adj (hleaf_eq ▸ hadj_nil hbk)
    refine ⟨isFreeLeaf_iff_parent_isFreeNode.mpr ⟨p₁, hp₁_adj, ?_⟩, hbk⟩
    rcases eq_or_ne p₁ A_src.root with hp_rt | hp_ne
    · rw [hp_rt]; exact A_src.isFreeNode_root
    · rw [hq_eq, toMergeSrc_of_ne A_src A_tgt c hp_ne, mergeInsertNet_isFreeNode_iff] at hq_free
      rcases hq_free with h | ⟨h, _⟩ | ⟨v, hv, hv_free⟩ | ⟨v, hv, _⟩
      · cases h
      · cases h
      · obtain rfl : v = ⟨p₁, hp_ne⟩ := (MergeVert.src.inj hv).symm
        exact hv_free
      · cases hv
  · rintro ⟨ha₁, hbk⟩
    obtain ⟨p', hp'_adj, hp'_free⟩ := isFreeLeaf_iff_parent_isFreeNode.mp ha₁
    obtain rfl : p' = p₁ := hp₁_uniq p' hp'_adj
    refine isFreeLeaf_iff_parent_isFreeNode.mpr ⟨toMergeSrc A_src A_tgt c p₁,
      hleaf_eq ▸ hadj_nil hbk, ?_⟩
    rcases eq_or_ne p₁ A_src.root with hp_rt | hp_ne
    · rw [hp_rt, toMergeSrc_root, mergeInsertNet_isFreeNode_iff]
      refine .inr (.inl ⟨rfl, fun r _ ↦ ?_⟩)
      obtain ⟨e, hr_mem⟩ := b.exists_mem r
      have he_adj : A_src.digraph.Adj e.1.1 e.1.2 := (isTreeEdge_iff.mp e.2).1
      have hrc_leaf : ℓ₁ = rootChild A_src := rootChild_eq (hp_rt ▸ hp₁_adj)
      have he_eq : e = e₁ := by
        rcases reflTransGen_iff_eq_or_transGen.mp (A_src.reflTransGen_root e.1.1) with h1 | h1
        · have h2 : e.1.2 = ℓ₁ := (rootChild_eq (h1 ▸ he_adj)).trans hrc_leaf.symm
          exact Subtype.ext (Prod.ext (h1.trans hp_rt.symm) h2)
        · have hreach : ReflTransGen A_src.digraph.Adj (rootChild A_src) e.1.1 :=
            reflTransGen_rootChild_of_ne A_src (fun h ↦ by
              rw [h] at h1
              exact A_src.acyclic A_src.root h1)
          have hreach' : ReflTransGen A_src.digraph.Adj ℓ₁ e.1.1 := hrc_leaf ▸ hreach
          have h1eq : e.1.1 = ℓ₁ :=
            (isSink_iff_isLeaf.mpr (A_src.isLeaf_leafOf a₁)).eq_of_reflTransGen hreach'
          have hout : A_src.digraph.outDegree ℓ₁ = 0 := isLeaf_iff.mp (A_src.isLeaf_leafOf a₁)
          have hpos : 0 < A_src.digraph.outDegree ℓ₁ :=
            Digraph.outDegree_pos_iff.mpr ⟨e.1.2, h1eq ▸ he_adj⟩
          omega
      rw [he_eq, hbk] at hr_mem
      cases hr_mem
    · rw [toMergeSrc_of_ne A_src A_tgt c hp_ne, mergeInsertNet_isFreeNode_iff]
      exact .inr (.inr (.inl ⟨⟨p₁, hp_ne⟩, rfl, hp'_free⟩))

/-- A target-side leaf `eL (.inr a₂)` in `mergeInsertNet A_src A_tgt eL b tc` is free if and only
if `a₂` is free in `A_tgt` and its parent is not selected in `tcNodes A_tgt tc`. -/
theorem isFreeLeaf_mergeInsertNet_inr {V₁ L₁ V₂ L₂ L : Type*}
    [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
    [DecidableEq V₁] [DecidableEq V₂]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ} (b : BucketPartition (TreeEdges A_src) c)
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) (a₂ : L₂) :
    (mergeInsertNet A_src A_tgt eL b tc).IsFreeLeaf (eL (.inr a₂)) ↔
      A_tgt.IsFreeLeaf a₂ ∧
        Classical.choose (A_tgt.existsUnique_parent_of_isLeaf a₂) ∉ tcNodes A_tgt tc := by
  set N := mergeInsertNet A_src A_tgt eL b tc
  set ℓ₂ := A_tgt.leafOf a₂
  set p₂ := Classical.choose (A_tgt.existsUnique_parent_of_isLeaf a₂)
  have hp₂_adj : A_tgt.digraph.Adj p₂ ℓ₂ :=
    (Classical.choose_spec (A_tgt.existsUnique_parent_of_isLeaf a₂)).1
  have hp₂_uniq : ∀ p', A_tgt.digraph.Adj p' ℓ₂ → p' = p₂ :=
    (Classical.choose_spec (A_tgt.existsUnique_parent_of_isLeaf a₂)).2
  have hne₂ : ℓ₂ ≠ A_tgt.root := A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf a₂)
  have hleaf_eq : N.leafOf (eL (.inr a₂)) = .tgt ⟨ℓ₂, hne₂⟩ :=
    mergeInsertNet_leafOf_inr A_src A_tgt eL b tc a₂
  by_cases hmem : p₂ ∈ tcNodes A_tgt tc
  · refine iff_of_false ?_ (fun h ↦ h.2 hmem)
    obtain ⟨r, hr⟩ := (mem_tcNodes_iff_exists_tcTargetEdge A_tgt tc p₂).mp hmem
    rcases eq_or_ne (tcTargetEdge A_tgt tc r).2 ℓ₂ with hsnd | hsnd
    · have hadj : N.digraph.Adj (.subTgt r) (N.leafOf (eL (.inr a₂))) := by
        rw [hleaf_eq, mergeInsertNet_digraph, mergeInsertDigraph_adj_subTgt_tgt]
        exact hsnd
      intro hf
      obtain ⟨q, hq_adj, hq_free⟩ := isFreeLeaf_iff_parent_isFreeNode.mp hf
      obtain rfl : q = .subTgt r := unique_parent_eq N (eL (.inr a₂)) hq_adj hadj
      rw [mergeInsertNet_isFreeNode_iff] at hq_free
      simp at hq_free
    · have hno : ∀ r' : Fin c, (p₂, ℓ₂) ≠ tcTargetEdge A_tgt tc r' := fun r' heq ↦ by
        have h1 : (tcTargetEdge A_tgt tc r').1 = (tcTargetEdge A_tgt tc r).1 :=
          (congrArg Prod.fst heq).symm.trans hr.symm
        obtain rfl : r' = r := tcTargetEdge_fst_inj A_tgt tc h1
        exact hsnd (congrArg Prod.snd heq).symm
      have hadj : N.digraph.Adj (toMergeTgt A_src A_tgt c p₂) (N.leafOf (eL (.inr a₂))) := by
        rw [hleaf_eq, ← toMergeTgt_of_ne A_src A_tgt c hne₂, mergeInsertNet_digraph,
          mergeInsertDigraph_adj_toMergeTgt_toMergeTgt]
        exact ⟨hp₂_adj, hno⟩
      intro hf
      obtain ⟨q, hq_adj, hq_free⟩ := isFreeLeaf_iff_parent_isFreeNode.mp hf
      obtain rfl : q = toMergeTgt A_src A_tgt c p₂ :=
        unique_parent_eq N (eL (.inr a₂)) hq_adj hadj
      rcases eq_or_ne p₂ A_tgt.root with hp_rt | hp_ne
      · rw [hp_rt, toMergeTgt_root, mergeInsertNet_isFreeNode_iff] at hq_free
        rcases hq_free with h | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · cases h
        · exact h r (hr.trans hp_rt)
        · cases h
        · cases h
      · rw [toMergeTgt_of_ne A_src A_tgt c hp_ne, mergeInsertNet_isFreeNode_iff] at hq_free
        rcases hq_free with h | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨v, hv, _, hnot⟩
        · cases h
        · cases h
        · cases h
        · exact hnot ((MergeVert.tgt.inj hv) ▸ hmem)
  · have hno : ∀ r : Fin c, (p₂, ℓ₂) ≠ tcTargetEdge A_tgt tc r := fun r heq ↦
      hmem ((mem_tcNodes_iff_exists_tcTargetEdge A_tgt tc p₂).mpr ⟨r, (congrArg Prod.fst heq).symm⟩)
    have hadj : N.digraph.Adj (toMergeTgt A_src A_tgt c p₂) (N.leafOf (eL (.inr a₂))) := by
      rw [hleaf_eq, ← toMergeTgt_of_ne A_src A_tgt c hne₂, mergeInsertNet_digraph,
        mergeInsertDigraph_adj_toMergeTgt_toMergeTgt]
      exact ⟨hp₂_adj, hno⟩
    have hiff : N.IsFreeLeaf (eL (.inr a₂)) ↔ N.IsFreeNode (toMergeTgt A_src A_tgt c p₂) :=
      ⟨fun hf ↦ let ⟨q, hq_adj, hq_free⟩ := isFreeLeaf_iff_parent_isFreeNode.mp hf
         (unique_parent_eq N (eL (.inr a₂)) hq_adj hadj) ▸ hq_free,
       fun hf ↦ isFreeLeaf_iff_parent_isFreeNode.mpr ⟨toMergeTgt A_src A_tgt c p₂, hadj, hf⟩⟩
    rw [hiff]
    refine and_iff_left hmem |>.trans ?_ |>.symm
    rcases eq_or_ne p₂ A_tgt.root with hp_rt | hp_ne
    · rw [hp_rt, toMergeTgt_root, mergeInsertNet_isFreeNode_iff]
      have ha₂ : A_tgt.IsFreeLeaf a₂ :=
        isFreeLeaf_iff_parent_isFreeNode.mpr ⟨p₂, hp₂_adj, hp_rt ▸ A_tgt.isFreeNode_root⟩
      refine iff_of_true ha₂ (.inr (.inl ⟨rfl, fun r hr ↦ ?_⟩))
      exact hmem ((mem_tcNodes_iff_exists_tcTargetEdge A_tgt tc p₂).mpr ⟨r, hr.trans hp_rt.symm⟩)
    · rw [toMergeTgt_of_ne A_src A_tgt c hp_ne, mergeInsertNet_isFreeNode_iff]
      constructor
      · intro ha₂
        obtain ⟨p', hp'_adj, hp'_free⟩ := isFreeLeaf_iff_parent_isFreeNode.mp ha₂
        obtain rfl : p' = p₂ := hp₂_uniq p' hp'_adj
        exact .inr (.inr (.inr ⟨⟨p₂, hp_ne⟩, rfl, hp'_free, hmem⟩))
      · rintro (h | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨v, hv, hv_free, _⟩)
        · cases h
        · cases h
        · cases h
        · obtain rfl : v = ⟨p₂, hp_ne⟩ := (MergeVert.tgt.inj hv).symm
          exact isFreeLeaf_iff_parent_isFreeNode.mpr ⟨p₂, hp₂_adj, hv_free⟩

/-! ### 2. Weighted Counts over Bucket Partitions and Target Choices -/

/-- Number of bucket partitions in which a distinguished bucket `e₀` is non-empty. -/
theorem card_bucketPartition_ne_nil {E₀ : Type*} [Fintype E₀] [DecidableEq E₀]
    (e₀ : E₀) (c : ℕ) :
    Fintype.card {b : BucketPartition E₀ c // b.buckets e₀ ≠ []} =
      if c = 0 then 0 else c * (Fintype.card E₀).ascFactorial (c - 1) := by
  classical
  let e : {b : BucketPartition E₀ c // b.buckets e₀ ≠ []} ≃
      {σ : SeqInsertionChoice E₀ c // ∃ r : Fin c, σ r = Sum.inl e₀} :=
    { toFun := fun ⟨b, hb⟩ ↦ ⟨(seqInsertionEquivBucketPartition E₀ c).symm b, by
        by_contra hno
        push Not at hno
        have hnil := (seqInsertionEquivBucketPartition_bucket_nil_iff c
          ((seqInsertionEquivBucketPartition E₀ c).symm b) e₀).mpr hno
        rw [(seqInsertionEquivBucketPartition E₀ c).apply_symm_apply] at hnil
        exact hb hnil⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨seqInsertionEquivBucketPartition E₀ c σ, by
        intro hnil
        have hno := (seqInsertionEquivBucketPartition_bucket_nil_iff c σ e₀).mp hnil
        obtain ⟨r, hr⟩ := hσ
        exact hno r hr⟩
      left_inv := fun ⟨b,
        _⟩ ↦ Subtype.ext ((seqInsertionEquivBucketPartition E₀ c).apply_symm_apply b)
      right_inv := fun ⟨σ,
        _⟩ ↦ Subtype.ext ((seqInsertionEquivBucketPartition E₀ c).symm_apply_apply σ) }
  rw [Fintype.card_congr e, card_seqInsertionChoice_hit]

private theorem card_taxa_eq_one_of_parent_root {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (a : L) (h : N.digraph.Adj N.root (N.leafOf a)) :
    Fintype.card L = 1 := by
  have hrc : N.leafOf a = rootChild N := rootChild_eq h
  rw [Fintype.card_eq_one_iff]
  refine ⟨a, fun b ↦ N.leafOf_injective ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp (N.reflTransGen_root (N.leafOf b)) with h1 | h1
  · exact (N.root_ne_of_isLeaf (N.isLeaf_leafOf b) h1).elim
  · have hreach : ReflTransGen N.digraph.Adj (rootChild N) (N.leafOf b) :=
      reflTransGen_rootChild_of_ne N (N.root_ne_of_isLeaf (N.isLeaf_leafOf b))
    exact (isSink_iff_isLeaf.mpr (N.isLeaf_leafOf a)).eq_of_reflTransGen (hrc.symm ▸ hreach)

/-- Weighted count of target choices hitting the parent of a free leaf `a₂`. -/
theorem weighted_sum_mem_tcNodes {V₂ L₂ : Type*} [Fintype V₂] [Fintype L₂] [DecidableEq V₂]
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (hTC₂ : A_tgt.IsTreeChild) (a₂ : L₂)
    (ha₂ : A_tgt.IsFreeLeaf a₂) (c : ℕ) :
    (∑ tc : TargetChoice (FreeTreeNodes A_tgt) c,
        if Classical.choose (A_tgt.existsUnique_parent_of_isLeaf a₂) ∈ tcNodes A_tgt tc then
          targetChoiceWeight tc else 0) =
      if c = 0 then 0 else
        2 ^ c * Nat.choose (Fintype.card L₂ - A_tgt.reticCount - 1) (c - 1) := by
  classical
  set p₂ := Classical.choose (A_tgt.existsUnique_parent_of_isLeaf a₂)
  have hp₂_adj : A_tgt.digraph.Adj p₂ (A_tgt.leafOf a₂) :=
    (Classical.choose_spec (A_tgt.existsUnique_parent_of_isLeaf a₂)).1
  have hp₂_uniq : ∀ p', A_tgt.digraph.Adj p' (A_tgt.leafOf a₂) → p' = p₂ :=
    (Classical.choose_spec (A_tgt.existsUnique_parent_of_isLeaf a₂)).2
  rcases eq_or_ne p₂ A_tgt.root with hp_rt | hp_ne
  · have hcard1 : Fintype.card L₂ = 1 := card_taxa_eq_one_of_parent_root A_tgt a₂ (hp_rt ▸ hp₂_adj)
    have hlt := A_tgt.reticCount_lt_taxa hTC₂
    have hret0 : A_tgt.reticCount = 0 := by omega
    have hft0 : Fintype.card (FreeTreeNodes A_tgt) = 0 := by
      rw [card_freeTreeNodes_eq hTC₂, hcard1, hret0]
    rw [Fintype.sum_sum_type]
    have hT0 : (∑ x : TargetChoiceT (FreeTreeNodes A_tgt) c,
        if p₂ ∈ tcNodes A_tgt (.inl x) then targetChoiceWeight (Sum.inl x) else 0) = 0 :=
      sum_eq_zero fun x _ ↦ by
        have hnot : p₂ ∉ tcNodes A_tgt (.inl x) := by
          rw [hp_rt, mem_tcNodes_root_iff]; rintro ⟨_, h⟩; cases h
        simp only [hnot, ↓reduceIte]
    have hR : (∑ x : TargetChoiceR (FreeTreeNodes A_tgt) c,
        if p₂ ∈ tcNodes A_tgt (.inr x) then targetChoiceWeight (Sum.inr x) else 0) =
        2 * Fintype.card (TargetChoiceR (FreeTreeNodes A_tgt) c) := by
      have hmem : ∀ x : TargetChoiceR (FreeTreeNodes A_tgt) c, p₂ ∈ tcNodes A_tgt (.inr x) :=
        fun x ↦ by rw [hp_rt, mem_tcNodes_root_iff]; exact ⟨x, rfl⟩
      simp only [hmem, ↓reduceIte, targetChoiceWeight_inr, sum_const, card_univ, smul_eq_mul]
      ring
    rw [hT0, zero_add, hR, card_targetChoiceR, hft0, hcard1, hret0]
    cases c with
    | zero => simp
    | succ c' => simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
  · obtain ⟨p', hp'_adj, hp'_free⟩ := isFreeLeaf_iff_parent_isFreeNode.mp ha₂
    obtain rfl : p' = p₂ := hp₂_uniq p' hp'_adj
    have hp₂_tn : A_tgt.IsTreeNode p₂ := by
      rcases (isFreeNode_iff.mp hp'_free).1 with hrt | ht
      · exact (hp_ne hrt).elim
      · exact ht
    let u₀ : FreeTreeNodes A_tgt := ⟨p₂, ⟨hp₂_tn, hp'_free⟩⟩
    have hmem_iff : ∀ tc : TargetChoice (FreeTreeNodes A_tgt) c,
        p₂ ∈ tcNodes A_tgt tc ↔ u₀ ∈ Sum.elim (fun x ↦ x.1.1) (fun x ↦ x.1.1) tc :=
      fun tc ↦ mem_tcNodes_freeTree_iff A_tgt tc u₀
    rw [Fintype.sum_sum_type]
    have hT : (∑ x : TargetChoiceT (FreeTreeNodes A_tgt) c,
        if p₂ ∈ tcNodes A_tgt (.inl x) then targetChoiceWeight (Sum.inl x) else 0) =
        Fintype.card {x : TargetChoiceT (FreeTreeNodes A_tgt) c // u₀ ∈ x.1.1} := by
      simp_rw [hmem_iff (.inl _), Sum.elim_inl, targetChoiceWeight_inl]
      rw [Fintype.card_subtype, Finset.card_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases h : u₀ ∈ x.1.1 <;> simp [h]
    have hR : (∑ x : TargetChoiceR (FreeTreeNodes A_tgt) c,
        if p₂ ∈ tcNodes A_tgt (.inr x) then targetChoiceWeight (Sum.inr x) else 0) =
        2 * Fintype.card {x : TargetChoiceR (FreeTreeNodes A_tgt) c // u₀ ∈ x.1.1} := by
      simp_rw [hmem_iff (.inr _), Sum.elim_inr, targetChoiceWeight_inr]
      rw [Fintype.card_subtype, Finset.card_filter, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases h : u₀ ∈ x.1.1 <;> simp [h]
    rw [hT, hR, card_targetChoice_mem_weighted u₀ c, card_freeTreeNodes_eq hTC₂]

/-- Total weighted count over all target choices. -/
theorem weighted_sum_all_tc {V₂ L₂ : Type*} [Fintype V₂] [Fintype L₂] [DecidableEq V₂]
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (hTC₂ : A_tgt.IsTreeChild) (c : ℕ) :
    (∑ tc : TargetChoice (FreeTreeNodes A_tgt) c, targetChoiceWeight tc) =
      2 ^ c * Nat.choose (Fintype.card L₂ - A_tgt.reticCount) c := by
  rw [Fintype.sum_sum_type]
  simp only [targetChoiceWeight_inl, targetChoiceWeight_inr, sum_const, card_univ, smul_eq_mul,
    mul_one, card_targetChoiceT, card_targetChoiceR, card_freeTreeNodes_eq hTC₂]
  rw [← targetEdgeCountT_def (Fintype.card L₂) A_tgt.reticCount c,
    ← targetEdgeCountR_def (Fintype.card L₂) A_tgt.reticCount c,
    mul_comm (targetEdgeCountR (Fintype.card L₂) A_tgt.reticCount c) 2]
  exact targetEdgeCountT_add_two_mul_R (A_tgt.reticCount_lt_taxa hTC₂) c

/-! ### 3. Relabeling Invariance for Sums over `TCNetwork` -/

private def relabelDigraphIso {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) : (N.relabel e).digraph.Iso N.digraph where
  toEquiv := Equiv.refl V
  map_rel_iff' := fun {u v} ↦ by rw [N.relabel_digraph]; rfl

private noncomputable def tcRelabelEquiv {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    (k : ℕ) (e : L₁ ≃ L₂) : TCNetwork L₁ k ≃ TCNetwork L₂ k where
  toFun := Quotient.lift
    (fun N ↦ toTCNetwork (N.1.relabel e) ((N.1.relabel_isTreeChild_iff e).mpr N.2.1)
      ((N.1.relabel_reticCount e).trans N.2.2))
    (fun N₁ N₂ ⟨φ⟩ ↦ (toTCNetwork_eq_iff
      ((N₁.1.relabel_isTreeChild_iff e).mpr N₁.2.1) ((N₁.1.relabel_reticCount e).trans N₁.2.2)
      ((N₂.1.relabel_isTreeChild_iff e).mpr N₂.2.1) ((N₂.1.relabel_reticCount e).trans N₂.2.2)).mpr
      ⟨{ toDigraphIso :=
           (relabelDigraphIso N₁.1 e).trans (φ.toDigraphIso.trans (relabelDigraphIso N₂.1 e).symm)
         map_leafOf := fun b ↦ by
           change φ.toDigraphIso ((N₁.1.relabel e).leafOf b) = (N₂.1.relabel e).leafOf b
           simp only [BinaryPhylogeneticNetwork.relabel_leafOf]
           exact φ.map_leafOf (e.symm b) }⟩)
  invFun := Quotient.lift
    (fun N ↦ toTCNetwork (N.1.relabel e.symm) ((N.1.relabel_isTreeChild_iff e.symm).mpr N.2.1)
      ((N.1.relabel_reticCount e.symm).trans N.2.2))
    (fun N₁ N₂ ⟨φ⟩ ↦ (toTCNetwork_eq_iff
      ((N₁.1.relabel_isTreeChild_iff e.symm).mpr N₁.2.1)
      ((N₁.1.relabel_reticCount e.symm).trans N₁.2.2)
      ((N₂.1.relabel_isTreeChild_iff e.symm).mpr N₂.2.1)
      ((N₂.1.relabel_reticCount e.symm).trans N₂.2.2)).mpr
      ⟨{ toDigraphIso :=
           (relabelDigraphIso N₁.1 e.symm).trans
             (φ.toDigraphIso.trans (relabelDigraphIso N₂.1 e.symm).symm)
         map_leafOf := fun a ↦ by
           change φ.toDigraphIso ((N₁.1.relabel e.symm).leafOf a) = (N₂.1.relabel e.symm).leafOf a
           simp only [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_symm]
           exact φ.map_leafOf (e a) }⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h N =>
      change Quotient.lift _ _ (Quotient.lift _ _ ⟦N⟧) = ⟦N⟧
      rw [Quotient.lift_mk]
      obtain ⟨M, hM⟩ := Quotient.exists_rep
        (toTCNetwork (N.1.relabel e) ((N.1.relabel_isTreeChild_iff e).mpr N.2.1)
          ((N.1.relabel_reticCount e).trans N.2.2))
      rw [← hM, Quotient.lift_mk, ← toTCNetwork_self N, toTCNetwork_eq_iff]
      have hiso : Nonempty ((N.1.relabel e).Iso M.1) := by
        rw [← toTCNetwork_eq_iff ((N.1.relabel_isTreeChild_iff e).mpr N.2.1)
          ((N.1.relabel_reticCount e).trans N.2.2) M.2.1 M.2.2, toTCNetwork_self, hM]
      obtain ⟨φ⟩ := hiso
      exact ⟨{ toDigraphIso :=
                 (relabelDigraphIso M.1 e.symm).trans
                   (φ.toDigraphIso.symm.trans (relabelDigraphIso N.1 e))
               map_leafOf := fun a ↦ by
                 have := φ.map_leafOf (e a)
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_apply_apply] at this
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_symm]
                 exact φ.toDigraphIso.symm_apply_eq.mpr this.symm }⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h N =>
      change Quotient.lift _ _ (Quotient.lift _ _ ⟦N⟧) = ⟦N⟧
      rw [Quotient.lift_mk]
      obtain ⟨M, hM⟩ := Quotient.exists_rep
        (toTCNetwork (N.1.relabel e.symm) ((N.1.relabel_isTreeChild_iff e.symm).mpr N.2.1)
          ((N.1.relabel_reticCount e.symm).trans N.2.2))
      rw [← hM, Quotient.lift_mk, ← toTCNetwork_self N, toTCNetwork_eq_iff]
      have hiso : Nonempty ((N.1.relabel e.symm).Iso M.1) := by
        rw [← toTCNetwork_eq_iff ((N.1.relabel_isTreeChild_iff e.symm).mpr N.2.1)
          ((N.1.relabel_reticCount e.symm).trans N.2.2) M.2.1 M.2.2, toTCNetwork_self, hM]
      obtain ⟨φ⟩ := hiso
      exact ⟨{ toDigraphIso :=
                 (relabelDigraphIso M.1 e).trans
                   (φ.toDigraphIso.symm.trans (relabelDigraphIso N.1 e.symm))
               map_leafOf := fun b ↦ by
                 have := φ.map_leafOf (e.symm b)
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_symm,
                   Equiv.apply_symm_apply] at this
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf]
                 exact φ.toDigraphIso.symm_apply_eq.mpr this.symm }⟩

/-- Total non-free leaf count over `TCNetwork L k` is invariant under taxon relabeling. -/
theorem sum_tcNonFreeLeafCount_relabel {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    (e : L₁ ≃ L₂) (k : ℕ) :
    (∑ q : TCNetwork L₁ k, tcNonFreeLeafCount q) = ∑ q : TCNetwork L₂ k, tcNonFreeLeafCount q := by
  refine Fintype.sum_equiv (tcRelabelEquiv k e)
    (fun q ↦ tcNonFreeLeafCount q) (fun q ↦ tcNonFreeLeafCount q) fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h M =>
    symm
    dsimp only [tcRelabelEquiv, Equiv.coe_fn_mk]
    rw [Quotient.lift_mk, tcNonFreeLeafCount_toTCNetwork,
      BinaryPhylogeneticNetwork.relabel_nonFreeLeafCount, tcNonFreeLeafCount_mk]

private theorem tcNonFreeLeafCount_le_card {L : Type*} [Fintype L] {k : ℕ} (q : TCNetwork L k) :
    tcNonFreeLeafCount q ≤ Fintype.card L := by
  have h := tcNonFreeLeafCount_add_tcFreeLeafCount q; omega

/-- Complement sum of non-free leaves over `TCNetwork L₁ k` expressed via `Fintype.card L₂`. -/
theorem sum_sub_tcNonFreeLeafCount_relabel {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    (e : L₁ ≃ L₂) (k : ℕ) :
    (∑ q : TCNetwork L₁ k, (Fintype.card L₁ - tcNonFreeLeafCount q)) =
      Fintype.card L₂ * tcCount (Fintype.card L₂) k -
        ∑ q : TCNetwork L₂ k, tcNonFreeLeafCount q := by
  rw [Finset.sum_tsub_distrib (s := Finset.univ) (fun q _ ↦ tcNonFreeLeafCount_le_card q),
    sum_const, card_univ, card_tcNetwork_eq, smul_eq_mul,
    Fintype.card_congr e, sum_tcNonFreeLeafCount_relabel e k, mul_comm]

private theorem nonFreeLeafCount_split {V₁ L₁ V₂ L₂ L : Type*}
    [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
    [DecidableEq V₁] [DecidableEq V₂]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ} (b : BucketPartition (TreeEdges A_src) c)
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    (mergeInsertNet A_src A_tgt eL b tc).nonFreeLeafCount =
      (∑ a₁ : L₁, @ite ℕ ((mergeInsertNet A_src A_tgt eL b tc).IsFreeLeaf (eL (.inl a₁)))
        (Classical.propDecidable _) 0 1) +
      (∑ a₂ : L₂, @ite ℕ ((mergeInsertNet A_src A_tgt eL b tc).IsFreeLeaf (eL (.inr a₂)))
        (Classical.propDecidable _) 0 1) := by
  classical
  set N := mergeInsertNet A_src A_tgt eL b tc
  have h1 : N.nonFreeLeafCount + N.freeLeafCount = Fintype.card L :=
    N.nonFreeLeafCount_add_freeLeafCount
  have h2 : N.freeLeafCount = ∑ a : L, @ite ℕ (N.IsFreeLeaf a) (Classical.propDecidable _) 1 0 := by
    rw [N.freeLeafCount_def, card_filter]
  have h3 : (∑ a : L, (@ite ℕ (N.IsFreeLeaf a) (Classical.propDecidable _) 1 0 +
      @ite ℕ (N.IsFreeLeaf a) (Classical.propDecidable _) 0 1)) = Fintype.card L := by
    have hpt : ∀ a : L, (@ite ℕ (N.IsFreeLeaf a) (Classical.propDecidable _) 1 0 +
        @ite ℕ (N.IsFreeLeaf a) (Classical.propDecidable _) 0 1) = 1 := fun a ↦ by
      split_ifs <;> rfl
    rw [sum_congr rfl fun a _ ↦ hpt a, sum_const, card_univ, smul_eq_mul, mul_one]
  have h4 : N.nonFreeLeafCount =
      ∑ a : L, @ite ℕ (N.IsFreeLeaf a) (Classical.propDecidable _) 0 1 := by
    rw [sum_add_distrib, ← h2] at h3
    omega
  rw [h4]
  refine (Equiv.sum_comp eL (fun a : L ↦
    @ite ℕ (N.IsFreeLeaf a) (Classical.propDecidable _) 0 1)).symm.trans ?_
  rw [Fintype.sum_sum_type]

private theorem sum_comm_mul_sum' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (w : β → ℕ) (f : α → β → γ → ℕ) :
    (∑ a : α, ∑ b : β, w b * ∑ c : γ, f a b c) =
      ∑ c : γ, ∑ b : β, ∑ a : α, w b * f a b c := by
  have h1 : (∑ a : α, ∑ b : β, w b * ∑ c : γ, f a b c) =
      ∑ a : α, ∑ b : β, ∑ c : γ, w b * f a b c :=
    sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ mul_sum ..
  rw [h1, sum_comm]
  refine (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm

private theorem sum_ite_compl_eq {α : Type*} [Fintype α] (P : α → Prop)
    [d : DecidablePred P] (a b : ℕ) :
    (∑ x : α, if P x then a else b) =
      (Fintype.card α - #{x : α | P x}) * b + #{x : α | P x} * a := by
  have h1 : (∑ x : α, if P x then a else b) =
      (∑ x : α, (if P x then 0 else 1) * b) + (∑ x : α, (if P x then 1 else 0) * a) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  have h01 : (∑ x : α, if P x then 0 else 1) = Fintype.card α - #{x : α | P x} := by
    have hpt : (∑ x : α, ((if P x then 1 else 0) + (if P x then 0 else 1))) = Fintype.card α := by
      have hp : ∀ x : α, (if P x then 1 else 0) + (if P x then 0 else 1) = 1 := fun x ↦ by
        split_ifs <;> rfl
      rw [sum_congr rfl fun x _ ↦ hp x, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [sum_add_distrib, ← card_filter] at hpt
    omega
  rw [h1, ← sum_mul, ← sum_mul, h01, ← card_filter]

/-- Weighted pair sum of `nonFreeLeafCount` over all bucket partitions and target choices
for a fixed pair of component networks `(A_src, A_tgt)`. -/
theorem nonFreeLeafCount_pair_sum {V₁ L₁ V₂ L₂ L : Type*}
    [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
    [DecidableEq V₁] [DecidableEq V₂]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (eL : L₁ ⊕ L₂ ≃ L) (_hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild)
    {m p i j : ℕ} (hm : Fintype.card L₁ = m) (hp : Fintype.card L₂ = p)
    (hi : A_src.reticCount = i) (hj : A_tgt.reticCount = j) (c : ℕ) :
    (∑ b : BucketPartition (TreeEdges A_src) c,
     ∑ tc : TargetChoice (FreeTreeNodes A_tgt) c,
       targetChoiceWeight tc * (mergeInsertNet A_src A_tgt eL b tc).nonFreeLeafCount) =
    (A_src.nonFreeLeafCount *
        (2 ^ c * Nat.choose (p - j) c * (2 * m + i - 1).ascFactorial c) +
      (m - A_src.nonFreeLeafCount) *
        (2 ^ c * Nat.choose (p - j) c *
          (if c = 0 then 0 else c * (2 * m + i - 1).ascFactorial (c - 1)))) +
    (A_tgt.nonFreeLeafCount *
        (2 ^ c * Nat.choose (p - j) c * (2 * m + i - 1).ascFactorial c) +
      (p - A_tgt.nonFreeLeafCount) *
        ((if c = 0 then 0 else 2 ^ c * Nat.choose (p - j - 1) (c - 1)) *
          (2 * m + i - 1).ascFactorial c)) := by
  classical
  set Q₀ := 2 ^ c * Nat.choose (p - j) c
  set S₀ := (2 * m + i - 1).ascFactorial c
  set S₃ := if c = 0 then 0 else c * (2 * m + i - 1).ascFactorial (c - 1)
  set T₄ := if c = 0 then 0 else 2 ^ c * Nat.choose (p - j - 1) (c - 1)
  have hb_all : Fintype.card (BucketPartition (TreeEdges A_src) c) = S₀ := by
    rw [card_bucketPartition, card_treeEdges_eq, hi, hm]
  have htc_all : (∑ tc : TargetChoice (FreeTreeNodes A_tgt) c, targetChoiceWeight tc) = Q₀ := by
    rw [weighted_sum_all_tc A_tgt hTC₂ c, hj, hp]
  let fL : BucketPartition (TreeEdges A_src) c → TargetChoice (FreeTreeNodes A_tgt) c → L₁ → ℕ :=
    fun b _ a₁ ↦
      if A_src.IsFreeLeaf a₁ ∧ b.buckets (leafIncomingTreeEdge A_src a₁) = [] then 0 else 1
  let fR : BucketPartition (TreeEdges A_src) c → TargetChoice (FreeTreeNodes A_tgt) c → L₂ → ℕ :=
    fun _ tc a₂ ↦
      if A_tgt.IsFreeLeaf a₂ ∧
        Classical.choose (A_tgt.existsUnique_parent_of_isLeaf a₂) ∉ tcNodes A_tgt tc
      then 0 else 1
  have hsplit_fun : ∀ (b : BucketPartition (TreeEdges A_src) c)
      (tc : TargetChoice (FreeTreeNodes A_tgt) c),
      (mergeInsertNet A_src A_tgt eL b tc).nonFreeLeafCount =
        (∑ a₁ : L₁, fL b tc a₁) + (∑ a₂ : L₂, fR b tc a₂) := by
    intro b tc
    rw [nonFreeLeafCount_split A_src A_tgt eL b tc]
    congr 1 <;> refine sum_congr rfl fun a _ ↦ ?_
    · dsimp only [fL]
      rw [if_congr (isFreeLeaf_mergeInsertNet_inl A_src A_tgt eL b tc a) rfl rfl]
    · dsimp only [fR]
      rw [if_congr (isFreeLeaf_mergeInsertNet_inr A_src A_tgt eL b tc a) rfl rfl]
  simp_rw [hsplit_fun, mul_add, sum_add_distrib]
  congr 1
  · have hsum_a₁ : ∀ a₁ : L₁,
        (∑ tc : TargetChoice (FreeTreeNodes A_tgt) c,
         ∑ b : BucketPartition (TreeEdges A_src) c, targetChoiceWeight tc * fL b tc a₁) =
        if A_src.IsFreeLeaf a₁ then Q₀ * S₃ else Q₀ * S₀ := by
      intro a₁
      dsimp only [fL]
      simp_rw [← mul_sum, ← sum_mul, htc_all]
      by_cases ha₁ : A_src.IsFreeLeaf a₁
      · simp only [ha₁, true_and]
        have hcard_ne : (∑ b : BucketPartition (TreeEdges A_src) c,
            if b.buckets (leafIncomingTreeEdge A_src a₁) = [] then 0 else 1) =
            Fintype.card {b : BucketPartition (TreeEdges A_src) c //
              b.buckets (leafIncomingTreeEdge A_src a₁) ≠ []} := by
          rw [Fintype.card_subtype, Finset.card_filter]
          refine sum_congr rfl fun b _ ↦ ?_
          by_cases h : b.buckets (leafIncomingTreeEdge A_src a₁) = [] <;> simp [h]
        rw [hcard_ne, card_bucketPartition_ne_nil, card_treeEdges_eq, hi, hm]
        rfl
      · simp only [ha₁, false_and, ↓reduceIte, sum_const, card_univ, smul_eq_mul, mul_one, hb_all]
    have hsum_nf : A_src.nonFreeLeafCount + A_src.freeLeafCount = m :=
      A_src.nonFreeLeafCount_add_freeLeafCount.trans hm
    have hcard_free : (@Finset.filter L₁ A_src.IsFreeLeaf (Classical.decPred _) univ).card =
        m - A_src.nonFreeLeafCount := by
      rw [← A_src.freeLeafCount_def]; omega
    have hcard_nf : m - (@Finset.filter L₁ A_src.IsFreeLeaf (Classical.decPred _) univ).card =
        A_src.nonFreeLeafCount := by omega
    refine (sum_comm_mul_sum' targetChoiceWeight fL).trans ?_
    rw [sum_congr rfl fun a₁ _ ↦ hsum_a₁ a₁,
      sum_ite_compl_eq A_src.IsFreeLeaf (Q₀ * S₃) (Q₀ * S₀), hm, hcard_nf, hcard_free]
  · have hsum_a₂ : ∀ a₂ : L₂,
        (∑ tc : TargetChoice (FreeTreeNodes A_tgt) c,
         ∑ b : BucketPartition (TreeEdges A_src) c, targetChoiceWeight tc * fR b tc a₂) =
        if A_tgt.IsFreeLeaf a₂ then T₄ * S₀ else Q₀ * S₀ := by
      intro a₂
      dsimp only [fR]
      simp_rw [← mul_sum, sum_const, card_univ, smul_eq_mul]
      have hcomm : (∑ tc : TargetChoice (FreeTreeNodes A_tgt) c,
          targetChoiceWeight tc * (Fintype.card (BucketPartition (TreeEdges A_src) c) *
            if A_tgt.IsFreeLeaf a₂ ∧
              Classical.choose (A_tgt.existsUnique_parent_of_isLeaf a₂) ∉ tcNodes A_tgt tc
            then 0 else 1)) =
          S₀ * ∑ tc : TargetChoice (FreeTreeNodes A_tgt) c,
            if A_tgt.IsFreeLeaf a₂ ∧
              Classical.choose (A_tgt.existsUnique_parent_of_isLeaf a₂) ∉ tcNodes A_tgt tc
            then 0 else targetChoiceWeight tc := by
        rw [mul_sum]
        refine sum_congr rfl fun tc _ ↦ ?_
        rw [hb_all]
        split_ifs <;> ring
      rw [hcomm]
      by_cases ha₂ : A_tgt.IsFreeLeaf a₂
      · simp only [ha₂, true_and, ↓reduceIte, ite_not]
        rw [weighted_sum_mem_tcNodes A_tgt hTC₂ a₂ ha₂ c, hj, hp, mul_comm S₀]
      · simp only [ha₂, false_and, ↓reduceIte, htc_all, mul_comm S₀ Q₀]
    have hsum_nf : A_tgt.nonFreeLeafCount + A_tgt.freeLeafCount = p :=
      A_tgt.nonFreeLeafCount_add_freeLeafCount.trans hp
    have hcard_free : (@Finset.filter L₂ A_tgt.IsFreeLeaf (Classical.decPred _) univ).card =
        p - A_tgt.nonFreeLeafCount := by
      rw [← A_tgt.freeLeafCount_def]; omega
    have hcard_nf : p - (@Finset.filter L₂ A_tgt.IsFreeLeaf (Classical.decPred _) univ).card =
        A_tgt.nonFreeLeafCount := by omega
    refine (sum_comm_mul_sum' targetChoiceWeight fR).trans ?_
    rw [sum_congr rfl fun a₂ _ ↦ hsum_a₂ a₂,
      sum_ite_compl_eq A_tgt.IsFreeLeaf (T₄ * S₀) (Q₀ * S₀), hp, hcard_nf, hcard_free]

end Papers.arxiv_2609_04979
