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

public import Papers.arxiv_2609_04979.EdgeInsertionDigraph

/-!
# Degree Formulas and the Merged Network `mergeInsertNet`

Proves exact vertex in- and out-degree preservation for `mergeInsertDigraph` and packages the
resulting binary tree-child network `mergeInsertNet` along with its vertex-class, free-node,
tree-child, and reticulation-count API for Section 3 of Yu and Zhang (`arXiv:2609.04979`).
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation
open BinaryPhylogeneticNetwork (isLeaf_iff isTreeNode_iff isReticNode_iff isTreeChild_def
  isFreeNode_iff isReticEdge_iff isTreeEdge_iff reticCount_def)

section MergeDegrees
variable {V₁ L₁ V₂ L₂ : Type*} [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂]
variable [DecidableEq V₁] [DecidableEq V₂]

omit [DecidableEq V₁] in
/-- Target child of `.w` in `mergeInsertDigraph`: `.subTgt r` if `A_tgt.root` is chosen in `tc`,
otherwise `.tgt ⟨rootChild A_tgt, _⟩`. -/
noncomputable def mergeTarget (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c :=
  if h : ∃ r : Fin c, (tcTargetEdge A_tgt tc r).1 = A_tgt.root then
    .subTgt (Classical.choose h)
  else .tgt ⟨rootChild A_tgt, rootChild_ne_root A_tgt⟩

omit [DecidableEq V₁] in
lemma mergeTarget_def (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    mergeTarget A_src A_tgt tc =
      if h : ∃ r : Fin c, (tcTargetEdge A_tgt tc r).1 = A_tgt.root then
        .subTgt (Classical.choose h)
      else .tgt ⟨rootChild A_tgt, rootChild_ne_root A_tgt⟩ := by rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
/-- Source child of `.w` in `mergeInsertDigraph`: head of the bucket on `rootTreeEdge A_src`, or
`.src ⟨rootChild A_src, _⟩` if empty. -/
noncomputable def mergeSource (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) :
    MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c :=
  match b.buckets (rootTreeEdge A_src) with
  | [] => .src ⟨rootChild A_src, rootChild_ne_root A_src⟩
  | r :: _ => .subSrc r

omit [DecidableEq V₁] [DecidableEq V₂] in
lemma mergeSource_def (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) :
    mergeSource A_src A_tgt b = match b.buckets (rootTreeEdge A_src) with
      | [] => .src ⟨rootChild A_src, rootChild_ne_root A_src⟩
      | r :: _ => .subSrc r := by rfl

section DegreeFormulas
variable (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
  {c : ℕ} (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c)

omit [DecidableEq V₁] in
theorem mergeTarget_ne_mergeSource :
    mergeTarget A_src A_tgt tc ≠ mergeSource A_src A_tgt b := by
  dsimp only [mergeTarget, mergeSource]
  split_ifs <;> cases b.buckets (rootTreeEdge A_src) <;> simp

theorem mergeInsertDigraph_adj_w_iff (y) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj .w y ↔
      y = mergeTarget A_src A_tgt tc ∨ y = mergeSource A_src A_tgt b := by
  dsimp only [mergeTarget, mergeSource]; cases y with
  | root | w => split_ifs <;> cases b.buckets (rootTreeEdge A_src) <;> simp
  | src v =>
    rw [mergeInsertDigraph_adj_w_src]
    split_ifs <;> cases b.buckets (rootTreeEdge A_src) <;> simp [Subtype.ext_iff]
  | subSrc r =>
    rw [mergeInsertDigraph_adj_w_subSrc]
    split_ifs <;> cases b.buckets (rootTreeEdge A_src) <;> simp [eq_comm]
  | tgt v =>
    rw [mergeInsertDigraph_adj_w_tgt]
    cases b.buckets (rootTreeEdge A_src) <;> simp only [reduceCtorEq, or_false] <;>
      split_ifs with h
    all_goals first | exact iff_of_false (fun h' ↦ h.elim fun r ↦ h'.2 r) nofun |
      simp [Subtype.ext_iff, not_exists.mp h]
  | subTgt r =>
    rw [mergeInsertDigraph_adj_w_subTgt]
    cases b.buckets (rootTreeEdge A_src) <;> simp only [reduceCtorEq, or_false] <;>
      split_ifs with h
    all_goals first | exact iff_of_false (fun hr ↦ h ⟨r, hr⟩) nofun |
      (simp only [MergeVert.subTgt.injEq]; exact ⟨fun hr ↦ tcTargetEdge_fst_inj A_tgt tc
        (hr.trans (Classical.choose_spec h).symm), fun hr ↦ hr ▸ Classical.choose_spec h⟩)

theorem mergeInsertDigraph_inDegree_root :
    (mergeInsertDigraph A_src A_tgt b tc).inDegree .root = 0 :=
  Digraph.inDegree_eq_zero_iff.mpr (mergeInsertDigraph_adj_left_root A_src A_tgt b tc)
theorem mergeInsertDigraph_outDegree_root :
    (mergeInsertDigraph A_src A_tgt b tc).outDegree .root = 1 := by
  classical rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one]
  exact ⟨.w, Finset.ext fun y ↦ by simp⟩
theorem mergeInsertDigraph_inDegree_w :
    (mergeInsertDigraph A_src A_tgt b tc).inDegree .w = 1 := by
  classical rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one]
  exact ⟨.root, Finset.ext fun x ↦ by cases x <;> simp⟩
theorem mergeInsertDigraph_outDegree_w :
    (mergeInsertDigraph A_src A_tgt b tc).outDegree .w = 2 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, show Finset.univ.filter
      (fun y ↦ (mergeInsertDigraph A_src A_tgt b tc).Adj .w y) =
      {mergeTarget A_src A_tgt tc, mergeSource A_src A_tgt b} from
    Finset.ext fun y ↦ by simp [mergeInsertDigraph_adj_w_iff]]
  exact Finset.card_pair (mergeTarget_ne_mergeSource A_src A_tgt b tc)

theorem mergeInsertDigraph_inDegree_subSrc (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).inDegree (.subSrc r) = 1 := by
  classical
  let e₀ := Classical.choose (b.exists_mem r)
  have he₀ : r ∈ b.buckets e₀ := Classical.choose_spec (b.exists_mem r)
  obtain ⟨x₀, hx₀⟩ := exists_inChain_fst_of_mem (u := toMergeSrc A_src A_tgt c e₀.1.1)
    (v := toMergeSrc A_src A_tgt c e₀.1.2) (List.mem_map_of_mem (f := MergeVert.subSrc) he₀)
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one]; refine ⟨x₀, Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hx ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc hx (h3 := fun e _ he ↦ ?_),
    fun h ↦ h ▸ (mergeInsertDigraph_adj_def ..).mpr (.inr (.inr (.inl ⟨e₀, hx₀⟩)))⟩
  have hmem : r ∈ b.buckets e := (InChain.snd_mem he).elim
    (fun h ↦ (toMergeSrc_ne_subSrc _ _ _ _ r h.symm).elim)
    fun hm ↦ let ⟨_, h1, h2⟩ := List.mem_map.mp hm; (MergeVert.subSrc.inj h2) ▸ h1
  obtain rfl := b.eq_of_mem hmem he₀
  exact InChain_eq_of_eq_snd ((b.nodup e₀).map fun _ _ ↦ MergeVert.subSrc.inj)
    (fun hm ↦ let ⟨r', hr'⟩ := mem_map_subSrc hm; toMergeSrc_ne_subSrc _ _ _ _ r' hr') he hx₀

theorem mergeInsertDigraph_outDegree_subSrc (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).outDegree (.subSrc r) = 2 := by
  classical
  let e₀ := Classical.choose (b.exists_mem r)
  have he₀ : r ∈ b.buckets e₀ := Classical.choose_spec (b.exists_mem r)
  obtain ⟨y₀, hy₀⟩ := exists_inChain_snd_of_mem (u := toMergeSrc A_src A_tgt c e₀.1.1)
    (v := toMergeSrc A_src A_tgt c e₀.1.2) (List.mem_map_of_mem (f := MergeVert.subSrc) he₀)
  have hne : MergeVert.subTgt r ≠ y₀ := fun h ↦ (InChain.snd_mem hy₀).elim
    (fun hy ↦ toMergeSrc_ne_subTgt _ _ _ _ r (h ▸ hy).symm)
    fun hy ↦ let ⟨_, hr'⟩ := mem_map_subSrc hy; by cases h.trans hr'
  rw [Digraph.outDegree_eq_card_filter, show Finset.univ.filter (fun y ↦
      (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r) y) = {.subTgt r, y₀} from
    Finset.ext fun y ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hy ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc hy
          (h4 := fun _ h1 h2 ↦ .inl (h2.trans (congrArg MergeVert.subTgt
            (MergeVert.subSrc.inj h1)).symm)) (h3 := fun e _ he ↦ .inr ?_),
        fun hy ↦ hy.elim (fun h ↦ by simp [h])
          (· ▸ (mergeInsertDigraph_adj_def ..).mpr (.inr (.inr (.inl ⟨e₀, hy₀⟩))))⟩
      have hmem : r ∈ b.buckets e := (InChain.fst_mem he).elim
        (fun h ↦ (toMergeSrc_ne_subSrc _ _ _ _ r h.symm).elim)
        fun hm ↦ let ⟨_, h1, h2⟩ := List.mem_map.mp hm; (MergeVert.subSrc.inj h2) ▸ h1
      obtain rfl := b.eq_of_mem hmem he₀
      exact InChain_eq_of_eq_fst ((b.nodup e₀).map fun _ _ ↦ MergeVert.subSrc.inj)
        (fun hm ↦ let ⟨r', hr'⟩ := mem_map_subSrc hm; toMergeSrc_ne_subSrc _ _ _ _ r' hr')
        he hy₀]
  exact Finset.card_pair hne

theorem mergeInsertDigraph_inDegree_subTgt (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).inDegree (.subTgt r) = 2 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, show Finset.univ.filter (fun x ↦
      (mergeInsertDigraph A_src A_tgt b tc).Adj x (.subTgt r)) =
      {.subSrc r, toMergeTgt A_src A_tgt c (tcTargetEdge A_tgt tc r).1} from
    Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
      cases x with
      | root | src _ | subTgt _ => simp at hx
      | w => rw [mergeInsertDigraph_adj_w_subTgt] at hx; exact .inr (by simp [hx])
      | subSrc r' => simp only [mergeInsertDigraph_adj_subSrc_subTgt] at hx; exact .inl (hx ▸ rfl)
      | tgt u =>
        rw [mergeInsertDigraph_adj_tgt_subTgt] at hx
        exact .inr (by rw [hx, toMergeTgt_of_ne _ _ _ u.2])]
  exact Finset.card_pair (toMergeTgt_ne_subSrc _ _ _ _ r).symm

theorem mergeInsertDigraph_outDegree_subTgt (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).outDegree (.subTgt r) = 1 := by
  classical rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨.tgt ⟨(tcTargetEdge A_tgt tc r).2,
    ne_root_of_adj_tgt A_tgt (tcTargetEdge_adj A_tgt tc r)⟩, Finset.ext fun y ↦ ?_⟩
  cases y with | tgt _ => simp [Subtype.ext_iff, eq_comm] | _ => simp

theorem mergeInsertDigraph_inDegree_src (v : {x : V₁ // x ≠ A_src.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).inDegree (.src v) = A_src.digraph.inDegree v.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  let g : MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c → V₁
    | .src u => u.1 | .subSrc r => (Classical.choose (b.exists_mem r)).1.1 | _ => A_src.root
  have hsub : ∀ r, (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r) (.src v) →
      ∃ e : TreeEdges A_src, e.1 = (g (.subSrc r), v.1) ∧ (b.buckets e).getLast? = some r := by
    intro r hr; rw [mergeInsertDigraph_adj_subSrc_src] at hr; obtain ⟨e, he, hgl⟩ := hr
    exact ⟨e, Prod.ext (by dsimp only [g]; rw [b.eq_of_mem
      (Classical.choose_spec (b.exists_mem r)) (List.mem_of_getLast? hgl)]) he, hgl⟩
  refine Finset.card_bij (fun x _ ↦ g x) (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hx' := (Finset.mem_filter.mp hx).2
    cases x <;> try simp only [mergeInsertDigraph_adj_root, mergeInsertDigraph_adj_w_src,
      mergeInsertDigraph_adj_src_src, mergeInsertDigraph_adj_tgt_src,
      mergeInsertDigraph_adj_subTgt_src, reduceCtorEq] at hx'
    all_goals dsimp only [g]
    · exact hx'.1 ▸ adj_rootChild A_src
    · exact hx'.elim (fun h ↦ (isReticEdge_iff.mp h).1)
        fun ⟨e, he, _⟩ ↦ by have h := (isTreeEdge_iff.mp e.2).1; rw [he] at h; exact h
    · obtain ⟨e, he, _⟩ := hsub _ hx'; have h := (isTreeEdge_iff.mp e.2).1; rw [he] at h; exact h⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
      cases x₁ <;> cases x₂ <;> try simp only [mergeInsertDigraph_adj_root,
        mergeInsertDigraph_adj_w_src, mergeInsertDigraph_adj_src_src,
        mergeInsertDigraph_adj_tgt_src, mergeInsertDigraph_adj_subTgt_src,
        reduceCtorEq] at h1 h2
      · rfl
      · rename_i u₂; exact (u₂.2 heq.symm).elim
      · obtain ⟨e, he, hgl⟩ := hsub _ h2
        have : e = rootTreeEdge A_src :=
          Subtype.ext (by rw [he, rootTreeEdge_val]; exact Prod.ext heq.symm h1.1)
        simp [this, h1.2] at hgl
      · rename_i u₁; exact (u₁.2 heq).elim
      · exact congrArg MergeVert.src (Subtype.ext heq)
      · obtain ⟨e', he', hgl⟩ := hsub _ h2
        rcases h1 with hr | ⟨e, he, hn⟩
        · exact ((isTreeEdge_iff.mp e'.2).2
            ((congrArg Prod.snd he').symm ▸ (isReticEdge_iff.mp hr).2)).elim
        · have : e = e' := Subtype.ext (by rw [he, he']; exact Prod.ext heq rfl)
          simp [← this, hn] at hgl
      · obtain ⟨e, he, hgl⟩ := hsub _ h1
        have : e = rootTreeEdge A_src :=
          Subtype.ext (by rw [he, rootTreeEdge_val]; exact Prod.ext heq h2.1)
        simp [this, h2.2] at hgl
      · obtain ⟨e', he', hgl⟩ := hsub _ h1
        rcases h2 with hr | ⟨e, he, hn⟩
        · exact ((isTreeEdge_iff.mp e'.2).2
            ((congrArg Prod.snd he').symm ▸ (isReticEdge_iff.mp hr).2)).elim
        · have : e = e' := Subtype.ext (by rw [he, he']; exact Prod.ext heq.symm rfl)
          simp [← this, hn] at hgl
      · obtain ⟨e₁, he₁, hg₁⟩ := hsub _ h1; obtain ⟨e₂, he₂, hg₂⟩ := hsub _ h2
        obtain rfl : e₁ = e₂ := Subtype.ext (by rw [he₁, he₂, heq])
        exact congrArg MergeVert.subSrc (Option.some.inj (hg₁.symm.trans hg₂))) fun u hu ↦ ?_
  have huv := (Finset.mem_filter.mp hu).2; by_cases hr : A_src.IsReticNode v.1
  · exact ⟨.src ⟨u, fun h ↦ A_src.not_isReticNode_of_adj_root (h ▸ huv) hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mergeInsertDigraph_adj_src_src A_src A_tgt b tc _ v).mpr
          (.inl (isReticEdge_iff.mpr ⟨huv, hr⟩))⟩, rfl⟩
  · let e : TreeEdges A_src := ⟨(u, v.1), isTreeEdge_iff.mpr ⟨huv, hr⟩⟩
    cases hgl : (b.buckets e).getLast? with
    | none =>
      refine ⟨toMergeSrc A_src A_tgt c u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← toMergeSrc_of_ne _ _ _ v.2, mergeInsertDigraph_adj_toMergeSrc_toMergeSrc]
        exact .inr ⟨e, rfl, List.getLast?_eq_none_iff.mp hgl⟩
      · by_cases hrt : u = A_src.root <;> simp [toMergeSrc_def, hrt, g]
    | some r =>
      exact ⟨.subSrc r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mergeInsertDigraph_adj_subSrc_src A_src A_tgt b tc r v).mpr ⟨e, rfl, hgl⟩⟩,
        by simp [g, e, b.eq_of_mem (Classical.choose_spec (b.exists_mem r))
          (List.mem_of_getLast? hgl)]⟩

theorem mergeInsertDigraph_outDegree_src (v : {x : V₁ // x ≠ A_src.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).outDegree (.src v) = A_src.digraph.outDegree v.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  let g : MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c → V₁
    | .src w => w.1 | .subSrc r => (Classical.choose (b.exists_mem r)).1.2 | _ => A_src.root
  have hsub : ∀ r, (mergeInsertDigraph A_src A_tgt b tc).Adj (.src v) (.subSrc r) →
      ∃ e : TreeEdges A_src, e.1 = (v.1, g (.subSrc r)) ∧ (b.buckets e).head? = some r := by
    intro r hr; rw [mergeInsertDigraph_adj_src_subSrc] at hr; obtain ⟨e, he, hhd⟩ := hr
    exact ⟨e, Prod.ext he (by dsimp only [g]; rw [b.eq_of_mem
      (Classical.choose_spec (b.exists_mem r)) (List.mem_of_head? hhd)]), hhd⟩
  refine Finset.card_bij (fun y _ ↦ g y) (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hy' := (Finset.mem_filter.mp hy).2
    cases y <;> try simp only [mergeInsertDigraph_adj_left_root, mergeInsertDigraph_adj_src_w,
      mergeInsertDigraph_adj_src_src, mergeInsertDigraph_adj_src_tgt,
      mergeInsertDigraph_adj_src_subTgt] at hy'
    all_goals dsimp only [g]
    · exact hy'.elim (fun h ↦ (isReticEdge_iff.mp h).1)
        fun ⟨e, he, _⟩ ↦ by have h := (isTreeEdge_iff.mp e.2).1; rw [he] at h; exact h
    · obtain ⟨e, he, _⟩ := hsub _ hy'; have h := (isTreeEdge_iff.mp e.2).1; rw [he] at h; exact h⟩)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
      cases y₁ <;> cases y₂ <;> try simp only [mergeInsertDigraph_adj_left_root,
        mergeInsertDigraph_adj_src_w, mergeInsertDigraph_adj_src_src,
        mergeInsertDigraph_adj_src_tgt, mergeInsertDigraph_adj_src_subTgt] at h1 h2
      · exact congrArg MergeVert.src (Subtype.ext heq)
      · obtain ⟨e', he', hhd⟩ := hsub _ h2
        rcases h1 with hr | ⟨e, he, hn⟩
        · exact ((isTreeEdge_iff.mp e'.2).2
            ((congrArg Prod.snd he').symm ▸ heq ▸ (isReticEdge_iff.mp hr).2)).elim
        · have : e = e' := Subtype.ext (by rw [he, he']; exact Prod.ext rfl heq)
          simp [← this, hn] at hhd
      · obtain ⟨e', he', hhd⟩ := hsub _ h1
        rcases h2 with hr | ⟨e, he, hn⟩
        · exact ((isTreeEdge_iff.mp e'.2).2
            ((congrArg Prod.snd he').symm ▸ heq.symm ▸ (isReticEdge_iff.mp hr).2)).elim
        · have : e = e' := Subtype.ext (by rw [he, he']; exact Prod.ext rfl heq.symm)
          simp [← this, hn] at hhd
      · obtain ⟨e₁, he₁, hh₁⟩ := hsub _ h1; obtain ⟨e₂, he₂, hh₂⟩ := hsub _ h2
        obtain rfl : e₁ = e₂ := Subtype.ext (by rw [he₁, he₂, heq])
        exact congrArg MergeVert.subSrc (Option.some.inj (hh₁.symm.trans hh₂))) fun w hw ↦ ?_
  have hvw := (Finset.mem_filter.mp hw).2; by_cases hr : A_src.IsReticNode w
  · exact ⟨.src ⟨w, ne_root_of_adj_src A_src hvw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mergeInsertDigraph_adj_src_src A_src A_tgt b tc v _).mpr
          (.inl (isReticEdge_iff.mpr ⟨hvw, hr⟩))⟩, rfl⟩
  · let e : TreeEdges A_src := ⟨(v.1, w), isTreeEdge_iff.mpr ⟨hvw, hr⟩⟩
    cases hbk : b.buckets e with
    | nil => exact ⟨.src ⟨w, ne_root_of_adj_src A_src hvw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mergeInsertDigraph_adj_src_src A_src A_tgt b tc v _).mpr (.inr ⟨e, rfl, hbk⟩)⟩, rfl⟩
    | cons r _ => exact ⟨.subSrc r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mergeInsertDigraph_adj_src_subSrc A_src A_tgt b tc v r).mpr
          ⟨e, rfl, by simp [hbk]⟩⟩, by simp [g, e,
          b.eq_of_mem (Classical.choose_spec (b.exists_mem r)) (by rw [hbk]; simp)]⟩

theorem mergeInsertDigraph_inDegree_tgt (v : {x : V₂ // x ≠ A_tgt.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).inDegree (.tgt v) = A_tgt.digraph.inDegree v.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  let g : MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c → V₂
    | .w => A_tgt.root | .tgt u => u.1
    | .subTgt r => (tcTargetEdge A_tgt tc r).1 | _ => A_tgt.root
  refine Finset.card_bij (fun x _ ↦ g x) (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hx' := (Finset.mem_filter.mp hx).2
    cases x <;> simp only [mergeInsertDigraph_adj_root, mergeInsertDigraph_adj_w_tgt,
      mergeInsertDigraph_adj_src_tgt, mergeInsertDigraph_adj_tgt_tgt,
      mergeInsertDigraph_adj_subSrc_tgt, mergeInsertDigraph_adj_subTgt_tgt,
      reduceCtorEq] at hx' <;> dsimp only [g]
    exacts [hx'.1 ▸ adj_rootChild A_tgt, hx'.1, hx' ▸ tcTargetEdge_adj A_tgt tc _]⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
      cases x₁ <;> cases x₂ <;> simp only [mergeInsertDigraph_adj_root,
        mergeInsertDigraph_adj_w_tgt, mergeInsertDigraph_adj_src_tgt,
        mergeInsertDigraph_adj_tgt_tgt, mergeInsertDigraph_adj_subSrc_tgt,
        mergeInsertDigraph_adj_subTgt_tgt, reduceCtorEq] at h1 h2
      · rfl
      · rename_i u₂; exact (u₂.2 heq.symm).elim
      · exact (h1.2 _ heq.symm).elim
      · rename_i u₁; exact (u₁.2 heq).elim
      · exact congrArg MergeVert.tgt (Subtype.ext heq)
      · exact (h1.2 _ (Prod.ext heq h2.symm)).elim
      · exact (h2.2 _ heq).elim
      · exact (h2.2 _ (Prod.ext heq.symm h1.symm)).elim
      · exact congrArg MergeVert.subTgt (tcTargetEdge_fst_inj A_tgt tc heq)) fun u hu ↦ ?_
  have huv := (Finset.mem_filter.mp hu).2
  by_cases hex : ∃ r : Fin c, tcTargetEdge A_tgt tc r = (u, v.1)
  · obtain ⟨r, hr⟩ := hex
    exact ⟨.subTgt r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mergeInsertDigraph_adj_subTgt_tgt A_src A_tgt b tc r v).mpr (congrArg Prod.snd hr)⟩,
      congrArg Prod.fst hr⟩
  · refine ⟨toMergeTgt A_src A_tgt c u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← toMergeTgt_of_ne _ _ _ v.2, mergeInsertDigraph_adj_toMergeTgt_toMergeTgt]
      exact ⟨huv, fun r h ↦ hex ⟨r, h.symm⟩⟩
    · by_cases hrt : u = A_tgt.root <;> simp [toMergeTgt_def, hrt, g]

theorem mergeInsertDigraph_outDegree_tgt (v : {x : V₂ // x ≠ A_tgt.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).outDegree (.tgt v) = A_tgt.digraph.outDegree v.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  let g : MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c → V₂
    | .tgt w => w.1 | .subTgt r => (tcTargetEdge A_tgt tc r).2 | _ => A_tgt.root
  refine Finset.card_bij (fun y _ ↦ g y) (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hy' := (Finset.mem_filter.mp hy).2
    cases y <;> simp only [mergeInsertDigraph_adj_left_root, mergeInsertDigraph_adj_tgt_w,
      mergeInsertDigraph_adj_tgt_src, mergeInsertDigraph_adj_tgt_tgt,
      mergeInsertDigraph_adj_tgt_subSrc, mergeInsertDigraph_adj_tgt_subTgt] at hy' <;>
      dsimp only [g]
    exacts [hy'.1, hy' ▸ tcTargetEdge_adj A_tgt tc _]⟩) (fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
    cases y₁ <;> cases y₂ <;> simp only [mergeInsertDigraph_adj_left_root,
      mergeInsertDigraph_adj_tgt_w, mergeInsertDigraph_adj_tgt_src,
      mergeInsertDigraph_adj_tgt_tgt, mergeInsertDigraph_adj_tgt_subSrc,
      mergeInsertDigraph_adj_tgt_subTgt] at h1 h2
    · exact congrArg MergeVert.tgt (Subtype.ext heq)
    · exact (h1.2 _ (Prod.ext h2.symm heq)).elim
    · exact (h2.2 _ (Prod.ext h1.symm heq.symm)).elim
    · exact congrArg MergeVert.subTgt
        (tcTargetEdge_fst_inj A_tgt tc (h1.trans h2.symm))) fun w hw ↦ ?_
  have hvw := (Finset.mem_filter.mp hw).2
  by_cases hex : ∃ r : Fin c, tcTargetEdge A_tgt tc r = (v.1, w)
  · obtain ⟨r, hr⟩ := hex
    exact ⟨.subTgt r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mergeInsertDigraph_adj_tgt_subTgt A_src A_tgt b tc v r).mpr (congrArg Prod.fst hr)⟩,
      congrArg Prod.snd hr⟩
  · exact ⟨.tgt ⟨w, ne_root_of_adj_tgt A_tgt hvw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mergeInsertDigraph_adj_tgt_tgt A_src A_tgt b tc v _).mpr
        ⟨hvw, fun r h ↦ hex ⟨r, h.symm⟩⟩⟩, rfl⟩
end DegreeFormulas
end MergeDegrees

section MergeNetwork
variable {V₁ L₁ V₂ L₂ L : Type*} [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
variable [DecidableEq V₁] [DecidableEq V₂]

private noncomputable def mergeLeafEquiv (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    {x : MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c //
      (mergeInsertDigraph A_src A_tgt b tc).outDegree x = 0} ≃ L where
  toFun
    | ⟨.root, h⟩ => absurd ((mergeInsertDigraph_outDegree_root A_src A_tgt b tc).symm.trans h)
        one_ne_zero
    | ⟨.w, h⟩ => absurd ((mergeInsertDigraph_outDegree_w A_src A_tgt b tc).symm.trans h) (by decide)
    | ⟨.subSrc r, h⟩ => absurd
        ((mergeInsertDigraph_outDegree_subSrc A_src A_tgt b tc r).symm.trans h) (by decide)
    | ⟨.subTgt r, h⟩ => absurd
        ((mergeInsertDigraph_outDegree_subTgt A_src A_tgt b tc r).symm.trans h) one_ne_zero
    | ⟨.src v, h⟩ => eL (.inl (A_src.leafEquiv ⟨v.1,
        (mergeInsertDigraph_outDegree_src A_src A_tgt b tc v).symm.trans h⟩))
    | ⟨.tgt v, h⟩ => eL (.inr (A_tgt.leafEquiv ⟨v.1,
        (mergeInsertDigraph_outDegree_tgt A_src A_tgt b tc v).symm.trans h⟩))
  invFun a := match eL.symm a with
    | .inl a₁ => ⟨.src ⟨A_src.leafOf a₁, A_src.root_ne_of_isLeaf (A_src.isLeaf_leafOf a₁)⟩,
        by rw [mergeInsertDigraph_outDegree_src]; exact isLeaf_iff.mp (A_src.isLeaf_leafOf a₁)⟩
    | .inr a₂ => ⟨.tgt ⟨A_tgt.leafOf a₂, A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf a₂)⟩,
        by rw [mergeInsertDigraph_outDegree_tgt]; exact isLeaf_iff.mp (A_tgt.isLeaf_leafOf a₂)⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    cases x with
    | root => have := mergeInsertDigraph_outDegree_root A_src A_tgt b tc; omega
    | w => have := mergeInsertDigraph_outDegree_w A_src A_tgt b tc; omega
    | subSrc r => have := mergeInsertDigraph_outDegree_subSrc A_src A_tgt b tc r; omega
    | subTgt r => have := mergeInsertDigraph_outDegree_subTgt A_src A_tgt b tc r; omega
    | src v => simp [A_src.leafOf_leafEquiv v.1
        ((mergeInsertDigraph_outDegree_src A_src A_tgt b tc v).symm.trans hx)]
    | tgt v => simp [A_tgt.leafOf_leafEquiv v.1
        ((mergeInsertDigraph_outDegree_tgt A_src A_tgt b tc v).symm.trans hx)]
  right_inv a := by
    dsimp only
    cases ha : eL.symm a with
    | inl a₁ => dsimp only; rw [A_src.leafEquiv_leafOf, eL.symm_apply_eq.mp ha]
    | inr a₂ => dsimp only; rw [A_tgt.leafEquiv_leafOf, eL.symm_apply_eq.mp ha]

/-- The merged binary phylogenetic network `A_src \oplus_{(b, tc)} A_tgt`. -/
noncomputable def mergeInsertNet (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    BinaryPhylogeneticNetwork
      (MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c) L where
  digraph := mergeInsertDigraph A_src A_tgt b tc
  acyclic := mergeInsertDigraph_isAcyclic A_src A_tgt b tc
  root := .root
  root_inDegree := mergeInsertDigraph_inDegree_root A_src A_tgt b tc
  root_outDegree := mergeInsertDigraph_outDegree_root A_src A_tgt b tc
  leafEquiv := mergeLeafEquiv A_src A_tgt eL b tc
  vertex_deg_dichotomy x := by
    cases x with
    | root => exact .inl rfl
    | w => exact .inr (.inr (.inl ⟨mergeInsertDigraph_inDegree_w A_src A_tgt b tc,
        mergeInsertDigraph_outDegree_w A_src A_tgt b tc⟩))
    | subSrc r => exact .inr (.inr (.inl ⟨mergeInsertDigraph_inDegree_subSrc A_src A_tgt b tc r,
        mergeInsertDigraph_outDegree_subSrc A_src A_tgt b tc r⟩))
    | subTgt r => exact .inr (.inr (.inr ⟨mergeInsertDigraph_inDegree_subTgt A_src A_tgt b tc r,
        mergeInsertDigraph_outDegree_subTgt A_src A_tgt b tc r⟩))
    | src v =>
      rw [mergeInsertDigraph_inDegree_src, mergeInsertDigraph_outDegree_src]
      rcases A_src.vertex_deg_dichotomy v.1 with h | h | h | h
      exacts [(v.2 h).elim, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h))]
    | tgt v =>
      rw [mergeInsertDigraph_inDegree_tgt, mergeInsertDigraph_outDegree_tgt]
      rcases A_tgt.vertex_deg_dichotomy v.1 with h | h | h | h
      exacts [(v.2 h).elim, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h))]

section MergeNetAPI
variable (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
  (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ} (b : BucketPartition (TreeEdges A_src) c)
  (tc : TargetChoice (FreeTreeNodes A_tgt) c)

@[simp] theorem mergeInsertNet_digraph :
    (mergeInsertNet A_src A_tgt eL b tc).digraph = mergeInsertDigraph A_src A_tgt b tc := by rfl
@[simp] theorem mergeInsertNet_root :
    (mergeInsertNet A_src A_tgt eL b tc).root = .root := by rfl
@[simp] theorem mergeInsertNet_rootChild : rootChild (mergeInsertNet A_src A_tgt eL b tc) = .w :=
  (rootChild_eq (N := mergeInsertNet A_src A_tgt eL b tc)
    ((mergeInsertDigraph_adj_root A_src A_tgt b tc .w).mpr rfl)).symm
theorem mergeInsertNet_leafOf (a : L) :
    (mergeInsertNet A_src A_tgt eL b tc).leafOf a = match eL.symm a with
      | .inl a₁ => .src ⟨A_src.leafOf a₁, A_src.root_ne_of_isLeaf (A_src.isLeaf_leafOf a₁)⟩
      | .inr a₂ => .tgt ⟨A_tgt.leafOf a₂, A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf a₂)⟩ := by
  rw [BinaryPhylogeneticNetwork.leafOf_def]
  change ((mergeLeafEquiv A_src A_tgt eL b tc).symm a).1 = _
  cases h : eL.symm a <;> simp [mergeLeafEquiv, h]
@[simp] theorem mergeInsertNet_leafOf_inl (a : L₁) :
    (mergeInsertNet A_src A_tgt eL b tc).leafOf (eL (.inl a)) =
      .src ⟨A_src.leafOf a, A_src.root_ne_of_isLeaf (A_src.isLeaf_leafOf a)⟩ := by
  simp [mergeInsertNet_leafOf]
@[simp] theorem mergeInsertNet_leafOf_inr (a : L₂) :
    (mergeInsertNet A_src A_tgt eL b tc).leafOf (eL (.inr a)) =
      .tgt ⟨A_tgt.leafOf a, A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf a)⟩ := by
  simp [mergeInsertNet_leafOf]

theorem mergeInsertNet_isLeaf_iff (x) :
    (mergeInsertNet A_src A_tgt eL b tc).IsLeaf x ↔
      (∃ v, x = .src v ∧ A_src.IsLeaf v.1) ∨ (∃ v, x = .tgt v ∧ A_tgt.IsLeaf v.1) := by
  rw [isLeaf_iff, mergeInsertNet_digraph]
  cases x <;> simp [mergeInsertDigraph_outDegree_root, mergeInsertDigraph_outDegree_w,
    mergeInsertDigraph_outDegree_subSrc, mergeInsertDigraph_outDegree_subTgt,
    mergeInsertDigraph_outDegree_src, mergeInsertDigraph_outDegree_tgt, isLeaf_iff]
theorem mergeInsertNet_isTreeNode_iff (x) :
    (mergeInsertNet A_src A_tgt eL b tc).IsTreeNode x ↔ x = .w ∨
      (∃ v, x = .src v ∧ A_src.IsTreeNode v.1) ∨ (∃ v, x = .tgt v ∧ A_tgt.IsTreeNode v.1) ∨
      (∃ r, x = .subSrc r) := by
  rw [isTreeNode_iff, mergeInsertNet_digraph]
  cases x <;> simp [mergeInsertDigraph_inDegree_root, mergeInsertDigraph_outDegree_root,
    mergeInsertDigraph_inDegree_w, mergeInsertDigraph_outDegree_w,
    mergeInsertDigraph_inDegree_subSrc, mergeInsertDigraph_outDegree_subSrc,
    mergeInsertDigraph_inDegree_subTgt, mergeInsertDigraph_outDegree_subTgt,
    mergeInsertDigraph_inDegree_src, mergeInsertDigraph_outDegree_src,
    mergeInsertDigraph_inDegree_tgt, mergeInsertDigraph_outDegree_tgt, isTreeNode_iff]
theorem mergeInsertNet_isReticNode_iff (x) :
    (mergeInsertNet A_src A_tgt eL b tc).IsReticNode x ↔
      (∃ v, x = .src v ∧ A_src.IsReticNode v.1) ∨ (∃ v, x = .tgt v ∧ A_tgt.IsReticNode v.1) ∨
      (∃ r, x = .subTgt r) := by
  rw [isReticNode_iff, mergeInsertNet_digraph]
  cases x <;> simp [mergeInsertDigraph_inDegree_root, mergeInsertDigraph_outDegree_root,
    mergeInsertDigraph_inDegree_w, mergeInsertDigraph_outDegree_w,
    mergeInsertDigraph_inDegree_subSrc, mergeInsertDigraph_outDegree_subSrc,
    mergeInsertDigraph_inDegree_subTgt, mergeInsertDigraph_outDegree_subTgt,
    mergeInsertDigraph_inDegree_src, mergeInsertDigraph_outDegree_src,
    mergeInsertDigraph_inDegree_tgt, mergeInsertDigraph_outDegree_tgt, isReticNode_iff]

private lemma not_retic_src (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c)
    {v : {x : V₁ // x ≠ A_src.root}} (h : ¬ A_src.IsReticNode v.1) :
    ¬ (mergeInsertNet A_src A_tgt eL b tc).IsReticNode (.src v) := by
  rw [mergeInsertNet_isReticNode_iff]
  rintro (⟨_, he, hr⟩ | ⟨_, he, _⟩ | ⟨_, he⟩) <;> cases he; exact h hr

private lemma not_retic_tgt (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c)
    {v : {x : V₂ // x ≠ A_tgt.root}} (h : ¬ A_tgt.IsReticNode v.1) :
    ¬ (mergeInsertNet A_src A_tgt eL b tc).IsReticNode (.tgt v) := by
  rw [mergeInsertNet_isReticNode_iff]
  rintro (⟨_, he, _⟩ | ⟨_, he, hr⟩ | ⟨_, he⟩) <;> cases he; exact h hr

theorem mergeInsertNet_isFreeNode_iff (x) :
    (mergeInsertNet A_src A_tgt eL b tc).IsFreeNode x ↔
      x = .root ∨ (x = .w ∧ ∀ r : Fin c, (tcTargetEdge A_tgt tc r).1 ≠ A_tgt.root) ∨
      (∃ v, x = .src v ∧ A_src.IsFreeNode v.1) ∨
      (∃ v, x = .tgt v ∧ A_tgt.IsFreeNode v.1 ∧ v.1 ∉ tcNodes A_tgt tc) := by
  cases x with
  | root => exact iff_of_true (mergeInsertNet A_src A_tgt eL b tc).isFreeNode_root (.inl rfl)
  | subTgt r => rw [isFreeNode_iff, mergeInsertNet_isTreeNode_iff]; simp
  | subSrc r =>
    rw [isFreeNode_iff, mergeInsertNet_digraph]
    refine iff_of_false (fun ⟨_, h⟩ ↦ h (.subTgt r) (by simp)
      (by rw [mergeInsertNet_isReticNode_iff]; exact .inr (.inr ⟨r, rfl⟩))) (by simp)
  | w =>
    simp only [isFreeNode_iff, mergeInsertNet_root, mergeInsertNet_isTreeNode_iff,
      mergeInsertNet_digraph, reduceCtorEq, false_or, true_and, false_and, exists_false, or_false]
    refine ⟨fun h r hr ↦ h (.subTgt r) (by simp [hr])
        (by rw [mergeInsertNet_isReticNode_iff]; exact .inr (.inr ⟨r, rfl⟩)), fun h z hz hzr ↦ ?_⟩
    cases z with
    | root | w | subSrc _ =>
      rw [mergeInsertNet_isReticNode_iff] at hzr
      rcases hzr with ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h'⟩ <;> cases h'
    | subTgt r => exact h r ((mergeInsertDigraph_adj_w_subTgt A_src A_tgt b tc r).mp hz)
    | src v =>
      rw [mergeInsertDigraph_adj_w_src] at hz
      exact not_retic_src A_src A_tgt eL b tc
        (A_src.not_isReticNode_of_adj_root (hz.1 ▸ adj_rootChild A_src)) hzr
    | tgt v =>
      rw [mergeInsertDigraph_adj_w_tgt] at hz
      exact not_retic_tgt A_src A_tgt eL b tc
        (A_tgt.not_isReticNode_of_adj_root (hz.1 ▸ adj_rootChild A_tgt)) hzr
  | src v =>
    simp only [isFreeNode_iff, mergeInsertNet_root, mergeInsertNet_isTreeNode_iff,
      mergeInsertNet_digraph, reduceCtorEq, false_or, or_false, false_and, exists_false,
      MergeVert.src.injEq, exists_eq_left', v.2]
    refine and_congr_right fun _ ↦ ⟨fun h z hvz hrz ↦ h (.src ⟨z, ne_root_of_adj_src A_src hvz⟩)
        ((mergeInsertDigraph_adj_src_src A_src A_tgt b tc v _).mpr
          (.inl (isReticEdge_iff.mpr ⟨hvz, hrz⟩)))
        (by rw [mergeInsertNet_isReticNode_iff]; exact .inl ⟨_, rfl, hrz⟩), fun h y hy hyr ↦ ?_⟩
    cases y with
    | root | w | tgt _ | subTgt _ => simp at hy
    | subSrc _ =>
      rw [mergeInsertNet_isReticNode_iff] at hyr
      rcases hyr with ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h'⟩ <;> cases h'
    | src w =>
      rw [mergeInsertDigraph_adj_src_src] at hy
      exact not_retic_src A_src A_tgt eL b tc (fun hr ↦ hy.elim
        (fun h1 ↦ h w.1 (isReticEdge_iff.mp h1).1 hr)
        fun ⟨e, he, _⟩ ↦ by have h1 := (isTreeEdge_iff.mp e.2).1; rw [he] at h1; exact h w.1 h1 hr)
        hyr
  | tgt v =>
    simp only [isFreeNode_iff, mergeInsertNet_root, mergeInsertNet_isTreeNode_iff,
      mergeInsertNet_digraph, reduceCtorEq, false_or, or_false, false_and, exists_false,
      MergeVert.tgt.injEq, exists_eq_left', v.2]
    refine ⟨fun ⟨ht, hch⟩ ↦ ⟨⟨ht, fun z hvz hrz ↦ hch (.tgt ⟨z, ne_root_of_adj_tgt A_tgt hvz⟩)
        ((mergeInsertDigraph_adj_tgt_tgt A_src A_tgt b tc v _).mpr ⟨hvz, fun r heq ↦
          tcTargetEdge_not_isRetic_snd A_tgt tc r (congrArg Prod.snd heq ▸ hrz)⟩)
        (by rw [mergeInsertNet_isReticNode_iff]; exact .inr (.inl ⟨_, rfl, hrz⟩))⟩, fun hm ↦ by
      obtain ⟨r, hr⟩ := (mem_tcNodes_iff_exists_tcTargetEdge A_tgt tc v.1).mp hm
      exact hch (.subTgt r) (by simp [hr])
        (by rw [mergeInsertNet_isReticNode_iff]; exact .inr (.inr ⟨r, rfl⟩))⟩,
      fun ⟨⟨ht, hch⟩, hnot⟩ ↦ ⟨ht, fun y hy hyr ↦ ?_⟩⟩
    cases y with
    | root | w | src _ | subSrc _ => simp at hy
    | subTgt r =>
      rw [mergeInsertDigraph_adj_tgt_subTgt] at hy
      exact hnot ((mem_tcNodes_iff_exists_tcTargetEdge A_tgt tc v.1).mpr ⟨r, hy⟩)
    | tgt w =>
      rw [mergeInsertDigraph_adj_tgt_tgt] at hy
      exact not_retic_tgt A_src A_tgt eL b tc (fun hr ↦ hch w.1 hy.1 hr) hyr

theorem mergeInsertNet_isTreeChild (hTC₁ : A_src.IsTreeChild) (hTC₂ : A_tgt.IsTreeChild) :
    (mergeInsertNet A_src A_tgt eL b tc).IsTreeChild := by
  rw [isTreeChild_def]; intro x hx; rw [mergeInsertNet_isLeaf_iff] at hx; push Not at hx
  cases x with
  | root =>
    exact ⟨.w, (mergeInsertDigraph_adj_root A_src A_tgt b tc .w).mpr rfl,
      by rw [mergeInsertNet_isReticNode_iff]; simp⟩
  | w =>
    refine ⟨mergeSource A_src A_tgt b,
      (mergeInsertDigraph_adj_w_iff A_src A_tgt b tc _).mpr (.inr rfl), ?_⟩
    dsimp only [mergeSource]; cases b.buckets (rootTreeEdge A_src) with
    | nil => exact not_retic_src _ _ _ _ _ (A_src.not_isReticNode_of_adj_root (adj_rootChild A_src))
    | cons _ _ => rw [mergeInsertNet_isReticNode_iff]; simp
  | subSrc r =>
    let e₀ := Classical.choose (b.exists_mem r)
    obtain ⟨y, hy⟩ := exists_inChain_snd_of_mem (u := toMergeSrc A_src A_tgt c e₀.1.1)
      (v := toMergeSrc A_src A_tgt c e₀.1.2)
      (List.mem_map_of_mem (Classical.choose_spec (b.exists_mem r)))
    refine ⟨y, (mergeInsertDigraph_adj_def ..).mpr (.inr (.inr (.inl ⟨e₀, hy⟩))), ?_⟩
    rcases InChain.snd_mem hy with rfl | hmem
    · rw [toMergeSrc_of_ne _ _ _ (ne_root_of_adj_src A_src (isTreeEdge_iff.mp e₀.2).1)]
      exact not_retic_src _ _ _ _ _ (isTreeEdge_iff.mp e₀.2).2
    · obtain ⟨_, rfl⟩ := mem_map_subSrc hmem; rw [mergeInsertNet_isReticNode_iff]; simp
  | subTgt r =>
    exact ⟨.tgt ⟨_, ne_root_of_adj_tgt A_tgt (tcTargetEdge_adj A_tgt tc r)⟩, by simp,
      not_retic_tgt _ _ _ _ _ (tcTargetEdge_not_isRetic_snd A_tgt tc r)⟩
  | src v =>
    obtain ⟨w, hvw, hnr⟩ := (isTreeChild_def A_src).mp hTC₁ v.1 (fun hl ↦ hx.1 v rfl hl)
    let e : TreeEdges A_src := ⟨(v.1, w), isTreeEdge_iff.mpr ⟨hvw, hnr⟩⟩
    cases hbk : b.buckets e with
    | nil =>
      exact ⟨.src ⟨w, ne_root_of_adj_src A_src hvw⟩,
        (mergeInsertDigraph_adj_src_src A_src A_tgt b tc v _).mpr (.inr ⟨e, rfl, hbk⟩),
        not_retic_src _ _ _ _ _ hnr⟩
    | cons r _ => exact ⟨.subSrc r, (mergeInsertDigraph_adj_src_subSrc A_src A_tgt b tc v r).mpr
        ⟨e, rfl, by simp [hbk]⟩, by rw [mergeInsertNet_isReticNode_iff]; simp⟩
  | tgt v =>
    by_cases hmem : v.1 ∈ tcNodes A_tgt tc
    · obtain ⟨r, hr⟩ := (mem_tcNodes_iff_exists_tcTargetEdge A_tgt tc v.1).mp hmem
      have ht : A_tgt.IsTreeNode v.1 :=
        ((isFreeNode_iff.mp (isFreeNode_of_mem_tcNodes hmem)).1).resolve_left v.2
      obtain ⟨c', hvc', _⟩ :=
        existsUnique_other_child_of_isTreeNode ht (hr ▸ tcTargetEdge_adj A_tgt tc r)
      obtain ⟨hnot_ret, hno⟩ := tcTargetEdge_other_child hmem ht hvc'.1
        (by rw [← hr, ← tcTargetEdge_snd_eq]; exact hvc'.2)
      exact ⟨.tgt ⟨c', ne_root_of_adj_tgt A_tgt hvc'.1⟩,
        (mergeInsertDigraph_adj_tgt_tgt A_src A_tgt b tc v _).mpr ⟨hvc'.1, hno⟩,
        not_retic_tgt _ _ _ _ _ hnot_ret⟩
    · obtain ⟨w, hvw, hnr⟩ := (isTreeChild_def A_tgt).mp hTC₂ v.1 (fun hl ↦ hx.2 v rfl hl)
      exact ⟨.tgt ⟨w, ne_root_of_adj_tgt A_tgt hvw⟩,
        (mergeInsertDigraph_adj_tgt_tgt A_src A_tgt b tc v _).mpr ⟨hvw, fun r heq ↦
          hmem ((show v.1 = (tcTargetEdge A_tgt tc r).1 from congrArg Prod.fst heq) ▸
            tcTargetEdge_fst_mem_tcNodes A_tgt tc r)⟩, not_retic_tgt _ _ _ _ _ hnr⟩

theorem mergeInsertNet_reticCount :
    (mergeInsertNet A_src A_tgt eL b tc).reticCount =
      A_src.reticCount + A_tgt.reticCount + c := by
  classical
  let e : {x // (mergeInsertNet A_src A_tgt eL b tc).IsReticNode x} ≃
      ({v // A_src.IsReticNode v} ⊕ {v // A_tgt.IsReticNode v}) ⊕ Fin c :=
    { toFun := fun
        | ⟨.src v, h⟩ =>
          .inl (.inl ⟨v.1, by rw [mergeInsertNet_isReticNode_iff] at h; simpa using h⟩)
        | ⟨.tgt v, h⟩ =>
          .inl (.inr ⟨v.1, by rw [mergeInsertNet_isReticNode_iff] at h; simpa using h⟩)
        | ⟨.subTgt r, _⟩ => .inr r
        | ⟨.root, h⟩ | ⟨.w, h⟩ | ⟨.subSrc _, h⟩ => by
            rw [mergeInsertNet_isReticNode_iff] at h; simp at h
      invFun := fun
        | .inl (.inl ⟨v, hv⟩) => ⟨.src ⟨v, A_src.root_ne_of_isReticNode hv⟩,
            by rw [mergeInsertNet_isReticNode_iff]; exact .inl ⟨_, rfl, hv⟩⟩
        | .inl (.inr ⟨v, hv⟩) => ⟨.tgt ⟨v, A_tgt.root_ne_of_isReticNode hv⟩,
            by rw [mergeInsertNet_isReticNode_iff]; exact .inr (.inl ⟨_, rfl, hv⟩)⟩
        | .inr r => ⟨.subTgt r, by rw [mergeInsertNet_isReticNode_iff]; exact .inr (.inr ⟨r, rfl⟩)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [mergeInsertNet_isReticNode_iff] at hx
        cases x <;> first | rfl | (rcases hx with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> cases h)
      right_inv := fun | .inl (.inl ⟨_, _⟩) | .inl (.inr ⟨_, _⟩) | .inr _ => rfl }
  rw [reticCount_def, reticCount_def, reticCount_def]
  simpa [Fintype.card_subtype] using Fintype.card_congr e

omit [DecidableEq V₁] [DecidableEq V₂] in
include A_src A_tgt eL in
theorem mergeInsertNet_two_le_card_taxa : 2 ≤ Fintype.card L := by
  have h1 := A_src.card_taxa_pos; have h2 := A_tgt.card_taxa_pos
  have := Fintype.card_congr eL; rw [Fintype.card_sum] at this; omega
end MergeNetAPI
end MergeNetwork

end Papers.arxiv_2609_04979
