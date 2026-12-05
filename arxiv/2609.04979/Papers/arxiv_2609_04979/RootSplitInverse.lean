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

public import Papers.arxiv_2609_04979.EdgeInsertion
public import Papers.arxiv_2609_04979.RootSplitRecord

/-!
# Backward Extraction from a Root Split to Edge Insertion

Given a tree-child network `N` (`2 ≤ |L|`) equipped with a root split `rs : RootSplit N` and
representative networks `(B_src, B_tgt)` isomorphic to `rs.srcNetwork` and `rs.tgtNetwork`, this
module constructs explicit parameters `(b, tc)` and a network isomorphism
`N.Iso (mergeInsertNet B_src B_tgt eL b tc)` sending `rs` to `mergeRootSplit`.

## Main declarations

- `exists_mergeInsert_iso_of_rootSplit`: existential backward extraction for Section 3 of Yu and
  Zhang (`arXiv:2609.04979`).
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation
open BinaryPhylogeneticNetwork (isLeaf_iff isTreeNode_iff isReticNode_iff isTreeChild_def
  isFreeNode_iff isReticEdge_iff isTreeEdge_iff relabel_digraph relabel_root relabel_leafOf)

section RootSplitBackward

private lemma not_isRetic_of_isLeaf' {V L : Type*} [Fintype V] [Fintype L]
    {N : BinaryPhylogeneticNetwork V L} {v : V}
    (h : N.IsLeaf v) (hr : N.IsReticNode v) : False := by
  have := isLeaf_iff.mp h; have := isReticNode_iff.mp hr; omega

private lemma not_isRetic_of_isTreeNode' {V L : Type*} [Fintype V] [Fintype L]
    {N : BinaryPhylogeneticNetwork V L} {v : V}
    (h : N.IsTreeNode v) (hr : N.IsReticNode v) : False := by
  have := isTreeNode_iff.mp h; have := isReticNode_iff.mp hr; omega

private lemma relabel_isTreeNode_iff {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) (v : V) :
    (N.relabel e).IsTreeNode v ↔ N.IsTreeNode v := by
  simp [isTreeNode_iff, relabel_digraph]

private lemma relabel_isFreeNode_iff {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) (v : V) :
    (N.relabel e).IsFreeNode v ↔ N.IsFreeNode v := by
  simp [isFreeNode_iff, BinaryPhylogeneticNetwork.relabel_root, relabel_digraph, isReticNode_iff]

private theorem crossTargetParent_exists {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) {e : V × V} (he : e ∈ rs.crossEdge) (hne : e.2 ≠ rs.target) :
    ∃ p : V, ∃ hp : p ∈ rs.tgtSet, N.digraph.Adj p e.2 ∧
      ∃ hpn : ¬ rs.tgtSupp (some ⟨p, hp⟩),
        (rs.tgtNetwork hTC hn).IsTreeNode ⟨some ⟨p, hp⟩, hpn⟩ ∧
        (rs.tgtNetwork hTC hn).IsFreeNode ⟨some ⟨p, hp⟩, hpn⟩ := by
  have htr : TransGen N.digraph.Adj rs.target e.2 :=
    (reflTransGen_iff_eq_or_transGen.mp
      (RootSplit.mem_tgtSet_iff.mp (RootSplit.mem_crossEdge_iff.mp he).2.2)).resolve_left hne
  obtain ⟨p, htp, hpe⟩ := TransGen.tail'_iff.mp htr
  have hp_tgt : p ∈ rs.tgtSet := RootSplit.mem_tgtSet_iff.mpr htp
  have hr : N.IsReticNode e.2 := rs.isReticNode_of_mem_crossEdge he
  have hp_tn : N.IsTreeNode p := N.isTreeNode_of_adj_of_isReticNode hTC hpe hr
  have hp_not : ¬ rs.tgtSupp (some ⟨p, hp_tgt⟩) :=
    (RootSplit.tgtSupp_some rs _).not.mpr fun ⟨h, _⟩ ↦ not_isRetic_of_isTreeNode' hp_tn h
  have hp_at : (rs.tgtNetwork hTC hn).IsTreeNode ⟨some ⟨p, hp_tgt⟩, hp_not⟩ := by
    rw [RootSplit.tgtNetwork_isTreeNode_iff, RootSplit.PTgtDigraph_outDegree_some,
      RootSplit.PTgtDigraph_inDegree_some_of_not_isRetic rs (not_isRetic_of_isTreeNode' hp_tn)]
    exact ⟨rfl, (isTreeNode_iff.mp hp_tn).2⟩
  refine ⟨p, hp_tgt, hpe, hp_not, hp_at, isFreeNode_iff.mpr ⟨.inr hp_at, fun c hc hcr ↦ ?_⟩⟩
  have hs := fun z hz ↦ (rs.tgtSupp_iff_deg hn z).mp hz
  rw [RootSplit.tgtNetwork_digraph, suppressDigraph_adj_iff_exit rs.PTgtDigraph_isAcyclic hs] at hc
  obtain ⟨z, hpz, rfl⟩ := hc
  cases z with
  | none => simp at hpz
  | some b =>
    have hpb : N.digraph.Adj p b.1 := (RootSplit.PTgtDigraph_adj_some_some rs ⟨p, hp_tgt⟩ b).mp hpz
    by_cases hsup : rs.tgtSupp (some b)
    · have := suppressDigraph_inDegree_one_of_child_supp rs.PTgtDigraph_isAcyclic hs
        (rs.PTgtDigraph_hchild hTC) hsup
      rw [isReticNode_iff, RootSplit.tgtNetwork_digraph] at hcr; omega
    · rw [suppressExit_eq rs.PTgtDigraph_isAcyclic hs hsup
        (suppressChain_refl rs.PTgtDigraph rs.tgtSupp (some b)),
        RootSplit.tgtNetwork_isReticNode_iff] at hcr
      dsimp only at hcr
      have hbr : b.1 ≠ e.2 := fun h ↦
        hsup ((RootSplit.tgtSupp_some rs b).mpr ⟨h ▸ hr, e.1, h ▸ he⟩)
      obtain ⟨c₀, hpc₀, hc₀_nr⟩ := (isTreeChild_def N).mp hTC p fun hl ↦ by
        have := isLeaf_iff.mp hl; have := isTreeNode_iff.mp hp_tn; omega
      obtain ⟨_, _, hyu⟩ := existsUnique_other_child_of_isTreeNode hp_tn hpe
      have hbc₀ : b.1 = c₀ := (hyu b.1 ⟨hpb, hbr⟩).trans
        (hyu c₀ ⟨hpc₀, fun h ↦ hc₀_nr (h ▸ hr)⟩).symm
      have := rs.PTgtDigraph_inDegree_some_of_not_isRetic (hbc₀ ▸ hc₀_nr); omega

private theorem crossEdge_inj_of_tgtParent {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (rs : RootSplit N)
    {e₁ e₂ : V × V} (he₁ : e₁ ∈ rs.crossEdge) (he₂ : e₂ ∈ rs.crossEdge)
    {p : V} (hp₁ : N.digraph.Adj p e₁.2) (hp₂ : N.digraph.Adj p e₂.2) : e₁ = e₂ := by
  have hp_tn := N.isTreeNode_of_adj_of_isReticNode hTC hp₁ (rs.isReticNode_of_mem_crossEdge he₁)
  have hp_nf : ¬ N.IsFreeNode p := fun hf ↦
    (isFreeNode_iff.mp hf).2 e₁.2 hp₁ (rs.isReticNode_of_mem_crossEdge he₁)
  obtain ⟨r₀, _, hr₀⟩ := N.existsUnique_reticChild_of_isTreeNode_not_isFree hTC hp_tn hp_nf
  have h2eq : e₁.2 = e₂.2 := (hr₀ e₁.2 ⟨hp₁, rs.isReticNode_of_mem_crossEdge he₁⟩).trans
    (hr₀ e₂.2 ⟨hp₂, rs.isReticNode_of_mem_crossEdge he₂⟩).symm
  exact Prod.ext (rs.eq_of_mem_crossEdge he₁ (h2eq ▸ he₂)) h2eq

private theorem existsUnique_src_entry {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (z : Option {v : V // v ∈ rs.srcSet}) (hz : rs.srcSupp z) :
    ∃ a : {x : Option {v : V // v ∈ rs.srcSet} // ¬ rs.srcSupp x},
      ∃ u : Option {v : V // v ∈ rs.srcSet},
        rs.PSrcDigraph.Adj a.1 u ∧ suppressChain rs.PSrcDigraph rs.srcSupp u z := by
  have hwf : WellFounded (TransGen rs.PSrcDigraph.Adj) := by
    have : IsTrans _ (TransGen rs.PSrcDigraph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen rs.PSrcDigraph.Adj) := ⟨rs.PSrcDigraph_isAcyclic⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction z using hwf.induction with
  | h w ih =>
    have hpos : 0 < rs.PSrcDigraph.inDegree w := by
      rw [((rs.srcSupp_iff_deg hTC hn w).mp hz).1]; exact Nat.zero_lt_one
    obtain ⟨x, hxw⟩ := Digraph.inDegree_pos_iff.mp hpos
    by_cases hx : rs.srcSupp x
    · obtain ⟨a, u, hau, hux⟩ := ih x (TransGen.single hxw) hx
      exact ⟨a, u, hau, hux.tail hx hxw⟩
    · exact ⟨⟨x, hx⟩, w, hxw, suppressChain_refl _ _ _⟩

private theorem not_isRetic_of_adj_retic {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) {r w : V}
    (hr : N.IsReticNode r) (hrw : N.digraph.Adj r w) : ¬ N.IsReticNode w := by
  classical
  obtain ⟨c, hrc, hc⟩ := (isTreeChild_def N).mp hTC r (fun hl ↦ not_isRetic_of_isLeaf' hl hr)
  have hout := (isReticNode_iff.mp hr).2
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout
  obtain ⟨z, hz⟩ := hout
  have hwz : w = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrw⟩)
  have hcz : c = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩)
  exact (hwz.trans hcz.symm) ▸ hc

private theorem inDegree_PSrcDigraph_root_eq_one {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) :
    rs.PSrcDigraph.inDegree (some ⟨rs.source, rs.source_mem_srcSet⟩) = 1 := by
  rw [rs.PSrcDigraph_inDegree_some hn]
  exact N.inDegree_eq_one_of_adj_of_not_isRetic rs.adj_source rs.not_isRetic_source

private lemma InChain_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {u v x y : α} : ∀ {ms : List α},
    InChain (f u) (f v) (ms.map f) (f x) (f y) ↔ InChain u v ms x y
  | [] => by simp [hf.eq_iff]
  | _ :: ms => by
    simp only [List.map_cons, InChain_cons, hf.eq_iff, InChain_map_iff hf (ms := ms)]

private theorem adj_rootChild_right_iff {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) {x : V} : N.digraph.Adj x (rootChild N) ↔ x = N.root :=
  ⟨fun h ↦ N.eq_of_adj_of_not_isRetic h (adj_rootChild N) (not_isReticNode_rootChild N),
   fun h ↦ h ▸ adj_rootChild N⟩

private lemma eq_of_suppressDigraph_adj_inDegree_two {V : Type*} [Fintype V]
    {D : Digraph V} {supp : V → Prop} [Fintype {v : V // ¬ supp v}]
    (hacyc : D.IsAcyclic) (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1)
    (hchild : ∀ z c : V, supp z → D.Adj z c → D.inDegree c = 1)
    {a b : {v : V // ¬ supp v}} (hadj : (suppressDigraph D supp).Adj a b)
    (hb : (suppressDigraph D supp).inDegree b = 2) : D.Adj a.1 b.1 := by
  rw [suppressDigraph_adj_iff] at hadj; obtain ⟨u, hau, hub⟩ := hadj
  rw [suppressChain_iff] at hub
  rcases ReflTransGen.cases_tail hub with rfl | ⟨z, _, hzb⟩
  · exact hau
  · rcases suppressStep_iff.mp hzb with ⟨hz, hzb'⟩
    rw [suppressDigraph_inDegree hacyc hdeg hchild b] at hb
    have := hchild z b.1 hz hzb'; omega

private theorem eq_of_inDegree_eq_one' {V : Type*} [Fintype V] {D : Digraph V} {x₁ x₂ c : V}
    (hind : D.inDegree c = 1) (h₁ : D.Adj x₁ c) (h₂ : D.Adj x₂ c) : x₁ = x₂ := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one] at hind
  obtain ⟨z, hz⟩ := hind
  have hz₁ : x₁ ∈ Finset.univ.filter (fun w ↦ D.Adj w c) := by simpa using h₁
  have hz₂ : x₂ ∈ Finset.univ.filter (fun w ↦ D.Adj w c) := by simpa using h₂
  rw [hz, Finset.mem_singleton] at hz₁ hz₂
  exact hz₁.trans hz₂.symm

/-- Backward extraction: any `(N, rs)` whose `srcNetwork` and `tgtNetwork` match `(B_src, B_tgt)`
via relabeled network isomorphisms is isomorphic (preserving `rs`) to `mergeInsertNet B_src B_tgt eL
b tc` for explicit choices `(b, tc)`. -/
theorem exists_mergeInsert_iso_of_rootSplit {V L V₁ L₁ V₂ L₂ : Type*}
    [Fintype V] [Fintype L] [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N)
    (B_src : BinaryPhylogeneticNetwork V₁ L₁)
    (B_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (e_src : {a : L // N.leafOf a ∈ rs.srcSet} ≃ L₁)
    (e_tgt : {a : L // N.leafOf a ∈ rs.tgtSet} ≃ L₂)
    (eL : L₁ ⊕ L₂ ≃ L)
    (heL_src : ∀ a, eL (.inl (e_src a)) = a.1) (heL_tgt : ∀ a, eL (.inr (e_tgt a)) = a.1)
    (ψ_src : (rs.srcNetwork hTC hn).Iso (B_src.relabel e_src.symm))
    (ψ_tgt : (rs.tgtNetwork hTC hn).Iso (B_tgt.relabel e_tgt.symm)) :
    ∃ (b : BucketPartition (TreeEdges B_src) rs.crossCount)
      (tc : TargetChoice (FreeTreeNodes B_tgt) rs.crossCount)
      (φ : N.Iso (mergeInsertNet B_src B_tgt eL b tc)),
      φ rs.target = (mergeRootSplit B_src B_tgt eL b tc).target ∧
      φ rs.source = (mergeRootSplit B_src B_tgt eL b tc).source := by
  classical
  -- Step 1: Extract target-side child & parent data for every cross edge `e ∈ rs.crossEdge`.
  let crossChild (e : {e : V × V // e ∈ rs.crossEdge}) : {v : V // v ∈ rs.tgtSet} :=
    let hr := rs.isReticNode_of_mem_crossEdge e.2
    let h := (isTreeChild_def N).mp hTC e.1.2 (fun hl ↦ not_isRetic_of_isLeaf' hl hr)
    ⟨Classical.choose h, rs.mem_tgtSet_of_adj (RootSplit.mem_crossEdge_iff.mp e.2).2.2
      (Classical.choose_spec h).1⟩
  have crossChild_spec : ∀ e : {e : V × V // e ∈ rs.crossEdge},
      N.digraph.Adj e.1.2 (crossChild e).1 ∧ ¬ N.IsReticNode (crossChild e).1 := fun e ↦
    Classical.choose_spec ((isTreeChild_def N).mp hTC e.1.2
      (fun hl ↦ not_isRetic_of_isLeaf' hl (rs.isReticNode_of_mem_crossEdge e.2)))
  have crossChild_not_supp : ∀ e : {e : V × V // e ∈ rs.crossEdge},
      ¬ rs.tgtSupp (some (crossChild e)) := fun e h ↦
    (crossChild_spec e).2 ((RootSplit.tgtSupp_some rs _).mp h).1
  have crossChild_eq_of_adj : ∀ (e : {e : V × V // e ∈ rs.crossEdge}) {w : V},
      N.digraph.Adj e.1.2 w → w = (crossChild e).1 := fun e w hw ↦ by
    have hout := (isReticNode_iff.mp (rs.isReticNode_of_mem_crossEdge e.2)).2
    rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout; obtain ⟨z, hz⟩ := hout
    exact (Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)).trans
      (Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (crossChild_spec e).1⟩)).symm
  -- Step 2: Build target choice `tc : TargetChoice (FreeTreeNodes B_tgt) rs.crossCount`.
  let tgtParentVert (e : {e : V × V // e ∈ rs.crossEdge ∧ e.2 ≠ rs.target}) :
      FreeTreeNodes B_tgt :=
    let h := crossTargetParent_exists N hTC hn rs e.2.1 e.2.2
    let p_net : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} :=
      ⟨some ⟨Classical.choose h, (Classical.choose_spec h).1⟩,
        (Classical.choose_spec h).2.2.1⟩
    have hft := (Classical.choose_spec h).2.2.2
    ⟨ψ_tgt p_net,
      (relabel_isTreeNode_iff _ _ _).mp ((ψ_tgt.map_isTreeNode_iff p_net).mpr hft.1),
      (relabel_isFreeNode_iff _ _ _).mp ((ψ_tgt.map_isFreeNode_iff p_net).mpr hft.2)⟩
  have tgtParentVert_adj : ∀ e : {e : V × V // e ∈ rs.crossEdge ∧ e.2 ≠ rs.target},
      B_tgt.digraph.Adj (tgtParentVert e).1
        (ψ_tgt ⟨some (crossChild ⟨e.1, e.2.1⟩), crossChild_not_supp ⟨e.1, e.2.1⟩⟩) := fun e ↦ by
    let h := crossTargetParent_exists N hTC hn rs e.2.1 e.2.2
    let p_net : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} :=
      ⟨some ⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2.2.1⟩
    let c_net : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} :=
      ⟨some (crossChild ⟨e.1, e.2.1⟩), crossChild_not_supp ⟨e.1, e.2.1⟩⟩
    have hadj_A : (rs.tgtNetwork hTC hn).digraph.Adj p_net c_net := by
      rw [RootSplit.tgtNetwork_digraph, suppressDigraph_adj_iff]
      refine ⟨some ⟨e.1.2, (RootSplit.mem_crossEdge_iff.mp e.2.1).2.2⟩,
        (RootSplit.PTgtDigraph_adj_some_some rs _ _).mpr (Classical.choose_spec h).2.1, ?_⟩
      exact suppressChain.head ((RootSplit.tgtSupp_some rs _).mpr
          ⟨rs.isReticNode_of_mem_crossEdge e.2.1, e.1.1, e.2.1⟩)
        ((RootSplit.PTgtDigraph_adj_some_some rs _ _).mpr
          (crossChild_spec ⟨e.1, e.2.1⟩).1)
        (suppressChain_refl _ _ _)
    have hadj_B := (ψ_tgt.map_adj_iff p_net c_net).mpr hadj_A
    rwa [relabel_digraph] at hadj_B
  have tgtParentVert_inj : Function.Injective tgtParentVert := fun e₁ e₂ heq ↦ by
    have h₁ := crossTargetParent_exists N hTC hn rs e₁.2.1 e₁.2.2
    have h₂ := crossTargetParent_exists N hTC hn rs e₂.2.1 e₂.2.2
    have hpeq := ψ_tgt.toDigraphIso.injective (congrArg Subtype.val heq)
    have hval := congrArg (fun z : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} ↦
      z.1) hpeq
    have hp_eq : Classical.choose h₁ = Classical.choose h₂ :=
      congrArg Subtype.val (Option.some.inj hval)
    exact Subtype.ext (crossEdge_inj_of_tgtParent N hTC rs e₁.2.1 e₂.2.1
      (Classical.choose_spec h₁).2.1 (hp_eq ▸ (Classical.choose_spec h₂).2.1))
  let S_tgt : Finset (FreeTreeNodes B_tgt) := Finset.univ.image tgtParentVert
  let S_cross_ne : Finset V := Finset.univ.filter (fun v ↦
    ∃ u, (u, v) ∈ rs.crossEdge ∧ v ≠ rs.target)
  have hS_card : S_tgt.card = if rs.isCaseT then rs.crossCount else rs.crossCount - 1 := by
    rw [Finset.card_image_of_injective _ tgtParentVert_inj, Finset.card_univ]
    have hbij : Fintype.card {e : V × V // e ∈ rs.crossEdge ∧ e.2 ≠ rs.target} =
        S_cross_ne.card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun e _ ↦ e.2)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, (Finset.mem_filter.mp he).2⟩)
        (fun e₁ he₁ e₂ he₂ h2 ↦ Prod.ext (rs.eq_of_mem_crossEdge (Finset.mem_filter.mp he₁).2.1
          (h2 ▸ (Finset.mem_filter.mp he₂).2.1)) h2)
        (fun v hv ↦ let ⟨u, hu, hne⟩ := (Finset.mem_filter.mp hv).2
          ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hne⟩, rfl⟩)
    have hall : Fintype.card {e : V × V // e ∈ rs.crossEdge} = rs.crossCount := by
      rw [RootSplit.crossCount_def, Fintype.card_subtype]
    by_cases hT : rs.isCaseT
    · simp only [hT, ↓reduceIte]; rw [hbij, ← hall, Fintype.card_subtype]
      refine (Finset.card_bij (fun e _ ↦ e.2)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1,
          (Finset.mem_filter.mp he).2, fun ht ↦ rs.not_crossEdge_target_of_isCaseT hT e.1
            (ht ▸ (Finset.mem_filter.mp he).2)⟩)
        (fun e₁ he₁ e₂ he₂ h2 ↦ Prod.ext (rs.eq_of_mem_crossEdge (Finset.mem_filter.mp he₁).2
          (h2 ▸ (Finset.mem_filter.mp he₂).2)) h2)
        (fun v hv ↦ let ⟨u, hu, _⟩ := (Finset.mem_filter.mp hv).2
          ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)).symm
    · simp only [hT, ↓reduceIte]; rw [hbij]
      have hR : rs.isCaseR := rs.isCaseT_or_isCaseR.resolve_left hT
      obtain ⟨u₀, hu₀⟩ := (rs.existsUnique_crossEdge_target_of_isCaseR hn hR).exists
      have hnot : rs.target ∉ S_cross_ne := by
        simp only [S_cross_ne, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro _ _ h; exact h rfl
      have hins : insert rs.target S_cross_ne =
          Finset.univ.filter (fun v ↦ ∃ u, (u, v) ∈ rs.crossEdge) := by
        ext v
        simp only [Finset.mem_insert, S_cross_ne, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨u₀, hu₀⟩) (fun ⟨u, hu, _⟩ ↦ ⟨u, hu⟩),
          fun ⟨u, hu⟩ ↦ if hvt : v = rs.target then .inl hvt else .inr ⟨u, hu, hvt⟩⟩
      have hcard_all : (Finset.univ.filter (fun v ↦ ∃ u, (u, v) ∈ rs.crossEdge)).card =
          rs.crossCount := by
        rw [← hall, Fintype.card_subtype]
        refine (Finset.card_bij (fun e _ ↦ e.2)
          (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1,
            (Finset.mem_filter.mp he).2⟩)
          (fun e₁ he₁ e₂ he₂ h2 ↦ Prod.ext (rs.eq_of_mem_crossEdge (Finset.mem_filter.mp he₁).2
            (h2 ▸ (Finset.mem_filter.mp he₂).2)) h2)
          (fun v hv ↦ let ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
            ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)).symm
      rw [← hcard_all, ← hins, Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
  have hex_tgtParent : ∀ u : S_tgt,
      ∃ e : {e : V × V // e ∈ rs.crossEdge ∧ e.2 ≠ rs.target}, tgtParentVert e = u.1 :=
    fun u ↦ by
      have hu := u.2; simp only [S_tgt, Finset.mem_image, Finset.mem_univ, true_and] at hu
      exact hu
  let f_tgt (u : S_tgt) : Bool :=
    let e := Classical.choose (hex_tgtParent u)
    (freeTreeChildEquiv B_tgt u.1).symm
      ⟨ψ_tgt ⟨some (crossChild ⟨e.1, e.2.1⟩), crossChild_not_supp ⟨e.1, e.2.1⟩⟩,
        (Classical.choose_spec (hex_tgtParent u)) ▸ tgtParentVert_adj e⟩
  let tc : TargetChoice (FreeTreeNodes B_tgt) rs.crossCount :=
    if hT : rs.isCaseT then
      Sum.inl ⟨⟨S_tgt, by have h := hS_card; simp only [hT, ↓reduceIte] at h; exact h⟩, f_tgt⟩
    else
      have hR : rs.isCaseR := rs.isCaseT_or_isCaseR.resolve_left hT
      have hpos : 0 < rs.crossCount := by
        obtain ⟨u₀, hu₀⟩ := (rs.existsUnique_crossEdge_target_of_isCaseR hn hR).exists
        rw [RootSplit.crossCount_def, Finset.card_pos]
        exact ⟨(u₀, rs.target), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
      Sum.inr ⟨⟨S_tgt, hpos, by have h := hS_card; simp only [hT, ↓reduceIte] at h; exact h⟩,
        f_tgt⟩
  have tc_child_tgtParentVert : ∀ e : {e : V × V // e ∈ rs.crossEdge ∧ e.2 ≠ rs.target},
      tcTargetChild B_tgt tc (tgtParentVert e).1 =
        ψ_tgt ⟨some (crossChild ⟨e.1, e.2.1⟩), crossChild_not_supp ⟨e.1, e.2.1⟩⟩ := fun e ↦ by
    have hu : tgtParentVert e ∈ S_tgt :=
      Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
    have hch : ∀ (u : S_tgt), (freeTreeChildEquiv B_tgt u.1 (f_tgt u)).1 =
        ψ_tgt ⟨some (crossChild ⟨(Classical.choose (hex_tgtParent u)).1,
          (Classical.choose (hex_tgtParent u)).2.1⟩),
          crossChild_not_supp ⟨(Classical.choose (hex_tgtParent u)).1,
            (Classical.choose (hex_tgtParent u)).2.1⟩⟩ := fun u ↦ by
      dsimp only [f_tgt]
      exact congrArg Subtype.val ((freeTreeChildEquiv B_tgt u.1).apply_symm_apply _)
    have huniq : Classical.choose (hex_tgtParent ⟨tgtParentVert e, hu⟩) = e :=
      tgtParentVert_inj (Classical.choose_spec (hex_tgtParent ⟨tgtParentVert e, hu⟩))
    by_cases hT : rs.isCaseT
    · have htc : tc = Sum.inl ⟨⟨S_tgt, by
          have h := hS_card; simp only [hT, ↓reduceIte] at h; exact h⟩, f_tgt⟩ := by
        dsimp only [tc]; simp only [hT, ↓reduceDIte]
      rw [htc, tcTargetChild_inl B_tgt _ hu]
      simpa [huniq] using hch ⟨tgtParentVert e, hu⟩
    · have hR : rs.isCaseR := rs.isCaseT_or_isCaseR.resolve_left hT
      have hpos : 0 < rs.crossCount := by
        obtain ⟨u₀, hu₀⟩ := (rs.existsUnique_crossEdge_target_of_isCaseR hn hR).exists
        rw [RootSplit.crossCount_def, Finset.card_pos]
        exact ⟨(u₀, rs.target), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
      have htc : tc = Sum.inr ⟨⟨S_tgt, hpos, by
          have h := hS_card; simp only [hT, ↓reduceIte] at h; exact h⟩, f_tgt⟩ := by
        dsimp only [tc]; simp only [hT, ↓reduceDIte]
      rw [htc, tcTargetChild_inr B_tgt _ hu]
      simpa [huniq] using hch ⟨tgtParentVert e, hu⟩
  have hmem_tcNodes : ∀ x : V₂, x ∈ tcNodes B_tgt tc ↔
      (x = B_tgt.root ∧ rs.isCaseR) ∨
      ∃ e : {e : V × V // e ∈ rs.crossEdge ∧ e.2 ≠ rs.target}, (tgtParentVert e).1 = x := by
    intro x
    have hroot : (∃ r, tc = Sum.inr r) ↔ rs.isCaseR := by
      dsimp only [tc]; split_ifs with hT
      · refine iff_of_false (fun ⟨_, h⟩ ↦ by cases h) ?_
        exact fun hR ↦ (rs.isCaseT_iff_not_isCaseR).mp hT hR
      · exact iff_of_true ⟨_, rfl⟩ (rs.isCaseT_or_isCaseR.resolve_left hT)
    have helim : (∃ hft : B_tgt.IsTreeNode x ∧ B_tgt.IsFreeNode x,
        ⟨x, hft⟩ ∈ Sum.elim (fun y : TargetChoiceT _ rs.crossCount ↦ y.1.1)
          (fun y : TargetChoiceR _ rs.crossCount ↦ y.1.1) tc) ↔
        ∃ e : {e : V × V // e ∈ rs.crossEdge ∧ e.2 ≠ rs.target}, (tgtParentVert e).1 = x := by
      have hS_eq : Sum.elim (fun y : TargetChoiceT _ rs.crossCount ↦ y.1.1)
          (fun y : TargetChoiceR _ rs.crossCount ↦ y.1.1) tc = S_tgt := by
        dsimp only [tc]; split_ifs <;> rfl
      rw [hS_eq]; constructor
      · rintro ⟨hft, hx⟩; simp only [S_tgt, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨e, he⟩ := hx; exact ⟨e, congrArg Subtype.val he⟩
      · rintro ⟨e, rfl⟩
        exact ⟨(tgtParentVert e).2, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
    rw [mem_tcNodes_iff, hroot, helim]
  -- Step 3: Biject `Fin rs.crossCount` (indexed by `tcOrder B_tgt tc`) with `rs.crossEdge`.
  have hex_crossOf : ∀ r : Fin rs.crossCount, ∃! e : {e : V × V // e ∈ rs.crossEdge},
      ((e.1.2 = rs.target ∧ (tcTargetEdge B_tgt tc r).1 = B_tgt.root) ∨
        ∃ hne : e.1.2 ≠ rs.target, (tcTargetEdge B_tgt tc r).1 =
          (tgtParentVert ⟨e.1, e.2, hne⟩).1) := fun r ↦ by
    have hr := tcTargetEdge_fst_mem_tcNodes B_tgt tc r
    rcases (hmem_tcNodes (tcTargetEdge B_tgt tc r).1).mp hr with ⟨hroot, hR⟩ | ⟨e, he⟩
    · obtain ⟨u₀, hu₀, hu₀_uniq⟩ := rs.existsUnique_crossEdge_target_of_isCaseR hn hR
      refine ⟨⟨(u₀, rs.target), hu₀⟩, .inl ⟨rfl, hroot⟩, fun e' he' ↦ ?_⟩
      rcases he' with ⟨h2, _⟩ | ⟨_, he'⟩
      · exact Subtype.ext (Prod.ext (hu₀_uniq e'.1.1 (h2 ▸ e'.2)) h2)
      · exact (B_tgt.root_ne_of_isTreeNode (tgtParentVert _).2.1 (hroot ▸ he'.symm)).elim
    · refine ⟨⟨e.1, e.2.1⟩, .inr ⟨e.2.2, he.symm⟩, fun e' he' ↦ ?_⟩
      rcases he' with ⟨_, hroot⟩ | ⟨hne', he'⟩
      · exact (B_tgt.root_ne_of_isTreeNode (tgtParentVert e).2.1 (hroot ▸ he)).elim
      · have hinj := tgtParentVert_inj (Subtype.ext (he'.symm.trans he.symm))
        exact Subtype.ext (congrArg Subtype.val hinj : e'.1 = e.1)
  let crossOf (r : Fin rs.crossCount) : {e : V × V // e ∈ rs.crossEdge} :=
    Classical.choose (hex_crossOf r).exists
  have crossOf_spec : ∀ r : Fin rs.crossCount,
      ((crossOf r).1.2 = rs.target ∧ (tcTargetEdge B_tgt tc r).1 = B_tgt.root) ∨
      ∃ hne : (crossOf r).1.2 ≠ rs.target,
        (tcTargetEdge B_tgt tc r).1 = (tgtParentVert ⟨(crossOf r).1, (crossOf r).2, hne⟩).1 :=
    fun r ↦ Classical.choose_spec (hex_crossOf r).exists
  have crossOf_inj : Function.Injective crossOf := fun r₁ r₂ heq ↦ by
    apply tcTargetEdge_fst_inj B_tgt tc
    dsimp only
    rcases crossOf_spec r₁ with ⟨ht₁, hr₁⟩ | ⟨hn₁, hp₁⟩ <;>
      rcases crossOf_spec r₂ with ⟨ht₂, hr₂⟩ | ⟨hn₂, hp₂⟩
    · exact hr₁.trans hr₂.symm
    · exact (hn₂ (heq ▸ ht₁)).elim
    · exact (hn₁ (heq.symm ▸ ht₂)).elim
    · rw [hp₁, hp₂]
      exact congrArg (fun z ↦ (tgtParentVert z).1)
        (Subtype.ext (congrArg Subtype.val heq : (crossOf r₁).1 = (crossOf r₂).1))
  have hcross_bij : Function.Bijective crossOf :=
    (Fintype.bijective_iff_injective_and_card crossOf).mpr
      ⟨crossOf_inj, by rw [Fintype.card_fin, RootSplit.crossCount_def, Fintype.card_subtype]⟩
  let crossEquivFin : {e : V × V // e ∈ rs.crossEdge} ≃ Fin rs.crossCount :=
    (Equiv.ofBijective crossOf hcross_bij).symm
  have crossOf_crossEquivFin : ∀ e, crossOf (crossEquivFin e) = e :=
    (Equiv.ofBijective crossOf hcross_bij).right_inv
  have crossEquivFin_crossOf : ∀ r, crossEquivFin (crossOf r) = r :=
    (Equiv.ofBijective crossOf hcross_bij).left_inv
  have tcTargetEdge_snd_map : ∀ r : Fin rs.crossCount,
      (tcTargetEdge B_tgt tc r).2 =
        ψ_tgt ⟨some (crossChild (crossOf r)), crossChild_not_supp (crossOf r)⟩ := fun r ↦ by
    rw [tcTargetEdge_snd_eq]
    rcases crossOf_spec r with ⟨ht, hroot⟩ | ⟨hne, hp⟩
    · rw [hroot, tcTargetChild_root]; symm; apply rootChild_eq
      have hadj : (rs.tgtNetwork hTC hn).digraph.Adj (rs.tgtNetwork hTC hn).root
          ⟨some (crossChild (crossOf r)), crossChild_not_supp (crossOf r)⟩ := by
        rw [RootSplit.tgtNetwork_digraph, RootSplit.tgtNetwork_root, suppressDigraph_adj_iff]
        refine ⟨some ⟨(crossOf r).1.2, (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩,
          (RootSplit.PTgtDigraph_adj_none_some rs _).mpr ht, ?_⟩
        exact suppressChain.head ((RootSplit.tgtSupp_some rs _).mpr
            ⟨rs.isReticNode_of_mem_crossEdge (crossOf r).2,
              (crossOf r).1.1, (crossOf r).2⟩)
          ((RootSplit.PTgtDigraph_adj_some_some rs _ _).mpr (crossChild_spec (crossOf r)).1)
          (suppressChain_refl _ _ _)
      have hadjB := (ψ_tgt.map_adj_iff _ _).mpr hadj
      rwa [relabel_digraph, ψ_tgt.map_root, relabel_root] at hadjB
    · rw [hp]; exact tc_child_tgtParentVert ⟨(crossOf r).1, (crossOf r).2, hne⟩
  -- Step 4: Construct `b : BucketPartition (TreeEdges B_src) rs.crossCount` via `suppChainList`.
  have src_of_supp : ∀ x : V, ∀ hx : x ∈ rs.srcSet, rs.srcSupp (some ⟨x, hx⟩) →
      ∃! r : Fin rs.crossCount, (crossOf r).1.1 = x := fun x hx hsup ↦ by
    obtain ⟨ht, v, hv⟩ := (RootSplit.srcSupp_some rs ⟨x, hx⟩).mp hsup
    have hnf : ¬ N.IsFreeNode x := fun hf ↦
      (isFreeNode_iff.mp hf).2 v (RootSplit.mem_crossEdge_iff.mp hv).1
        (rs.isReticNode_of_mem_crossEdge hv)
    obtain ⟨r₀, _, hr₀⟩ := N.existsUnique_reticChild_of_isTreeNode_not_isFree hTC ht hnf
    refine ⟨crossEquivFin ⟨(x, v), hv⟩, by dsimp only; rw [crossOf_crossEquivFin],
      fun r' hr' ↦ ?_⟩
    have hv_eq : (crossOf r').1.2 = v :=
      (hr₀ _ ⟨hr' ▸ (RootSplit.mem_crossEdge_iff.mp (crossOf r').2).1,
        rs.isReticNode_of_mem_crossEdge (crossOf r').2⟩).trans
        (hr₀ v ⟨(RootSplit.mem_crossEdge_iff.mp hv).1,
          rs.isReticNode_of_mem_crossEdge hv⟩).symm
    have he_eq : crossOf r' = ⟨(x, v), hv⟩ := Subtype.ext (Prod.ext hr' hv_eq)
    rw [← he_eq, crossEquivFin_crossOf]
  let srcFin (x : V) (hx : x ∈ rs.srcSet) (hsup : rs.srcSupp (some ⟨x, hx⟩)) :
      Fin rs.crossCount :=
    Classical.choose (src_of_supp x hx hsup).exists
  have srcFin_spec : ∀ (x : V) (hx : x ∈ rs.srcSet) (hsup : rs.srcSupp (some ⟨x, hx⟩)),
      (crossOf (srcFin x hx hsup)).1.1 = x :=
    fun x hx hsup ↦ Classical.choose_spec (src_of_supp x hx hsup).exists
  have srcFin_crossOf : ∀ (r : Fin rs.crossCount) (hx : (crossOf r).1.1 ∈ rs.srcSet)
      (hsup : rs.srcSupp (some ⟨(crossOf r).1.1, hx⟩)), srcFin _ hx hsup = r :=
    fun r hx hsup ↦ (src_of_supp _ hx hsup).unique (srcFin_spec _ hx hsup) rfl
  let srcChainMap (z : Option {v : V // v ∈ rs.srcSet}) (hz : rs.srcSupp z) : Fin rs.crossCount :=
    match z, hz with
    | none, hz => False.elim (RootSplit.srcSupp_none rs hz)
    | some x, hz => srcFin x.1 x.2 hz
  have srcChainMap_inj : ∀ {z₁ z₂} (h₁ : rs.srcSupp z₁) (h₂ : rs.srcSupp z₂),
      srcChainMap z₁ h₁ = srcChainMap z₂ h₂ → z₁ = z₂ := fun {z₁ z₂} h₁ h₂ heq ↦ by
    cases z₁ with | none => exact (RootSplit.srcSupp_none rs h₁).elim | some x₁ =>
    cases z₂ with | none => exact (RootSplit.srcSupp_none rs h₂).elim | some x₂ =>
    have h1 := srcFin_spec x₁.1 x₁.2 h₁
    have h2 := srcFin_spec x₂.1 x₂.2 h₂
    rw [show srcChainMap (some x₁) h₁ = srcFin x₁.1 x₁.2 h₁ from rfl,
      show srcChainMap (some x₂) h₂ = srcFin x₂.1 x₂.2 h₂ from rfl] at heq
    rw [heq] at h1; exact congrArg some (Subtype.ext (h1.symm.trans h2))
  let hdeg_src := fun z hz ↦ (rs.srcSupp_iff_deg hTC hn z).mp hz
  let edgeEntry (e : TreeEdges B_src) : Option {v : V // v ∈ rs.srcSet} :=
    let a := ψ_src.toDigraphIso.symm e.1.1
    let d := ψ_src.toDigraphIso.symm e.1.2
    have hadj : (rs.srcNetwork hTC hn).digraph.Adj a d := by
      rw [show a = ψ_src.toDigraphIso.symm e.1.1 from rfl,
        show d = ψ_src.toDigraphIso.symm e.1.2 from rfl,
        ψ_src.toDigraphIso.symm.map_rel_iff, relabel_digraph]
      exact (isTreeEdge_iff.mp e.2).1
    have hadj' : ∃ u : Option {v : V // v ∈ rs.srcSet}, rs.PSrcDigraph.Adj a.1 u ∧
        suppressExit rs.PSrcDigraph rs.srcSupp rs.PSrcDigraph_isAcyclic hdeg_src u = d := by
      rwa [RootSplit.srcNetwork_digraph,
        suppressDigraph_adj_iff_exit rs.PSrcDigraph_isAcyclic hdeg_src] at hadj
    Classical.choose hadj'
  have edgeEntry_spec : ∀ e : TreeEdges B_src,
      rs.PSrcDigraph.Adj (ψ_src.toDigraphIso.symm e.1.1).1 (edgeEntry e) ∧
      suppressExit rs.PSrcDigraph rs.srcSupp rs.PSrcDigraph_isAcyclic hdeg_src (edgeEntry e) =
        ψ_src.toDigraphIso.symm e.1.2 := fun e ↦
    Classical.choose_spec (by
      have hadj : (suppressDigraph rs.PSrcDigraph rs.srcSupp).Adj
          (ψ_src.toDigraphIso.symm e.1.1) (ψ_src.toDigraphIso.symm e.1.2) := by
        refine Eq.mp (congrArg (fun D : Digraph _ ↦ D.Adj _ _)
          (RootSplit.srcNetwork_digraph hTC hn rs)) ?_
        rw [ψ_src.toDigraphIso.symm.map_rel_iff, relabel_digraph]
        exact (isTreeEdge_iff.mp e.2).1
      rwa [suppressDigraph_adj_iff_exit rs.PSrcDigraph_isAcyclic hdeg_src] at hadj)
  let b : BucketPartition (TreeEdges B_src) rs.crossCount :=
    { buckets := fun e ↦
        (suppChainList rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src (edgeEntry e)).pmap
          (fun z hz ↦ srcChainMap z hz)
          (fun z hz ↦ ((mem_suppChainList_iff rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src).mp
            hz).1)
      nodup := fun e ↦ by
        refine (suppChainList_nodup rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src
          (edgeEntry e)).pmap ?_
        exact fun z₁ hz₁ z₂ hz₂ h ↦ srcChainMap_inj _ _ h
      disjoint := fun e₁ e₂ hne r hr₁ hr₂ ↦ by
        rw [List.mem_pmap] at hr₁ hr₂
        obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := hr₁; obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := hr₂
        have hz₁ := (mem_suppChainList_iff rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src).mp hz₁_mem
        have hz₂ := (mem_suppChainList_iff rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src).mp hz₂_mem
        obtain rfl : z₁ = z₂ := srcChainMap_inj _ _ (hz₁_eq.trans hz₂_eq.symm)
        have h_entry := supp_chain_entry_unique rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src
          hz₁.1 (ψ_src.toDigraphIso.symm e₁.1.1).2 (edgeEntry_spec e₁).1 hz₁.2
          (ψ_src.toDigraphIso.symm e₂.1.1).2 (edgeEntry_spec e₂).1 hz₂.2
        have h_exit : ψ_src.toDigraphIso.symm e₁.1.2 = ψ_src.toDigraphIso.symm e₂.1.2 := by
          rw [← (edgeEntry_spec e₁).2, ← (edgeEntry_spec e₂).2]
          exact (suppressExit_eq rs.PSrcDigraph_isAcyclic hdeg_src
              (suppressExit_spec rs.PSrcDigraph_isAcyclic hdeg_src z₁).1
              (hz₁.2.trans (suppressChain_suppressExit rs.PSrcDigraph_isAcyclic hdeg_src z₁))).trans
            (suppressExit_eq rs.PSrcDigraph_isAcyclic hdeg_src
              (suppressExit_spec rs.PSrcDigraph_isAcyclic hdeg_src z₁).1
              (hz₂.2.trans
                (suppressChain_suppressExit rs.PSrcDigraph_isAcyclic hdeg_src z₁))).symm
        have ha : e₁.1.1 = e₂.1.1 := ψ_src.toDigraphIso.symm.injective (Subtype.ext h_entry.1)
        have hd : e₁.1.2 = e₂.1.2 := ψ_src.toDigraphIso.symm.injective h_exit
        exact hne (Subtype.ext (Prod.ext ha hd))
      exists_mem := fun r ↦ by
        have hx_src : (crossOf r).1.1 ∈ rs.srcSet :=
          (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.1
        have hx_tn : N.IsTreeNode (crossOf r).1.1 := N.isTreeNode_of_adj_of_isReticNode hTC
          (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).1
          (rs.isReticNode_of_mem_crossEdge (crossOf r).2)
        have hsup : rs.srcSupp (some ⟨(crossOf r).1.1, hx_src⟩) :=
          (RootSplit.srcSupp_some rs _).mpr ⟨hx_tn, (crossOf r).1.2, (crossOf r).2⟩
        obtain ⟨a, u, hau, huz⟩ := existsUnique_src_entry N hTC hn rs _ hsup
        let d := suppressExit rs.PSrcDigraph rs.srcSupp rs.PSrcDigraph_isAcyclic hdeg_src u
        have hd_eq : d = suppressExit rs.PSrcDigraph rs.srcSupp rs.PSrcDigraph_isAcyclic hdeg_src
            (some ⟨(crossOf r).1.1, hx_src⟩) :=
          suppressExit_eq _ _ (suppressExit_spec _ _ _).1
            (huz.trans (suppressChain_suppressExit _ _ _))
        have had : (rs.srcNetwork hTC hn).digraph.Adj a d := by
          rw [RootSplit.srcNetwork_digraph,
            suppressDigraph_adj_iff_exit rs.PSrcDigraph_isAcyclic hdeg_src]
          exact ⟨u, hau, rfl⟩
        have hd_in : (rs.srcNetwork hTC hn).digraph.inDegree d = 1 := by
          rw [RootSplit.srcNetwork_digraph, hd_eq]
          exact suppressDigraph_inDegree_one_of_child_supp rs.PSrcDigraph_isAcyclic hdeg_src
            (rs.PSrcDigraph_hchild hTC hn) hsup
        have hd_nr : ¬ B_src.IsReticNode (ψ_src d) := fun hr ↦ by
          have hr' : (B_src.relabel e_src.symm).IsReticNode (ψ_src d) := by
            simpa [isReticNode_iff, relabel_digraph] using hr
          have := (isReticNode_iff.mp ((ψ_src.map_isReticNode_iff d).mp hr')).1; omega
        have hadB : B_src.digraph.Adj (ψ_src a) (ψ_src d) := by
          rw [← relabel_digraph B_src e_src.symm, ψ_src.map_adj_iff]; exact had
        let e : TreeEdges B_src := ⟨(ψ_src a, ψ_src d), isTreeEdge_iff.mpr ⟨hadB, hd_nr⟩⟩
        have ha_eq : ψ_src.toDigraphIso.symm e.1.1 = a := by
          dsimp only [e]; exact ψ_src.toDigraphIso.symm_apply_apply a
        have hd_eq' : ψ_src.toDigraphIso.symm e.1.2 = d := by
          dsimp only [e]; exact ψ_src.toDigraphIso.symm_apply_apply d
        have hed : edgeEntry e = u :=
          suppressExit_injOn_outNeighbors rs.PSrcDigraph_isAcyclic hdeg_src
            (rs.PSrcDigraph_hchild hTC hn) a.2 (ha_eq ▸ (edgeEntry_spec e).1) hau
            ((edgeEntry_spec e).2.trans hd_eq')
        refine ⟨e, List.mem_pmap.mpr ⟨some ⟨(crossOf r).1.1, hx_src⟩, hed ▸
          (mem_suppChainList_iff rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src).mpr ⟨hsup, huz⟩,
          srcFin_crossOf r hx_src hsup⟩⟩ }
  -- Step 5: Construct target-side suppressed index map `tgtFin` and source-side chain existence.
  have hex_edge : ∀ z : Option {v : V // v ∈ rs.srcSet}, rs.srcSupp z →
      ∃ e : TreeEdges B_src, suppressChain rs.PSrcDigraph rs.srcSupp (edgeEntry e) z := by
    intro z hz
    cases z with
    | none => exact (RootSplit.srcSupp_none rs hz).elim
    | some x =>
      let r := srcFin x.1 x.2 hz
      obtain ⟨e, he⟩ := b.exists_mem r
      rw [List.mem_pmap] at he; obtain ⟨w, hw_mem, hw_eq⟩ := he
      have hw := (mem_suppChainList_iff rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src).mp hw_mem
      have hweq : w = some x := srcChainMap_inj hw.1 hz hw_eq
      exact ⟨e, hweq ▸ hw.2⟩
  have tgt_of_supp : ∀ x : V, ∀ hx : x ∈ rs.tgtSet, rs.tgtSupp (some ⟨x, hx⟩) →
      ∃! r : Fin rs.crossCount, (crossOf r).1.2 = x := fun x hx hsup ↦ by
    obtain ⟨_, u, hu⟩ := (RootSplit.tgtSupp_some rs ⟨x, hx⟩).mp hsup
    refine ⟨crossEquivFin ⟨(u, x), hu⟩, by dsimp only; rw [crossOf_crossEquivFin],
      fun r' hr' ↦ ?_⟩
    have he_eq : crossOf r' = ⟨(u, x), hu⟩ :=
      Subtype.ext (Prod.ext (rs.eq_of_mem_crossEdge (hr' ▸ (crossOf r').2) hu) hr')
    rw [← he_eq, crossEquivFin_crossOf]
  let tgtFin (x : V) (hx : x ∈ rs.tgtSet) (hsup : rs.tgtSupp (some ⟨x, hx⟩)) :
      Fin rs.crossCount :=
    Classical.choose (tgt_of_supp x hx hsup).exists
  have tgtFin_spec : ∀ (x : V) (hx : x ∈ rs.tgtSet) (hsup : rs.tgtSupp (some ⟨x, hx⟩)),
      (crossOf (tgtFin x hx hsup)).1.2 = x :=
    fun x hx hsup ↦ Classical.choose_spec (tgt_of_supp x hx hsup).exists
  have tgtFin_crossOf : ∀ (r : Fin rs.crossCount) (hx : (crossOf r).1.2 ∈ rs.tgtSet)
      (hsup : rs.tgtSupp (some ⟨(crossOf r).1.2, hx⟩)), tgtFin _ hx hsup = r :=
    fun r hx hsup ↦ (tgt_of_supp _ hx hsup).unique (tgtFin_spec _ hx hsup) rfl
  -- Step 6: Vertex maps `mapSrc`, `mapTgt`, and the equivalence `eV : V ≃ MergeVert ...`.
  let mapSrc (z : Option {v : V // v ∈ rs.srcSet}) :
      MergeVert {x : V₁ // x ≠ B_src.root} {x : V₂ // x ≠ B_tgt.root} rs.crossCount :=
    match z with
    | none => .w
    | some v =>
      if hsup : rs.srcSupp (some v) then .subSrc (srcFin v.1 v.2 hsup)
      else .src ⟨ψ_src ⟨some v, hsup⟩, fun h ↦ by
        have h0 : ψ_src ⟨some v, hsup⟩ = (B_src.relabel e_src.symm).root :=
          h.trans (relabel_root _ _).symm
        rw [← ψ_src.map_root, RootSplit.srcNetwork_root] at h0
        cases congrArg Subtype.val (ψ_src.toDigraphIso.injective h0)⟩
  let mapTgt (z : Option {v : V // v ∈ rs.tgtSet}) :
      MergeVert {x : V₁ // x ≠ B_src.root} {x : V₂ // x ≠ B_tgt.root} rs.crossCount :=
    match z with
    | none => .w
    | some v =>
      if hsup : rs.tgtSupp (some v) then .subTgt (tgtFin v.1 v.2 hsup)
      else .tgt ⟨ψ_tgt ⟨some v, hsup⟩, fun h ↦ by
        have h0 : ψ_tgt ⟨some v, hsup⟩ = (B_tgt.relabel e_tgt.symm).root :=
          h.trans (relabel_root _ _).symm
        rw [← ψ_tgt.map_root, RootSplit.tgtNetwork_root] at h0
        cases congrArg Subtype.val (ψ_tgt.toDigraphIso.injective h0)⟩
  let bwdSrc : Option {v : V // v ∈ rs.srcSet} → V
    | none => rootChild N | some v => v.1
  let bwdTgt : Option {v : V // v ∈ rs.tgtSet} → V
    | none => rootChild N | some v => v.1
  let bwd : MergeVert {x : V₁ // x ≠ B_src.root} {x : V₂ // x ≠ B_tgt.root} rs.crossCount → V
    | .root => N.root | .w => rootChild N
    | .subSrc r => (crossOf r).1.1 | .subTgt r => (crossOf r).1.2
    | .src u =>
      match h : (ψ_src.toDigraphIso.symm u.1).1 with
      | none => False.elim (u.2 (by
          have h0 : ψ_src.toDigraphIso.symm u.1 = (rs.srcNetwork hTC hn).root := by
            rw [RootSplit.srcNetwork_root]; exact Subtype.ext h
          rw [ψ_src.toDigraphIso.symm_apply_eq.mp h0, ψ_src.coe_toDigraphIso, ψ_src.map_root,
            relabel_root]))
      | some v => v.1
    | .tgt v =>
      match h : (ψ_tgt.toDigraphIso.symm v.1).1 with
      | none => False.elim (v.2 (by
          have h0 : ψ_tgt.toDigraphIso.symm v.1 = (rs.tgtNetwork hTC hn).root := by
            rw [RootSplit.tgtNetwork_root]; exact Subtype.ext h
          rw [ψ_tgt.toDigraphIso.symm_apply_eq.mp h0, ψ_tgt.coe_toDigraphIso, ψ_tgt.map_root,
            relabel_root]))
      | some w => w.1
  let fwd (x : V) :
      MergeVert {x : V₁ // x ≠ B_src.root} {x : V₂ // x ≠ B_tgt.root} rs.crossCount :=
    if h1 : x = N.root then .root
    else if h2 : x = rootChild N then .w
    else if hsrc : x ∈ rs.srcSet then mapSrc (some ⟨x, hsrc⟩)
    else if htgt : x ∈ rs.tgtSet then mapTgt (some ⟨x, htgt⟩)
    else False.elim (by rcases rs.vertex_partition hn x with h | h | h | h <;> contradiction)
  have fwd_root : fwd N.root = .root := by dsimp only [fwd]; simp only [↓reduceDIte]
  have fwd_rootChild : fwd (rootChild N) = .w := by
    dsimp only [fwd]; simp only [rootChild_ne_root N, ↓reduceDIte]
  have fwd_src : ∀ {x : V} (hx : x ∈ rs.srcSet), fwd x = mapSrc (some ⟨x, hx⟩) :=
    fun {x} hx ↦ by
      have h1 : x ≠ N.root := fun h ↦ rs.root_notMem_srcSet (h ▸ hx)
      have h2 : x ≠ rootChild N := fun h ↦ rs.rootChild_notMem_srcSet (h ▸ hx)
      dsimp only [fwd]; simp only [h1, h2, hx, ↓reduceDIte]
  have fwd_tgt : ∀ {x : V} (hx : x ∈ rs.tgtSet), fwd x = mapTgt (some ⟨x, hx⟩) :=
    fun {x} hx ↦ by
      have h1 : x ≠ N.root := fun h ↦ rs.root_notMem_tgtSet (h ▸ hx)
      have h2 : x ≠ rootChild N := fun h ↦ rs.rootChild_notMem_tgtSet (h ▸ hx)
      have h3 : x ∉ rs.srcSet := fun h ↦ (RootSplit.mem_srcSet_iff.mp h).2 hx
      dsimp only [fwd]; simp only [h1, h2, h3, hx, ↓reduceDIte]
  have bwd_mapSrc : ∀ z, bwd (mapSrc z) = bwdSrc z := fun
    | none => rfl
    | some v => by
      dsimp only [mapSrc]; split_ifs with hsup
      · exact srcFin_spec v.1 v.2 hsup
      · dsimp only [bwd]
        have hu_eq : (ψ_src.toDigraphIso.symm (ψ_src ⟨some v, hsup⟩)).1 = some v :=
          congrArg (fun z : {z : Option {v : V // v ∈ rs.srcSet} // ¬ rs.srcSupp z} ↦ z.1)
            (ψ_src.toDigraphIso.symm_apply_apply ⟨some v, hsup⟩)
        split
        · next h => exact absurd (h.symm.trans hu_eq) (by simp)
        · next w h => exact congrArg Subtype.val (Option.some.inj (h.symm.trans hu_eq))
  have bwd_mapTgt : ∀ z, bwd (mapTgt z) = bwdTgt z := fun
    | none => rfl
    | some v => by
      dsimp only [mapTgt]; split_ifs with hsup
      · exact tgtFin_spec v.1 v.2 hsup
      · dsimp only [bwd]
        have hu_eq : (ψ_tgt.toDigraphIso.symm (ψ_tgt ⟨some v, hsup⟩)).1 = some v :=
          congrArg (fun z : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} ↦ z.1)
            (ψ_tgt.toDigraphIso.symm_apply_apply ⟨some v, hsup⟩)
        split
        · next h => exact absurd (h.symm.trans hu_eq) (by simp)
        · next w h => exact congrArg Subtype.val (Option.some.inj (h.symm.trans hu_eq))
  let eV : V ≃ MergeVert {x : V₁ // x ≠ B_src.root} {x : V₂ // x ≠ B_tgt.root} rs.crossCount :=
    { toFun := fwd, invFun := bwd
      left_inv := fun x ↦ by
        rcases rs.vertex_partition hn x with rfl | rfl | hx | hx
        · simp only [fwd_root]; rfl
        · simp only [fwd_rootChild]; rfl
        · rw [fwd_src hx, bwd_mapSrc (some ⟨x, hx⟩)]
        · rw [fwd_tgt hx, bwd_mapTgt (some ⟨x, hx⟩)]
      right_inv := fun m ↦ by
        cases m with
        | root => exact fwd_root
        | w => exact fwd_rootChild
        | subSrc r =>
          have hx_src : (crossOf r).1.1 ∈ rs.srcSet :=
            (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.1
          have hx_tn : N.IsTreeNode (crossOf r).1.1 := N.isTreeNode_of_adj_of_isReticNode hTC
            (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).1
            (rs.isReticNode_of_mem_crossEdge (crossOf r).2)
          have hsup : rs.srcSupp (some ⟨(crossOf r).1.1, hx_src⟩) :=
            (RootSplit.srcSupp_some rs _).mpr ⟨hx_tn, (crossOf r).1.2, (crossOf r).2⟩
          simp only [bwd, fwd_src hx_src, mapSrc, hsup, ↓reduceDIte, srcFin_crossOf]
        | subTgt r =>
          have hx_tgt : (crossOf r).1.2 ∈ rs.tgtSet :=
            (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2
          have hsup : rs.tgtSupp (some ⟨(crossOf r).1.2, hx_tgt⟩) :=
            (RootSplit.tgtSupp_some rs _).mpr
              ⟨rs.isReticNode_of_mem_crossEdge (crossOf r).2, (crossOf r).1.1, (crossOf r).2⟩
          simp only [bwd, fwd_tgt hx_tgt, mapTgt, hsup, ↓reduceDIte, tgtFin_crossOf]
        | src u =>
          dsimp only [bwd]
          split
          · next h => contradiction
          · next v h =>
            have hns : ¬ rs.srcSupp (some v) := by
              have := (ψ_src.toDigraphIso.symm u.1).2; rwa [h] at this
            have hu_eq : ψ_src ⟨some v, hns⟩ = u.1 := by
              have hsub : (⟨some v, hns⟩ : _) = ψ_src.toDigraphIso.symm u.1 := Subtype.ext h.symm
              rw [hsub, ← ψ_src.coe_toDigraphIso, ψ_src.toDigraphIso.apply_symm_apply]
            simp only [fwd_src v.2, mapSrc, hns, ↓reduceDIte, MergeVert.src.injEq, Subtype.ext_iff]
            exact hu_eq
        | tgt v =>
          dsimp only [bwd]
          split
          · next h => contradiction
          · next w h =>
            have hns : ¬ rs.tgtSupp (some w) := by
              have := (ψ_tgt.toDigraphIso.symm v.1).2; rwa [h] at this
            have hv_eq : ψ_tgt ⟨some w, hns⟩ = v.1 := by
              have hsub : (⟨some w, hns⟩ : _) = ψ_tgt.toDigraphIso.symm v.1 := Subtype.ext h.symm
              rw [hsub, ← ψ_tgt.coe_toDigraphIso, ψ_tgt.toDigraphIso.apply_symm_apply]
            simp only [fwd_tgt w.2, mapTgt, hns, ↓reduceDIte, MergeVert.tgt.injEq, Subtype.ext_iff]
            exact hv_eq }
  have mapSrc_inj : Function.Injective mapSrc := fun z₁ z₂ h ↦ by
    have hb := congrArg bwd h; rw [bwd_mapSrc z₁, bwd_mapSrc z₂] at hb
    cases z₁ <;> cases z₂
    · rfl
    · rename_i v; change rootChild N = v.1 at hb
      exact (rs.rootChild_notMem_srcSet (hb ▸ v.2)).elim
    · rename_i v; change v.1 = rootChild N at hb
      exact (rs.rootChild_notMem_srcSet (hb.symm ▸ v.2)).elim
    · exact congrArg some (Subtype.ext hb)
  have mapSrc_toMergeSrc : ∀ x : {z : Option {v : V // v ∈ rs.srcSet} // ¬ rs.srcSupp z},
      mapSrc x.1 = toMergeSrc B_src B_tgt rs.crossCount (ψ_src x) := by
    rintro ⟨z, hz⟩; cases z with
    | none =>
      have hrt : ψ_src ⟨none, hz⟩ = B_src.root := by
        rw [← RootSplit.srcNetwork_root hTC hn rs, ψ_src.map_root, relabel_root]
      rw [hrt, toMergeSrc_root]
    | some v =>
      have hne : ψ_src ⟨some v, hz⟩ ≠ B_src.root := fun h ↦ by
        have h0 : ψ_src ⟨some v, hz⟩ = (B_src.relabel e_src.symm).root :=
          h.trans (relabel_root _ _).symm
        rw [← ψ_src.map_root, RootSplit.srcNetwork_root] at h0
        cases congrArg Subtype.val (ψ_src.toDigraphIso.injective h0)
      rw [toMergeSrc_of_ne _ _ _ hne]; dsimp only [mapSrc]; simp only [hz, ↓reduceDIte]
  have bucket_map_subSrc : ∀ e : TreeEdges B_src,
      (b.buckets e).map .subSrc =
        (suppChainList rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src (edgeEntry e)).map mapSrc := by
    intro e; dsimp only [b]
    have hpmap : ∀ (l : List (Option {v : V // v ∈ rs.srcSet})) (hl : ∀ z ∈ l, rs.srcSupp z),
        (l.pmap (fun z hz ↦ srcChainMap z hz) hl).map MergeVert.subSrc = l.map mapSrc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons z zs ih =>
        intro hl
        rw [List.pmap_cons, List.map_cons, List.map_cons,
          ih (fun w hw ↦ hl w (List.mem_cons_of_mem z hw))]
        congr 1; have hz := hl z List.mem_cons_self
        cases z with
        | none => exact (RootSplit.srcSupp_none rs hz).elim
        | some v =>
          dsimp only [srcChainMap, mapSrc]; simp only [hz, ↓reduceDIte]
    exact hpmap _ _
  -- Step 7: Prove adjacency equivalence on source, target, and cross parts.
  have srcAdj_iff : ∀ x y : Option {v : V // v ∈ rs.srcSet}, y ≠ none →
      ((mergeInsertDigraph B_src B_tgt b tc).Adj (mapSrc x) (mapSrc y) ↔
        rs.PSrcDigraph.Adj x y) := by
    intro x y hy_ne
    have hto : ∀ e : TreeEdges B_src, InChain (toMergeSrc B_src B_tgt rs.crossCount e.1.1)
        (toMergeSrc B_src B_tgt rs.crossCount e.1.2) ((b.buckets e).map .subSrc)
        (mapSrc x) (mapSrc y) ↔
        (x = (ψ_src.toDigraphIso.symm e.1.1).1 ∧ y = edgeEntry e) ∨
          (rs.srcSupp x ∧ suppressChain rs.PSrcDigraph rs.srcSupp (edgeEntry e) x ∧
            rs.PSrcDigraph.Adj x y) := fun e ↦ by
      have ha1 : toMergeSrc B_src B_tgt rs.crossCount e.1.1 =
          mapSrc (ψ_src.toDigraphIso.symm e.1.1).1 := by
        rw [mapSrc_toMergeSrc, ← ψ_src.coe_toDigraphIso, ψ_src.toDigraphIso.apply_symm_apply]
      have hd1 : toMergeSrc B_src B_tgt rs.crossCount e.1.2 =
          mapSrc (suppressExit rs.PSrcDigraph rs.srcSupp rs.PSrcDigraph_isAcyclic hdeg_src
            (edgeEntry e)).1 := by
        rw [(edgeEntry_spec e).2, mapSrc_toMergeSrc, ← ψ_src.coe_toDigraphIso,
          ψ_src.toDigraphIso.apply_symm_apply]
      rw [ha1, hd1, bucket_map_subSrc e, InChain_map_iff mapSrc_inj]
      exact inChain_suppChainList_iff rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src _ _ _ _
    constructor
    · intro hadj
      refine mergeInsertDigraph_adj_elim B_src B_tgt b tc hadj
        (h1 := fun h1 _ ↦ by cases x with | none => cases h1 | some vx =>
          dsimp only [mapSrc] at h1; by_cases hx : rs.srcSupp (some vx) <;>
            simp only [hx, ↓reduceDIte] at h1 <;> cases h1)
        (h2 := fun u v _ hr h1 h2 ↦ by
          by_cases hx : rs.srcSupp x
          · cases x with | none => exact (RootSplit.srcSupp_none rs hx).elim | some vx =>
            dsimp only [mapSrc] at h1; simp only [hx, ↓reduceDIte] at h1
            rcases eq_or_ne u B_src.root with rfl | hu
            · simp at h1
            · simp at h1
          · by_cases hy : rs.srcSupp y
            · cases y with | none => exact (hy_ne rfl).elim | some vy =>
              dsimp only [mapSrc] at h2; simp only [hy, ↓reduceDIte] at h2
              rcases eq_or_ne v B_src.root with rfl | hv
              · simp at h2
              · simp at h2
            · let x' : {z // ¬ rs.srcSupp z} := ⟨x, hx⟩
              let y' : {z // ¬ rs.srcSupp z} := ⟨y, hy⟩
              have hx_eq : ψ_src x' = u := by
                have hm := mapSrc_toMergeSrc x'
                rw [← h1, toMergeSrc_inj] at hm; exact hm.symm
              have hy_eq : ψ_src y' = v := by
                have hm := mapSrc_toMergeSrc y'
                rw [← h2, toMergeSrc_inj] at hm; exact hm.symm
              have hr' : (rs.srcNetwork hTC hn).IsReticEdge x' y' := by
                have hret : (B_src.relabel e_src.symm).IsReticEdge (ψ_src x') (ψ_src y') := by
                  simpa [hx_eq, hy_eq, relabel_digraph, isReticEdge_iff, isReticNode_iff] using hr
                rw [isReticEdge_iff] at hret ⊢
                exact ⟨(ψ_src.map_adj_iff x' y').mp hret.1,
                  (ψ_src.map_isReticNode_iff y').mp hret.2⟩
              rw [isReticEdge_iff, isReticNode_iff, RootSplit.srcNetwork_digraph] at hr'
              exact eq_of_suppressDigraph_adj_inDegree_two rs.PSrcDigraph_isAcyclic hdeg_src
                (rs.PSrcDigraph_hchild hTC hn) hr'.1 hr'.2.1)
        (h3 := fun e _ he ↦ by
          rcases (hto e).mp he with ⟨rfl, rfl⟩ | ⟨_, _, hxy⟩
          · exact (edgeEntry_spec e).1
          · exact hxy)
        (h4 := fun r _ h2 ↦ by cases y with | none => exact (hy_ne rfl).elim | some vy =>
          dsimp only [mapSrc] at h2; by_cases hy : rs.srcSupp (some vy) <;>
            simp only [hy, ↓reduceDIte] at h2 <;> cases h2)
        (h5 := fun u v hv _ _ _ h2 ↦ by
          cases y with | none => exact (hy_ne rfl).elim | some vy =>
          dsimp only [mapSrc] at h2
          by_cases hy : rs.srcSupp (some vy)
          · simp only [hy, ↓reduceDIte] at h2
            rcases eq_or_ne v B_tgt.root with rfl | hv'
            · simp at h2
            · simp at h2
          · simp only [hy, ↓reduceDIte] at h2
            have hm : mapSrc (some vy) = toMergeSrc B_src B_tgt rs.crossCount
                (ψ_src ⟨some vy, hy⟩) := mapSrc_toMergeSrc ⟨some vy, hy⟩
            dsimp only [mapSrc] at hm; simp only [hy, ↓reduceDIte] at hm
            have h0 := (toMergeSrc_eq_toMergeTgt_iff B_src B_tgt rs.crossCount).mp
              (h2.trans hm).symm
            exact (hv h0.2).elim)
        (h6 := fun _ _ h2 ↦ by cases y with | none => exact (hy_ne rfl).elim | some vy =>
          dsimp only [mapSrc] at h2; by_cases hy : rs.srcSupp (some vy) <;>
            simp only [hy, ↓reduceDIte] at h2 <;> cases h2)
        (h7 := fun _ _ h1 _ ↦ by cases x with | none => cases h1 | some vx =>
          dsimp only [mapSrc] at h1; by_cases hx : rs.srcSupp (some vx) <;>
            simp only [hx, ↓reduceDIte] at h1 <;> cases h1)
    · intro hxy
      by_cases hx : rs.srcSupp x
      · obtain ⟨e, he⟩ := hex_edge x hx
        exact (mergeInsertDigraph_adj_def ..).mpr
          (.inr (.inr (.inl ⟨e, (hto e).mpr (.inr ⟨hx, he, hxy⟩)⟩)))
      · let x' : {z // ¬ rs.srcSupp z} := ⟨x, hx⟩
        let d := suppressExit rs.PSrcDigraph rs.srcSupp rs.PSrcDigraph_isAcyclic hdeg_src y
        have had : (rs.srcNetwork hTC hn).digraph.Adj x' d := by
          rw [RootSplit.srcNetwork_digraph,
            suppressDigraph_adj_iff_exit rs.PSrcDigraph_isAcyclic hdeg_src]
          exact ⟨y, hxy, rfl⟩
        by_cases hdr : (rs.srcNetwork hTC hn).IsReticNode d
        · have hy_ns : ¬ rs.srcSupp y := fun hys ↦ by
            have h1 := suppressDigraph_inDegree_one_of_child_supp rs.PSrcDigraph_isAcyclic hdeg_src
              (rs.PSrcDigraph_hchild hTC hn) hys
            have h2 := (isReticNode_iff.mp hdr).1
            rw [RootSplit.srcNetwork_digraph] at h2
            exact absurd (h1.symm.trans h2) (by decide)
          have hd_eq : d = ⟨y, hy_ns⟩ := suppressExit_eq _ _ hy_ns (suppressChain_refl _ _ _)
          have hrB : B_src.IsReticEdge (ψ_src x') (ψ_src d) := by
            have := isReticEdge_iff.mpr
              ⟨(ψ_src.map_adj_iff x' d).mpr had, (ψ_src.map_isReticNode_iff d).mpr hdr⟩
            simpa [relabel_digraph, isReticEdge_iff, isReticNode_iff] using this
          rw [mapSrc_toMergeSrc x', mapSrc_toMergeSrc ⟨y, hy_ns⟩]
          refine (mergeInsertDigraph_adj_def ..).mpr (.inr (.inl ⟨ψ_src x', ψ_src d, hrB, rfl, ?_⟩))
          exact congrArg (fun z ↦ toMergeSrc B_src B_tgt rs.crossCount (ψ_src z)) hd_eq.symm
        · have hadB : B_src.digraph.Adj (ψ_src x') (ψ_src d) := by
            rw [← relabel_digraph B_src e_src.symm, ψ_src.map_adj_iff]; exact had
          have hd_nr : ¬ B_src.IsReticNode (ψ_src d) := by
            simpa [relabel_digraph, isReticNode_iff] using (ψ_src.map_isReticNode_iff d).not.mpr hdr
          let e : TreeEdges B_src := ⟨(ψ_src x', ψ_src d), isTreeEdge_iff.mpr ⟨hadB, hd_nr⟩⟩
          have ha_eq : ψ_src.toDigraphIso.symm e.1.1 = x' := by
            dsimp only [e]; exact ψ_src.toDigraphIso.symm_apply_apply x'
          have hd_eq : ψ_src.toDigraphIso.symm e.1.2 = d := by
            dsimp only [e]; exact ψ_src.toDigraphIso.symm_apply_apply d
          have hey : edgeEntry e = y :=
            suppressExit_injOn_outNeighbors rs.PSrcDigraph_isAcyclic hdeg_src
              (rs.PSrcDigraph_hchild hTC hn) x'.2 (ha_eq ▸ (edgeEntry_spec e).1) hxy
              ((edgeEntry_spec e).2.trans hd_eq)
          exact (mergeInsertDigraph_adj_def ..).mpr
            (.inr (.inr (.inl ⟨e, (hto e).mpr (.inl ⟨congrArg Subtype.val ha_eq.symm, hey.symm⟩)⟩)))
  have tgtAdj_iff : ∀ x : Option {v : V // v ∈ rs.tgtSet}, ∀ w : {v : V // v ∈ rs.tgtSet},
      ((mergeInsertDigraph B_src B_tgt b tc).Adj (mapTgt x) (mapTgt (some w)) ↔
        rs.PTgtDigraph.Adj x (some w)) := by
    intro x w
    let hdeg_tgt := fun z hz ↦ (rs.tgtSupp_iff_deg hn z).mp hz
    have hψ_tgt_root : ψ_tgt ⟨none, RootSplit.tgtSupp_none rs⟩ = B_tgt.root := by
      rw [← RootSplit.tgtNetwork_root hTC hn rs, ψ_tgt.map_root, relabel_root]
    by_cases hx : rs.tgtSupp x <;> by_cases hy : rs.tgtSupp (some w)
    · cases x with | none => exact (RootSplit.tgtSupp_none rs hx).elim | some v =>
      dsimp only [mapTgt]
      simp only [hx, hy, ↓reduceDIte, mergeInsertDigraph_adj_subTgt_subTgt,
        RootSplit.PTgtDigraph_adj_some_some]
      exact iff_of_false not_false fun hvw ↦
        (not_isRetic_of_adj_retic N hTC ((RootSplit.tgtSupp_some rs v).mp hx).1 hvw)
          ((RootSplit.tgtSupp_some rs w).mp hy).1
    · cases x with | none => exact (RootSplit.tgtSupp_none rs hx).elim | some v =>
      let r₁ := tgtFin v.1 v.2 hx
      have hv_eq : v.1 = (crossOf r₁).1.2 := (tgtFin_spec v.1 v.2 hx).symm
      dsimp only [mapTgt]
      simp only [hx, hy, ↓reduceDIte, mergeInsertDigraph_adj_subTgt_tgt,
        tcTargetEdge_snd_map, RootSplit.PTgtDigraph_adj_some_some]
      refine ⟨fun heq ↦ ?_, fun hvw ↦ ?_⟩
      · have heq' := congrArg Subtype.val
          (Option.some.inj (congrArg Subtype.val (ψ_tgt.toDigraphIso.injective heq)))
        exact hv_eq ▸ heq' ▸ (crossChild_spec (crossOf r₁)).1
      · have hcw : w.1 = (crossChild (crossOf r₁)).1 := crossChild_eq_of_adj (crossOf r₁)
          (hv_eq ▸ hvw)
        exact congrArg ψ_tgt (Subtype.ext (congrArg some (Subtype.ext hcw.symm)))
    · let r₂ := tgtFin w.1 w.2 hy
      have hw_eq : w.1 = (crossOf r₂).1.2 := (tgtFin_spec w.1 w.2 hy).symm
      let x' : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} := ⟨x, hx⟩
      have hLHS : (mergeInsertDigraph B_src B_tgt b tc).Adj (mapTgt x) (.subTgt r₂) ↔
          (tcTargetEdge B_tgt tc r₂).1 = ψ_tgt x' := by
        cases x with
        | none =>
          dsimp only [mapTgt]; rw [show x' = ⟨none, RootSplit.tgtSupp_none rs⟩ from rfl,
            hψ_tgt_root]
          exact mergeInsertDigraph_adj_w_subTgt B_src B_tgt b tc r₂
        | some v =>
          dsimp only [mapTgt]; simp only [hx, ↓reduceDIte]
          exact mergeInsertDigraph_adj_tgt_subTgt B_src B_tgt b tc _ r₂
      have hsub : mapTgt (some w) = .subTgt r₂ := by
        dsimp only [mapTgt]; simp only [hy, ↓reduceDIte]; rfl
      rw [hsub, hLHS]
      rcases crossOf_spec r₂ with ⟨ht, hroot⟩ | ⟨hne, hp⟩
      · rw [hroot]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hx0 : x' = ⟨none, RootSplit.tgtSupp_none rs⟩ := ψ_tgt.toDigraphIso.injective
            (by simp_rw [ψ_tgt.coe_toDigraphIso]; rw [hψ_tgt_root]; exact h.symm)
          rw [show x = x'.1 from rfl, hx0]
          exact (RootSplit.PTgtDigraph_adj_none_some rs _).mpr (hw_eq.trans ht)
        · cases x with
          | none => exact hψ_tgt_root.symm
          | some v =>
            rw [RootSplit.PTgtDigraph_adj_some_some] at h
            rw [hw_eq, ht] at h
            exact (N.acyclic rs.target (TransGen.tail' (RootSplit.mem_tgtSet_iff.mp v.2) h)).elim
      · have hparent := crossTargetParent_exists N hTC hn rs (crossOf r₂).2 hne
        let p₀ : V := Classical.choose hparent
        have hp₀_tgt : p₀ ∈ rs.tgtSet := (Classical.choose_spec hparent).1
        have hp₀_adj : N.digraph.Adj p₀ (crossOf r₂).1.2 := (Classical.choose_spec hparent).2.1
        have hp₀_ns : ¬ rs.tgtSupp (some ⟨p₀, hp₀_tgt⟩) := (Classical.choose_spec hparent).2.2.1
        have hpv : (tgtParentVert ⟨(crossOf r₂).1, (crossOf r₂).2, hne⟩).1 =
            ψ_tgt ⟨some ⟨p₀, hp₀_tgt⟩, hp₀_ns⟩ := rfl
        rw [hp, hpv]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [show x = x'.1 from rfl, ← congrArg Subtype.val (ψ_tgt.toDigraphIso.injective h)]
          exact (RootSplit.PTgtDigraph_adj_some_some rs _ _).mpr (hw_eq ▸ hp₀_adj)
        · cases x with
          | none =>
            rw [RootSplit.PTgtDigraph_adj_none_some] at h
            exact (hne (hw_eq.symm.trans h)).elim
          | some v =>
            have hcr : ((crossOf r₂).1.1, (crossOf r₂).1.2) ∈ rs.crossEdge := (crossOf r₂).2
            have hin : rs.PTgtDigraph.inDegree (some w) = 1 :=
              rs.PTgtDigraph_inDegree_some_of_isRetic_cross
                ((RootSplit.tgtSupp_some rs w).mp hy).1 (hw_eq ▸ hcr)
            have hv_eq := Option.some.inj (eq_of_inDegree_eq_one' hin
              ((RootSplit.PTgtDigraph_adj_some_some rs ⟨p₀, hp₀_tgt⟩ w).mpr
                (hw_eq ▸ hp₀_adj)) h)
            exact congrArg ψ_tgt (Subtype.ext (congrArg some hv_eq))
    · let x' : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} := ⟨x, hx⟩
      let y' : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} := ⟨some w, hy⟩
      have hLHS : (mergeInsertDigraph B_src B_tgt b tc).Adj (mapTgt x) (mapTgt (some w)) ↔
          (B_tgt.relabel e_tgt.symm).digraph.Adj (ψ_tgt x') (ψ_tgt y') ∧
            ∀ r : Fin rs.crossCount, (ψ_tgt x', ψ_tgt y') ≠ tcTargetEdge B_tgt tc r := by
        have hy_ne : ψ_tgt y' ≠ B_tgt.root := fun h ↦ by
          cases congrArg Subtype.val (ψ_tgt.toDigraphIso.injective (h.trans hψ_tgt_root.symm))
        have hm_y' : mapTgt (some w) = .tgt ⟨ψ_tgt y', hy_ne⟩ := by
          dsimp only [mapTgt, y']; simp only [hy, ↓reduceDIte]
        rw [hm_y']; cases x with
        | none =>
          dsimp only [mapTgt]
          rw [show x' = ⟨none, RootSplit.tgtSupp_none rs⟩ from rfl,
            mergeInsertDigraph_adj_w_tgt, relabel_digraph, hψ_tgt_root, adj_root_iff]
          refine and_congr_right fun hrc ↦ ⟨fun h r heq ↦ h r (congrArg Prod.fst heq).symm,
            fun h r hfst ↦ h r (Prod.ext hfst.symm ?_)⟩
          dsimp only at hrc
          rw [hrc, tcTargetEdge_snd_eq, hfst, tcTargetChild_root]
        | some v =>
          dsimp only [mapTgt]; simp only [hx, ↓reduceDIte]
          simp only [mergeInsertDigraph_adj_tgt_tgt, relabel_digraph]; rfl
      rw [hLHS, ψ_tgt.map_adj_iff, RootSplit.tgtNetwork_digraph,
        suppressDigraph_adj_iff_exit rs.PTgtDigraph_isAcyclic hdeg_tgt]
      have hcross_eq : ∀ r : Fin rs.crossCount,
          (ψ_tgt x', ψ_tgt y') = tcTargetEdge B_tgt tc r ↔
            rs.PTgtDigraph.Adj x (some ⟨(crossOf r).1.2,
              (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩) ∧
            suppressExit rs.PTgtDigraph rs.tgtSupp rs.PTgtDigraph_isAcyclic hdeg_tgt
              (some ⟨(crossOf r).1.2,
                (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩) = y' := fun r ↦ by
        let zr : Option {v : V // v ∈ rs.tgtSet} :=
          some ⟨(crossOf r).1.2, (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩
        have hzr_sup : rs.tgtSupp zr := (RootSplit.tgtSupp_some rs _).mpr
          ⟨rs.isReticNode_of_mem_crossEdge (crossOf r).2, (crossOf r).1.1, (crossOf r).2⟩
        have h1 : ψ_tgt x' = (tcTargetEdge B_tgt tc r).1 ↔ rs.PTgtDigraph.Adj x zr := by
          have hz_eq : (mergeInsertDigraph B_src B_tgt b tc).Adj (mapTgt x) (.subTgt r) ↔
              (tcTargetEdge B_tgt tc r).1 = ψ_tgt x' := by
            cases x with
            | none =>
              dsimp only [mapTgt]; rw [show x' = ⟨none, RootSplit.tgtSupp_none rs⟩ from rfl,
                hψ_tgt_root]
              exact mergeInsertDigraph_adj_w_subTgt B_src B_tgt b tc r
            | some v =>
              dsimp only [mapTgt]; simp only [hx, ↓reduceDIte]
              exact mergeInsertDigraph_adj_tgt_subTgt B_src B_tgt b tc _ r
          have hzr_map : mapTgt zr = .subTgt r := by
            dsimp only [mapTgt, zr]
            split_ifs with h'
            · exact congrArg MergeVert.subTgt (tgtFin_crossOf r _ h')
            · exact (h' hzr_sup).elim
          have h2 : (mergeInsertDigraph B_src B_tgt b tc).Adj (mapTgt x) (mapTgt zr) ↔
              rs.PTgtDigraph.Adj x zr := by
            rw [hzr_map, hz_eq]
            rcases crossOf_spec r with ⟨ht, hroot⟩ | ⟨hne, hp⟩
            · rw [hroot]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · have hx0 : x' = ⟨none, RootSplit.tgtSupp_none rs⟩ := ψ_tgt.toDigraphIso.injective
                  (by simp_rw [ψ_tgt.coe_toDigraphIso]; rw [hψ_tgt_root]; exact h.symm)
                rw [show x = x'.1 from rfl, hx0]
                exact (RootSplit.PTgtDigraph_adj_none_some rs _).mpr ht
              · cases x with
                | none => exact hψ_tgt_root.symm
                | some v =>
                  rw [RootSplit.PTgtDigraph_adj_some_some] at h
                  exact (N.acyclic rs.target
                    (TransGen.tail' (RootSplit.mem_tgtSet_iff.mp v.2) (ht ▸ h))).elim
            · have hparent := crossTargetParent_exists N hTC hn rs (crossOf r).2 hne
              let p₀ : V := Classical.choose hparent
              have hp₀_tgt : p₀ ∈ rs.tgtSet := (Classical.choose_spec hparent).1
              have hp₀_adj : N.digraph.Adj p₀ (crossOf r).1.2 := (Classical.choose_spec hparent).2.1
              have hp₀_ns : ¬ rs.tgtSupp (some ⟨p₀, hp₀_tgt⟩) :=
                (Classical.choose_spec hparent).2.2.1
              rw [hp, show (tgtParentVert ⟨(crossOf r).1, (crossOf r).2, hne⟩).1 =
                ψ_tgt ⟨some ⟨p₀, hp₀_tgt⟩, hp₀_ns⟩ from rfl]
              refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rw [show x = x'.1 from rfl, ← congrArg Subtype.val (ψ_tgt.toDigraphIso.injective h)]
                exact (RootSplit.PTgtDigraph_adj_some_some rs _ _).mpr hp₀_adj
              · cases x with
                | none =>
                  rw [RootSplit.PTgtDigraph_adj_none_some] at h
                  exact (hne h).elim
                | some v =>
                  have hcr : ((crossOf r).1.1, (crossOf r).1.2) ∈ rs.crossEdge := (crossOf r).2
                  have hin := rs.PTgtDigraph_inDegree_some_of_isRetic_cross
                    (a := ⟨(crossOf r).1.2, (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩)
                    (rs.isReticNode_of_mem_crossEdge (crossOf r).2) hcr
                  have hv_eq := Option.some.inj (eq_of_inDegree_eq_one' hin
                    ((RootSplit.PTgtDigraph_adj_some_some rs ⟨p₀, hp₀_tgt⟩
                      ⟨(crossOf r).1.2, (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩).mpr
                      hp₀_adj)
                    h)
                  exact congrArg ψ_tgt (Subtype.ext (congrArg some hv_eq))
          exact eq_comm.trans (hz_eq.symm.trans (hzr_map ▸ h2))
        have h2 : ψ_tgt y' = (tcTargetEdge B_tgt tc r).2 ↔
            suppressExit rs.PTgtDigraph rs.tgtSupp rs.PTgtDigraph_isAcyclic hdeg_tgt zr = y' := by
          rw [tcTargetEdge_snd_map r]
          have heq_sub : suppressExit rs.PTgtDigraph rs.tgtSupp rs.PTgtDigraph_isAcyclic hdeg_tgt
              zr = ⟨some (crossChild (crossOf r)), crossChild_not_supp (crossOf r)⟩ := by
            refine suppressExit_eq _ _ (crossChild_not_supp (crossOf r)) ?_
            exact suppressChain.head hzr_sup
              ((RootSplit.PTgtDigraph_adj_some_some rs _ _).mpr (crossChild_spec (crossOf r)).1)
              (suppressChain_refl _ _ _)
          rw [heq_sub]
          exact ⟨fun h ↦ ψ_tgt.toDigraphIso.injective h.symm, fun h ↦ (congrArg ψ_tgt h).symm⟩
        rw [Prod.ext_iff, h1, h2]
      constructor
      · rintro ⟨⟨z, hxz, hzy⟩, hno⟩
        by_cases hzs : rs.tgtSupp z
        · cases z with | none => exact (RootSplit.tgtSupp_none rs hzs).elim | some vz =>
          let r := tgtFin vz.1 vz.2 hzs
          have hzr : some vz = some ⟨(crossOf r).1.2,
              (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩ :=
            congrArg some (Subtype.ext (tgtFin_spec vz.1 vz.2 hzs).symm)
          exact (hno r ((hcross_eq r).mpr ⟨hzr ▸ hxz, hzr ▸ hzy⟩)).elim
        · have hzw : some w = z := congrArg (fun p : {z // ¬ rs.tgtSupp z} ↦ p.1)
            (hzy.symm.trans (suppressExit_eq _ _ hzs (suppressChain_refl _ _ _)))
          exact hzw ▸ hxz
      · intro hxw
        refine ⟨⟨some w, hxw, suppressExit_eq _ _ hy (suppressChain_refl _ _ _)⟩, fun r hr ↦ ?_⟩
        obtain ⟨hxz, hzy⟩ := (hcross_eq r).mp hr
        have heq_exit : suppressExit rs.PTgtDigraph rs.tgtSupp rs.PTgtDigraph_isAcyclic hdeg_tgt
            (some w) = suppressExit rs.PTgtDigraph rs.tgtSupp rs.PTgtDigraph_isAcyclic hdeg_tgt
            (some ⟨(crossOf r).1.2, (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩) :=
          (suppressExit_eq _ _ hy (suppressChain_refl _ _ _)).trans hzy.symm
        have hzw := suppressExit_injOn_outNeighbors rs.PTgtDigraph_isAcyclic hdeg_tgt
          (rs.PTgtDigraph_hchild hTC) hx hxw hxz heq_exit
        exact hy (hzw ▸ (RootSplit.tgtSupp_some rs _).mpr
          ⟨rs.isReticNode_of_mem_crossEdge (crossOf r).2, (crossOf r).1.1, (crossOf r).2⟩)
  -- Step 8: Assemble `φ : N.Iso (mergeInsertNet B_src B_tgt eL b tc)`.
  have src_pre_eq : ∀ u : {x : V₁ // x ≠ B_src.root},
      ∃ v : {v : V // v ∈ rs.srcSet}, ¬ rs.srcSupp (some v) ∧ mapSrc (some v) = .src u := fun u ↦ by
    have hne_rt : ψ_src.toDigraphIso.symm u.1 ≠ (rs.srcNetwork hTC hn).root := fun h ↦ u.2 (by
      rw [ψ_src.toDigraphIso.symm_apply_eq.mp h, ψ_src.coe_toDigraphIso, ψ_src.map_root,
        relabel_root])
    cases hz : (ψ_src.toDigraphIso.symm u.1).1 with
    | none => exact (hne_rt (Subtype.ext (hz.trans
        (congrArg Subtype.val (RootSplit.srcNetwork_root hTC hn rs)).symm))).elim
    | some v =>
      have hns : ¬ rs.srcSupp (some v) := (ψ_src.toDigraphIso.symm u.1).2 |> (hz ▸ ·)
      refine ⟨v, hns, ?_⟩
      dsimp only [mapSrc]; simp only [hns, ↓reduceDIte, MergeVert.src.injEq, Subtype.ext_iff]
      rw [show (⟨some v, hns⟩ : {z // ¬ rs.srcSupp z}) = ψ_src.toDigraphIso.symm u.1 from
        Subtype.ext hz.symm, ← ψ_src.coe_toDigraphIso, ψ_src.toDigraphIso.apply_symm_apply]
  have subSrc_pre_eq : ∀ r : Fin rs.crossCount,
      ∃ v : {v : V // v ∈ rs.srcSet}, mapSrc (some v) = .subSrc r := fun r ↦ by
    have hx_src : (crossOf r).1.1 ∈ rs.srcSet := (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.1
    have hsup : rs.srcSupp (some ⟨(crossOf r).1.1, hx_src⟩) := (RootSplit.srcSupp_some rs _).mpr
      ⟨N.isTreeNode_of_adj_of_isReticNode hTC (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).1
        (rs.isReticNode_of_mem_crossEdge (crossOf r).2), (crossOf r).1.2, (crossOf r).2⟩
    exact ⟨⟨(crossOf r).1.1, hx_src⟩,
      by dsimp only [mapSrc]; simp only [hsup, ↓reduceDIte, srcFin_crossOf]⟩
  have tgt_pre_eq : ∀ v : {x : V₂ // x ≠ B_tgt.root},
      ∃ w : {v : V // v ∈ rs.tgtSet}, ¬ rs.tgtSupp (some w) ∧ mapTgt (some w) = .tgt v := fun v ↦ by
    have hne_rt : ψ_tgt.toDigraphIso.symm v.1 ≠ (rs.tgtNetwork hTC hn).root := fun h ↦ v.2 (by
      rw [ψ_tgt.toDigraphIso.symm_apply_eq.mp h, ψ_tgt.coe_toDigraphIso, ψ_tgt.map_root,
        relabel_root])
    cases hz : (ψ_tgt.toDigraphIso.symm v.1).1 with
    | none => exact (hne_rt (Subtype.ext (hz.trans
        (congrArg Subtype.val (RootSplit.tgtNetwork_root hTC hn rs)).symm))).elim
    | some w =>
      have hns : ¬ rs.tgtSupp (some w) := (ψ_tgt.toDigraphIso.symm v.1).2 |> (hz ▸ ·)
      refine ⟨w, hns, ?_⟩
      dsimp only [mapTgt]; simp only [hns, ↓reduceDIte, MergeVert.tgt.injEq, Subtype.ext_iff]
      rw [show (⟨some w, hns⟩ : {z // ¬ rs.tgtSupp z}) = ψ_tgt.toDigraphIso.symm v.1 from
        Subtype.ext hz.symm, ← ψ_tgt.coe_toDigraphIso, ψ_tgt.toDigraphIso.apply_symm_apply]
  have subTgt_pre_eq : ∀ r : Fin rs.crossCount,
      ∃ w : {v : V // v ∈ rs.tgtSet}, mapTgt (some w) = .subTgt r := fun r ↦ by
    have hx_tgt : (crossOf r).1.2 ∈ rs.tgtSet := (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2
    have hsup : rs.tgtSupp (some ⟨(crossOf r).1.2, hx_tgt⟩) := (RootSplit.tgtSupp_some rs _).mpr
      ⟨rs.isReticNode_of_mem_crossEdge (crossOf r).2, (crossOf r).1.1, (crossOf r).2⟩
    exact ⟨⟨(crossOf r).1.2, hx_tgt⟩,
      by dsimp only [mapTgt]; simp only [hsup, ↓reduceDIte, tgtFin_crossOf]⟩
  have bwdSrc_adj_iff : ∀ (x : Option {v : V // v ∈ rs.srcSet}) (w : {v : V // v ∈ rs.srcSet}),
      N.digraph.Adj (bwdSrc x) (bwdSrc (some w)) ↔ rs.PSrcDigraph.Adj x (some w) := fun x w ↦ by
    cases x with
    | none =>
      rw [RootSplit.PSrcDigraph_adj_none_some]; dsimp only [bwdSrc]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rs.adj_source⟩
      rcases rs.child_rootChild_eq_target_or_source hn h with ht | hs
      · exact ((RootSplit.mem_srcSet_iff.mp w.2).2 (ht ▸ rs.target_mem_tgtSet)).elim
      · exact hs
    | some _ => exact (RootSplit.PSrcDigraph_adj_some_some rs _ _).symm
  have bwdTgt_adj_iff : ∀ (x : Option {v : V // v ∈ rs.tgtSet}) (w : {v : V // v ∈ rs.tgtSet}),
      N.digraph.Adj (bwdTgt x) (bwdTgt (some w)) ↔ rs.PTgtDigraph.Adj x (some w) := fun x w ↦ by
    cases x with
    | none =>
      rw [RootSplit.PTgtDigraph_adj_none_some]; dsimp only [bwdTgt]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rs.adj_target⟩
      rcases rs.child_rootChild_eq_target_or_source hn h with ht | hs
      · exact ht
      · exact (rs.source_notMem_tgtSet (hs ▸ w.2)).elim
    | some _ => exact (RootSplit.PTgtDigraph_adj_some_some rs _ _).symm
  have map_tgt_src_false : ∀ (a c : MergeVert {x : V₁ // x ≠ B_src.root}
      {x : V₂ // x ≠ B_tgt.root} rs.crossCount),
      bwd a ∈ rs.tgtSet → bwd c ∈ rs.srcSet →
      ¬ (mergeInsertDigraph B_src B_tgt b tc).Adj a c →
      ((mergeInsertDigraph B_src B_tgt b tc).Adj a c ↔ N.digraph.Adj (bwd a) (bwd c)) :=
    fun _ _ ha hc hno ↦ iff_of_false hno fun hadj ↦ rs.not_adj_tgt_src ha hc hadj
  have hleaf : ∀ a : L,
      fwd (N.leafOf a) = (mergeInsertNet B_src B_tgt eL b tc).leafOf a := fun a ↦ by
    cases ha : eL.symm a with
    | inl a₁ =>
      let a₀ : {b : L // N.leafOf b ∈ rs.srcSet} := e_src.symm a₁
      have ha₀ : a₀.1 = a := by
        calc a₀.1 = eL (.inl (e_src a₀)) := (heL_src a₀).symm
          _ = eL (.inl a₁) := by simp [a₀]
          _ = a := by rw [← ha, eL.apply_symm_apply]
      have ha_src : N.leafOf a ∈ rs.srcSet := ha₀ ▸ a₀.2
      have ha_ns : ¬ rs.srcSupp (some ⟨N.leafOf a, ha_src⟩) :=
        rs.not_srcSupp_leafOf ⟨a, ha_src⟩
      rw [fwd_src ha_src]
      conv_rhs => rw [← eL.apply_symm_apply a, ha, mergeInsertNet_leafOf_inl]
      dsimp only [mapSrc]; simp only [ha_ns, ↓reduceDIte]
      simp only [MergeVert.src.injEq, Subtype.ext_iff]
      have hleaf' : (⟨some ⟨N.leafOf a, ha_src⟩, ha_ns⟩ :
          {z // ¬ rs.srcSupp z}) = (rs.srcNetwork hTC hn).leafOf ⟨a, ha_src⟩ := by
        rw [RootSplit.srcNetwork_leafOf]
      rw [hleaf', ← ψ_src.coe_toDigraphIso, ψ_src.map_leafOf, relabel_leafOf, Equiv.symm_symm]
      rw [show (⟨a, ha_src⟩ : {b : L // N.leafOf b ∈ rs.srcSet}) = a₀ from Subtype.ext ha₀.symm]
      simp [a₀]
    | inr a₂ =>
      let a₀ : {b : L // N.leafOf b ∈ rs.tgtSet} := e_tgt.symm a₂
      have ha₀ : a₀.1 = a := by
        calc a₀.1 = eL (.inr (e_tgt a₀)) := (heL_tgt a₀).symm
          _ = eL (.inr a₂) := by simp [a₀]
          _ = a := by rw [← ha, eL.apply_symm_apply]
      have ha_tgt : N.leafOf a ∈ rs.tgtSet := ha₀ ▸ a₀.2
      have ha_ns : ¬ rs.tgtSupp (some ⟨N.leafOf a, ha_tgt⟩) :=
        rs.not_tgtSupp_leafOf ⟨a, ha_tgt⟩
      rw [fwd_tgt ha_tgt]
      conv_rhs => rw [← eL.apply_symm_apply a, ha, mergeInsertNet_leafOf_inr]
      dsimp only [mapTgt]; simp only [ha_ns, ↓reduceDIte]
      simp only [MergeVert.tgt.injEq, Subtype.ext_iff]
      have hleaf' : (⟨some ⟨N.leafOf a, ha_tgt⟩, ha_ns⟩ :
          {z // ¬ rs.tgtSupp z}) = (rs.tgtNetwork hTC hn).leafOf ⟨a, ha_tgt⟩ := by
        rw [RootSplit.tgtNetwork_leafOf]
      rw [hleaf', ← ψ_tgt.coe_toDigraphIso, ψ_tgt.map_leafOf, relabel_leafOf, Equiv.symm_symm]
      rw [show (⟨a, ha_tgt⟩ : {b : L // N.leafOf b ∈ rs.tgtSet}) = a₀ from Subtype.ext ha₀.symm]
      simp [a₀]
  have bwd_mem_src : ∀ u : {x : V₁ // x ≠ B_src.root}, bwd (.src u) ∈ rs.srcSet := fun u ↦ by
    obtain ⟨vx, _, hvx⟩ := src_pre_eq u
    have h := bwd_mapSrc (some vx); rw [← hvx, h]; exact vx.2
  have bwd_mem_tgt : ∀ v : {x : V₂ // x ≠ B_tgt.root}, bwd (.tgt v) ∈ rs.tgtSet := fun v ↦ by
    obtain ⟨wx, _, hwx⟩ := tgt_pre_eq v
    have h := bwd_mapTgt (some wx); rw [← hwx, h]; exact wx.2
  let eDG : Digraph.Iso N.digraph (mergeInsertNet B_src B_tgt eL b tc).digraph :=
    { toEquiv := eV,
      map_rel_iff' := fun {x y} ↦ by
        obtain ⟨a, rfl⟩ := eV.symm.surjective x; obtain ⟨c, rfl⟩ := eV.symm.surjective y
        simp only [Equiv.apply_symm_apply, mergeInsertNet_digraph]
        change (mergeInsertDigraph B_src B_tgt b tc).Adj a c ↔ N.digraph.Adj (bwd a) (bwd c)
        have hlr : ∀ z, ¬ (mergeInsertDigraph B_src B_tgt b tc).Adj z .root := by simp
        cases a with
        | root =>
          rw [mergeInsertDigraph_adj_root, adj_root_iff]
          exact ⟨fun hc ↦ by rw [hc], fun hb ↦ eV.symm.injective (show bwd c = bwd .w from hb)⟩
        | w =>
          cases c with
          | root => exact iff_of_false (hlr _) fun h ↦ ne_root_of_adj_src N h rfl
          | w => exact iff_of_false (by simp) (N.acyclic.isLoopless.not_adj_self _)
          | src u =>
            obtain ⟨vy, _, hvy⟩ := src_pre_eq u
            rw [show MergeVert.w = mapSrc none from rfl, ← hvy, bwd_mapSrc none,
              bwd_mapSrc (some vy), srcAdj_iff none (some vy) (by simp), ← bwdSrc_adj_iff none vy]
          | subSrc r =>
            obtain ⟨vy, hvy⟩ := subSrc_pre_eq r
            rw [show MergeVert.w = mapSrc none from rfl, ← hvy, bwd_mapSrc none,
              bwd_mapSrc (some vy), srcAdj_iff none (some vy) (by simp), ← bwdSrc_adj_iff none vy]
          | tgt v =>
            obtain ⟨wy, _, hwy⟩ := tgt_pre_eq v
            rw [show MergeVert.w = mapTgt none from rfl, ← hwy, bwd_mapTgt none,
              bwd_mapTgt (some wy), tgtAdj_iff none wy, ← bwdTgt_adj_iff none wy]
          | subTgt r =>
            obtain ⟨wy, hwy⟩ := subTgt_pre_eq r
            rw [show MergeVert.w = mapTgt none from rfl, ← hwy, bwd_mapTgt none,
              bwd_mapTgt (some wy), tgtAdj_iff none wy, ← bwdTgt_adj_iff none wy]
        | src u =>
          cases c with
          | root => exact iff_of_false (hlr _) fun h ↦ ne_root_of_adj_src N h rfl
          | w =>
            exact iff_of_false (by simp) fun h ↦
              rs.root_notMem_srcSet ((adj_rootChild_right_iff N).mp h ▸ bwd_mem_src u)
          | src v =>
            obtain ⟨vx, _, hvx⟩ := src_pre_eq u; obtain ⟨vy, _, hvy⟩ := src_pre_eq v
            rw [← hvx, ← hvy, bwd_mapSrc (some vx), bwd_mapSrc (some vy),
              srcAdj_iff (some vx) (some vy) (by simp), ← bwdSrc_adj_iff (some vx) vy]
          | subSrc r =>
            obtain ⟨vx, _, hvx⟩ := src_pre_eq u; obtain ⟨vy, hvy⟩ := subSrc_pre_eq r
            rw [← hvx, ← hvy, bwd_mapSrc (some vx), bwd_mapSrc (some vy),
              srcAdj_iff (some vx) (some vy) (by simp), ← bwdSrc_adj_iff (some vx) vy]
          | tgt v =>
            obtain ⟨vx, hvx_ns, hvx⟩ := src_pre_eq u; obtain ⟨wy, _, hwy⟩ := tgt_pre_eq v
            refine iff_of_false (by simp) fun hadj ↦ hvx_ns ?_
            rw [← hvx, ← hwy, bwd_mapSrc (some vx), bwd_mapTgt (some wy)] at hadj
            have hc : (vx.1, wy.1) ∈ rs.crossEdge :=
              RootSplit.mem_crossEdge_iff.mpr ⟨hadj, vx.2, wy.2⟩
            exact (RootSplit.srcSupp_some rs vx).mpr ⟨N.isTreeNode_of_adj_of_isReticNode hTC hadj
              (rs.isReticNode_of_mem_crossEdge hc), wy.1, hc⟩
          | subTgt r =>
            obtain ⟨vx, hvx_ns, hvx⟩ := src_pre_eq u
            refine iff_of_false (by simp) fun hadj ↦ hvx_ns ?_
            rw [← hvx, bwd_mapSrc (some vx)] at hadj; dsimp only [bwd, bwdSrc] at hadj
            have hc : (vx.1, (crossOf r).1.2) ∈ rs.crossEdge := RootSplit.mem_crossEdge_iff.mpr
              ⟨hadj, vx.2, (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2⟩
            exact (RootSplit.srcSupp_some rs vx).mpr ⟨N.isTreeNode_of_adj_of_isReticNode hTC hadj
              (rs.isReticNode_of_mem_crossEdge hc), (crossOf r).1.2, hc⟩
        | subSrc r =>
          cases c with
          | root => exact iff_of_false (hlr _) fun h ↦ ne_root_of_adj_src N h rfl
          | w =>
            exact iff_of_false (by simp) fun h ↦ rs.root_notMem_srcSet
              ((adj_rootChild_right_iff N).mp h ▸
                (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.1)
          | src v =>
            obtain ⟨vx, hvx⟩ := subSrc_pre_eq r; obtain ⟨vy, _, hvy⟩ := src_pre_eq v
            rw [← hvx, ← hvy, bwd_mapSrc (some vx), bwd_mapSrc (some vy),
              srcAdj_iff (some vx) (some vy) (by simp), ← bwdSrc_adj_iff (some vx) vy]
          | subSrc r₂ =>
            obtain ⟨vx, hvx⟩ := subSrc_pre_eq r; obtain ⟨vy, hvy⟩ := subSrc_pre_eq r₂
            rw [← hvx, ← hvy, bwd_mapSrc (some vx), bwd_mapSrc (some vy),
              srcAdj_iff (some vx) (some vy) (by simp), ← bwdSrc_adj_iff (some vx) vy]
          | tgt v =>
            obtain ⟨wy, hwy_ns, hwy⟩ := tgt_pre_eq v
            refine iff_of_false (by simp) fun hadj ↦ hwy_ns ?_
            rw [← hwy, bwd_mapTgt (some wy)] at hadj; dsimp only [bwd, bwdTgt] at hadj
            have hc : ((crossOf r).1.1, wy.1) ∈ rs.crossEdge := RootSplit.mem_crossEdge_iff.mpr
              ⟨hadj, (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.1, wy.2⟩
            exact (RootSplit.tgtSupp_some rs wy).mpr
              ⟨rs.isReticNode_of_mem_crossEdge hc, (crossOf r).1.1, hc⟩
          | subTgt r₂ =>
            rw [mergeInsertDigraph_adj_subSrc_subTgt]; dsimp only [bwd]
            refine ⟨fun h ↦ h ▸ (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).1, fun hadj ↦ ?_⟩
            have hc : ((crossOf r).1.1, (crossOf r₂).1.2) ∈ rs.crossEdge :=
              RootSplit.mem_crossEdge_iff.mpr ⟨hadj,
                (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.1,
                (RootSplit.mem_crossEdge_iff.mp (crossOf r₂).2).2.2⟩
            have hx_tn := N.isTreeNode_of_adj_of_isReticNode hTC
              (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).1
              (rs.isReticNode_of_mem_crossEdge (crossOf r).2)
            have hx_nf : ¬ N.IsFreeNode (crossOf r).1.1 := fun hf ↦ (isFreeNode_iff.mp hf).2 _
              (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).1
              (rs.isReticNode_of_mem_crossEdge (crossOf r).2)
            obtain ⟨r₀, _, hr₀⟩ :=
              N.existsUnique_reticChild_of_isTreeNode_not_isFree hTC hx_tn hx_nf
            have h2eq : (crossOf r).1.2 = (crossOf r₂).1.2 :=
              (hr₀ _ ⟨(RootSplit.mem_crossEdge_iff.mp (crossOf r).2).1,
                rs.isReticNode_of_mem_crossEdge (crossOf r).2⟩).trans
              (hr₀ _ ⟨hadj, rs.isReticNode_of_mem_crossEdge hc⟩).symm
            exact crossOf_inj (Subtype.ext (Prod.ext (rs.eq_of_mem_crossEdge (crossOf r).2
              (h2eq ▸ (crossOf r₂).2)) h2eq))
        | tgt u =>
          cases c with
          | root => exact iff_of_false (hlr _) fun h ↦ ne_root_of_adj_src N h rfl
          | w =>
            exact iff_of_false (by simp) fun h ↦
              rs.root_notMem_tgtSet ((adj_rootChild_right_iff N).mp h ▸ bwd_mem_tgt u)
          | src v =>
            exact map_tgt_src_false (.tgt u) (.src v) (bwd_mem_tgt u) (bwd_mem_src v) (by simp)
          | subSrc r =>
            exact map_tgt_src_false (.tgt u) (.subSrc r) (bwd_mem_tgt u)
              (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.1 (by simp)
          | tgt v =>
            obtain ⟨wx, _, hwx⟩ := tgt_pre_eq u; obtain ⟨wy, _, hwy⟩ := tgt_pre_eq v
            rw [← hwx, ← hwy, bwd_mapTgt (some wx), bwd_mapTgt (some wy),
              tgtAdj_iff (some wx) wy, ← bwdTgt_adj_iff (some wx) wy]
          | subTgt r =>
            obtain ⟨wx, _, hwx⟩ := tgt_pre_eq u; obtain ⟨wy, hwy⟩ := subTgt_pre_eq r
            rw [← hwx, ← hwy, bwd_mapTgt (some wx), bwd_mapTgt (some wy),
              tgtAdj_iff (some wx) wy, ← bwdTgt_adj_iff (some wx) wy]
        | subTgt r =>
          cases c with
          | root => exact iff_of_false (hlr _) fun h ↦ ne_root_of_adj_src N h rfl
          | w =>
            exact iff_of_false (by simp) fun h ↦ rs.root_notMem_tgtSet
              ((adj_rootChild_right_iff N).mp h ▸
                (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2)
          | src v =>
            exact map_tgt_src_false (.subTgt r) (.src v)
              (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2 (bwd_mem_src v) (by simp)
          | subSrc r₂ =>
            exact map_tgt_src_false (.subTgt r) (.subSrc r₂)
              (RootSplit.mem_crossEdge_iff.mp (crossOf r).2).2.2
              (RootSplit.mem_crossEdge_iff.mp (crossOf r₂).2).2.1 (by simp)
          | tgt v =>
            obtain ⟨wx, hwx⟩ := subTgt_pre_eq r; obtain ⟨wy, _, hwy⟩ := tgt_pre_eq v
            rw [← hwx, ← hwy, bwd_mapTgt (some wx), bwd_mapTgt (some wy),
              tgtAdj_iff (some wx) wy, ← bwdTgt_adj_iff (some wx) wy]
          | subTgt r₂ =>
            obtain ⟨wx, hwx⟩ := subTgt_pre_eq r; obtain ⟨wy, hwy⟩ := subTgt_pre_eq r₂
            rw [← hwx, ← hwy, bwd_mapTgt (some wx), bwd_mapTgt (some wy),
              tgtAdj_iff (some wx) wy, ← bwdTgt_adj_iff (some wx) wy] }
  let φ : N.Iso (mergeInsertNet B_src B_tgt eL b tc) := { toDigraphIso := eDG, map_leafOf := hleaf }
  have hφ : ∀ x, φ x = fwd x := fun _ ↦ rfl
  refine ⟨b, tc, φ, ?_, ?_⟩
  · rw [hφ, fwd_tgt rs.target_mem_tgtSet, mergeRootSplit_target, mergeTarget_def]
    split_ifs with h
    · let r := Classical.choose h
      have ht : (crossOf r).1.2 = rs.target := (crossOf_spec r).elim (fun h ↦ h.1) fun ⟨hne, hp⟩ ↦
        (B_tgt.root_ne_of_isTreeNode (tgtParentVert ⟨_, (crossOf r).2, hne⟩).2.1
          (hp.symm.trans (Classical.choose_spec h))).elim
      have hmem : ((crossOf r).1.1, rs.target) ∈ rs.crossEdge := by rw [← ht]; exact (crossOf r).2
      have hret : N.IsReticNode rs.target := by
        rw [← ht]; exact rs.isReticNode_of_mem_crossEdge (crossOf r).2
      have hsup : rs.tgtSupp (some ⟨rs.target, rs.target_mem_tgtSet⟩) :=
        (RootSplit.tgtSupp_some rs _).mpr ⟨hret, (crossOf r).1.1, hmem⟩
      simp only [mapTgt, hsup, ↓reduceDIte]
      exact congrArg MergeVert.subTgt ((tgt_of_supp rs.target rs.target_mem_tgtSet hsup).unique
        (tgtFin_spec rs.target rs.target_mem_tgtSet hsup) ht)
    · have hns : ¬ rs.tgtSupp (some ⟨rs.target, rs.target_mem_tgtSet⟩) := fun hsup ↦
        (crossOf_spec (tgtFin rs.target rs.target_mem_tgtSet hsup)).elim
          (fun ⟨_, hroot⟩ ↦ h ⟨_, hroot⟩)
          (fun ⟨hne, _⟩ ↦ hne (tgtFin_spec rs.target rs.target_mem_tgtSet hsup))
      simp only [mapTgt, hns, ↓reduceDIte, MergeVert.tgt.injEq, Subtype.ext_iff]
      have hadjB : (B_tgt.relabel e_tgt.symm).digraph.Adj B_tgt.root
          (ψ_tgt ⟨some ⟨rs.target, rs.target_mem_tgtSet⟩, hns⟩) := by
        rw [← relabel_root (N := B_tgt) (e := e_tgt.symm), ← ψ_tgt.map_root,
          ψ_tgt.map_adj_iff, RootSplit.tgtNetwork_digraph hTC hn rs,
          suppressDigraph_adj_iff, RootSplit.tgtNetwork_root]
        exact ⟨_, (RootSplit.PTgtDigraph_adj_none_some rs _).mpr rfl, suppressChain_refl _ _ _⟩
      rw [relabel_digraph] at hadjB
      exact rootChild_eq hadjB
  · rw [hφ, fwd_src rs.source_mem_srcSet, mergeRootSplit_source, mergeSource_def]
    have hrt_none : ψ_src.toDigraphIso.symm B_src.root = (rs.srcNetwork hTC hn).root :=
      ψ_src.toDigraphIso.symm_apply_eq.mpr
        (by rw [ψ_src.coe_toDigraphIso, ψ_src.map_root, relabel_root])
    have hrc_eq : ψ_src.toDigraphIso.symm (rootChild B_src) =
        suppressExit rs.PSrcDigraph rs.srcSupp rs.PSrcDigraph_isAcyclic hdeg_src
          (some ⟨rs.source, rs.source_mem_srcSet⟩) := by
      have hadj1 : (suppressDigraph rs.PSrcDigraph rs.srcSupp).Adj (rs.srcNetwork hTC hn).root
          (ψ_src.toDigraphIso.symm (rootChild B_src)) := by
        rw [← RootSplit.srcNetwork_digraph hTC hn rs, ← ψ_src.toDigraphIso.map_rel_iff,
          ψ_src.toDigraphIso.apply_symm_apply, ψ_src.coe_toDigraphIso, ψ_src.map_root,
          relabel_digraph, relabel_root]
        exact adj_rootChild B_src
      rw [RootSplit.srcNetwork_root,
        suppressDigraph_adj_iff_exit rs.PSrcDigraph_isAcyclic hdeg_src] at hadj1
      obtain ⟨u₁, hu₁, hu₁_eq⟩ := hadj1
      have hu_eq : u₁ = some ⟨rs.source, rs.source_mem_srcSet⟩ := by
        cases u₁ with
        | none => exact (RootSplit.PSrcDigraph_adj_none_none rs hu₁).elim
        | some v => exact congrArg some (Subtype.ext
            ((RootSplit.PSrcDigraph_adj_none_some rs v).mp hu₁))
      rw [← hu₁_eq, hu_eq]
    have he_src : edgeEntry (rootTreeEdge B_src) = some ⟨rs.source, rs.source_mem_srcSet⟩ := by
      have hspec := edgeEntry_spec (rootTreeEdge B_src)
      rw [rootTreeEdge_val, hrt_none, hrc_eq, RootSplit.srcNetwork_root] at hspec
      exact suppressExit_injOn_outNeighbors rs.PSrcDigraph_isAcyclic hdeg_src
        (rs.PSrcDigraph_hchild hTC hn) (RootSplit.srcSupp_none rs) hspec.1 (by simp) hspec.2
    cases hbk : b.buckets (rootTreeEdge B_src) with
    | nil =>
      dsimp only [b] at hbk; rw [he_src, List.pmap_eq_nil_iff] at hbk
      have hns : ¬ rs.srcSupp (some ⟨rs.source, rs.source_mem_srcSet⟩) := fun hsup ↦ by
        simp [suppChainList_of_supp rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src hsup] at hbk
      have hψ := (congrArg ψ_src.toDigraphIso
        (hrc_eq.trans (suppressExit_eq _ _ hns (suppressChain_refl _ _ _)))).symm
      rw [ψ_src.toDigraphIso.apply_symm_apply, ψ_src.coe_toDigraphIso] at hψ
      simp only [mapSrc, hns, ↓reduceDIte, MergeVert.src.injEq, Subtype.ext_iff]; exact hψ
    | cons r ms =>
      have hhd : (b.buckets (rootTreeEdge B_src)).head? = some r := by simp [hbk]
      simp only [b, he_src] at hhd
      have hsup : rs.srcSupp (some ⟨rs.source, rs.source_mem_srcSet⟩) := by_contra fun hns ↦ by
        simp [suppChainList_of_not_supp rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src hns] at hhd
      have hhead : ∀ (l : List _) (H : ∀ z ∈ l, rs.srcSupp z) (t),
          l = some ⟨rs.source, rs.source_mem_srcSet⟩ :: t →
          (l.pmap (fun z hz ↦ srcChainMap z hz) H).head? =
            some (srcChainMap (some ⟨rs.source, rs.source_mem_srcSet⟩) hsup) := by
        rintro _ H t rfl; rfl
      rw [hhead _ _ _ (suppChainList_of_supp rs.PSrcDigraph_isAcyclic rs.srcSupp hdeg_src hsup),
        Option.some.injEq] at hhd
      simp only [mapSrc, hsup, ↓reduceDIte]; exact congrArg MergeVert.subSrc hhd

end RootSplitBackward
end Papers.arxiv_2609_04979
