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

public import Papers.arxiv_2609_04979.NetworkIso
public import Papers.arxiv_2609_04979.Suppression

/-!
# Root Decomposition and Legal Root Splits

This module formalizes Section 3 of Yu and Zhang (`arXiv:2609.04979`) up to
Lemma `lem:legal` (a)--(e): root-child decomposition, `descendantSet` (`D(u)`), `RootSplit`
(unifying Case **T** and Case **R**), vertex partition and closedness of `tgtSet`, cross edges,
pre-networks `PTgtDigraph` and `PSrcDigraph` suppressed into `tgtNetwork` and `srcNetwork`,
reticulation count balance `i + j + c = k` and bounds on `crossCount`, and isomorphism transport.

## Main declarations

- `rootChild`, `isTreeNode_rootChild`, `existsUnique_two_children_rootChild`, `descendantSet`,
  `inducedSubnetwork`
- `RootSplit`, `RootSplit.isCaseT`, `RootSplit.isCaseR`, `RootSplit.card_eq_of_treeChild`,
  `RootSplit.tgtSet`, `RootSplit.srcSet`, `RootSplit.crossEdge`, `RootSplit.crossCount`
- `RootSplit.vertex_partition`, `RootSplit.mem_tgtSet_of_adj`,
  `RootSplit.isReticEdge_of_mem_crossEdge`
- `RootSplit.PTgtDigraph`, `RootSplit.PSrcDigraph`, `RootSplit.tgtSupp`, `RootSplit.srcSupp`,
  `RootSplit.tgtNetwork`, `RootSplit.srcNetwork`, `RootSplit.card_srcTaxa_add_tgtTaxa`
- `RootSplit.reticCount_src_add_tgt_add_cross`,
  `RootSplit.crossCount_le_freeTreeNodes_of_isCaseT`,
  `RootSplit.crossCount_le_freeNodes_of_isCaseR`
- `RootSplit.map`, `RootSplit.mapEquiv`, `RootSplit.tgtNetworkIso`, `RootSplit.srcNetworkIso`

## Source correspondence

- `PB_Proof.tex`, Section 3, Definition (Root split), and Lemma `lem:legal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation
open BinaryPhylogeneticNetwork (isLeaf_iff isTreeNode_iff isReticNode_iff isTreeChild_def
  isFreeNode_iff isReticEdge_iff reticCount_def freeTreeNodeCount_def freeNodeCount_def
  isSink_iff_isLeaf isSource_iff_eq_root relabel_digraph relabel_leafOf)

/-! ### 1. Root Child, Reachability `D(u)`, and `RootSplit` -/

section RootChild
variable {V L : Type*} [Fintype V] [Fintype L]

private lemma not_isRetic_of_isLeaf {N : BinaryPhylogeneticNetwork V L} {v : V}
    (h : N.IsLeaf v) (hr : N.IsReticNode v) : False := by
  have := isLeaf_iff.mp h; have := isReticNode_iff.mp hr; omega
private lemma not_isRetic_of_isTreeNode {N : BinaryPhylogeneticNetwork V L} {v : V}
    (h : N.IsTreeNode v) (hr : N.IsReticNode v) : False := by
  have := isTreeNode_iff.mp h; have := isReticNode_iff.mp hr; omega
private lemma not_isLeaf_of_isTreeNode {N : BinaryPhylogeneticNetwork V L} {v : V}
    (h : N.IsTreeNode v) (hl : N.IsLeaf v) : False := by
  have := isLeaf_iff.mp hl; have := isTreeNode_iff.mp h; omega

private theorem eq_of_outDegree_eq_one {D : Digraph V} {x y₁ y₂ : V}
    (hout : D.outDegree x = 1) (h₁ : D.Adj x y₁) (h₂ : D.Adj x y₂) : y₁ = y₂ := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout; obtain ⟨z, hz⟩ := hout
  have ha (y) (hy : D.Adj x y) : y = z :=
    Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  exact (ha y₁ h₁).trans (ha y₂ h₂).symm

private theorem eq_or_eq_of_inDegree_eq_two {D : Digraph V} {x₁ x₂ y v : V}
    (hind : D.inDegree v = 2) (h₁ : D.Adj x₁ v) (h₂ : D.Adj x₂ v) (hy : D.Adj y v)
    (hne : x₁ ≠ x₂) : y = x₁ ∨ y = x₂ := by
  classical
  by_contra hnot; push Not at hnot
  have hsub : ({y, x₁, x₂} : Finset V) ⊆ Finset.univ.filter (D.Adj · v) := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu ⊢; rcases hu with rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  have hdeg : (Finset.univ.filter (D.Adj · v)).card = D.inDegree v := by
    convert (Digraph.inDegree_eq_card_filter D v).symm
  rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hne] at hle; omega

/-- A binary phylogenetic network has a unique child of its root (`root_outDegree = 1`). -/
theorem existsUnique_rootChild (N : BinaryPhylogeneticNetwork V L) :
    ∃! w : V, N.digraph.Adj N.root w := by
  classical
  have hout := N.root_outDegree
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout; obtain ⟨w, hw⟩ := hout
  exact ⟨w, (Finset.mem_filter.mp (hw ▸ Finset.mem_singleton_self w)).2, fun w' hw' ↦
    Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩)⟩

/-- The unique child `w` of the root of `N`. -/
noncomputable def rootChild (N : BinaryPhylogeneticNetwork V L) : V :=
  Classical.choose (existsUnique_rootChild N).exists
theorem adj_rootChild (N : BinaryPhylogeneticNetwork V L) :
    N.digraph.Adj N.root (rootChild N) := Classical.choose_spec (existsUnique_rootChild N).exists
theorem rootChild_eq {N : BinaryPhylogeneticNetwork V L} {w : V} (hw : N.digraph.Adj N.root w) :
    w = rootChild N := (existsUnique_rootChild N).unique hw (adj_rootChild N)
@[simp] theorem adj_root_iff {N : BinaryPhylogeneticNetwork V L} {w : V} :
    N.digraph.Adj N.root w ↔ w = rootChild N := ⟨rootChild_eq, fun h ↦ h ▸ adj_rootChild N⟩
theorem rootChild_ne_root (N : BinaryPhylogeneticNetwork V L) : rootChild N ≠ N.root :=
  fun h ↦ N.acyclic.isLoopless.not_adj_self N.root (h ▸ adj_rootChild N)
theorem not_isReticNode_rootChild (N : BinaryPhylogeneticNetwork V L) :
    ¬ N.IsReticNode (rootChild N) := N.not_isReticNode_of_adj_root (adj_rootChild N)

/-- When `2 ≤ |L|`, the unique child of the root is a tree node. -/
theorem isTreeNode_rootChild {N : BinaryPhylogeneticNetwork V L} (hn : 2 ≤ Fintype.card L) :
    N.IsTreeNode (rootChild N) :=
  ((N.not_isReticNode_iff_of_adj (adj_rootChild N)).mp (not_isReticNode_rootChild N)).elim
    (fun hl ↦ by
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card L)
      have hreach (c : L) : N.leafOf c = rootChild N := by
        rcases reflTransGen_iff_eq_or_transGen.mp (N.reflTransGen_root (N.leafOf c)) with h | h
        · exact (N.root_ne_of_isLeaf (N.isLeaf_leafOf c) h).elim
        · obtain ⟨y, hry, hyc⟩ := TransGen.head'_iff.mp h; rw [adj_root_iff] at hry
          exact (isSink_iff_isLeaf.mpr hl).eq_of_reflTransGen (hry ▸ hyc)
      exact (hab (N.leafOf_injective ((hreach a).trans (hreach b).symm))).elim) id

/-- Every tree node has two distinct children exhausting its out-neighborhood. -/
theorem exists_two_children_of_isTreeNode {N : BinaryPhylogeneticNetwork V L} {u : V}
    (hu : N.IsTreeNode u) : ∃ x y : V, x ≠ y ∧ N.digraph.Adj u x ∧ N.digraph.Adj u y ∧
      ∀ z : V, N.digraph.Adj u z → z = x ∨ z = y := by
  classical
  have hout := (isTreeNode_iff.mp hu).2
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_two] at hout; obtain ⟨x, y, hxy, hs⟩ := hout
  exact ⟨x, y, hxy, (Finset.mem_filter.mp (hs ▸ Finset.mem_insert_self x {y})).2,
    (Finset.mem_filter.mp (hs ▸ Finset.mem_insert_of_mem (by simp))).2, fun z hz ↦ by
      have := hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this⟩

/-- A tree node with a given child `x` has a unique other child `y ≠ x`. -/
theorem existsUnique_other_child_of_isTreeNode {N : BinaryPhylogeneticNetwork V L} {u x : V}
    (hu : N.IsTreeNode u) (hux : N.digraph.Adj u x) : ∃! y : V, N.digraph.Adj u y ∧ y ≠ x := by
  obtain ⟨c₁, c₂, hne, hc₁, hc₂, hall⟩ := exists_two_children_of_isTreeNode hu
  rcases hall x hux with rfl | rfl
  · exact ⟨c₂, ⟨hc₂, hne.symm⟩, fun z ⟨hz, hzx⟩ ↦ (hall z hz).elim (fun h ↦ (hzx h).elim) id⟩
  · exact ⟨c₁, ⟨hc₁, hne⟩, fun z ⟨hz, hzx⟩ ↦ (hall z hz).elim id (fun h ↦ (hzx h).elim)⟩

/-- When `rootChild N` is a tree node, it has two distinct children exhausting its out-neighbors.
-/
theorem existsUnique_two_children_rootChild {N : BinaryPhylogeneticNetwork V L}
    (hrc : N.IsTreeNode (rootChild N)) :
    ∃ x y : V, x ≠ y ∧ N.digraph.Adj (rootChild N) x ∧ N.digraph.Adj (rootChild N) y ∧
      ∀ z : V, N.digraph.Adj (rootChild N) z → z = x ∨ z = y :=
  exists_two_children_of_isTreeNode hrc

private theorem not_isRetic_other_child_of_isTreeNode {N : BinaryPhylogeneticNetwork V L}
    (hTC : N.IsTreeChild) {u r b : V} (hu : N.IsTreeNode u) (hur : N.digraph.Adj u r)
    (hr : N.IsReticNode r) (hub : N.digraph.Adj u b) (hbr : b ≠ r) : ¬ N.IsReticNode b := by
  obtain ⟨c, huc, hc⟩ := (isTreeChild_def N).mp hTC u (not_isLeaf_of_isTreeNode hu)
  obtain ⟨_, _, hyu⟩ := existsUnique_other_child_of_isTreeNode hu hur
  exact ((hyu b ⟨hub, hbr⟩).trans (hyu c ⟨huc, fun h ↦ hc (h ▸ hr)⟩).symm) ▸ hc
end RootChild

section DescendantSet
variable {V L : Type*} [Fintype V] [Fintype L]

/-- The set `D(u)` of vertices reachable from `u` in zero or more directed steps. -/
def descendantSet (N : BinaryPhylogeneticNetwork V L) (u : V) : Set V :=
  {v | ReflTransGen N.digraph.Adj u v}
lemma descendantSet_def (N : BinaryPhylogeneticNetwork V L) (u : V) :
    descendantSet N u = {v | ReflTransGen N.digraph.Adj u v} := by rfl
@[simp, grind =] theorem mem_descendantSet_iff {N : BinaryPhylogeneticNetwork V L} {u v : V} :
    v ∈ descendantSet N u ↔ ReflTransGen N.digraph.Adj u v := by
  rw [descendantSet_def, Set.mem_ofPred_eq]
theorem mem_descendantSet_self (N : BinaryPhylogeneticNetwork V L) (u : V) :
    u ∈ descendantSet N u := mem_descendantSet_iff.mpr .refl
theorem mem_descendantSet_of_adj {N : BinaryPhylogeneticNetwork V L} {u v w : V}
    (hv : v ∈ descendantSet N u) (hvw : N.digraph.Adj v w) : w ∈ descendantSet N u :=
  mem_descendantSet_iff.mpr ((mem_descendantSet_iff.mp hv).tail hvw)

/-- Subnetwork `N_S` induced by a subset `S : Set V` of vertices. -/
def inducedSubnetwork (N : BinaryPhylogeneticNetwork V L) (S : Set V) :
    Digraph {v : V // v ∈ S} := N.digraph.induce S
lemma inducedSubnetwork_def (N : BinaryPhylogeneticNetwork V L) (S : Set V) :
    inducedSubnetwork N S = N.digraph.induce S := by rfl
@[simp, grind =] theorem inducedSubnetwork_adj {N : BinaryPhylogeneticNetwork V L} {S : Set V}
    {a b : {v : V // v ∈ S}} : (inducedSubnetwork N S).Adj a b ↔ N.digraph.Adj a.1 b.1 := by
  rw [inducedSubnetwork_def, Digraph.induce_adj]
end DescendantSet

/-- A root split of `N` chooses an ordered pair `(target, source)` of distinct children of
`rootChild N` such that `source` is not a reticulation node. This unifies Case **T** (where
`target` is also non-reticulation, giving `2` splits) and Case **R** (where `target` is the
unique reticulation child of `rootChild N`, giving `1` split). -/
@[ext]
structure RootSplit {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) where
  /-- Target child `x` of `rootChild N`. -/
  target : V
  /-- Source child `y` of `rootChild N`. -/
  source : V
  /-- `target` is a child of `rootChild N`. -/
  adj_target : N.digraph.Adj (rootChild N) target
  /-- `source` is a child of `rootChild N`. -/
  adj_source : N.digraph.Adj (rootChild N) source
  /-- `target` and `source` are distinct. -/
  target_ne_source : target ≠ source
  /-- `source` is not a reticulation node. -/
  not_isRetic_source : ¬ N.IsReticNode source

noncomputable instance instFintypeRootSplit {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) : Fintype (RootSplit N) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun rs : RootSplit N ↦ (rs.target, rs.source))
    (fun _ _ h ↦ RootSplit.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))

namespace RootSplit
section Classification
variable {V L : Type*} [Fintype V] [Fintype L] {N : BinaryPhylogeneticNetwork V L}

/-- Case **T**: `target` is not a reticulation node. -/
def isCaseT (rs : RootSplit N) : Prop := ¬ N.IsReticNode rs.target
lemma isCaseT_def (rs : RootSplit N) : rs.isCaseT = ¬ N.IsReticNode rs.target := by rfl
@[simp, grind =] theorem isCaseT_iff {rs : RootSplit N} :
    rs.isCaseT ↔ ¬ N.IsReticNode rs.target := by rw [isCaseT_def]
/-- Case **R**: `target` is a reticulation node. -/
def isCaseR (rs : RootSplit N) : Prop := N.IsReticNode rs.target
lemma isCaseR_def (rs : RootSplit N) : rs.isCaseR = N.IsReticNode rs.target := by rfl
@[simp, grind =] theorem isCaseR_iff {rs : RootSplit N} :
    rs.isCaseR ↔ N.IsReticNode rs.target := by rw [isCaseR_def]
theorem isCaseT_iff_not_isCaseR (rs : RootSplit N) : rs.isCaseT ↔ ¬ rs.isCaseR := by
  rw [isCaseT_iff, isCaseR_iff]
theorem isCaseT_or_isCaseR (rs : RootSplit N) : rs.isCaseT ∨ rs.isCaseR := by
  rw [isCaseT_iff, isCaseR_iff]; exact (Classical.em (N.IsReticNode rs.target)).symm

/-- In Case **T**, swapping `target` and `source` produces the other `RootSplit`. -/
def swap (rs : RootSplit N) (hT : rs.isCaseT) : RootSplit N where
  target := rs.source; source := rs.target
  adj_target := rs.adj_source; adj_source := rs.adj_target
  target_ne_source := rs.target_ne_source.symm; not_isRetic_source := isCaseT_iff.mp hT
@[simp] theorem swap_target (rs : RootSplit N) (hT : rs.isCaseT) :
    (rs.swap hT).target = rs.source := by rfl
@[simp] theorem swap_source (rs : RootSplit N) (hT : rs.isCaseT) :
    (rs.swap hT).source = rs.target := by rfl
theorem swap_isCaseT (rs : RootSplit N) (hT : rs.isCaseT) : (rs.swap hT).isCaseT := by
  rw [isCaseT_iff, swap_target]; exact rs.not_isRetic_source
@[simp] theorem swap_swap (rs : RootSplit N) (hT : rs.isCaseT) :
    (rs.swap hT).swap (rs.swap_isCaseT hT) = rs := by ext <;> simp
theorem swap_ne (rs : RootSplit N) (hT : rs.isCaseT) : rs.swap hT ≠ rs := fun h ↦
  rs.target_ne_source ((congrArg RootSplit.target h).symm.trans (swap_target rs hT))

theorem child_rootChild_eq_target_or_source (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) {z : V}
    (hz : N.digraph.Adj (rootChild N) z) : z = rs.target ∨ z = rs.source := by
  by_cases hzt : z = rs.target
  · exact .inl hzt
  · obtain ⟨_, _, hyu⟩ := existsUnique_other_child_of_isTreeNode
      (isTreeNode_rootChild (N := N) hn) rs.adj_target
    exact .inr ((hyu z ⟨hz, hzt⟩).trans
      (hyu rs.source ⟨rs.adj_source, rs.target_ne_source.symm⟩).symm)

/-- Every tree-child network with `2 ≤ |L|` admits at least one `RootSplit`. -/
theorem exists_rootSplit (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) :
    Nonempty (RootSplit N) := by
  have hrc := isTreeNode_rootChild (N := N) hn
  obtain ⟨y, hy_adj, hy_nr⟩ := (isTreeChild_def N).mp hTC _ (not_isLeaf_of_isTreeNode hrc)
  obtain ⟨x, hx_adj, hxy⟩ := (existsUnique_other_child_of_isTreeNode hrc hy_adj).exists
  exact ⟨⟨x, y, hx_adj, hy_adj, hxy, hy_nr⟩⟩

theorem eq_or_eq_swap_of_isCaseT (hn : 2 ≤ Fintype.card L) {rs : RootSplit N} (hT : rs.isCaseT)
    (rs' : RootSplit N) : rs' = rs ∨ rs' = rs.swap hT := by
  rcases rs.child_rootChild_eq_target_or_source hn rs'.adj_target with ht | ht <;>
    rcases rs.child_rootChild_eq_target_or_source hn rs'.adj_source with hs | hs <;>
    first | exact (rs'.target_ne_source (ht.trans hs.symm)).elim
          | exact .inl (RootSplit.ext ht hs) | exact .inr (RootSplit.ext ht hs)

theorem card_eq_two_of_isCaseT (hn : 2 ≤ Fintype.card L) {rs : RootSplit N} (hT : rs.isCaseT) :
    Fintype.card (RootSplit N) = 2 := by
  classical
  have huniv : (Finset.univ : Finset (RootSplit N)) = {rs, rs.swap hT} := Finset.ext fun rs' ↦ by
    simpa using eq_or_eq_swap_of_isCaseT hn hT rs'
  rw [← Finset.card_univ, huniv, Finset.card_pair (rs.swap_ne hT).symm]

theorem eq_of_isCaseR (hn : 2 ≤ Fintype.card L) {rs : RootSplit N} (hR : rs.isCaseR)
    (rs' : RootSplit N) : rs' = rs := by
  rcases rs.child_rootChild_eq_target_or_source hn rs'.adj_target with ht | ht <;>
    rcases rs.child_rootChild_eq_target_or_source hn rs'.adj_source with hs | hs <;>
    first | exact (rs'.target_ne_source (ht.trans hs.symm)).elim
          | exact RootSplit.ext ht hs | exact (rs'.not_isRetic_source (hs ▸ isCaseR_iff.mp hR)).elim

theorem card_eq_one_of_isCaseR (hn : 2 ≤ Fintype.card L) {rs : RootSplit N} (hR : rs.isCaseR) :
    Fintype.card (RootSplit N) = 1 := Fintype.card_eq_one_iff.mpr ⟨rs, eq_of_isCaseR hn hR⟩

/-- Explicit root-split count classification: `2` in Case **T** and `1` in Case **R**. -/
theorem card_eq_of_treeChild (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) :
    Fintype.card (RootSplit N) =
      @ite ℕ (∀ c : V, N.digraph.Adj (rootChild N) c → ¬ N.IsReticNode c)
        (Classical.propDecidable _) 2 1 := by
  obtain ⟨rs⟩ := exists_rootSplit hTC hn; split_ifs with h
  · exact card_eq_two_of_isCaseT hn (isCaseT_iff.mpr (h rs.target rs.adj_target))
  · push Not at h; obtain ⟨c, hrc, hc⟩ := h
    rcases rs.child_rootChild_eq_target_or_source hn hrc with rfl | rfl
    exacts [card_eq_one_of_isCaseR hn (isCaseR_iff.mpr hc), (rs.not_isRetic_source hc).elim]
end Classification

section Sets
variable {V L : Type*} [Fintype V] [Fintype L] {N : BinaryPhylogeneticNetwork V L}

/-- Target vertex set `D(x)` of a root split `rs`. -/
def tgtSet (rs : RootSplit N) : Set V := descendantSet N rs.target
lemma tgtSet_def (rs : RootSplit N) : rs.tgtSet = descendantSet N rs.target := by rfl
@[simp, grind =] theorem mem_tgtSet_iff {rs : RootSplit N} {v : V} :
    v ∈ rs.tgtSet ↔ ReflTransGen N.digraph.Adj rs.target v := by
  rw [tgtSet_def, mem_descendantSet_iff]
/-- Source vertex set `D(y) \ D(x)` of a root split `rs`. -/
def srcSet (rs : RootSplit N) : Set V := descendantSet N rs.source \ descendantSet N rs.target
lemma srcSet_def (rs : RootSplit N) :
    rs.srcSet = descendantSet N rs.source \ descendantSet N rs.target := by rfl
@[simp, grind =] theorem mem_srcSet_iff {rs : RootSplit N} {v : V} :
    v ∈ rs.srcSet ↔ ReflTransGen N.digraph.Adj rs.source v ∧ v ∉ rs.tgtSet := by
  rw [srcSet_def, Set.mem_sdiff, mem_descendantSet_iff, tgtSet_def, mem_descendantSet_iff]
/-- Cross-edge set `C_→ = {(u, v) ∈ E(N) | u ∈ srcSet, v ∈ tgtSet}`. -/
def crossEdge (rs : RootSplit N) : Set (V × V) :=
  {e | N.digraph.Adj e.1 e.2 ∧ e.1 ∈ rs.srcSet ∧ e.2 ∈ rs.tgtSet}
lemma crossEdge_def (rs : RootSplit N) :
    rs.crossEdge = {e | N.digraph.Adj e.1 e.2 ∧ e.1 ∈ rs.srcSet ∧ e.2 ∈ rs.tgtSet} := by rfl
@[simp, grind =] theorem mem_crossEdge_iff {rs : RootSplit N} {e : V × V} :
    e ∈ rs.crossEdge ↔ N.digraph.Adj e.1 e.2 ∧ e.1 ∈ rs.srcSet ∧ e.2 ∈ rs.tgtSet := by
  rw [crossEdge_def, Set.mem_ofPred_eq]
/-- Number `c = |C_→|` of cross edges of a root split `rs`. -/
noncomputable def crossCount (rs : RootSplit N) : ℕ :=
  (@Finset.filter (V × V) (fun e ↦ e ∈ rs.crossEdge) (Classical.decPred _) Finset.univ).card
lemma crossCount_def (rs : RootSplit N) : rs.crossCount =
    (@Finset.filter (V × V) (fun e ↦ e ∈ rs.crossEdge) (Classical.decPred _) Finset.univ).card :=
  by rfl
theorem crossCount_eq_ncard (rs : RootSplit N) : rs.crossCount = rs.crossEdge.ncard := by
  classical
  rw [crossCount_def, ← Set.ncard_coe_finset]; congr 1; ext e; simp
noncomputable instance instDecidableMemTgtSet (rs : RootSplit N) (v : V) :
    Decidable (v ∈ rs.tgtSet) := Classical.propDecidable _
noncomputable instance instDecidableMemSrcSet (rs : RootSplit N) (v : V) :
    Decidable (v ∈ rs.srcSet) := Classical.propDecidable _
end Sets

/-! ### 2. Lemma `lem:legal` (a)--(c): Nonemptiness, Partition, Closedness, and Cross Edges -/

section LegalABC
variable {V L : Type*} [Fintype V] [Fintype L] {N : BinaryPhylogeneticNetwork V L}

/-- Lemma `lem:legal` (a): `target` belongs to `tgtSet`. -/
theorem target_mem_tgtSet (rs : RootSplit N) : rs.target ∈ rs.tgtSet := mem_tgtSet_iff.mpr .refl
theorem tgtSet_nonempty (rs : RootSplit N) : rs.tgtSet.Nonempty := ⟨rs.target, rs.target_mem_tgtSet⟩
/-- Lemma `lem:legal` (a): `source` does not belong to `tgtSet`. -/
theorem source_notMem_tgtSet (rs : RootSplit N) : rs.source ∉ rs.tgtSet := by
  intro hmem
  rcases reflTransGen_iff_eq_or_transGen.mp (mem_tgtSet_iff.mp hmem) with heq | htr
  · exact rs.target_ne_source heq.symm
  · obtain ⟨u, htu, hus⟩ := TransGen.tail'_iff.mp htr
    exact N.acyclic (rootChild N) (TransGen.head' rs.adj_target
      ((N.eq_of_adj_of_not_isRetic hus rs.adj_source rs.not_isRetic_source) ▸ htu))
/-- Lemma `lem:legal` (a): `source` belongs to `srcSet`. -/
theorem source_mem_srcSet (rs : RootSplit N) : rs.source ∈ rs.srcSet :=
  mem_srcSet_iff.mpr ⟨.refl, rs.source_notMem_tgtSet⟩
theorem srcSet_nonempty (rs : RootSplit N) : rs.srcSet.Nonempty := ⟨rs.source, rs.source_mem_srcSet⟩
theorem root_notMem_descendantSet {u : V} (hu : u ≠ N.root) : N.root ∉ descendantSet N u :=
  fun hmem ↦ hu ((isSource_iff_eq_root.mpr rfl).eq_of_reflTransGen (mem_descendantSet_iff.mp hmem))
private lemma ne_root_of_adj (N : BinaryPhylogeneticNetwork V L) {u v : V}
    (h : N.digraph.Adj u v) : v ≠ N.root := fun heq ↦ by
  have := N.root_inDegree; have := Digraph.inDegree_pos_iff.mpr ⟨u, heq ▸ h⟩; omega
theorem root_notMem_tgtSet (rs : RootSplit N) : N.root ∉ rs.tgtSet :=
  root_notMem_descendantSet (ne_root_of_adj N rs.adj_target)
theorem rootChild_notMem_tgtSet (rs : RootSplit N) : rootChild N ∉ rs.tgtSet := fun hmem ↦
  N.acyclic (rootChild N) (TransGen.head' rs.adj_target (mem_tgtSet_iff.mp hmem))
theorem root_notMem_srcSet (rs : RootSplit N) : N.root ∉ rs.srcSet := fun hmem ↦
  root_notMem_descendantSet (ne_root_of_adj N rs.adj_source)
    (mem_descendantSet_iff.mpr (mem_srcSet_iff.mp hmem).1)
theorem rootChild_notMem_srcSet (rs : RootSplit N) : rootChild N ∉ rs.srcSet := fun hmem ↦
  N.acyclic (rootChild N) (TransGen.head' rs.adj_source (mem_srcSet_iff.mp hmem).1)
theorem disjoint_srcSet_tgtSet (rs : RootSplit N) : Disjoint rs.srcSet rs.tgtSet :=
  Set.disjoint_left.mpr fun _ hv ↦ (mem_srcSet_iff.mp hv).2

/-- Four-way vertex partition `V = {root} ⊔ {rootChild N} ⊔ srcSet ⊔ tgtSet`. -/
theorem vertex_partition (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) (v : V) :
    v = N.root ∨ v = rootChild N ∨ v ∈ rs.srcSet ∨ v ∈ rs.tgtSet := by
  rcases reflTransGen_iff_eq_or_transGen.mp (N.reflTransGen_root v) with rfl | hrt
  · exact .inl rfl
  · obtain ⟨w, hrw, hwv⟩ := TransGen.head'_iff.mp hrt; rw [adj_root_iff.mp hrw] at hwv
    rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwc
    · exact .inr (.inl rfl)
    · obtain ⟨c, hrc, hcv⟩ := TransGen.head'_iff.mp hwc
      rcases rs.child_rootChild_eq_target_or_source hn hrc with rfl | rfl
      exacts [.inr (.inr (.inr (mem_tgtSet_iff.mpr hcv))), if hv : v ∈ rs.tgtSet then
        .inr (.inr (.inr hv)) else .inr (.inr (.inl (mem_srcSet_iff.mpr ⟨hcv, hv⟩)))]

/-- Lemma `lem:legal` (b): `tgtSet` is closed under outgoing edges of `N`. -/
theorem mem_tgtSet_of_adj (rs : RootSplit N) {u v : V} (hu : u ∈ rs.tgtSet)
    (huv : N.digraph.Adj u v) : v ∈ rs.tgtSet :=
  mem_tgtSet_iff.mpr ((mem_tgtSet_iff.mp hu).tail huv)
/-- Lemma `lem:legal` (b): there is no directed edge from `tgtSet` to `srcSet`. -/
theorem not_adj_tgt_src (rs : RootSplit N) {u v : V} (hu : u ∈ rs.tgtSet)
    (hv : v ∈ rs.srcSet) : ¬ N.digraph.Adj u v :=
  fun huv ↦ (mem_srcSet_iff.mp hv).2 (rs.mem_tgtSet_of_adj hu huv)
theorem mem_srcSet_or_tgtSet_of_adj_srcSet (rs : RootSplit N) {u v : V} (hu : u ∈ rs.srcSet)
    (huv : N.digraph.Adj u v) : v ∈ rs.srcSet ∨ v ∈ rs.tgtSet :=
  if hv : v ∈ rs.tgtSet then .inr hv
  else .inl (mem_srcSet_iff.mpr ⟨(mem_srcSet_iff.mp hu).1.tail huv, hv⟩)

theorem adj_srcSet_cases (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) {u v : V}
    (hv : v ∈ rs.srcSet) (huv : N.digraph.Adj u v) :
    (u = rootChild N ∧ v = rs.source) ∨ u ∈ rs.srcSet := by
  rcases rs.vertex_partition hn u with rfl | rfl | hu | hu
  · rw [adj_root_iff] at huv; exact (rs.rootChild_notMem_srcSet (huv ▸ hv)).elim
  · rcases rs.child_rootChild_eq_target_or_source hn huv with rfl | rfl
    exacts [((mem_srcSet_iff.mp hv).2 rs.target_mem_tgtSet).elim, .inl ⟨rfl, rfl⟩]
  exacts [.inr hu, (rs.not_adj_tgt_src hu hv huv).elim]

theorem adj_tgtSet_cases (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) {u v : V}
    (hv : v ∈ rs.tgtSet) (huv : N.digraph.Adj u v) :
    (u = rootChild N ∧ v = rs.target) ∨ (u, v) ∈ rs.crossEdge ∨ u ∈ rs.tgtSet := by
  rcases rs.vertex_partition hn u with rfl | rfl | hu | hu
  · rw [adj_root_iff] at huv; exact (rs.rootChild_notMem_tgtSet (huv ▸ hv)).elim
  · rcases rs.child_rootChild_eq_target_or_source hn huv with rfl | rfl
    exacts [.inl ⟨rfl, rfl⟩, (rs.source_notMem_tgtSet hv).elim]
  exacts [.inr (.inl (mem_crossEdge_iff.mpr ⟨huv, hu, hv⟩)), .inr (.inr hu)]

/-- Lemma `lem:legal` (c): the head of any cross edge is a reticulation node. -/
theorem isReticNode_of_mem_crossEdge (rs : RootSplit N) {u v : V}
    (he : (u, v) ∈ rs.crossEdge) : N.IsReticNode v := by
  rcases mem_crossEdge_iff.mp he with ⟨huv, hu, hv⟩; by_contra hnr
  by_cases hvt : v = rs.target
  · subst hvt
    exact rs.rootChild_notMem_srcSet ((N.eq_of_adj_of_not_isRetic huv rs.adj_target hnr) ▸ hu)
  · obtain ⟨u', htu', hu'v⟩ := TransGen.tail'_iff.mp
      ((reflTransGen_iff_eq_or_transGen.mp (mem_tgtSet_iff.mp hv)).resolve_left hvt)
    exact (mem_srcSet_iff.mp hu).2 (mem_tgtSet_iff.mpr
      ((N.eq_of_adj_of_not_isRetic huv hu'v hnr) ▸ htu'))

/-- Lemma `lem:legal` (c): every cross edge is a reticulation edge of `N`. -/
theorem isReticEdge_of_mem_crossEdge (rs : RootSplit N) {u v : V}
    (he : (u, v) ∈ rs.crossEdge) : N.IsReticEdge u v :=
  isReticEdge_iff.mpr ⟨(mem_crossEdge_iff.mp he).1, rs.isReticNode_of_mem_crossEdge he⟩

private theorem exists_parent_notMem_srcSet_of_mem_tgtSet (rs : RootSplit N) {v : V}
    (hv : v ∈ rs.tgtSet) : ∃ w : V, w ∉ rs.srcSet ∧ N.digraph.Adj w v := by
  by_cases hvt : v = rs.target
  · exact ⟨rootChild N, rs.rootChild_notMem_srcSet, hvt ▸ rs.adj_target⟩
  · obtain ⟨w, htw, hwv⟩ := TransGen.tail'_iff.mp
      ((reflTransGen_iff_eq_or_transGen.mp (mem_tgtSet_iff.mp hv)).resolve_left hvt)
    exact ⟨w, fun hs ↦ (mem_srcSet_iff.mp hs).2 (mem_tgtSet_iff.mpr htw), hwv⟩

/-- At most one cross edge can enter a given vertex of `tgtSet`. -/
theorem eq_of_mem_crossEdge (rs : RootSplit N) {u₁ u₂ v : V}
    (h₁ : (u₁, v) ∈ rs.crossEdge) (h₂ : (u₂, v) ∈ rs.crossEdge) : u₁ = u₂ := by
  have hind := (isReticNode_iff.mp (rs.isReticNode_of_mem_crossEdge h₁)).1
  rcases mem_crossEdge_iff.mp h₁ with ⟨hu₁v, _, hv⟩
  rcases mem_crossEdge_iff.mp h₂ with ⟨hu₂v, _, _⟩
  obtain ⟨w, hw_not, hwv⟩ := rs.exists_parent_notMem_srcSet_of_mem_tgtSet hv
  by_contra hne
  rcases eq_or_eq_of_inDegree_eq_two hind hu₁v hu₂v hwv hne with rfl | rfl <;> exact hw_not ‹_›

/-- In Case **R**, there is a unique cross edge entering `rs.target`. -/
theorem existsUnique_crossEdge_target_of_isCaseR (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (hR : rs.isCaseR) : ∃! u : V, (u, rs.target) ∈ rs.crossEdge := by
  classical
  have hind := (isReticNode_iff.mp (isCaseR_iff.mp hR)).1
  have hex : ∃ u : V, u ≠ rootChild N ∧ N.digraph.Adj u rs.target := by
    by_contra hno; push Not at hno
    have hsub : Finset.univ.filter (N.digraph.Adj · rs.target) = {rootChild N} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu ↦ by_contra fun hne ↦ hno u hne hu, fun heq ↦ heq ▸ rs.adj_target⟩
    rw [Digraph.inDegree_eq_card_filter, hsub, Finset.card_singleton] at hind; omega
  obtain ⟨u, hune, hut⟩ := hex
  have hcross : (u, rs.target) ∈ rs.crossEdge := by
    rcases rs.adj_tgtSet_cases hn rs.target_mem_tgtSet hut with ⟨hur, _⟩ | hc | hu_tgt
    exacts [(hune hur).elim, hc,
      (N.acyclic rs.target (TransGen.tail' (mem_tgtSet_iff.mp hu_tgt) hut)).elim]
  exact ⟨u, hcross, fun u' hu' ↦ rs.eq_of_mem_crossEdge hu' hcross⟩

theorem not_crossEdge_target_of_isCaseT (rs : RootSplit N) (hT : rs.isCaseT) (u : V) :
    (u, rs.target) ∉ rs.crossEdge :=
  fun hc ↦ (isCaseT_iff.mp hT) (rs.isReticNode_of_mem_crossEdge hc)
end LegalABC

/-! ### 3. Lemma `lem:legal` (d): Pre-Networks and Suppressed Networks `tgtNetwork`, `srcNetwork` -/

section PlantedHelpers

private def plantedDigraph {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) (S : Set V) (r : V) :
    Digraph (Option {v : V // v ∈ S}) where
  Adj | none, some b => b.1 = r | some a, some b => N.digraph.Adj a.1 b.1 | _, none => False

private theorem planted_isAcyclic {V W : Type*} {D : Digraph V} (hacyc : D.IsAcyclic)
    {P : Digraph (Option W)} (val : W → V) (hnone : ∀ z, ¬ P.Adj z none)
    (hsome : ∀ a b : W, P.Adj (some a) (some b) → D.Adj (val a) (val b)) : P.IsAcyclic := by
  have hne : ∀ {z₁ z₂}, TransGen P.Adj z₁ z₂ → z₂ ≠ none := fun h hz ↦ by
    subst hz; rcases TransGen.tail'_iff.mp h with ⟨_, _, hadj⟩; exact hnone _ hadj
  have hpath : ∀ {z₁ z₂}, TransGen P.Adj z₁ z₂ →
      ∀ a b : W, z₁ = some a → z₂ = some b → TransGen D.Adj (val a) (val b) := by
    intro z₁ z₂ h; induction h with
    | @single _ hadj => rintro a b rfl rfl; exact .single (hsome a b hadj)
    | @tail z₂ _ h₁₂ hadj ih => rintro a b rfl rfl; cases z₂ with
      | none => exact (hne h₁₂ rfl).elim
      | some c => exact (ih a c rfl rfl).tail (hsome c b hadj)
  intro z hz; cases z with
  | none => exact hne hz rfl | some a => exact hacyc (val a) (hpath hz a a rfl rfl)

private theorem planted_inDegree_none {W : Type*} [Fintype W] (P : Digraph (Option W))
    (hnone : ∀ z, ¬ P.Adj z none) : P.inDegree none = 0 :=
  (Digraph.inDegree_eq_zero_iff).mpr hnone

private theorem planted_outDegree_none {W : Type*} [Fintype W] (P : Digraph (Option W))
    (r : W) (hroot : ∀ b : W, P.Adj none (some b) ↔ b = r) (hnn : ¬ P.Adj none none) :
    P.outDegree none = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨some r, Finset.ext fun z ↦ ?_⟩
  cases z with
  | none => simp [hnn]
  | some b => simpa using (hroot b).trans ⟨congrArg some, Option.some.inj⟩

private noncomputable def plantedLeafEquiv {V L : Type*} [Fintype V] [Fintype L]
    (N : BinaryPhylogeneticNetwork V L) {S : Set V}
    (P : Digraph (Option {v : V // v ∈ S})) [Fintype {v : V // v ∈ S}]
    (hnone : P.outDegree none = 1)
    (hsome : ∀ a : {v : V // v ∈ S}, P.outDegree (some a) = 0 ↔ N.digraph.outDegree a.1 = 0) :
    {z : Option {v : V // v ∈ S} // P.outDegree z = 0} ≃ {a : L // N.leafOf a ∈ S} where
  toFun
    | ⟨none, h⟩ => absurd (hnone.symm.trans h) one_ne_zero
    | ⟨some a, h⟩ => ⟨N.leafEquiv ⟨a.1, (hsome a).mp h⟩,
        by rw [N.leafOf_leafEquiv a.1 ((hsome a).mp h)]; exact a.2⟩
  invFun a := ⟨some ⟨N.leafOf a.1, a.2⟩, (hsome _).mpr (isLeaf_iff.mp (N.isLeaf_leafOf a.1))⟩
  left_inv
    | ⟨none, hz⟩ => absurd (hnone.symm.trans hz) one_ne_zero
    | ⟨some a, hz⟩ =>
        Subtype.ext (congrArg some (Subtype.ext (N.leafOf_leafEquiv a.1 ((hsome a).mp hz))))
  right_inv a := Subtype.ext (N.leafEquiv_leafOf a.1)

private abbrev plantedDegProp {W : Type*} [Fintype W] (P : Digraph (Option W))
    (supp : Option W → Prop) (a : W) : Prop :=
  (P.outDegree (some a) = 0 ∧ P.inDegree (some a) = 1 ∧ ¬ supp (some a)) ∨
  (P.inDegree (some a) = 1 ∧ P.outDegree (some a) = 2 ∧ ¬ supp (some a)) ∨
  (P.inDegree (some a) = 2 ∧ P.outDegree (some a) = 1 ∧ ¬ supp (some a)) ∨
  (P.inDegree (some a) = 1 ∧ P.outDegree (some a) = 1 ∧ supp (some a))

private theorem planted_supp_and_dich {W : Type*} [Fintype W] (P : Digraph (Option W))
    (supp : Option W → Prop) (hsn : ¬ supp none)
    (hin0 : P.inDegree none = 0) (hout0 : P.outDegree none = 1)
    (hcases : ∀ a : W, plantedDegProp P supp a) :
    (∀ z, supp z ↔ P.inDegree z = 1 ∧ P.outDegree z = 1) ∧
    (∀ z, z = none ∨ (P.outDegree z = 0 ∧ P.inDegree z = 1) ∨
      (P.inDegree z = 1 ∧ P.outDegree z = 2) ∨ (P.inDegree z = 2 ∧ P.outDegree z = 1) ∨
      (P.inDegree z = 1 ∧ P.outDegree z = 1)) := by
  dsimp only [plantedDegProp] at hcases; refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · cases z with
    | none => simp only [hsn, hin0, hout0, false_iff, not_and]; omega
    | some a => rcases hcases a with ⟨_, _, hn⟩ | ⟨_, _, hn⟩ | ⟨_, _, hn⟩ | ⟨h1, h2, hs⟩ <;>
        first | exact iff_of_false hn (fun h ↦ by omega) | exact iff_of_true hs ⟨h1, h2⟩
  · cases z with
    | none => exact .inl rfl
    | some a =>
      rcases hcases a with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      exacts [.inr (.inl ⟨h1, h2⟩), .inr (.inr (.inl ⟨h1, h2⟩)),
        .inr (.inr (.inr (.inl ⟨h1, h2⟩))), .inr (.inr (.inr (.inr ⟨h1, h2⟩)))]

private lemma card_filter_classical_eq {α : Type*} [Fintype α] (P : α → Prop)
    [d : DecidablePred P] :
    (@Finset.filter α P (Classical.decPred _) Finset.univ).card = (Finset.univ.filter P).card :=
  congrArg Finset.card (congrArg (fun dec ↦ @Finset.filter α P dec Finset.univ)
    (Subsingleton.elim _ d))

private theorem planted_reticCount_bij {V W : Type*} [Fintype V] [Fintype W]
    (val : W → V) (hinj : Injective val) (P : Digraph (Option W)) (hnone : P.inDegree none = 0)
    (Q : V → Prop) (hf : ∀ a : W, P.inDegree (some a) = 2 ∧ P.outDegree (some a) = 1 → Q (val a))
    (hb : ∀ v : V, Q v → ∃ a : W, val a = v ∧ P.inDegree (some a) = 2 ∧ P.outDegree (some a) = 1) :
    (@Finset.filter (Option W) (fun z ↦ P.inDegree z = 2 ∧ P.outDegree z = 1)
      (Classical.decPred _) Finset.univ).card =
      (@Finset.filter V Q (Classical.decPred _) Finset.univ).card := by
  classical
  rw [card_filter_classical_eq, card_filter_classical_eq]
  refine Finset.card_bij (fun z hz ↦ match z with
      | none => False.elim (by have h := (Finset.mem_filter.mp hz).2.1; rw [hnone] at h; omega)
      | some a => val a)
    (fun z hz ↦ by cases z with | none => simp [hnone] at hz | some a =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf a (Finset.mem_filter.mp hz).2⟩)
    (fun z₁ hz₁ z₂ hz₂ h ↦ by cases z₁ with | none => simp [hnone] at hz₁ | some _ =>
      cases z₂ with | none => simp [hnone] at hz₂ | some _ => exact congrArg some (hinj h))
    (fun v hv ↦ let ⟨a, ha⟩ := hb v (Finset.mem_filter.mp hv).2
      ⟨some a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, ha.1⟩)

end PlantedHelpers

section PreNetworks
variable {V L : Type*} [Fintype V] [Fintype L] {N : BinaryPhylogeneticNetwork V L}

/-- Target pre-network `P_{tgt}` with planted root `none` and `none → some ⟨target, _⟩`. -/
def PTgtDigraph (rs : RootSplit N) : Digraph (Option {v : V // v ∈ rs.tgtSet}) :=
  plantedDigraph N rs.tgtSet rs.target
lemma PTgtDigraph_def (rs : RootSplit N) :
    rs.PTgtDigraph = ⟨fun x y ↦ match x, y with
      | none, some b => b.1 = rs.target
      | some a, some b => N.digraph.Adj a.1 b.1 | _, none => False⟩ := by
  dsimp only [PTgtDigraph, plantedDigraph]; congr 1; funext x y; cases x <;> cases y <;> rfl
@[simp] theorem PTgtDigraph_adj_none_none (rs : RootSplit N) : ¬ rs.PTgtDigraph.Adj none none := id
@[simp] theorem PTgtDigraph_adj_none_some (rs : RootSplit N) (b : {v : V // v ∈ rs.tgtSet}) :
    rs.PTgtDigraph.Adj none (some b) ↔ b.1 = rs.target := Iff.rfl
@[simp] theorem PTgtDigraph_adj_some_none (rs : RootSplit N) (a : {v : V // v ∈ rs.tgtSet}) :
    ¬ rs.PTgtDigraph.Adj (some a) none := id
@[simp] theorem PTgtDigraph_adj_some_some (rs : RootSplit N) (a b : {v : V // v ∈ rs.tgtSet}) :
    rs.PTgtDigraph.Adj (some a) (some b) ↔ N.digraph.Adj a.1 b.1 := Iff.rfl

/-- Vertices suppressed in `PTgtDigraph`: reticulation nodes of `N` in `tgtSet` receiving a cross
edge. -/
def tgtSupp (rs : RootSplit N) (z : Option {v : V // v ∈ rs.tgtSet}) : Prop :=
  match z with | none => False | some a => N.IsReticNode a.1 ∧ ∃ u : V, (u, a.1) ∈ rs.crossEdge
lemma tgtSupp_def (rs : RootSplit N) (z : Option {v : V // v ∈ rs.tgtSet}) :
    rs.tgtSupp z = match z with
      | none => False | some a => N.IsReticNode a.1 ∧ ∃ u : V, (u, a.1) ∈ rs.crossEdge := by
  rfl
@[simp] theorem tgtSupp_none (rs : RootSplit N) : ¬ rs.tgtSupp none := by rw [tgtSupp_def]; exact id
@[simp, grind =] theorem tgtSupp_some (rs : RootSplit N) (a : {v : V // v ∈ rs.tgtSet}) :
    rs.tgtSupp (some a) ↔ N.IsReticNode a.1 ∧ ∃ u : V, (u, a.1) ∈ rs.crossEdge := by
  rw [tgtSupp_def]
noncomputable instance instDecidableTgtSupp (rs : RootSplit N)
    (z : Option {v : V // v ∈ rs.tgtSet}) : Decidable (rs.tgtSupp z) := Classical.propDecidable _

theorem PTgtDigraph_isAcyclic (rs : RootSplit N) : rs.PTgtDigraph.IsAcyclic :=
  planted_isAcyclic N.acyclic Subtype.val (fun z ↦ by cases z <;> simp) (fun _ _ h ↦ h)
theorem PTgtDigraph_inDegree_none (rs : RootSplit N) : rs.PTgtDigraph.inDegree none = 0 :=
  planted_inDegree_none rs.PTgtDigraph (fun z ↦ by cases z <;> simp)
theorem PTgtDigraph_outDegree_none (rs : RootSplit N) : rs.PTgtDigraph.outDegree none = 1 :=
  planted_outDegree_none rs.PTgtDigraph ⟨rs.target, rs.target_mem_tgtSet⟩
    (fun b ↦ (PTgtDigraph_adj_none_some rs b).trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩)
    (PTgtDigraph_adj_none_none rs)

theorem PTgtDigraph_outDegree_some (rs : RootSplit N) (a : {v : V // v ∈ rs.tgtSet}) :
    rs.PTgtDigraph.outDegree (some a) = N.digraph.outDegree a.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]; symm
  refine Finset.card_bij
    (fun w hw ↦ some ⟨w, rs.mem_tgtSet_of_adj a.2 (Finset.mem_filter.mp hw).2⟩)
    (fun _ hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (Option.some.inj h))
    (fun z hz ↦ by cases z with | none => simp at hz | some b =>
      exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)

private theorem PTgtDigraph_inDegree_some_eq_one (rs : RootSplit N) {a : {v : V // v ∈ rs.tgtSet}}
    (hnt : a.1 = rs.target → ∀ u ∈ rs.tgtSet, ¬ N.digraph.Adj u a.1)
    (huniq : ∀ u₁ ∈ rs.tgtSet, N.digraph.Adj u₁ a.1 →
      ∀ u₂ ∈ rs.tgtSet, N.digraph.Adj u₂ a.1 → u₁ = u₂) :
    rs.PTgtDigraph.inDegree (some a) = 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one]
  by_cases hat : a.1 = rs.target
  · refine ⟨none, Finset.ext fun z ↦ ?_⟩
    cases z with
    | none => simp [hat]
    | some b => simpa [PTgtDigraph_adj_some_some] using hnt hat b.1 b.2
  · obtain ⟨u, htu, hua⟩ := TransGen.tail'_iff.mp
      ((reflTransGen_iff_eq_or_transGen.mp (mem_tgtSet_iff.mp a.2)).resolve_left hat)
    refine ⟨some ⟨u, mem_tgtSet_iff.mpr htu⟩, Finset.ext fun z ↦ ?_⟩
    cases z with
    | none => simp [hat]
    | some b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        PTgtDigraph_adj_some_some, Option.some.injEq, Subtype.ext_iff]
      exact ⟨fun hba ↦ huniq b.1 b.2 hba u (mem_tgtSet_iff.mpr htu) hua, fun hbu ↦ hbu ▸ hua⟩

theorem PTgtDigraph_inDegree_some_of_not_isRetic (rs : RootSplit N)
    {a : {v : V // v ∈ rs.tgtSet}} (ha : ¬ N.IsReticNode a.1) :
    rs.PTgtDigraph.inDegree (some a) = 1 :=
  rs.PTgtDigraph_inDegree_some_eq_one
    (fun hat _ hu hua ↦ rs.rootChild_notMem_tgtSet
      ((N.eq_of_adj_of_not_isRetic hua (hat ▸ rs.adj_target) ha) ▸ hu))
    (fun _ _ h₁ _ _ h₂ ↦ N.eq_of_adj_of_not_isRetic h₁ h₂ ha)

theorem PTgtDigraph_inDegree_some_of_isRetic_cross (rs : RootSplit N)
    {a : {v : V // v ∈ rs.tgtSet}} (ha : N.IsReticNode a.1) {u₀ : V}
    (hu₀ : (u₀, a.1) ∈ rs.crossEdge) : rs.PTgtDigraph.inDegree (some a) = 1 := by
  have hind := (isReticNode_iff.mp ha).1
  rcases mem_crossEdge_iff.mp hu₀ with ⟨hu₀a, hu₀_src, _⟩; dsimp only at hu₀a
  have hu₀not : u₀ ∉ rs.tgtSet := (mem_srcSet_iff.mp hu₀_src).2
  have hrc_ne : rootChild N ≠ u₀ := fun h ↦ rs.rootChild_notMem_srcSet (h ▸ hu₀_src)
  refine rs.PTgtDigraph_inDegree_some_eq_one (fun hat _ hu hua ↦ ?_) (fun _ _ h₁ _ _ h₂ ↦ ?_)
  · rcases eq_or_eq_of_inDegree_eq_two hind (hat ▸ rs.adj_target) hu₀a hua hrc_ne with rfl | rfl
    exacts [rs.rootChild_notMem_tgtSet hu, hu₀not hu]
  · by_contra hne
    rcases eq_or_eq_of_inDegree_eq_two hind h₁ h₂ hu₀a hne with h | h <;> exact hu₀not (h ▸ ‹_›)

theorem PTgtDigraph_inDegree_some_of_isRetic_not_cross (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) {a : {v : V // v ∈ rs.tgtSet}} (ha : N.IsReticNode a.1)
    (hno : ¬ ∃ u : V, (u, a.1) ∈ rs.crossEdge) : rs.PTgtDigraph.inDegree (some a) = 2 := by
  classical
  have hat : a.1 ≠ rs.target := fun heq ↦
    let ⟨u, hu⟩ := (rs.existsUnique_crossEdge_target_of_isCaseR hn
      (isCaseR_iff.mpr (heq ▸ ha))).exists
    hno ⟨u, heq.symm ▸ hu⟩
  rw [← (isReticNode_iff.mp ha).1, Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun z _ ↦ match z with | none => rootChild N | some b => b.1)
    (fun z hz ↦ by cases z with | none => simp [hat] at hz | some b =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
    (fun z₁ hz₁ z₂ hz₂ h ↦ by cases z₁ with | none => simp [hat] at hz₁ | some _ =>
      cases z₂ with | none => simp [hat] at hz₂ | some _ => exact congrArg some (Subtype.ext h))
    (fun u hu ↦ by
      rcases rs.adj_tgtSet_cases hn a.2 (Finset.mem_filter.mp hu).2 with ⟨_, hta⟩ | hc | hu_tgt
      exacts [(hat hta).elim, (hno ⟨u, hc⟩).elim, ⟨some ⟨u, hu_tgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩])

private theorem PTgtDigraph_deg_cases (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (a : {v : V // v ∈ rs.tgtSet}) : plantedDegProp rs.PTgtDigraph rs.tgtSupp a := by
  dsimp only [plantedDegProp]; rw [PTgtDigraph_outDegree_some, tgtSupp_some]
  rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode a.1 with hrt | hl | ht | hr
  · exact (rs.root_notMem_tgtSet (hrt ▸ a.2)).elim
  · exact .inl ⟨isLeaf_iff.mp hl,
      rs.PTgtDigraph_inDegree_some_of_not_isRetic (not_isRetic_of_isLeaf hl),
      fun h ↦ not_isRetic_of_isLeaf hl h.1⟩
  · exact .inr (.inl ⟨rs.PTgtDigraph_inDegree_some_of_not_isRetic (not_isRetic_of_isTreeNode ht),
      (isTreeNode_iff.mp ht).2, fun h ↦ not_isRetic_of_isTreeNode ht h.1⟩)
  · by_cases hex : ∃ u : V, (u, a.1) ∈ rs.crossEdge
    · exact .inr (.inr (.inr ⟨rs.PTgtDigraph_inDegree_some_of_isRetic_cross hr hex.choose_spec,
        (isReticNode_iff.mp hr).2, hr, hex.choose, hex.choose_spec⟩))
    · exact .inr (.inr (.inl ⟨rs.PTgtDigraph_inDegree_some_of_isRetic_not_cross hn hr hex,
        (isReticNode_iff.mp hr).2, fun h ↦ hex h.2⟩))

theorem tgtSupp_iff_deg (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (z : Option {v : V // v ∈ rs.tgtSet}) :
    rs.tgtSupp z ↔ rs.PTgtDigraph.inDegree z = 1 ∧ rs.PTgtDigraph.outDegree z = 1 :=
  (planted_supp_and_dich rs.PTgtDigraph rs.tgtSupp (tgtSupp_none rs)
    (PTgtDigraph_inDegree_none rs) (PTgtDigraph_outDegree_none rs)
    (PTgtDigraph_deg_cases hn rs)).1 z

theorem PTgtDigraph_deg_dichotomy (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (z : Option {v : V // v ∈ rs.tgtSet}) :
    z = none ∨ (rs.PTgtDigraph.outDegree z = 0 ∧ rs.PTgtDigraph.inDegree z = 1) ∨
    (rs.PTgtDigraph.inDegree z = 1 ∧ rs.PTgtDigraph.outDegree z = 2) ∨
    (rs.PTgtDigraph.inDegree z = 2 ∧ rs.PTgtDigraph.outDegree z = 1) ∨
    (rs.PTgtDigraph.inDegree z = 1 ∧ rs.PTgtDigraph.outDegree z = 1) :=
  (planted_supp_and_dich rs.PTgtDigraph rs.tgtSupp (tgtSupp_none rs)
    (PTgtDigraph_inDegree_none rs) (PTgtDigraph_outDegree_none rs)
    (PTgtDigraph_deg_cases hn rs)).2 z

theorem PTgtDigraph_hchild (hTC : N.IsTreeChild) (rs : RootSplit N)
    (z c : Option {v : V // v ∈ rs.tgtSet}) (hz : rs.tgtSupp z) (hzc : rs.PTgtDigraph.Adj z c) :
    rs.PTgtDigraph.inDegree c = 1 := by
  cases z with | none => exact (tgtSupp_none rs hz).elim | some a => cases c with
    | none => simp at hzc
    | some b =>
      obtain ⟨ha_ret, _⟩ := (tgtSupp_some rs a).mp hz
      obtain ⟨c', hac', hc'⟩ :=
        (isTreeChild_def N).mp hTC a.1 (fun hl ↦ not_isRetic_of_isLeaf hl ha_ret)
      exact rs.PTgtDigraph_inDegree_some_of_not_isRetic
        ((eq_of_outDegree_eq_one (isReticNode_iff.mp ha_ret).2 hzc hac') ▸ hc')

theorem PTgtDigraph_htc (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (z : Option {v : V // v ∈ rs.tgtSet}) (_ : ¬ rs.tgtSupp z)
    (hout : rs.PTgtDigraph.outDegree z ≠ 0) :
    ∃ c : Option {v : V // v ∈ rs.tgtSet},
      rs.PTgtDigraph.Adj z c ∧ rs.PTgtDigraph.inDegree c = 1 := by
  cases z with
  | none =>
    refine ⟨some ⟨rs.target, rs.target_mem_tgtSet⟩, rfl, ?_⟩
    by_cases hr : N.IsReticNode rs.target
    · exact rs.PTgtDigraph_inDegree_some_of_isRetic_cross hr
        (rs.existsUnique_crossEdge_target_of_isCaseR hn (isCaseR_iff.mpr hr)).exists.choose_spec
    · exact rs.PTgtDigraph_inDegree_some_of_not_isRetic hr
  | some a =>
    rw [PTgtDigraph_outDegree_some] at hout
    obtain ⟨b, hab, hb_nr⟩ := (isTreeChild_def N).mp hTC a.1 (fun h ↦ hout (isLeaf_iff.mp h))
    exact ⟨some ⟨b, rs.mem_tgtSet_of_adj a.2 hab⟩, hab,
      rs.PTgtDigraph_inDegree_some_of_not_isRetic hb_nr⟩

private noncomputable def tgtLeafEquiv (rs : RootSplit N) :
    {z : Option {v : V // v ∈ rs.tgtSet} // rs.PTgtDigraph.outDegree z = 0} ≃
      {a : L // N.leafOf a ∈ rs.tgtSet} :=
  plantedLeafEquiv N rs.PTgtDigraph rs.PTgtDigraph_outDegree_none
    (fun a ↦ by rw [rs.PTgtDigraph_outDegree_some a])

/-- Lemma `lem:legal` (d): suppressed target network `A_{tgt}` on taxa `{a : L // N.leafOf a ∈
rs.tgtSet}`. -/
noncomputable def tgtNetwork (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) :
    BinaryPhylogeneticNetwork
      {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z}
      {a : L // N.leafOf a ∈ rs.tgtSet} :=
  suppressNetwork rs.PTgtDigraph rs.PTgtDigraph_isAcyclic none rs.tgtSupp
    (tgtSupp_none rs) (PTgtDigraph_inDegree_none rs) (PTgtDigraph_outDegree_none rs)
    (tgtLeafEquiv rs) (PTgtDigraph_deg_dichotomy hn rs) (tgtSupp_iff_deg hn rs)
    (PTgtDigraph_hchild hTC rs)

theorem not_tgtSupp_leafOf (rs : RootSplit N) (a : {a : L // N.leafOf a ∈ rs.tgtSet}) :
    ¬ rs.tgtSupp (some ⟨N.leafOf a.1, a.2⟩) := by
  rw [tgtSupp_some]; intro ⟨hr, _⟩; exact not_isRetic_of_isLeaf (N.isLeaf_leafOf a.1) hr

section TgtNetworkAPI
variable (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)

@[simp] theorem tgtNetwork_digraph :
    (rs.tgtNetwork hTC hn).digraph = suppressDigraph rs.PTgtDigraph rs.tgtSupp :=
  suppressNetwork_digraph
@[simp] theorem tgtNetwork_root : (rs.tgtNetwork hTC hn).root = ⟨none, tgtSupp_none rs⟩ :=
  suppressNetwork_root
@[simp] theorem tgtNetwork_leafOf (a : {a : L // N.leafOf a ∈ rs.tgtSet}) :
    (rs.tgtNetwork hTC hn).leafOf a = ⟨some ⟨N.leafOf a.1, a.2⟩, rs.not_tgtSupp_leafOf a⟩ :=
  Subtype.ext (congrArg Subtype.val (suppressNetwork_leafOf (leafEquiv := tgtLeafEquiv rs) a))
theorem tgtNetwork_isLeaf_iff {v} :
    (rs.tgtNetwork hTC hn).IsLeaf v ↔ rs.PTgtDigraph.outDegree v.1 = 0 := suppressNetwork_isLeaf_iff
theorem tgtNetwork_isTreeNode_iff {v} : (rs.tgtNetwork hTC hn).IsTreeNode v ↔
    rs.PTgtDigraph.inDegree v.1 = 1 ∧ rs.PTgtDigraph.outDegree v.1 = 2 :=
  suppressNetwork_isTreeNode_iff
theorem tgtNetwork_isReticNode_iff {v} : (rs.tgtNetwork hTC hn).IsReticNode v ↔
    rs.PTgtDigraph.inDegree v.1 = 2 ∧ rs.PTgtDigraph.outDegree v.1 = 1 :=
  suppressNetwork_isReticNode_iff
theorem tgtNetwork_isTreeChild : (rs.tgtNetwork hTC hn).IsTreeChild :=
  suppressNetwork_isTreeChild (PTgtDigraph_htc hTC hn rs)

theorem tgtNetwork_reticCount_eq : (rs.tgtNetwork hTC hn).reticCount =
    (@Finset.filter V
      (fun v ↦ N.IsReticNode v ∧ v ∈ rs.tgtSet ∧ ¬ ∃ u : V, (u, v) ∈ rs.crossEdge)
      (Classical.decPred _) Finset.univ).card := by
  dsimp only [tgtNetwork]; rw [suppressNetwork_reticCount]
  refine planted_reticCount_bij Subtype.val Subtype.val_injective rs.PTgtDigraph
    (PTgtDigraph_inDegree_none rs) _ (fun a ⟨hin, hout⟩ ↦ ?_) (fun v ⟨hr, hv, hno⟩ ↦ ⟨⟨v, hv⟩,
      rfl, rs.PTgtDigraph_inDegree_some_of_isRetic_not_cross hn hr hno,
      (PTgtDigraph_outDegree_some rs ⟨v, hv⟩).trans (isReticNode_iff.mp hr).2⟩)
  rw [PTgtDigraph_outDegree_some] at hout
  rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode a.1 with hrt | hl | ht | hr
  exacts [(rs.root_notMem_tgtSet (hrt ▸ a.2)).elim, by have := isLeaf_iff.mp hl; omega,
    by have := rs.PTgtDigraph_inDegree_some_of_not_isRetic (not_isRetic_of_isTreeNode ht); omega,
    ⟨hr, a.2, fun ⟨u, hu⟩ ↦
      absurd (rs.PTgtDigraph_inDegree_some_of_isRetic_cross hr hu) (by omega)⟩]
end TgtNetworkAPI

theorem card_tgtTaxa_pos (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) :
    1 ≤ Fintype.card {a : L // N.leafOf a ∈ rs.tgtSet} := (rs.tgtNetwork hTC hn).card_taxa_pos

/-- Source pre-network `P_{src}` with planted root `none` and `none → some ⟨source, _⟩`. -/
def PSrcDigraph (rs : RootSplit N) : Digraph (Option {v : V // v ∈ rs.srcSet}) :=
  plantedDigraph N rs.srcSet rs.source
lemma PSrcDigraph_def (rs : RootSplit N) :
    rs.PSrcDigraph = ⟨fun x y ↦ match x, y with
      | none, some b => b.1 = rs.source
      | some a, some b => N.digraph.Adj a.1 b.1 | _, none => False⟩ := by
  dsimp only [PSrcDigraph, plantedDigraph]; congr 1; funext x y; cases x <;> cases y <;> rfl
@[simp] theorem PSrcDigraph_adj_none_none (rs : RootSplit N) : ¬ rs.PSrcDigraph.Adj none none := id
@[simp] theorem PSrcDigraph_adj_none_some (rs : RootSplit N) (b : {v : V // v ∈ rs.srcSet}) :
    rs.PSrcDigraph.Adj none (some b) ↔ b.1 = rs.source := Iff.rfl
@[simp] theorem PSrcDigraph_adj_some_none (rs : RootSplit N) (a : {v : V // v ∈ rs.srcSet}) :
    ¬ rs.PSrcDigraph.Adj (some a) none := id
@[simp] theorem PSrcDigraph_adj_some_some (rs : RootSplit N) (a b : {v : V // v ∈ rs.srcSet}) :
    rs.PSrcDigraph.Adj (some a) (some b) ↔ N.digraph.Adj a.1 b.1 := Iff.rfl

/-- Vertices suppressed in `PSrcDigraph`: tree nodes of `N` in `srcSet` with an outgoing cross
edge. -/
def srcSupp (rs : RootSplit N) (z : Option {v : V // v ∈ rs.srcSet}) : Prop :=
  match z with | none => False | some a => N.IsTreeNode a.1 ∧ ∃ v : V, (a.1, v) ∈ rs.crossEdge
lemma srcSupp_def (rs : RootSplit N) (z : Option {v : V // v ∈ rs.srcSet}) :
    rs.srcSupp z = match z with
      | none => False | some a => N.IsTreeNode a.1 ∧ ∃ v : V, (a.1, v) ∈ rs.crossEdge := by
  rfl
@[simp] theorem srcSupp_none (rs : RootSplit N) : ¬ rs.srcSupp none := by rw [srcSupp_def]; exact id
@[simp, grind =] theorem srcSupp_some (rs : RootSplit N) (a : {v : V // v ∈ rs.srcSet}) :
    rs.srcSupp (some a) ↔ N.IsTreeNode a.1 ∧ ∃ v : V, (a.1, v) ∈ rs.crossEdge := by
  rw [srcSupp_def]
noncomputable instance instDecidableSrcSupp (rs : RootSplit N)
    (z : Option {v : V // v ∈ rs.srcSet}) : Decidable (rs.srcSupp z) := Classical.propDecidable _

theorem PSrcDigraph_isAcyclic (rs : RootSplit N) : rs.PSrcDigraph.IsAcyclic :=
  planted_isAcyclic N.acyclic Subtype.val (fun z ↦ by cases z <;> simp) (fun _ _ h ↦ h)
theorem PSrcDigraph_inDegree_none (rs : RootSplit N) : rs.PSrcDigraph.inDegree none = 0 :=
  planted_inDegree_none rs.PSrcDigraph (fun z ↦ by cases z <;> simp)
theorem PSrcDigraph_outDegree_none (rs : RootSplit N) : rs.PSrcDigraph.outDegree none = 1 :=
  planted_outDegree_none rs.PSrcDigraph ⟨rs.source, rs.source_mem_srcSet⟩
    (fun b ↦ (PSrcDigraph_adj_none_some rs b).trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩)
    (PSrcDigraph_adj_none_none rs)

theorem PSrcDigraph_inDegree_some (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (a : {v : V // v ∈ rs.srcSet}) : rs.PSrcDigraph.inDegree (some a) = N.digraph.inDegree a.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun z _ ↦ match z with | none => rootChild N | some b => b.1)
    (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases z with
      | none => exact ((PSrcDigraph_adj_none_some rs a).mp (Finset.mem_filter.mp hz).2) ▸
          rs.adj_source
      | some b => exact (Finset.mem_filter.mp hz).2⟩)
    (fun z₁ _ z₂ _ h ↦ by cases z₁ with
      | none => cases z₂ with
        | none => rfl
        | some b => dsimp only at h; exact (rs.rootChild_notMem_srcSet (h ▸ b.2)).elim
      | some b => cases z₂ with
        | none => dsimp only at h; exact (rs.rootChild_notMem_srcSet (h.symm ▸ b.2)).elim
        | some c => exact congrArg some (Subtype.ext h))
    (fun u hu ↦ by
      rcases rs.adj_srcSet_cases hn a.2 (Finset.mem_filter.mp hu).2 with ⟨hrc, has⟩ | hus
      · exact ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, has⟩, hrc.symm⟩
      · exact ⟨some ⟨u, hus⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)

private theorem PSrcDigraph_outDegree_add_cross (rs : RootSplit N)
    (a : {v : V // v ∈ rs.srcSet}) [DecidablePred (fun w ↦ (a.1, w) ∈ rs.crossEdge)] :
    rs.PSrcDigraph.outDegree (some a) +
      (Finset.univ.filter (fun w ↦ (a.1, w) ∈ rs.crossEdge)).card = N.digraph.outDegree a.1 := by
  classical
  have hc1 : (Finset.univ.filter (fun w ↦ N.digraph.Adj a.1 w ∧ w ∈ rs.srcSet)).card =
      rs.PSrcDigraph.outDegree (some a) := by
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun w hw ↦ some ⟨w, (Finset.mem_filter.mp hw).2.2⟩)
      (fun _ hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (Option.some.inj h))
      (fun z hz ↦ by cases z with | none => simp at hz | some b => exact ⟨b.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2, b.2⟩, rfl⟩)
  have hc2 : (Finset.univ.filter (fun w ↦ N.digraph.Adj a.1 w ∧ w ∈ rs.tgtSet)).card =
      (Finset.univ.filter (fun w ↦ (a.1, w) ∈ rs.crossEdge)).card := by
    convert congrArg Finset.card (Finset.ext fun w ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_crossEdge_iff]
      exact ⟨fun ⟨h, ht⟩ ↦ ⟨h, a.2, ht⟩, fun ⟨h, _, ht⟩ ↦ ⟨h, ht⟩⟩ :
        Finset.univ.filter (fun w ↦ N.digraph.Adj a.1 w ∧ w ∈ rs.tgtSet) =
          Finset.univ.filter (fun w ↦ (a.1, w) ∈ rs.crossEdge))
  rw [← hc1, ← hc2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun w _ h1 h2 ↦
    (mem_srcSet_iff.mp h1.2).2 h2.2), Digraph.outDegree_eq_card_filter]
  congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim And.left And.left, fun haw ↦ (rs.mem_srcSet_or_tgtSet_of_adj_srcSet
    a.2 haw).elim (fun h ↦ .inl ⟨haw, h⟩) (fun h ↦ .inr ⟨haw, h⟩)⟩

theorem PSrcDigraph_outDegree_some_of_isLeaf (rs : RootSplit N) {a : {v : V // v ∈ rs.srcSet}}
    (ha : N.IsLeaf a.1) : rs.PSrcDigraph.outDegree (some a) = 0 := by
  classical
  have := rs.PSrcDigraph_outDegree_add_cross a; have := isLeaf_iff.mp ha; omega

theorem PSrcDigraph_outDegree_some_of_isReticNode (hTC : N.IsTreeChild) (rs : RootSplit N)
    {a : {v : V // v ∈ rs.srcSet}} (ha : N.IsReticNode a.1) :
    rs.PSrcDigraph.outDegree (some a) = 1 := by
  classical
  have := rs.PSrcDigraph_outDegree_add_cross a; have ho := (isReticNode_iff.mp ha).2
  have : (Finset.univ.filter (fun w ↦ (a.1, w) ∈ rs.crossEdge)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ by
      obtain ⟨c, hac, hc_nr⟩ :=
        (isTreeChild_def N).mp hTC a.1 (fun hl ↦ not_isRetic_of_isLeaf hl ha)
      exact hc_nr ((eq_of_outDegree_eq_one ho hac (mem_crossEdge_iff.mp hw).1) ▸
        rs.isReticNode_of_mem_crossEdge hw))
  omega

theorem PSrcDigraph_outDegree_some_of_isTreeNode (hTC : N.IsTreeChild) (rs : RootSplit N)
    {a : {v : V // v ∈ rs.srcSet}} (ha : N.IsTreeNode a.1) :
    rs.PSrcDigraph.outDegree (some a) =
      @ite ℕ (∃ v : V, (a.1, v) ∈ rs.crossEdge) (Classical.propDecidable _) 1 2 := by
  classical
  have := rs.PSrcDigraph_outDegree_add_cross a; have := (isTreeNode_iff.mp ha).2
  have hle : (Finset.univ.filter (fun w ↦ (a.1, w) ∈ rs.crossEdge)).card ≤ 1 :=
    Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
      rw [Finset.mem_filter] at hw₁ hw₂; by_contra hne
      exact not_isRetic_other_child_of_isTreeNode hTC ha (mem_crossEdge_iff.mp hw₁.2).1
        (rs.isReticNode_of_mem_crossEdge hw₁.2) (mem_crossEdge_iff.mp hw₂.2).1 (Ne.symm hne)
        (rs.isReticNode_of_mem_crossEdge hw₂.2)
  split_ifs with hex
  · obtain ⟨v, hv⟩ := hex
    have : 0 < (Finset.univ.filter (fun w ↦ (a.1, w) ∈ rs.crossEdge)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩; omega
  · have : (Finset.univ.filter (fun w ↦ (a.1, w) ∈ rs.crossEdge)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ hex ⟨w, hw⟩); omega

private theorem PSrcDigraph_deg_cases (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (a : {v : V // v ∈ rs.srcSet}) :
    plantedDegProp rs.PSrcDigraph rs.srcSupp a := by
  dsimp only [plantedDegProp]; rw [PSrcDigraph_inDegree_some hn rs a, srcSupp_some]
  rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode a.1 with hrt | hl | ht | hr
  · exact (rs.root_notMem_srcSet (hrt ▸ a.2)).elim
  · exact .inl ⟨rs.PSrcDigraph_outDegree_some_of_isLeaf hl, N.isLeaf_inDegree_eq hl,
      fun h ↦ not_isLeaf_of_isTreeNode h.1 hl⟩
  · have ⟨hi, _⟩ := isTreeNode_iff.mp ht
    have ho := rs.PSrcDigraph_outDegree_some_of_isTreeNode hTC ht
    by_cases hex : ∃ v : V, (a.1, v) ∈ rs.crossEdge
    · simp only [hex, ↓reduceIte] at ho; exact .inr (.inr (.inr ⟨hi, ho, ht, hex⟩))
    · simp only [hex, ↓reduceIte] at ho; exact .inr (.inl ⟨hi, ho, fun h ↦ hex h.2⟩)
  · exact .inr (.inr (.inl ⟨(isReticNode_iff.mp hr).1,
      rs.PSrcDigraph_outDegree_some_of_isReticNode hTC hr,
      fun h ↦ not_isRetic_of_isTreeNode h.1 hr⟩))

theorem srcSupp_iff_deg (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (z : Option {v : V // v ∈ rs.srcSet}) :
    rs.srcSupp z ↔ rs.PSrcDigraph.inDegree z = 1 ∧ rs.PSrcDigraph.outDegree z = 1 :=
  (planted_supp_and_dich rs.PSrcDigraph rs.srcSupp (srcSupp_none rs)
    (PSrcDigraph_inDegree_none rs) (PSrcDigraph_outDegree_none rs)
    (PSrcDigraph_deg_cases hTC hn rs)).1 z

theorem PSrcDigraph_deg_dichotomy (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (z : Option {v : V // v ∈ rs.srcSet}) :
    z = none ∨ (rs.PSrcDigraph.outDegree z = 0 ∧ rs.PSrcDigraph.inDegree z = 1) ∨
    (rs.PSrcDigraph.inDegree z = 1 ∧ rs.PSrcDigraph.outDegree z = 2) ∨
    (rs.PSrcDigraph.inDegree z = 2 ∧ rs.PSrcDigraph.outDegree z = 1) ∨
    (rs.PSrcDigraph.inDegree z = 1 ∧ rs.PSrcDigraph.outDegree z = 1) :=
  (planted_supp_and_dich rs.PSrcDigraph rs.srcSupp (srcSupp_none rs)
    (PSrcDigraph_inDegree_none rs) (PSrcDigraph_outDegree_none rs)
    (PSrcDigraph_deg_cases hTC hn rs)).2 z

theorem PSrcDigraph_hchild (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (z c : Option {v : V // v ∈ rs.srcSet}) (hz : rs.srcSupp z) (hzc : rs.PSrcDigraph.Adj z c) :
    rs.PSrcDigraph.inDegree c = 1 := by
  cases z with | none => exact (srcSupp_none rs hz).elim | some a => cases c with
    | none => simp at hzc
    | some b =>
      obtain ⟨ha_tn, v, hv⟩ := (srcSupp_some rs a).mp hz
      have hnr := not_isRetic_other_child_of_isTreeNode hTC ha_tn (mem_crossEdge_iff.mp hv).1
        (rs.isReticNode_of_mem_crossEdge hv) hzc
        (fun heq ↦ (mem_srcSet_iff.mp b.2).2 (heq ▸ (mem_crossEdge_iff.mp hv).2.2))
      rw [PSrcDigraph_inDegree_some hn rs b]; exact N.inDegree_eq_one_of_adj_of_not_isRetic hzc hnr

theorem PSrcDigraph_htc (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)
    (z : Option {v : V // v ∈ rs.srcSet}) (_ : ¬ rs.srcSupp z)
    (hout : rs.PSrcDigraph.outDegree z ≠ 0) :
    ∃ c : Option {v : V // v ∈ rs.srcSet},
      rs.PSrcDigraph.Adj z c ∧ rs.PSrcDigraph.inDegree c = 1 := by
  cases z with
  | none =>
    refine ⟨some ⟨rs.source, rs.source_mem_srcSet⟩, rfl, ?_⟩
    rw [PSrcDigraph_inDegree_some hn rs _]
    exact N.inDegree_eq_one_of_adj_of_not_isRetic rs.adj_source rs.not_isRetic_source
  | some a =>
    obtain ⟨b, hab, hb_nr⟩ := (isTreeChild_def N).mp hTC a.1
      (fun hl ↦ hout (rs.PSrcDigraph_outDegree_some_of_isLeaf hl))
    have hb_src : b ∈ rs.srcSet := (rs.mem_srcSet_or_tgtSet_of_adj_srcSet a.2 hab).elim id
      fun hb ↦ (hb_nr (rs.isReticNode_of_mem_crossEdge
        (mem_crossEdge_iff.mpr ⟨hab, a.2, hb⟩))).elim
    refine ⟨some ⟨b, hb_src⟩, hab, ?_⟩
    rw [PSrcDigraph_inDegree_some hn rs _]; exact N.inDegree_eq_one_of_adj_of_not_isRetic hab hb_nr

private theorem PSrcDigraph_outDegree_some_eq_zero_iff (hTC : N.IsTreeChild) (rs : RootSplit N)
    (a : {v : V // v ∈ rs.srcSet}) :
    rs.PSrcDigraph.outDegree (some a) = 0 ↔ N.digraph.outDegree a.1 = 0 := by
  rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode a.1 with hrt | hl | ht | hr
  · exact (rs.root_notMem_srcSet (hrt ▸ a.2)).elim
  · exact (iff_of_true (isLeaf_iff.mp hl) (rs.PSrcDigraph_outDegree_some_of_isLeaf hl)).symm
  · have := (isTreeNode_iff.mp ht).2
    have h2 := rs.PSrcDigraph_outDegree_some_of_isTreeNode hTC ht; split_ifs at h2 <;> omega
  · have := (isReticNode_iff.mp hr).2
    have := rs.PSrcDigraph_outDegree_some_of_isReticNode hTC hr; omega

private noncomputable def srcLeafEquiv (hTC : N.IsTreeChild) (rs : RootSplit N) :
    {z : Option {v : V // v ∈ rs.srcSet} // rs.PSrcDigraph.outDegree z = 0} ≃
      {a : L // N.leafOf a ∈ rs.srcSet} :=
  plantedLeafEquiv N rs.PSrcDigraph rs.PSrcDigraph_outDegree_none
    (PSrcDigraph_outDegree_some_eq_zero_iff hTC rs)

/-- Lemma `lem:legal` (d): suppressed source network `A_{src}` on taxa `{a : L // N.leafOf a ∈
rs.srcSet}`. -/
noncomputable def srcNetwork (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) :
    BinaryPhylogeneticNetwork
      {z : Option {v : V // v ∈ rs.srcSet} // ¬ rs.srcSupp z}
      {a : L // N.leafOf a ∈ rs.srcSet} :=
  suppressNetwork rs.PSrcDigraph rs.PSrcDigraph_isAcyclic none rs.srcSupp
    (srcSupp_none rs) (PSrcDigraph_inDegree_none rs) (PSrcDigraph_outDegree_none rs)
    (srcLeafEquiv hTC rs) (PSrcDigraph_deg_dichotomy hTC hn rs) (srcSupp_iff_deg hTC hn rs)
    (PSrcDigraph_hchild hTC hn rs)

theorem not_srcSupp_leafOf (rs : RootSplit N) (a : {a : L // N.leafOf a ∈ rs.srcSet}) :
    ¬ rs.srcSupp (some ⟨N.leafOf a.1, a.2⟩) := by
  rw [srcSupp_some]; intro ⟨ht, _⟩; exact not_isLeaf_of_isTreeNode ht (N.isLeaf_leafOf a.1)

section SrcNetworkAPI
variable (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N)

@[simp] theorem srcNetwork_digraph :
    (rs.srcNetwork hTC hn).digraph = suppressDigraph rs.PSrcDigraph rs.srcSupp :=
  suppressNetwork_digraph
@[simp] theorem srcNetwork_root : (rs.srcNetwork hTC hn).root = ⟨none, srcSupp_none rs⟩ :=
  suppressNetwork_root
@[simp] theorem srcNetwork_leafOf (a : {a : L // N.leafOf a ∈ rs.srcSet}) :
    (rs.srcNetwork hTC hn).leafOf a = ⟨some ⟨N.leafOf a.1, a.2⟩, rs.not_srcSupp_leafOf a⟩ :=
  Subtype.ext (congrArg Subtype.val (suppressNetwork_leafOf (leafEquiv := srcLeafEquiv hTC rs) a))
theorem srcNetwork_isLeaf_iff {v} :
    (rs.srcNetwork hTC hn).IsLeaf v ↔ rs.PSrcDigraph.outDegree v.1 = 0 := suppressNetwork_isLeaf_iff
theorem srcNetwork_isTreeNode_iff {v} : (rs.srcNetwork hTC hn).IsTreeNode v ↔
    rs.PSrcDigraph.inDegree v.1 = 1 ∧ rs.PSrcDigraph.outDegree v.1 = 2 :=
  suppressNetwork_isTreeNode_iff
theorem srcNetwork_isReticNode_iff {v} : (rs.srcNetwork hTC hn).IsReticNode v ↔
    rs.PSrcDigraph.inDegree v.1 = 2 ∧ rs.PSrcDigraph.outDegree v.1 = 1 :=
  suppressNetwork_isReticNode_iff
theorem srcNetwork_isTreeChild : (rs.srcNetwork hTC hn).IsTreeChild :=
  suppressNetwork_isTreeChild (PSrcDigraph_htc hTC hn rs)

theorem srcNetwork_reticCount_eq : (rs.srcNetwork hTC hn).reticCount =
    (@Finset.filter V (fun v ↦ N.IsReticNode v ∧ v ∈ rs.srcSet)
      (Classical.decPred _) Finset.univ).card := by
  dsimp only [srcNetwork]; rw [suppressNetwork_reticCount]
  refine planted_reticCount_bij Subtype.val Subtype.val_injective rs.PSrcDigraph
    (PSrcDigraph_inDegree_none rs) _ (fun a ⟨hin, _⟩ ↦ ?_) (fun v ⟨hr, hv⟩ ↦ ⟨⟨v, hv⟩, rfl,
      (PSrcDigraph_inDegree_some hn rs ⟨v, hv⟩).trans (isReticNode_iff.mp hr).1,
      rs.PSrcDigraph_outDegree_some_of_isReticNode hTC hr⟩)
  rw [PSrcDigraph_inDegree_some hn rs a] at hin
  rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode a.1 with hrt | hl | ht | hr
  exacts [(rs.root_notMem_srcSet (hrt ▸ a.2)).elim, by have := N.isLeaf_inDegree_eq hl; omega,
    by have := (isTreeNode_iff.mp ht).1; omega, ⟨hr, a.2⟩]
end SrcNetworkAPI

theorem card_srcTaxa_pos (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) :
    1 ≤ Fintype.card {a : L // N.leafOf a ∈ rs.srcSet} := (rs.srcNetwork hTC hn).card_taxa_pos

/-- Lemma `lem:legal` (d): `m + p = n`. -/
theorem card_srcTaxa_add_tgtTaxa (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) :
    Fintype.card {a : L // N.leafOf a ∈ rs.srcSet} +
      Fintype.card {a : L // N.leafOf a ∈ rs.tgtSet} = Fintype.card L := by
  classical
  have hrc := isTreeNode_rootChild (N := N) hn
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ (mem_srcSet_iff.mp h1).2 h2)]
  convert Finset.card_univ (α := L); ext a
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases rs.vertex_partition hn (N.leafOf a) with hrt | hrc_eq | hsrc | htgt
  · exact (N.root_ne_of_isLeaf (N.isLeaf_leafOf a) hrt).elim
  · have hl := isLeaf_iff.mp (N.isLeaf_leafOf a); have := (isTreeNode_iff.mp hrc).2
    rw [hrc_eq] at hl; omega
  exacts [.inl hsrc, .inr htgt]

end PreNetworks

/-! ### 4. Lemma `lem:legal` (e): Reticulation Balance `i + j + c = k` and Bounds on `c` -/

section LegalE
variable {V L : Type*} [Fintype V] [Fintype L] {N : BinaryPhylogeneticNetwork V L}

private theorem crossCount_eq_card_retic_tgt (rs : RootSplit N) :
    rs.crossCount = (@Finset.filter V
      (fun v ↦ N.IsReticNode v ∧ v ∈ rs.tgtSet ∧ ∃ u : V, (u, v) ∈ rs.crossEdge)
      (Classical.decPred _) Finset.univ).card := by
  classical
  rw [crossCount_def]
  refine Finset.card_bij (fun e _ ↦ e.2)
    (fun _ he ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                   exact ⟨rs.isReticNode_of_mem_crossEdge he, (mem_crossEdge_iff.mp he).2.2, _, he⟩)
    (fun _ he₁ _ he₂ h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      exact Prod.ext (rs.eq_of_mem_crossEdge he₁ (h2 ▸ he₂)) h2)
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨_, _, u, hu⟩ := hv; exact ⟨(u, v), hu, rfl⟩)

/-- Lemma `lem:legal` (e): `i + j + c = k`. -/
theorem reticCount_src_add_tgt_add_cross (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) :
    (rs.srcNetwork hTC hn).reticCount + (rs.tgtNetwork hTC hn).reticCount + rs.crossCount =
      N.reticCount := by
  classical
  let sS := Finset.univ.filter (fun v : V ↦ N.IsReticNode v ∧ v ∈ rs.srcSet)
  let sT0 := Finset.univ.filter
    (fun v : V ↦ N.IsReticNode v ∧ v ∈ rs.tgtSet ∧ ¬ ∃ u : V, (u, v) ∈ rs.crossEdge)
  let sT1 := Finset.univ.filter
    (fun v : V ↦ N.IsReticNode v ∧ v ∈ rs.tgtSet ∧ ∃ u : V, (u, v) ∈ rs.crossEdge)
  rw [rs.srcNetwork_reticCount_eq hTC hn, rs.tgtNetwork_reticCount_eq hTC hn,
    rs.crossCount_eq_card_retic_tgt, reticCount_def]
  have hsum : sS.card + sT0.card + sT1.card = (Finset.univ.filter N.IsReticNode).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ hs ht ↦
        (mem_srcSet_iff.mp hs.2).2 ht.2.1),
      ← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_union_left, Finset.disjoint_filter, Finset.disjoint_filter]
        exact ⟨fun v _ hs ht ↦ (mem_srcSet_iff.mp hs.2).2 ht.2.1, fun _ _ h0 h1 ↦ h0.2.2 h1.2.2⟩)]
    congr 1; ext v; simp only [sT1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ by rcases h with (⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩ <;> exact hr, fun hr ↦ ?_⟩
    rcases rs.vertex_partition hn v with rfl | rfl | hv_src | hv_tgt
    exacts [(N.root_ne_of_isReticNode hr rfl).elim, (not_isReticNode_rootChild N hr).elim,
      .inl (.inl ⟨hr, hv_src⟩), if hex : ∃ u : V, (u, v) ∈ rs.crossEdge then
        .inr ⟨hr, hv_tgt, hex⟩ else .inl (.inr ⟨hr, hv_tgt, hex⟩)]
  convert hsum

private theorem tgtNetwork_isFreeNode_of_parent_of_crossEdge (hTC : N.IsTreeChild)
    (hn : 2 ≤ Fintype.card L) (rs : RootSplit N) {p r : V} (hp_tgt : p ∈ rs.tgtSet)
    (hpr : N.digraph.Adj p r) (hr : N.IsReticNode r) (hcross : ∃ u : V, (u, r) ∈ rs.crossEdge) :
    ∃ hp_not : ¬ rs.tgtSupp (some ⟨p, hp_tgt⟩),
      (rs.tgtNetwork hTC hn).IsTreeNode ⟨some ⟨p, hp_tgt⟩, hp_not⟩ ∧
      (rs.tgtNetwork hTC hn).IsFreeNode ⟨some ⟨p, hp_tgt⟩, hp_not⟩ := by
  have hp_tn := N.isTreeNode_of_adj_of_isReticNode hTC hpr hr
  have hp_not : ¬ rs.tgtSupp (some ⟨p, hp_tgt⟩) :=
    (tgtSupp_some rs _).not.mpr fun ⟨h, _⟩ ↦ not_isRetic_of_isTreeNode hp_tn h
  have hp_at : (rs.tgtNetwork hTC hn).IsTreeNode ⟨some ⟨p, hp_tgt⟩, hp_not⟩ := by
    rw [tgtNetwork_isTreeNode_iff, PTgtDigraph_outDegree_some,
      PTgtDigraph_inDegree_some_of_not_isRetic rs (not_isRetic_of_isTreeNode hp_tn)]
    exact ⟨rfl, (isTreeNode_iff.mp hp_tn).2⟩
  refine ⟨hp_not, hp_at, isFreeNode_iff.mpr ⟨.inr hp_at, fun c hc hcr ↦ ?_⟩⟩
  have hs := fun z hz ↦ (rs.tgtSupp_iff_deg hn z).mp hz
  rw [tgtNetwork_digraph, suppressDigraph_adj_iff_exit rs.PTgtDigraph_isAcyclic hs] at hc
  obtain ⟨z, hpz, rfl⟩ := hc
  cases z with | none => simp at hpz | some b =>
    have hpb : N.digraph.Adj p b.1 := (PTgtDigraph_adj_some_some rs ⟨p, hp_tgt⟩ b).mp hpz
    by_cases hsup : rs.tgtSupp (some b)
    · have := suppressDigraph_inDegree_one_of_child_supp rs.PTgtDigraph_isAcyclic hs
        (PTgtDigraph_hchild hTC rs) hsup
      rw [isReticNode_iff, tgtNetwork_digraph] at hcr; omega
    · rw [suppressExit_eq rs.PTgtDigraph_isAcyclic hs hsup
        (suppressChain_refl rs.PTgtDigraph rs.tgtSupp (some b)), tgtNetwork_isReticNode_iff] at hcr
      dsimp only at hcr
      have hbr : b.1 ≠ r := fun h ↦ hsup ((tgtSupp_some rs b).mpr ⟨h ▸ hr, h ▸ hcross⟩)
      have := rs.PTgtDigraph_inDegree_some_of_not_isRetic
        (not_isRetic_other_child_of_isTreeNode hTC hp_tn hpr hr hpb hbr); omega

private noncomputable def crossTargetParent (rs : RootSplit N) (e : V × V)
    (he : e ∈ rs.crossEdge) (hne : e.2 ≠ rs.target) :
    {p : V // p ∈ rs.tgtSet ∧ N.digraph.Adj p e.2} :=
  let h := TransGen.tail'_iff.mp ((reflTransGen_iff_eq_or_transGen.mp
    (mem_tgtSet_iff.mp (mem_crossEdge_iff.mp he).2.2)).resolve_left hne)
  ⟨Classical.choose h, mem_tgtSet_iff.mpr (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

private theorem crossEdge_inj_of_parent_eq (hTC : N.IsTreeChild) (rs : RootSplit N)
    {e₁ e₂ : V × V} (he₁ : e₁ ∈ rs.crossEdge) (he₂ : e₂ ∈ rs.crossEdge)
    {p : V} (hp₁ : N.digraph.Adj p e₁.2) (hp₂ : N.digraph.Adj p e₂.2) : e₁ = e₂ := by
  have hp_tn := N.isTreeNode_of_adj_of_isReticNode hTC hp₁ (rs.isReticNode_of_mem_crossEdge he₁)
  have hp_nf : ¬ N.IsFreeNode p := fun hf ↦
    (isFreeNode_iff.mp hf).2 e₁.2 hp₁ (rs.isReticNode_of_mem_crossEdge he₁)
  obtain ⟨r₀, _, hr₀⟩ := N.existsUnique_reticChild_of_isTreeNode_not_isFree hTC hp_tn hp_nf
  have h2eq : e₁.2 = e₂.2 := (hr₀ e₁.2 ⟨hp₁, rs.isReticNode_of_mem_crossEdge he₁⟩).trans
    (hr₀ e₂.2 ⟨hp₂, rs.isReticNode_of_mem_crossEdge he₂⟩).symm
  exact Prod.ext (rs.eq_of_mem_crossEdge he₁ (h2eq ▸ he₂)) h2eq

private theorem crossCount_le_filter_tgt (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (P : {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} → Prop)
    (hroot : ∀ e ∈ rs.crossEdge, e.2 = rs.target → P (rs.tgtNetwork hTC hn).root)
    (hpar : ∀ {p r : V} (hp : p ∈ rs.tgtSet), N.digraph.Adj p r →
      N.IsReticNode r → (∃ u, (u, r) ∈ rs.crossEdge) →
      ∃ hpn : ¬ rs.tgtSupp (some ⟨p, hp⟩), P ⟨some ⟨p, hp⟩, hpn⟩) :
    rs.crossCount ≤ (@Finset.filter {z : Option {v : V // v ∈ rs.tgtSet} // ¬ rs.tgtSupp z} P
        (Classical.decPred _) Finset.univ).card := by
  classical
  rw [crossCount_def]
  refine Finset.card_le_card_of_injOn
    (fun e ↦ if he : e ∈ rs.crossEdge then
      if hne : e.2 = rs.target then (rs.tgtNetwork hTC hn).root
      else let p := rs.crossTargetParent e he hne
        ⟨some ⟨p.1, p.2.1⟩, (hpar p.2.1 p.2.2 (rs.isReticNode_of_mem_crossEdge he) ⟨e.1, he⟩).1⟩
    else (rs.tgtNetwork hTC hn).root)
    (fun e he ↦ by
      have he' := (Finset.mem_filter.mp he).2
      simp only [he', ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hne
      · exact hroot e he' hne
      · let p := rs.crossTargetParent e he' hne
        exact (hpar p.2.1 p.2.2 (rs.isReticNode_of_mem_crossEdge he') ⟨e.1, he'⟩).2)
    (fun e₁ he₁ e₂ he₂ hfeq ↦ by
      have he₁' := (Finset.mem_filter.mp he₁).2; have he₂' := (Finset.mem_filter.mp he₂).2
      simp only [he₁', he₂', ↓reduceDIte] at hfeq
      by_cases h1t : e₁.2 = rs.target <;> by_cases h2t : e₂.2 = rs.target <;>
        simp only [h1t, h2t, ↓reduceDIte, tgtNetwork_root] at hfeq <;>
        try cases congrArg Subtype.val hfeq
      · have h2eq := h1t.trans h2t.symm
        exact Prod.ext (rs.eq_of_mem_crossEdge he₁' (h2eq ▸ he₂')) h2eq
      · let p₁ := rs.crossTargetParent e₁ he₁' h1t; let p₂ := rs.crossTargetParent e₂ he₂' h2t
        exact rs.crossEdge_inj_of_parent_eq hTC he₁' he₂' p₁.2.2
          (congrArg Subtype.val (Option.some.inj (congrArg Subtype.val hfeq)) ▸ p₂.2.2))

/-- Lemma `lem:legal` (e), Case **T**: `c ≤ p - j - 1` (number of free tree nodes in `A_{tgt}`).
-/
theorem crossCount_le_freeTreeNodes_of_isCaseT (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (hT : rs.isCaseT) :
    rs.crossCount ≤ (rs.tgtNetwork hTC hn).freeTreeNodeCount := by
  rw [freeTreeNodeCount_def]
  exact crossCount_le_filter_tgt hTC hn rs
    (fun v ↦ (rs.tgtNetwork hTC hn).IsTreeNode v ∧ (rs.tgtNetwork hTC hn).IsFreeNode v)
    (fun e he ht ↦ (rs.not_crossEdge_target_of_isCaseT hT e.1 (ht ▸ he)).elim)
    (fun hp hpr hr hc ↦ rs.tgtNetwork_isFreeNode_of_parent_of_crossEdge hTC hn hp hpr hr hc)

theorem crossCount_le_sub_of_isCaseT (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (hT : rs.isCaseT) :
    rs.crossCount ≤ Fintype.card {a : L // N.leafOf a ∈ rs.tgtSet} -
      (rs.tgtNetwork hTC hn).reticCount - 1 := by
  have := rs.crossCount_le_freeTreeNodes_of_isCaseT hTC hn hT
  have := (rs.tgtNetwork hTC hn).card_freeTreeNodes (rs.tgtNetwork_isTreeChild hTC hn); omega

/-- Lemma `lem:legal` (e), Case **R**: `c ≤ p - j` (number of free nodes in `A_{tgt}`). -/
theorem crossCount_le_freeNodes_of_isCaseR (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (_ : rs.isCaseR) :
    rs.crossCount ≤ (rs.tgtNetwork hTC hn).freeNodeCount := by
  rw [freeNodeCount_def]
  exact crossCount_le_filter_tgt hTC hn rs (rs.tgtNetwork hTC hn).IsFreeNode
    (fun _ _ _ ↦ (rs.tgtNetwork hTC hn).isFreeNode_root) (fun hp hpr hr hc ↦
      let ⟨hpn, _, hfn⟩ := rs.tgtNetwork_isFreeNode_of_parent_of_crossEdge hTC hn hp hpr hr hc
      ⟨hpn, hfn⟩)

theorem crossCount_le_sub_of_isCaseR (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N) (hR : rs.isCaseR) :
    rs.crossCount ≤ Fintype.card {a : L // N.leafOf a ∈ rs.tgtSet} -
      (rs.tgtNetwork hTC hn).reticCount := by
  have := rs.crossCount_le_freeNodes_of_isCaseR hTC hn hR
  have := (rs.tgtNetwork hTC hn).card_freeNodes (rs.tgtNetwork_isTreeChild hTC hn); omega

end LegalE
end RootSplit

/-! ### 5. Isomorphism Transport of `RootSplit`, `tgtNetwork`, and `srcNetwork` -/

section IsoTransport

private lemma reflTransGen_equiv_iff {α β : Type*} (e : α ≃ β)
    {R₁ : α → α → Prop} {R₂ : β → β → Prop} (hR : ∀ a b, R₂ (e a) (e b) ↔ R₁ a b) {u v : α} :
    ReflTransGen R₂ (e u) (e v) ↔ ReflTransGen R₁ u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rec .refl fun _ hbc ih ↦ ih.tail ((hR _ _).mpr hbc)⟩
  suffices ∀ x y, ReflTransGen R₂ x y → ∀ a b, e a = x → e b = y → ReflTransGen R₁ a b from
    this _ _ h u v rfl rfl
  intro x y hxy; induction hxy with
  | refl => intro a b ha hb; rw [e.injective (ha.trans hb.symm)]
  | @tail y z _ hyz ih =>
    intro a b ha hb; obtain ⟨c, hc⟩ := e.surjective y
    exact (ih a c ha hc).tail ((hR c b).mp (hc ▸ hb ▸ hyz))

namespace BinaryPhylogeneticNetwork.Iso
variable {V₁ V₂ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype L]

theorem map_rootChild {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) : φ (rootChild N₁) = rootChild N₂ := by
  apply rootChild_eq; rw [← φ.map_root, φ.map_adj_iff]; exact adj_rootChild N₁

theorem mem_descendantSet_iff {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) {u v : V₁} :
    φ v ∈ descendantSet N₂ (φ u) ↔ v ∈ descendantSet N₁ u := by
  rw [arxiv_2609_04979.mem_descendantSet_iff, arxiv_2609_04979.mem_descendantSet_iff]
  exact reflTransGen_equiv_iff φ.toDigraphIso.toEquiv (fun a b ↦ φ.map_adj_iff a b)

end BinaryPhylogeneticNetwork.Iso

namespace RootSplit
variable {V₁ V₂ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype L]
variable {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}

/-- Transport a `RootSplit N₁` along a network isomorphism `φ : N₁.Iso N₂`. -/
def map (rs : RootSplit N₁) (φ : N₁.Iso N₂) : RootSplit N₂ where
  target := φ rs.target; source := φ rs.source
  adj_target := by rw [← φ.map_rootChild, φ.map_adj_iff]; exact rs.adj_target
  adj_source := by rw [← φ.map_rootChild, φ.map_adj_iff]; exact rs.adj_source
  target_ne_source := φ.toDigraphIso.injective.ne rs.target_ne_source
  not_isRetic_source := (φ.map_isReticNode_iff _).not.mpr rs.not_isRetic_source

/-- Bijection between root splits induced by a network isomorphism `φ : N₁.Iso N₂`. -/
def mapEquiv (φ : N₁.Iso N₂) : RootSplit N₁ ≃ RootSplit N₂ where
  toFun rs := rs.map φ
  invFun rs :=
    let hrc : φ.toDigraphIso.symm (rootChild N₂) = rootChild N₁ :=
      φ.toDigraphIso.symm_apply_eq.mpr φ.map_rootChild.symm
    { target := φ.toDigraphIso.symm rs.target, source := φ.toDigraphIso.symm rs.source
      adj_target := by rw [← hrc, ← φ.toDigraphIso.map_rel_iff]; simpa using rs.adj_target
      adj_source := by rw [← hrc, ← φ.toDigraphIso.map_rel_iff]; simpa using rs.adj_source
      target_ne_source := φ.toDigraphIso.symm.injective.ne rs.target_ne_source
      not_isRetic_source := by
        rw [← φ.map_isReticNode_iff, ← φ.coe_toDigraphIso, φ.toDigraphIso.apply_symm_apply]
        exact rs.not_isRetic_source }
  left_inv rs := by ext <;> exact φ.toDigraphIso.symm_apply_apply _
  right_inv rs := by ext <;> exact φ.toDigraphIso.apply_symm_apply _

@[simp] theorem mapEquiv_apply (φ : N₁.Iso N₂) (rs : RootSplit N₁) :
    mapEquiv φ rs = rs.map φ := by rfl

section MapAPI
variable (rs : RootSplit N₁) (φ : N₁.Iso N₂)

@[simp] theorem map_target : (rs.map φ).target = φ rs.target := by rfl
@[simp] theorem map_source : (rs.map φ).source = φ rs.source := by rfl
theorem map_isCaseT_iff : (rs.map φ).isCaseT ↔ rs.isCaseT := by
  rw [isCaseT_iff, isCaseT_iff, map_target, φ.map_isReticNode_iff]
theorem map_isCaseR_iff : (rs.map φ).isCaseR ↔ rs.isCaseR := by
  rw [isCaseR_iff, isCaseR_iff, map_target, φ.map_isReticNode_iff]
theorem mem_map_tgtSet_iff (v : V₁) : φ v ∈ (rs.map φ).tgtSet ↔ v ∈ rs.tgtSet := by
  rw [tgtSet_def, tgtSet_def, map_target]; exact φ.mem_descendantSet_iff
theorem mem_map_srcSet_iff (v : V₁) : φ v ∈ (rs.map φ).srcSet ↔ v ∈ rs.srcSet := by
  rw [srcSet_def, srcSet_def, map_source, map_target, Set.mem_sdiff, Set.mem_sdiff]
  exact and_congr φ.mem_descendantSet_iff (not_congr φ.mem_descendantSet_iff)
theorem mem_map_crossEdge_iff (u v : V₁) :
    (φ u, φ v) ∈ (rs.map φ).crossEdge ↔ (u, v) ∈ rs.crossEdge := by
  simp only [mem_crossEdge_iff, φ.map_adj_iff, mem_map_srcSet_iff, mem_map_tgtSet_iff]

@[simp] theorem map_crossCount : (rs.map φ).crossCount = rs.crossCount := by
  classical
  rw [crossCount_def, crossCount_def]
  refine Finset.card_bij (fun e _ ↦ (φ.toDigraphIso.symm e.1, φ.toDigraphIso.symm e.2))
    (fun _ he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [← mem_map_crossEdge_iff rs φ]
      simpa only [← φ.coe_toDigraphIso, φ.toDigraphIso.apply_symm_apply] using he)
    (fun _ _ _ _ h ↦ Prod.ext (φ.toDigraphIso.symm.injective (congrArg Prod.fst h))
      (φ.toDigraphIso.symm.injective (congrArg Prod.snd h)))
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨(φ e.1, φ e.2), (mem_map_crossEdge_iff rs φ e.1 e.2).mpr he,
        Prod.ext (φ.toDigraphIso.symm_apply_apply e.1) (φ.toDigraphIso.symm_apply_apply e.2)⟩)

/-- Equivalence between target taxa induced by a network isomorphism `φ : N₁.Iso N₂`. -/
@[expose] def tgtTaxaEquiv :
    {a : L // N₁.leafOf a ∈ rs.tgtSet} ≃ {a : L // N₂.leafOf a ∈ (rs.map φ).tgtSet} where
  toFun a := ⟨a.1, by
    rw [← φ.map_leafOf a.1, φ.coe_toDigraphIso]; exact (mem_map_tgtSet_iff rs φ _).mpr a.2⟩
  invFun a := ⟨a.1, by
    rw [← mem_map_tgtSet_iff rs φ, ← φ.coe_toDigraphIso, φ.map_leafOf a.1]; exact a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between source taxa induced by a network isomorphism `φ : N₁.Iso N₂`. -/
@[expose] def srcTaxaEquiv :
    {a : L // N₁.leafOf a ∈ rs.srcSet} ≃ {a : L // N₂.leafOf a ∈ (rs.map φ).srcSet} where
  toFun a := ⟨a.1, by
    rw [← φ.map_leafOf a.1, φ.coe_toDigraphIso]; exact (mem_map_srcSet_iff rs φ _).mpr a.2⟩
  invFun a := ⟨a.1, by
    rw [← mem_map_srcSet_iff rs φ, ← φ.coe_toDigraphIso, φ.map_leafOf a.1]; exact a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end MapAPI

private theorem suppressChain_iso_iff {W₁ W₂ : Type*} {D₁ : Digraph W₁} {D₂ : Digraph W₂}
    {supp₁ : W₁ → Prop} {supp₂ : W₂ → Prop} (ψ : D₁.Iso D₂)
    (hsupp : ∀ w, supp₂ (ψ w) ↔ supp₁ w) {u b : W₁} :
    suppressChain D₂ supp₂ (ψ u) (ψ b) ↔ suppressChain D₁ supp₁ u b := by
  rw [suppressChain_iff, suppressChain_iff]
  exact reflTransGen_equiv_iff ψ.toEquiv
    (fun a b ↦ by simp only [suppressStep_iff]; exact and_congr (hsupp a) ψ.map_rel_iff)

private def plantedSuppressIso (φ : N₁.Iso N₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (hS : ∀ v : V₁, φ v ∈ S₂ ↔ v ∈ S₁) {r₁ : V₁}
    {supp₁ : Option {v : V₁ // v ∈ S₁} → Prop} {supp₂ : Option {v : V₂ // v ∈ S₂} → Prop}
    [Fintype {w // ¬ supp₁ w}] [Fintype {w // ¬ supp₂ w}]
    {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂] (eL : L₁ ≃ L₂)
    {A₁ : BinaryPhylogeneticNetwork {w // ¬ supp₁ w} L₁}
    {A₂ : BinaryPhylogeneticNetwork {w // ¬ supp₂ w} L₂}
    (hD₁ : A₁.digraph = suppressDigraph (plantedDigraph N₁ S₁ r₁) supp₁)
    (hD₂ : A₂.digraph = suppressDigraph (plantedDigraph N₂ S₂ (φ r₁)) supp₂)
    (hsn₁ : ¬ supp₁ none) (hsn₂ : ¬ supp₂ none)
    (hsupp_some : ∀ a : {v : V₁ // v ∈ S₁},
      supp₂ (some ⟨φ a.1, (hS a.1).mpr a.2⟩) ↔ supp₁ (some a))
    (hleaf : ∀ a : L₁, ∃ a₁ a₂, (A₁.leafOf a).1 = some a₁ ∧
      (A₂.leafOf (eL a)).1 = some a₂ ∧ φ a₁.1 = a₂.1) : A₁.Iso (A₂.relabel eL.symm) :=
  let e : {v : V₁ // v ∈ S₁} ≃ {v : V₂ // v ∈ S₂} :=
    { toFun := fun v ↦ ⟨φ v.1, (hS v.1).mpr v.2⟩
      invFun := fun v ↦ ⟨φ.toDigraphIso.symm v.1, (hS _).mp
        (by simpa only [← φ.coe_toDigraphIso, φ.toDigraphIso.apply_symm_apply] using v.2)⟩
      left_inv := fun v ↦ Subtype.ext (φ.toDigraphIso.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (φ.toDigraphIso.apply_symm_apply v.1) }
  let ψ : (plantedDigraph N₁ S₁ r₁).Iso (plantedDigraph N₂ S₂ (φ r₁)) :=
    { toFun := Option.map e, invFun := Option.map e.symm
      left_inv := fun z ↦ by cases z <;> simp, right_inv := fun z ↦ by cases z <;> simp
      map_rel_iff' := fun {a b} ↦ by
        cases a <;> cases b <;> dsimp [Option.map, plantedDigraph]
        exacts [Iff.rfl, φ.toDigraphIso.injective.eq_iff, Iff.rfl, φ.map_adj_iff _ _] }
  have hsupp : ∀ w, supp₂ (ψ w) ↔ supp₁ w :=
    fun | none => iff_of_false hsn₂ hsn₁ | some a => hsupp_some a
  { toDigraphIso :=
      { toFun := fun w ↦ ⟨ψ w.1, (hsupp w.1).not.mpr w.2⟩
        invFun := fun w ↦ ⟨ψ.symm w.1, fun hs ↦ w.2 ((ψ.apply_symm_apply w.1) ▸ (hsupp _).mpr hs)⟩
        left_inv := fun w ↦ Subtype.ext (ψ.symm_apply_apply w.1)
        right_inv := fun w ↦ Subtype.ext (ψ.apply_symm_apply w.1)
        map_rel_iff' := fun {a b} ↦ by
          rw [relabel_digraph, hD₁, hD₂, suppressDigraph_adj_iff, suppressDigraph_adj_iff]
          refine ⟨?_, fun ⟨u₁, ha₁, hu₁⟩ ↦
            ⟨ψ u₁, ψ.map_rel_iff.mpr ha₁, (suppressChain_iso_iff ψ hsupp).mpr hu₁⟩⟩
          rintro ⟨u₂, ha₂, hu₂⟩; obtain ⟨u₁, rfl⟩ := ψ.surjective u₂
          exact ⟨u₁, ψ.map_rel_iff.mp ha₂, (suppressChain_iso_iff ψ hsupp).mp hu₂⟩ }
    map_leafOf := fun a ↦ by
      obtain ⟨a₁, a₂, ha₁, ha₂, heq⟩ := hleaf a
      apply Subtype.ext; change ψ (A₁.leafOf a).1 = (A₂.relabel eL.symm |>.leafOf a).1
      rw [relabel_leafOf, Equiv.symm_symm, ha₁, ha₂]; exact congrArg some (Subtype.ext heq) }

private lemma exists_iso_iff (φ : N₁.Iso N₂) {P : V₂ → Prop} {Q : V₁ → Prop}
    (h : ∀ x, P (φ x) ↔ Q x) : (∃ y, P y) ↔ ∃ x, Q x :=
  ⟨fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := φ.toDigraphIso.surjective y
    ⟨x, (h x).mp ((hx.symm.trans (φ.coe_toDigraphIso x)) ▸ hy)⟩,
   fun ⟨x, hx⟩ ↦ ⟨φ x, (h x).mpr hx⟩⟩

/-- Induced isomorphism on target subnetworks `A_{tgt}` under `φ : N₁.Iso N₂`. -/
noncomputable def tgtNetworkIso (hTC₁ : N₁.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N₁) (φ : N₁.Iso N₂) :
    (rs.tgtNetwork hTC₁ hn).Iso
      (((rs.map φ).tgtNetwork ((φ.isTreeChild_iff).mp hTC₁) hn).relabel
        (rs.tgtTaxaEquiv φ).symm) :=
  plantedSuppressIso φ (mem_map_tgtSet_iff rs φ) (rs.tgtTaxaEquiv φ)
    (tgtNetwork_digraph hTC₁ hn rs) (tgtNetwork_digraph ((φ.isTreeChild_iff).mp hTC₁) hn (rs.map φ))
    (tgtSupp_none rs) (tgtSupp_none (rs.map φ))
    (fun a ↦ by
      rw [tgtSupp_some, tgtSupp_some, φ.map_isReticNode_iff]
      exact and_congr_right fun _ ↦ exists_iso_iff φ fun u ↦ mem_map_crossEdge_iff rs φ u a.1)
    (fun a ↦ ⟨⟨N₁.leafOf a.1, a.2⟩, ⟨N₂.leafOf a.1, ((rs.tgtTaxaEquiv φ) a).2⟩,
      by rw [tgtNetwork_leafOf], by rw [tgtNetwork_leafOf]; rfl, φ.map_leafOf a.1⟩)

/-- Induced isomorphism on source subnetworks `A_{src}` under `φ : N₁.Iso N₂`. -/
noncomputable def srcNetworkIso (hTC₁ : N₁.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    (rs : RootSplit N₁) (φ : N₁.Iso N₂) :
    (rs.srcNetwork hTC₁ hn).Iso
      (((rs.map φ).srcNetwork ((φ.isTreeChild_iff).mp hTC₁) hn).relabel
        (rs.srcTaxaEquiv φ).symm) :=
  plantedSuppressIso φ (mem_map_srcSet_iff rs φ) (rs.srcTaxaEquiv φ)
    (srcNetwork_digraph hTC₁ hn rs) (srcNetwork_digraph ((φ.isTreeChild_iff).mp hTC₁) hn (rs.map φ))
    (srcSupp_none rs) (srcSupp_none (rs.map φ))
    (fun a ↦ by
      rw [srcSupp_some, srcSupp_some, φ.map_isTreeNode_iff]
      exact and_congr_right fun _ ↦ exists_iso_iff φ fun v ↦ mem_map_crossEdge_iff rs φ a.1 v)
    (fun a ↦ ⟨⟨N₁.leafOf a.1, a.2⟩, ⟨N₂.leafOf a.1, ((rs.srcTaxaEquiv φ) a).2⟩,
      by rw [srcNetwork_leafOf], by rw [srcNetwork_leafOf]; rfl, φ.map_leafOf a.1⟩)

end RootSplit
end IsoTransport

end Papers.arxiv_2609_04979
