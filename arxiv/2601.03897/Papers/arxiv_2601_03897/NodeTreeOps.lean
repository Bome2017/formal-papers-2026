module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Implementing Binary Search Trees in GP 2 (Extended Abstract)", arXiv:2601.03897v1,
   https://arxiv.org/abs/2601.03897v1, DOI: https://doi.org/10.4204/EPTCS.440.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03897.NodeTree
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs

/-!
# Search-Path, Right-Spine, Insert, Remove, and Swap Edge Lemmas on `NodeTree`

This module extends `NodeTree.lean` with the exact tree-update lemmas needed by the GP 2 rule
verification in `RuleSteps.lean` and `Correctness.lean`:

- `NodeTree.OnSearchPath`: invariant maintained by `{go_right1, go_left1}!`.
- `NodeTree.OnRightSpine`: invariant maintained by `go_right2!` during Case 3 deletion.
- Exact `bstEdgePairs`, `ids`, `IdsDistinct`, `keyAt`, and `keys` lemmas for
  `NodeTree.insertWithId`, `NodeTree.removeNode`, and `NodeTree.swapNodes`.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Search-Path Invariant (`{go_right1, go_left1}!`) -/

/-- Vertex `u` lies on the BST search path for key `x` in `nt`. -/
@[expose] public def NodeTree.OnSearchPath (x : ℤ) (u : ℕ) : NodeTree → Prop
  | .nil => False
  | .node (v, a) l r =>
    v = u ∨ (x < a ∧ NodeTree.OnSearchPath x u l) ∨ (a < x ∧ NodeTree.OnSearchPath x u r)

/-- Any vertex on a search path belongs to `NodeTree.ids nt`. -/
public theorem NodeTree.mem_ids_of_onSearchPath {x : ℤ} {u : ℕ} {nt : NodeTree}
    (h : NodeTree.OnSearchPath x u nt) : u ∈ NodeTree.ids nt := by
  induction nt with
  | nil => exact h.elim
  | node p l r ihl ihr =>
    rcases h with rfl | ⟨_, hl⟩ | ⟨_, hr⟩
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hl))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr hr))

/-- Stepping to the left child preserves `OnSearchPath` when `x < a`. -/
public theorem NodeTree.onSearchPath_left {x a : ℤ} {u vl : ℕ} {kl : ℤ} {ll lr r nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hpath : NodeTree.OnSearchPath x u nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) (.node (vl, kl) ll lr) r))
    (hx : x < a) : NodeTree.OnSearchPath x vl nt := by
  induction nt with
  | nil => exact hpath.elim
  | node p tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨hpeq, rfl, rfl⟩
      have hpa : p.2 = a := congrArg Prod.snd hpeq
      exact Or.inr (Or.inl ⟨hpa ▸ hx, Or.inl rfl⟩)
    · rcases hpath with rfl | ⟨hxp, hpl⟩ | ⟨hpx, hpr⟩
      · exact absurd rfl hpu
      · have huL : u ∈ NodeTree.ids tl := NodeTree.mem_ids_of_onSearchPath hpl
        obtain ⟨k', l', r', hsubL⟩ := NodeTree.exists_subtreeAt_of_mem huL
        rw [hsubL] at hsub; simp only [Option.or, Option.some.injEq] at hsub
        rw [hsub] at hsubL
        exact Or.inr (Or.inl ⟨hxp, ihl hndl hpl hsubL⟩)
      · have huR : u ∈ NodeTree.ids tr := NodeTree.mem_ids_of_onSearchPath hpr
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        rw [NodeTree.subtreeAt_eq_none_of_notMem huNotL] at hsub
        simp only [Option.or] at hsub
        exact Or.inr (Or.inr ⟨hpx, ihr hndr hpr hsub⟩)

/-- Stepping to the right child preserves `OnSearchPath` when `a < x`. -/
public theorem NodeTree.onSearchPath_right {x a : ℤ} {u vr : ℕ} {kr : ℤ} {l rl rr nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hpath : NodeTree.OnSearchPath x u nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l (.node (vr, kr) rl rr)))
    (hx : a < x) : NodeTree.OnSearchPath x vr nt := by
  induction nt with
  | nil => exact hpath.elim
  | node p tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨hpeq, rfl, rfl⟩
      have hpa : p.2 = a := congrArg Prod.snd hpeq
      exact Or.inr (Or.inr ⟨hpa ▸ hx, Or.inl rfl⟩)
    · rcases hpath with rfl | ⟨hxp, hpl⟩ | ⟨hpx, hpr⟩
      · exact absurd rfl hpu
      · have huL : u ∈ NodeTree.ids tl := NodeTree.mem_ids_of_onSearchPath hpl
        obtain ⟨k', l', r', hsubL⟩ := NodeTree.exists_subtreeAt_of_mem huL
        rw [hsubL] at hsub; simp only [Option.or, Option.some.injEq] at hsub
        rw [hsub] at hsubL
        exact Or.inr (Or.inl ⟨hxp, ihl hndl hpl hsubL⟩)
      · have huR : u ∈ NodeTree.ids tr := NodeTree.mem_ids_of_onSearchPath hpr
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        rw [NodeTree.subtreeAt_eq_none_of_notMem huNotL] at hsub
        simp only [Option.or] at hsub
        exact Or.inr (Or.inr ⟨hpx, ihr hndr hpr hsub⟩)

/-- At a search-path stopping node `(u, a)` where `x < a ∧ l = .nil` or `a < x ∧ r = .nil`,
the key `x` does not occur in `nt`. -/
public theorem NodeTree.notMem_elements_of_searchStop {x a : ℤ} {u : ℕ} {l r nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hpath : NodeTree.OnSearchPath x u nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r))
    (hstop : (x < a ∧ l = .nil) ∨ (a < x ∧ r = .nil)) :
    x ∉ SearchTree.elements (NodeTree.keys nt) := by
  induction nt with
  | nil => exact hpath.elim
  | node p tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    obtain ⟨hol, hor, hla, har⟩ := ho
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨hpeq, rfl, rfl⟩
      have hpa : p.2 = a := congrArg Prod.snd hpeq
      subst hpa
      simp only [NodeTree.keys_node, SearchTree.mem_elements_node, not_or]
      rcases hstop with ⟨hxa, rfl⟩ | ⟨hax, rfl⟩
      · refine ⟨ne_of_lt hxa, by simp [SearchTree.elements], fun hxr ↦ ?_⟩
        exact lt_asymm hxa (har x hxr)
      · refine ⟨ne_of_gt hax, fun hxl ↦ lt_asymm hax (hla x hxl),
          by simp [SearchTree.elements]⟩
    · rcases hpath with rfl | ⟨hxp, hpl⟩ | ⟨hpx, hpr⟩
      · exact absurd rfl hpu
      · have huL : u ∈ NodeTree.ids tl := NodeTree.mem_ids_of_onSearchPath hpl
        obtain ⟨k', l', r', hsubL⟩ := NodeTree.exists_subtreeAt_of_mem huL
        rw [hsubL] at hsub; simp only [Option.or, Option.some.injEq] at hsub
        rw [hsub] at hsubL
        have hnotL := ihl hndl hol hpl hsubL
        simp only [NodeTree.keys_node, SearchTree.mem_elements_node, not_or] at hnotL ⊢
        exact ⟨ne_of_lt hxp, hnotL, fun hxr ↦ lt_asymm hxp (har x hxr)⟩
      · have huR : u ∈ NodeTree.ids tr := NodeTree.mem_ids_of_onSearchPath hpr
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        rw [NodeTree.subtreeAt_eq_none_of_notMem huNotL] at hsub
        simp only [Option.or] at hsub
        have hnotR := ihr hndr hor hpr hsub
        simp only [NodeTree.keys_node, SearchTree.mem_elements_node, not_or] at hnotR ⊢
        exact ⟨ne_of_gt hpx, fun hxl ↦ lt_asymm hpx (hla x hxl), hnotR⟩

private theorem bstEdgePairs_node_split (g : ℕ) (p : ℕ × ℤ) (a b : NodeTree) :
    bstEdgePairs g (.node p a b) =
      insert (g, p.1) (bstEdgePairs p.1 a ∪ bstEdgePairs p.1 b) := by
  cases a <;> cases b <;>
    (ext e; simp only [bstEdgePairs_node, NodeTree.internalEdges_node, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]; tauto)

/-- At a search-path stopping node `(u, a)` with empty child on the side of `x`, `insertWithId w x`
adds exactly the single vertex `w` to `ids` and the single edge `(u, w)` to `bstEdgePairs g nt`. -/
public theorem NodeTree.insertWithId_at_searchStop {g u w : ℕ} {x a : ℤ} {l r nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt)
    (hpath : NodeTree.OnSearchPath x u nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r))
    (hstop : (x < a ∧ l = .nil) ∨ (a < x ∧ r = .nil)) :
    NodeTree.ids (NodeTree.insertWithId w x nt) = insert w (NodeTree.ids nt) ∧
    NodeTree.topId (NodeTree.insertWithId w x nt) = NodeTree.topId nt ∧
    bstEdgePairs g (NodeTree.insertWithId w x nt) = insert (u, w) (bstEdgePairs g nt) := by
  induction nt generalizing g with
  | nil => exact hpath.elim
  | node p tl tr ihl ihr =>
    rcases p with ⟨pv, pk⟩
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpu
    · simp only [Option.some.injEq, BinaryTree.node.injEq, Prod.mk.injEq] at hsub
      rcases hsub with ⟨⟨_, rfl⟩, rfl, rfl⟩
      subst hpu
      rcases hstop with ⟨hxa, rfl⟩ | ⟨hax, rfl⟩
      · simp only [NodeTree.insertWithId_node, NodeTree.insertWithId_nil, hxa, ↓reduceIte,
          NodeTree.ids_node]
        refine ⟨by ext z; simp; tauto, rfl, ?_⟩
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, bstEdgePairs_node_split]
        have hnil : ∀ v, bstEdgePairs v .nil = ∅ := fun _ ↦ rfl
        simp only [hnil, Finset.empty_union, Finset.union_empty]
        ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      · have hnotlt : ¬ x < pk := not_lt.mpr (le_of_lt hax)
        simp only [NodeTree.insertWithId_node, NodeTree.insertWithId_nil, hnotlt, hax, ↓reduceIte,
          NodeTree.ids_node]
        refine ⟨by ext z; simp; tauto, rfl, ?_⟩
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, bstEdgePairs_node_split]
        have hnil : ∀ v, bstEdgePairs v .nil = ∅ := fun _ ↦ rfl
        simp only [hnil, Finset.union_empty]
        ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · rcases hpath with rfl | ⟨hxp, hpl⟩ | ⟨hpx, hpr⟩
      · exact absurd rfl hpu
      · have huL : u ∈ NodeTree.ids tl := NodeTree.mem_ids_of_onSearchPath hpl
        obtain ⟨k', l', r', hsubL⟩ := NodeTree.exists_subtreeAt_of_mem huL
        rw [hsubL] at hsub; simp only [Option.or, Option.some.injEq] at hsub
        rw [hsub] at hsubL
        obtain ⟨hids, _, hbst⟩ := ihl (g := pv) hndl hpl hsubL
        simp only [NodeTree.insertWithId_node, hxp, ↓reduceIte]
        refine ⟨by simp only [NodeTree.ids_node, hids]; ext z; simp; tauto, rfl, ?_⟩
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, hbst]
        ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      · have huR : u ∈ NodeTree.ids tr := NodeTree.mem_ids_of_onSearchPath hpr
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        rw [NodeTree.subtreeAt_eq_none_of_notMem huNotL] at hsub
        simp only [Option.or] at hsub
        obtain ⟨hids, _, hbst⟩ := ihr (g := pv) hndr hpr hsub
        have hnotlt : ¬ x < pk := not_lt.mpr (le_of_lt hpx)
        simp only [NodeTree.insertWithId_node, hnotlt, hpx, ↓reduceIte]
        refine ⟨by simp only [NodeTree.ids_node, hids]; ext z; simp; tauto, rfl, ?_⟩
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, hbst]
        ext e; simp only [Finset.mem_insert, Finset.mem_union]; tauto

/-- `keyAt` of every pre-existing node is preserved by `insertWithId`, and `keyAt w` equals `some x`
at a search-path stopping node. -/
public theorem NodeTree.keyAt_insertWithId {w u : ℕ} {x a : ℤ} {l r nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hw : w ∉ NodeTree.ids nt)
    (hpath : NodeTree.OnSearchPath x u nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, a) l r))
    (hstop : (x < a ∧ l = .nil) ∨ (a < x ∧ r = .nil)) (v : ℕ) :
    NodeTree.keyAt v (NodeTree.insertWithId w x nt) =
      if v = w then some x else NodeTree.keyAt v nt := by
  induction nt with
  | nil => exact hpath.elim
  | node p tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    simp only [NodeTree.ids_node, Finset.mem_insert, Finset.mem_union, not_or] at hw
    obtain ⟨hwp, hwl, hwr⟩ := hw
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨hpeq, rfl, rfl⟩
      subst hpu
      have hpa : p.2 = a := congrArg Prod.snd hpeq
      subst hpa
      rcases hstop with ⟨hxa, rfl⟩ | ⟨hax, rfl⟩
      · simp only [NodeTree.insertWithId_node, NodeTree.insertWithId_nil, hxa, ↓reduceIte,
          NodeTree.keyAt_node]
        by_cases hpv : p.1 = v
        · subst hpv; simp [Ne.symm hwp]
        · by_cases hvw : v = w
          · subst hvw; simp [hpv]
          · simp [hpv, hvw, Ne.symm hvw]
      · have hnotlt : ¬ x < p.2 := not_lt.mpr (le_of_lt hax)
        simp only [NodeTree.insertWithId_node, NodeTree.insertWithId_nil, hnotlt, hax, ↓reduceIte,
          NodeTree.keyAt_node]
        by_cases hpv : p.1 = v
        · subst hpv; simp [Ne.symm hwp]
        · by_cases hvw : v = w
          · subst hvw
            have hnone : NodeTree.keyAt v tl = none :=
              NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hwl)
            simp [hpv, hnone]
          · cases NodeTree.keyAt v tl <;> simp [hpv, hvw, Ne.symm hvw]
    · rcases hpath with rfl | ⟨hxp, hpl⟩ | ⟨hpx, hpr⟩
      · exact absurd rfl hpu
      · have huL : u ∈ NodeTree.ids tl := NodeTree.mem_ids_of_onSearchPath hpl
        obtain ⟨k', l', r', hsubL⟩ := NodeTree.exists_subtreeAt_of_mem huL
        rw [hsubL] at hsub; simp only [Option.or, Option.some.injEq] at hsub
        rw [hsub] at hsubL
        have ih := ihl hndl hwl hpl hsubL
        simp only [NodeTree.insertWithId_node, hxp, ↓reduceIte, NodeTree.keyAt_node]
        by_cases hpv : p.1 = v
        · subst hpv; simp [Ne.symm hwp]
        · simp only [hpv, ↓reduceIte, ih]
          split_ifs with hvw
          · rfl
          · rfl
      · have huR : u ∈ NodeTree.ids tr := NodeTree.mem_ids_of_onSearchPath hpr
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        rw [NodeTree.subtreeAt_eq_none_of_notMem huNotL] at hsub
        simp only [Option.or] at hsub
        have ih := ihr hndr hwr hpr hsub
        have hnotlt : ¬ x < p.2 := not_lt.mpr (le_of_lt hpx)
        simp only [NodeTree.insertWithId_node, hnotlt, hpx, ↓reduceIte, NodeTree.keyAt_node]
        by_cases hpv : p.1 = v
        · subst hpv; simp [Ne.symm hwp]
        · simp only [hpv, ↓reduceIte, ih]
          cases hls : NodeTree.subtreeAt v tl with
          | some sl =>
            have hvL : v ∈ NodeTree.ids tl :=
              (NodeTree.subtreeAt_spec hls).2.1 (by
                obtain ⟨kv, lv, rv, rfl⟩ := (NodeTree.subtreeAt_spec hls).1; simp)
            have hvw : v ≠ w := fun h ↦ hwl (h ▸ hvL)
            obtain ⟨kv, lv, rv, rfl⟩ := (NodeTree.subtreeAt_spec hls).1
            rw [NodeTree.keyAt_of_subtreeAt_node hls]
            simp [hvw]
          | none =>
            rw [NodeTree.keyAt_of_subtreeAt_none hls]
            simp

/-! ### Removal Lemmas (`delete_leaf` and `delete_midl`) -/

/-- Removing a vertex `u` with at most one child removes `u` from `NodeTree.ids`. -/
public theorem NodeTree.ids_removeNode {nt l r : NodeTree} {u : ℕ} {k : ℤ}
    (hnd : NodeTree.IdsDistinct nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, k) l r))
    (hdeg : l = .nil ∨ r = .nil) :
    NodeTree.ids (NodeTree.removeNode u nt) = (NodeTree.ids nt).erase u ∧
    NodeTree.IdsDistinct (NodeTree.removeNode u nt) := by
  induction nt with
  | nil => simp at hsub
  | node p tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨_, rfl, rfl⟩
      subst hpu
      rcases hdeg with rfl | rfl
      · simp only [NodeTree.removeNode_node, ↓reduceIte, NodeTree.ids_node, NodeTree.ids_nil,
          Finset.empty_union]
        exact ⟨(Finset.erase_insert hnr).symm, hndr⟩
      · simp only [NodeTree.removeNode_node, ↓reduceIte, NodeTree.ids_node, NodeTree.ids_nil,
          Finset.union_empty]
        cases tl with
        | nil => simp
        | node pl ll lr => exact ⟨(Finset.erase_insert hnl).symm, hndl⟩
    · cases h1 : NodeTree.subtreeAt u tl with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have huL : u ∈ NodeTree.ids tl := (NodeTree.subtreeAt_spec h1).2.1 (by simp)
        have huNotR : u ∉ NodeTree.ids tr := Finset.disjoint_left.mp hdisj huL
        obtain ⟨hidsL, hndL⟩ := ihl hndl h1
        have hremR := NodeTree.removeNode_eq_self_of_notMem huNotR
        simp only [NodeTree.removeNode_node, hpu, ↓reduceIte, hremR, NodeTree.ids_node,
          NodeTree.idsDistinct_node,
          hidsL]
        refine ⟨?_, hndL, hndr, fun h ↦ hnl (Finset.mem_of_mem_erase h), hnr,
          Finset.disjoint_of_subset_left (Finset.erase_subset u _) hdisj⟩
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, hzl⟩ | hzr)
          · exact ⟨hpu, Or.inl rfl⟩
          · exact ⟨hne, Or.inr (Or.inl hzl)⟩
          · exact ⟨fun h ↦ huNotR (h ▸ hzr), Or.inr (Or.inr hzr)⟩
        · rintro ⟨hne, rfl | hzl | hzr⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hne, hzl⟩)
          · exact Or.inr (Or.inr hzr)
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have huR : u ∈ NodeTree.ids tr :=
          (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        obtain ⟨hidsR, hndR⟩ := ihr hndr hsub
        have hremL := NodeTree.removeNode_eq_self_of_notMem huNotL
        simp only [NodeTree.removeNode_node, hpu, ↓reduceIte, hremL, NodeTree.ids_node,
          NodeTree.idsDistinct_node,
          hidsR]
        refine ⟨?_, hndl, hndR, hnl, fun h ↦ hnr (Finset.mem_of_mem_erase h),
          Finset.disjoint_of_subset_right (Finset.erase_subset u _) hdisj⟩
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | hzl | ⟨hne, hzr⟩)
          · exact ⟨hpu, Or.inl rfl⟩
          · exact ⟨fun h ↦ huNotL (h ▸ hzl), Or.inr (Or.inl hzl)⟩
          · exact ⟨hne, Or.inr (Or.inr hzr)⟩
        · rintro ⟨hne, rfl | hzl | hzr⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hzl)
          · exact Or.inr (Or.inr ⟨hne, hzr⟩)

/-- `keyAt` of every surviving node `v ≠ u` is preserved by `removeNode u`. -/
public theorem NodeTree.keyAt_removeNode {nt l r : NodeTree} {u v : ℕ} {k : ℤ}
    (hnd : NodeTree.IdsDistinct nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, k) l r))
    (hdeg : l = .nil ∨ r = .nil) (hvu : v ≠ u) :
    NodeTree.keyAt v (NodeTree.removeNode u nt) = NodeTree.keyAt v nt := by
  induction nt with
  | nil => simp at hsub
  | node p tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨_, rfl, rfl⟩
      subst hpu
      rcases hdeg with rfl | rfl
      · simp [NodeTree.removeNode_node, NodeTree.keyAt_node, Ne.symm hvu]
      · cases tl with
        | nil =>
          simp [NodeTree.removeNode_node, NodeTree.keyAt_node, Ne.symm hvu]
        | node pl ll lr =>
          simp only [NodeTree.removeNode_node, ↓reduceIte]
          conv_rhs => rw [NodeTree.keyAt_node]
          simp only [Ne.symm hvu, ↓reduceIte, NodeTree.keyAt_nil]
          cases NodeTree.keyAt v (.node pl ll lr) <;> rfl
    · cases h1 : NodeTree.subtreeAt u tl with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have huL : u ∈ NodeTree.ids tl := (NodeTree.subtreeAt_spec h1).2.1 (by simp)
        have huNotR : u ∉ NodeTree.ids tr := Finset.disjoint_left.mp hdisj huL
        have hremR := NodeTree.removeNode_eq_self_of_notMem huNotR
        have ih := ihl hndl h1
        simp only [NodeTree.removeNode_node, hpu, ↓reduceIte, hremR, NodeTree.keyAt_node, ih]
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have huR : u ∈ NodeTree.ids tr := (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        have hremL := NodeTree.removeNode_eq_self_of_notMem huNotL
        have ih := ihr hndr hsub
        simp only [NodeTree.removeNode_node, hpu, ↓reduceIte, hremL, NodeTree.keyAt_node, ih]

/-- Edge-pair update for `delete_leaf` (removing leaf `u` with parent `p`). -/
public theorem NodeTree.bstEdgePairs_removeNode_leaf {g p u : ℕ} {k : ℤ} {nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hg : g ∉ NodeTree.ids nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, k) .nil .nil))
    (hpar : (p, u) ∈ bstEdgePairs g nt) :
    bstEdgePairs g (NodeTree.removeNode u nt) = (bstEdgePairs g nt).erase (p, u) := by
  induction nt generalizing g with
  | nil => simp at hsub
  | node q tl tr ihl ihr =>
    have ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hqu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨_, rfl, rfl⟩
      subst hqu
      have hpg : p = g := bstEdgePairs_unique_parent hnd hpar (by simp [bstEdgePairs_node])
      subst hpg
      simp [NodeTree.removeNode_node, bstEdgePairs_node, NodeTree.internalEdges_node]
    · cases h1 : NodeTree.subtreeAt u tl with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have huL : u ∈ NodeTree.ids tl := (NodeTree.subtreeAt_spec h1).2.1 (by simp)
        have huNotR : u ∉ NodeTree.ids tr := Finset.disjoint_left.mp hdisj huL
        have hremR := NodeTree.removeNode_eq_self_of_notMem huNotR
        have hparL : (p, u) ∈ bstEdgePairs q.1 tl := by
          obtain ⟨p', hp'⟩ := bstEdgePairs_exists_parent (g := q.1) huL
          have hp'In : (p', u) ∈ bstEdgePairs g (.node q tl tr) := by
            rw [bstEdgePairs_node_split]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp')
          exact (bstEdgePairs_unique_parent hnd hpar hp'In) ▸ hp'
        have ih := ihl hndl hnl h1 hparL
        have hpu_ne_gq : (p, u) ≠ (g, q.1) := fun h ↦ hqu (Prod.mk.inj h).2.symm
        have hpu_notR : (p, u) ∉ bstEdgePairs q.1 tr := fun h ↦
          huNotR (mem_bstEdgePairs_endpoints h).2
        simp only [NodeTree.removeNode_node, hqu, ↓reduceIte, hremR]
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, ih]
        ext e
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, h1'⟩ | h2')
          · exact ⟨hpu_ne_gq.symm, Or.inl rfl⟩
          · exact ⟨hne, Or.inr (Or.inl h1')⟩
          · exact ⟨fun h ↦ hpu_notR (h ▸ h2'), Or.inr (Or.inr h2')⟩
        · rintro ⟨hne, rfl | h1' | h2'⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hne, h1'⟩)
          · exact Or.inr (Or.inr h2')
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have huR : u ∈ NodeTree.ids tr :=
          (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        have hremL := NodeTree.removeNode_eq_self_of_notMem huNotL
        have hparR : (p, u) ∈ bstEdgePairs q.1 tr := by
          obtain ⟨p', hp'⟩ := bstEdgePairs_exists_parent (g := q.1) huR
          have hp'In : (p', u) ∈ bstEdgePairs g (.node q tl tr) := by
            rw [bstEdgePairs_node_split]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hp')
          exact (bstEdgePairs_unique_parent hnd hpar hp'In) ▸ hp'
        have ih := ihr hndr hnr hsub hparR
        have hpu_ne_gq : (p, u) ≠ (g, q.1) := fun h ↦ hqu (Prod.mk.inj h).2.symm
        have hpu_notL : (p, u) ∉ bstEdgePairs q.1 tl := fun h ↦
          huNotL (mem_bstEdgePairs_endpoints h).2
        simp only [NodeTree.removeNode_node, hqu, ↓reduceIte, hremL]
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, ih]
        ext e
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | h1' | ⟨hne, h2'⟩)
          · exact ⟨hpu_ne_gq.symm, Or.inl rfl⟩
          · exact ⟨fun h ↦ hpu_notL (h ▸ h1'), Or.inr (Or.inl h1')⟩
          · exact ⟨hne, Or.inr (Or.inr h2')⟩
        · rintro ⟨hne, rfl | h1' | h2'⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr ⟨hne, h2'⟩)

/-- Edge-pair update for `delete_midl` (splicing out one-child node `u` with parent `p` and
sole child `c`). -/
public theorem NodeTree.bstEdgePairs_removeNode_oneChild {g p u c : ℕ} {k : ℤ} {l r nt : NodeTree}
    (hnd : NodeTree.IdsDistinct nt) (hg : g ∉ NodeTree.ids nt)
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, k) l r))
    (hchild : (l.topId = some c ∧ r = .nil) ∨ (l = .nil ∧ r.topId = some c))
    (hpar : (p, u) ∈ bstEdgePairs g nt) :
    bstEdgePairs g (NodeTree.removeNode u nt) =
      insert (p, c) (((bstEdgePairs g nt).erase (p, u)).erase (u, c)) := by
  induction nt generalizing g with
  | nil => simp at hsub
  | node q tl tr ihl ihr =>
    have ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hqu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨_, rfl, rfl⟩
      subst hqu
      have hpg : p = g := bstEdgePairs_unique_parent hnd hpar (by simp [bstEdgePairs_node])
      subst hpg
      rcases hchild with ⟨htopL, rfl⟩ | ⟨rfl, htopR⟩
      · cases tl with
        | nil => simp at htopL
        | node pl ll lr =>
          simp only [NodeTree.topId_node, Option.some.injEq] at htopL; subst htopL
          have hnot1 : (p, q.1) ∉ NodeTree.internalEdges (.node pl ll lr) := fun h ↦
            hnl (NodeTree.mem_ids_of_mem_internalEdges h).2
          have hnot2 : (q.1, pl.1) ∉ NodeTree.internalEdges (.node pl ll lr) :=
            NodeTree.not_mem_internalEdges_top hndl q.1
          rw [bstEdgePairs_node_split]
          simp only [NodeTree.removeNode_node, ↓reduceIte, bstEdgePairs_node, bstEdgePairs_nil,
            Finset.union_empty]
          ext e
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | hi)
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h ↦ hnot2 (h ▸ hi), fun h ↦ hnot1 (h ▸ hi), Or.inr (Or.inr hi)⟩
          · rintro (rfl | ⟨hne1, hne2, rfl | rfl | hi⟩)
            · exact Or.inl rfl
            · exact absurd rfl hne2
            · exact absurd rfl hne1
            · exact Or.inr hi
      · cases tr with
        | nil => simp at htopR
        | node pr rl rr =>
          simp only [NodeTree.topId_node, Option.some.injEq] at htopR; subst htopR
          have hnot1 : (p, q.1) ∉ NodeTree.internalEdges (.node pr rl rr) := fun h ↦
            hnr (NodeTree.mem_ids_of_mem_internalEdges h).2
          have hnot2 : (q.1, pr.1) ∉ NodeTree.internalEdges (.node pr rl rr) :=
            NodeTree.not_mem_internalEdges_top hndr q.1
          rw [bstEdgePairs_node_split]
          simp only [NodeTree.removeNode_node, ↓reduceIte, bstEdgePairs_node, bstEdgePairs_nil,
            Finset.empty_union]
          ext e
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | hi)
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h ↦ hnot2 (h ▸ hi), fun h ↦ hnot1 (h ▸ hi), Or.inr (Or.inr hi)⟩
          · rintro (rfl | ⟨hne1, hne2, rfl | rfl | hi⟩)
            · exact Or.inl rfl
            · exact absurd rfl hne2
            · exact absurd rfl hne1
            · exact Or.inr hi
    · cases h1 : NodeTree.subtreeAt u tl with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have hsp := NodeTree.subtreeAt_spec h1
        have huL : u ∈ NodeTree.ids tl := hsp.2.1 (by simp)
        have hcL : c ∈ NodeTree.ids tl := by
          apply hsp.2.1
          rcases hchild with ⟨htL, _⟩ | ⟨_, htR⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (NodeTree.mem_ids_of_topId htL))
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (NodeTree.mem_ids_of_topId htR))
        have huNotR : u ∉ NodeTree.ids tr := Finset.disjoint_left.mp hdisj huL
        have hcNotR : c ∉ NodeTree.ids tr := Finset.disjoint_left.mp hdisj hcL
        have hremR := NodeTree.removeNode_eq_self_of_notMem huNotR
        have hparL : (p, u) ∈ bstEdgePairs q.1 tl := by
          obtain ⟨p', hp'⟩ := bstEdgePairs_exists_parent (g := q.1) huL
          have hp'In : (p', u) ∈ bstEdgePairs g (.node q tl tr) := by
            rw [bstEdgePairs_node_split]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp')
          exact (bstEdgePairs_unique_parent hnd hpar hp'In) ▸ hp'
        have ih := ihl hndl hnl h1 hparL
        have hpu_ne_gq : (p, u) ≠ (g, q.1) := fun h ↦ hqu (Prod.mk.inj h).2.symm
        have huc_ne_gq : (u, c) ≠ (g, q.1) := fun h ↦ hnl ((Prod.mk.inj h).2 ▸ hcL)
        have hpu_notR : (p, u) ∉ bstEdgePairs q.1 tr := fun h ↦
          huNotR (mem_bstEdgePairs_endpoints h).2
        have huc_notR : (u, c) ∉ bstEdgePairs q.1 tr := fun h ↦
          hcNotR (mem_bstEdgePairs_endpoints h).2
        simp only [NodeTree.removeNode_node, hqu, ↓reduceIte, hremR]
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, ih]
        ext e
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | (rfl | ⟨hne1, hne2, h1'⟩) | h2')
          · exact Or.inr ⟨huc_ne_gq.symm, hpu_ne_gq.symm, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne1, hne2, Or.inr (Or.inl h1')⟩
          · exact Or.inr
              ⟨fun h ↦ huc_notR (h ▸ h2'), fun h ↦ hpu_notR (h ▸ h2'), Or.inr (Or.inr h2')⟩
        · rintro (rfl | ⟨hne1, hne2, rfl | h1' | h2'⟩)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr ⟨hne1, hne2, h1'⟩))
          · exact Or.inr (Or.inr h2')
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have hsp := NodeTree.subtreeAt_spec hsub
        have huR : u ∈ NodeTree.ids tr := hsp.2.1 (by simp)
        have hcR : c ∈ NodeTree.ids tr := by
          apply hsp.2.1
          rcases hchild with ⟨htL, _⟩ | ⟨_, htR⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (NodeTree.mem_ids_of_topId htL))
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (NodeTree.mem_ids_of_topId htR))
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        have hcNotL : c ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj hcR
        have hremL := NodeTree.removeNode_eq_self_of_notMem huNotL
        have hparR : (p, u) ∈ bstEdgePairs q.1 tr := by
          obtain ⟨p', hp'⟩ := bstEdgePairs_exists_parent (g := q.1) huR
          have hp'In : (p', u) ∈ bstEdgePairs g (.node q tl tr) := by
            rw [bstEdgePairs_node_split]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hp')
          exact (bstEdgePairs_unique_parent hnd hpar hp'In) ▸ hp'
        have ih := ihr hndr hnr hsub hparR
        have hpu_ne_gq : (p, u) ≠ (g, q.1) := fun h ↦ hqu (Prod.mk.inj h).2.symm
        have huc_ne_gq : (u, c) ≠ (g, q.1) := fun h ↦ hnr ((Prod.mk.inj h).2 ▸ hcR)
        have hpu_notL : (p, u) ∉ bstEdgePairs q.1 tl := fun h ↦
          huNotL (mem_bstEdgePairs_endpoints h).2
        have huc_notL : (u, c) ∉ bstEdgePairs q.1 tl := fun h ↦
          hcNotL (mem_bstEdgePairs_endpoints h).2
        simp only [NodeTree.removeNode_node, hqu, ↓reduceIte, hremL]
        rw [bstEdgePairs_node_split, bstEdgePairs_node_split, ih]
        ext e
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | h1' | (rfl | ⟨hne1, hne2, h2'⟩))
          · exact Or.inr ⟨huc_ne_gq.symm, hpu_ne_gq.symm, Or.inl rfl⟩
          · exact Or.inr
              ⟨fun h ↦ huc_notL (h ▸ h1'), fun h ↦ hpu_notL (h ▸ h1'), Or.inr (Or.inl h1')⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne1, hne2, Or.inr (Or.inr h2')⟩
        · rintro (rfl | ⟨hne1, hne2, rfl | h1' | h2'⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr (Or.inr ⟨hne1, hne2, h2'⟩))

/-- Removing a leaf or one-child node `(u, ku)` from an ordered `NodeTree` yields `eraseLeftMax`. -/
public theorem NodeTree.keys_removeNode_eq_eraseLeftMax {nt l r : NodeTree} {u : ℕ} {ku : ℤ}
    (hnd : NodeTree.IdsDistinct nt) (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, ku) l r))
    (hdeg : l = .nil ∨ r = .nil) :
    NodeTree.keys (NodeTree.removeNode u nt) = eraseLeftMax ku (NodeTree.keys nt) := by
  induction nt with
  | nil => simp at hsub
  | node q tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    obtain ⟨hol, hor, hla, har⟩ := ho
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hqu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨hqeq, rfl, rfl⟩
      subst hqu
      have hqk : q.2 = ku := congrArg Prod.snd hqeq
      subst hqk
      rcases hdeg with rfl | rfl
      · cases tr <;> simp [NodeTree.removeNode_node, eraseLeftMax_node]
      · cases tl <;> simp [NodeTree.removeNode_node, eraseLeftMax_node]
    · cases h1 : NodeTree.subtreeAt u tl with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have huL : u ∈ NodeTree.ids tl := (NodeTree.subtreeAt_spec h1).2.1 (by simp)
        have hku_lt : ku < q.2 := hla ku (NodeTree.key_mem_elements_of_subtreeAt h1)
        have hremR := NodeTree.removeNode_eq_self_of_notMem (Finset.disjoint_left.mp hdisj huL)
        have ih := ihl hndl hol h1
        simp only [NodeTree.removeNode_node, hqu, ↓reduceIte, hremR, NodeTree.keys_node,
          eraseLeftMax_node, hku_lt] at ih ⊢
        exact congrArg₂ (BinaryTree.node q.2) ih rfl
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have huR : u ∈ NodeTree.ids tr :=
          (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
        have hku_gt : q.2 < ku := har ku (NodeTree.key_mem_elements_of_subtreeAt hsub)
        have hnotlt : ¬ ku < q.2 := not_lt.mpr (le_of_lt hku_gt)
        have hremL := NodeTree.removeNode_eq_self_of_notMem (Finset.disjoint_right.mp hdisj huR)
        have ih := ihr hndr hor hsub
        simp only [NodeTree.removeNode_node, hqu, ↓reduceIte, hremL, NodeTree.keys_node,
          eraseLeftMax_node, hnotlt, hku_gt] at ih ⊢
        exact congrArg₂ (BinaryTree.node q.2) rfl ih

/-! ### Right-Spine and Post-Swap `keyAt` / `subtreeAt` Lemmas -/

/-- Vertex `u` lies on the right spine starting at the top of `nt` (invariant of `go_right2!`). -/
@[expose] public def NodeTree.OnRightSpine (u : ℕ) : NodeTree → Prop
  | .nil => False
  | .node (v, _) _ r => v = u ∨ NodeTree.OnRightSpine u r

/-- A vertex on the right spine of `.node p l r` with empty right subtree is the unique rightmost
node `NodeTree.rightmost p r`. -/
public theorem NodeTree.eq_rightmost_of_onRightSpine {p : ℕ × ℤ} {l r lm : NodeTree}
    {m : ℕ} {km : ℤ} (hnd : NodeTree.IdsDistinct (.node p l r))
    (hsp : NodeTree.OnRightSpine m (.node p l r))
    (hsub : NodeTree.subtreeAt m (.node p l r) = some (.node (m, km) lm .nil)) :
    (m, km) = NodeTree.rightmost p r := by
  induction r generalizing p l with
  | nil =>
    rcases hsp with rfl | hfalse
    · simp only [NodeTree.subtreeAt_node, ↓reduceIte, Option.some.injEq,
        BinaryTree.node.injEq] at hsub
      exact hsub.1.symm
    · exact hfalse.elim
  | node q rl rr _ ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    rcases hsp with rfl | hspR
    · simp at hsub
    · have hmR : m ∈ NodeTree.ids (.node q rl rr) := by
        have aux : ∀ (t : NodeTree), NodeTree.OnRightSpine m t → m ∈ NodeTree.ids t := by
          intro t ht
          induction t with
          | nil => exact ht.elim
          | node x a b _ ib =>
            rcases ht with rfl | h'
            · simp
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ib h'))
        exact aux _ hspR
      have hmp : p.1 ≠ m := fun h ↦ hnr (h ▸ hmR)
      have hmNotL : m ∉ NodeTree.ids l := Finset.disjoint_right.mp hdisj hmR
      simp only [NodeTree.subtreeAt_node, hmp, ↓reduceIte,
        NodeTree.subtreeAt_eq_none_of_notMem hmNotL, Option.or] at hsub
      exact ihr hr hspR hsub

/-- `keyAt` of every vertex in `nt.swapNodes u ku m km` agrees with `nt.keyAt` when `u` holds `ku`
and `m` holds `km` (since each vertex ID keeps its own key!). -/
public theorem NodeTree.keyAt_swapNodes {nt : NodeTree} {u m : ℕ} {ku km : ℤ}
    (hnd : NodeTree.IdsDistinct nt)
    (hku : NodeTree.keyAt u nt = some ku) (hkm : NodeTree.keyAt m nt = some km) (v : ℕ) :
    NodeTree.keyAt v (NodeTree.swapNodes u ku m km nt) = NodeTree.keyAt v nt := by
  have hsubtree_swap : ∀ (t : NodeTree) (w : ℕ) (kw : ℤ),
      NodeTree.IdsDistinct t →
      (u ∈ NodeTree.ids t → NodeTree.keyAt u t = some ku) →
      (m ∈ NodeTree.ids t → NodeTree.keyAt m t = some km) →
      NodeTree.keyAt w (NodeTree.swapNodes u ku m km t) =
        if w = u then (if m ∈ NodeTree.ids t then some ku else none)
        else if w = m then (if u ∈ NodeTree.ids t then some km else none)
        else NodeTree.keyAt w t := by
    intro t w kw
    induction t with
    | nil =>
      intro _ _ _
      simp
    | node p tl tr ihl ihr =>
      intro hnd' hu' hm'
      obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd'
      have huL : u ∈ NodeTree.ids tl → NodeTree.keyAt u tl = some ku := by
        intro hmem
        have := hu' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))
        have hpu : p.1 ≠ u := fun h ↦ hnl (h ▸ hmem)
        obtain ⟨k', l', r', hs⟩ := NodeTree.exists_subtreeAt_of_mem hmem
        simpa [NodeTree.keyAt_node, hpu, NodeTree.keyAt_of_subtreeAt_node hs] using this
      have huR : u ∈ NodeTree.ids tr → NodeTree.keyAt u tr = some ku := by
        intro hmem
        have := hu' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))
        have hpu : p.1 ≠ u := fun h ↦ hnr (h ▸ hmem)
        have hnotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj hmem
        simpa [NodeTree.keyAt_node, hpu,
          NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hnotL)] using this
      have hmL : m ∈ NodeTree.ids tl → NodeTree.keyAt m tl = some km := by
        intro hmem
        have := hm' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))
        have hpm : p.1 ≠ m := fun h ↦ hnl (h ▸ hmem)
        obtain ⟨k', l', r', hs⟩ := NodeTree.exists_subtreeAt_of_mem hmem
        simpa [NodeTree.keyAt_node, hpm, NodeTree.keyAt_of_subtreeAt_node hs] using this
      have hmR : m ∈ NodeTree.ids tr → NodeTree.keyAt m tr = some km := by
        intro hmem
        have := hm' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))
        have hpm : p.1 ≠ m := fun h ↦ hnr (h ▸ hmem)
        have hnotL : m ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj hmem
        simpa [NodeTree.keyAt_node, hpm,
          NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hnotL)] using this
      have ihL := ihl hndl huL hmL
      have ihR := ihr hndr huR hmR
      have hsw_idsL := NodeTree.ids_swapNodes u ku m km tl
      have hsw_idsR := NodeTree.ids_swapNodes u ku m km tr
      have hmemSw : ∀ (s : Finset ℕ), w ∈ s.image (Equiv.swap u m) ↔ Equiv.swap u m w ∈ s := by
        intro s
        constructor
        · intro h; rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩; simpa using hy
        · intro h; exact Finset.mem_image.mpr ⟨Equiv.swap u m w, h, Equiv.swap_apply_self _ _ _⟩
      -- Case split on whether the swapped root equals `w`.
      by_cases hroot : Equiv.swap u m p.1 = w
      · have hroot' : (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1 = w := by
          split_ifs with h1 h2
          · simpa [h1, Equiv.swap_apply_left] using hroot
          · simpa [h2, Equiv.swap_apply_right] using hroot
          · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hroot
        simp only [NodeTree.swapNodes_node, NodeTree.keyAt_node, hroot', ↓reduceIte]
        by_cases hpu : p.1 = u
        · subst hpu
          have hwm : w = m := by simpa [Equiv.swap_apply_left] using hroot.symm
          subst hwm
          by_cases hwp : w = p.1
          · subst hwp
            have h1 := hu' (by simp)
            have h2 := hm' (by simp)
            simp only [NodeTree.keyAt_node, ↓reduceIte] at h1 h2
            simp_all
          · simp [hwp]
        · by_cases hpm : p.1 = m
          · subst hpm
            have hwu : w = u := by simpa [Equiv.swap_apply_right] using hroot.symm
            subst hwu
            simp [hpu]
          · have hwp : w = p.1 := by simpa [Equiv.swap_apply_of_ne_of_ne hpu hpm] using hroot.symm
            subst hwp
            simp [hpu, hpm]
      · have hroot' : (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1 ≠ w := by
          split_ifs with h1 h2
          · simpa [h1, Equiv.swap_apply_left] using hroot
          · simpa [h2, Equiv.swap_apply_right] using hroot
          · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hroot
        simp only [NodeTree.swapNodes_node, NodeTree.keyAt_node, hroot', ↓reduceIte]
        by_cases hswL : Equiv.swap u m w ∈ NodeTree.ids tl
        · have hwSwL : w ∈ NodeTree.ids (NodeTree.swapNodes u ku m km tl) := by
            rw [hsw_idsL, hmemSw]; exact hswL
          obtain ⟨k1, l1, r1, hs1⟩ := NodeTree.exists_subtreeAt_of_mem hwSwL
          have hk1 := NodeTree.keyAt_of_subtreeAt_node hs1
          rw [hk1, Option.some_or, ← hk1, ihL]
          by_cases hwu : w = u
          · subst hwu
            have hmIn : m ∈ NodeTree.ids tl := by simpa [Equiv.swap_apply_left] using hswL
            simp [hmIn]
          · by_cases hwm : w = m
            · subst hwm
              have huIn : u ∈ NodeTree.ids tl := by simpa [Equiv.swap_apply_right] using hswL
              simp [hwu, huIn]
            · have hwIn : w ∈ NodeTree.ids tl := by
                simpa [Equiv.swap_apply_of_ne_of_ne hwu hwm] using hswL
              have hpw : p.1 ≠ w := fun h ↦ hnl (h ▸ hwIn)
              obtain ⟨k2, l2, r2, hs2⟩ := NodeTree.exists_subtreeAt_of_mem hwIn
              simp [hwu, hwm, hpw, NodeTree.keyAt_of_subtreeAt_node hs2]
        · have hwNotSwL : w ∉ NodeTree.ids (NodeTree.swapNodes u ku m km tl) := by
            rw [hsw_idsL, hmemSw]; exact hswL
          rw [NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hwNotSwL),
            Option.none_or, ihR]
          by_cases hwu : w = u
          · subst hwu
            have hmNotL : m ∉ NodeTree.ids tl := by simpa [Equiv.swap_apply_left] using hswL
            have hpm : p.1 ≠ m := fun h ↦ hroot (by simp [h, Equiv.swap_apply_right])
            simp [hpm.symm, hmNotL]
          · by_cases hwm : w = m
            · subst hwm
              have huNotL : u ∉ NodeTree.ids tl := by simpa [Equiv.swap_apply_right] using hswL
              have hpu : p.1 ≠ u := fun h ↦ hroot (by simp [h, Equiv.swap_apply_left])
              simp [hwu, hpu.symm, huNotL]
            · have hwNotL : w ∉ NodeTree.ids tl := by
                simpa [Equiv.swap_apply_of_ne_of_ne hwu hwm] using hswL
              have hpw : p.1 ≠ w := fun h ↦ hroot (by
                subst h; exact Equiv.swap_apply_of_ne_of_ne hwu hwm)
              simp only [hwu, hwm, ↓reduceIte, hpw,
                NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hwNotL),
                Option.none_or]
  have huMem : u ∈ NodeTree.ids nt := by
    by_contra hnot
    rw [NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hnot)] at hku
    cases hku
  have hmMem : m ∈ NodeTree.ids nt := by
    by_contra hnot
    rw [NodeTree.keyAt_of_subtreeAt_none (NodeTree.subtreeAt_eq_none_of_notMem hnot)] at hkm
    cases hkm
  rw [hsubtree_swap nt v 0 hnd (fun _ ↦ hku) (fun _ ↦ hkm)]
  by_cases hvu : v = u
  · subst hvu; simp [hmMem, hku]
  · by_cases hvm : v = m
    · subst hvm; simp [hvu, huMem, hkm]
    · simp [hvu, hvm]

/-- After `swapNodes u ku m km nt`, node `u` sits at `m`'s former position (with the mapped left
subtree of `m` and empty right subtree when `m` had empty right subtree). -/
public theorem NodeTree.subtreeAt_swapNodes_of_nil_right {nt lm : NodeTree} {u m : ℕ}
    {ku km : ℤ} (hnd : NodeTree.IdsDistinct nt) (hum : u ≠ m)
    (hsub : NodeTree.subtreeAt m nt = some (.node (m, km) lm .nil)) :
    NodeTree.subtreeAt u (NodeTree.swapNodes u ku m km nt) =
      some (.node (u, ku) (NodeTree.swapNodes u ku m km lm) .nil) := by
  induction nt with
  | nil => simp at hsub
  | node p tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    rw [NodeTree.subtreeAt_node] at hsub
    split_ifs at hsub with hpm
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨_, rfl, rfl⟩
      subst hpm
      simp [NodeTree.swapNodes_node, NodeTree.subtreeAt_node, Ne.symm hum]
    · cases h1 : NodeTree.subtreeAt m tl with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have hmL : m ∈ NodeTree.ids tl := (NodeTree.subtreeAt_spec h1).2.1 (by simp)
        have hpSwNe : (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1 ≠ u := by
          split_ifs with h1
          · exact Ne.symm hum
          · exact h1
        have ih := ihl hndl h1
        change NodeTree.subtreeAt u (.node (if p.1 = u then (m, km) else if p.1 = m then (u, ku)
          else p) (NodeTree.swapNodes u ku m km tl) (NodeTree.swapNodes u ku m km tr)) = _
        simp only [NodeTree.subtreeAt_node, hpSwNe, ↓reduceIte, ih, Option.or]
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have hmR : m ∈ NodeTree.ids tr :=
          (NodeTree.subtreeAt_spec hsub).2.1 (by simp)
        have hmNotL : m ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj hmR
        have huNotSwL : u ∉ NodeTree.ids (NodeTree.swapNodes u ku m km tl) := by
          rw [NodeTree.ids_swapNodes]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, heq⟩
          have : y = m := (Equiv.swap u m).injective (heq.trans (Equiv.swap_apply_right u m).symm)
          exact hmNotL (this ▸ hy)
        have hpSwNe : (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1 ≠ u := by
          split_ifs with h1
          · exact Ne.symm hum
          · exact h1
        have ih := ihr hndr hsub
        change NodeTree.subtreeAt u (.node (if p.1 = u then (m, km) else if p.1 = m then (u, ku)
          else p) (NodeTree.swapNodes u ku m km tl) (NodeTree.swapNodes u ku m km tr)) = _
        simp only [NodeTree.subtreeAt_node, hpSwNe, ↓reduceIte,
          NodeTree.subtreeAt_eq_none_of_notMem huNotSwL, Option.or, ih]

end Papers.arxiv_2601_03897

end
