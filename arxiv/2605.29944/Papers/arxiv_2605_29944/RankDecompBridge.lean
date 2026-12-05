module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29944.Defs

import Mathlib.Data.Set.Card

/-!
# Rooted Binary Rank-Decompositions and Linear Rank-Width Bridge (Sections 2.1, 4.1)

This module proves the exact equivalence between unrooted subcubic rank layouts
(`SimpleGraph.HasRankwidthLe`), linear layouts (`linearRankwidth`), and rooted binary
rank-decompositions (`RootedRankDecomp`):

## Main results

* `hasRankwidthLe_of_rootedRankDecomp`, `rankwidth_le_rootedRankDecomp_width`,
  `exists_rootedRankDecomp_of_hasRankwidthLe`: exact equivalence between unrooted
  `SimpleGraph.HasRankwidthLe` and rooted `RootedRankDecomp` on finite nonempty graphs.
* `exists_rootedRankDecomp_of_linearLayout`, `rankwidth_le_linearRankwidth`: `rw(G) ≤ lrw(G)` for
  every finite simple graph `G` (Section 2.1, Corollary 1).
-/

public section

namespace Papers.arxiv_2605_29944

/-! ### 1. Rooted Binary Trees vs. Subcubic Rank Layouts and `rw(G) ≤ lrw(G)` -/

section RootedRankBridge

/-- Node index type of a rooted binary tree `t`. -/
private abbrev TreeNode {V : Type*} : RootedBinTree V → Type
  | .leaf _ => Unit
  | .join l r => Unit ⊕ TreeNode l ⊕ TreeNode r

@[instance_reducible]
private def treeNodeFintype {V : Type*} : (t : RootedBinTree V) → Fintype (TreeNode t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .join l r =>
    let _ := treeNodeFintype l
    let _ := treeNodeFintype r
    inferInstanceAs (Fintype (Unit ⊕ TreeNode l ⊕ TreeNode r))

/-- Root vertex of `TreeNode t`. -/
private def rootNode {V : Type*} : (t : RootedBinTree V) → TreeNode t
  | .leaf _ => ()
  | .join _ _ => .inl ()

/-- Underlying undirected tree graph of a `RootedBinTree V`. -/
private def treeGraph {V : Type*} : (t : RootedBinTree V) → SimpleGraph (TreeNode t)
  | .leaf _ => ⊥
  | .join l r =>
    { Adj := fun x y ↦
        match x, y with
        | .inl (), .inr (.inl a) => a = rootNode l
        | .inr (.inl a), .inl () => a = rootNode l
        | .inl (), .inr (.inr b) => b = rootNode r
        | .inr (.inr b), .inl () => b = rootNode r
        | .inr (.inl a), .inr (.inl a') => (treeGraph l).Adj a a'
        | .inr (.inr b), .inr (.inr b') => (treeGraph r).Adj b b'
        | _, _ => False
      symm := ⟨fun x y h ↦ by
        rcases x with ⟨⟩ | a | b <;> rcases y with ⟨⟩ | a' | b' <;>
          first | exact h | exact h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases x with ⟨⟩ | a | b
        · exact h
        · exact (treeGraph l).loopless.irrefl a h
        · exact (treeGraph r).loopless.irrefl b h⟩ }

private def treeLeftHom {V : Type*} (l r : RootedBinTree V) :
    treeGraph l →g treeGraph (.join l r) :=
  ⟨fun a ↦ .inr (.inl a), fun h ↦ h⟩

private def treeRightHom {V : Type*} (l r : RootedBinTree V) :
    treeGraph r →g treeGraph (.join l r) :=
  ⟨fun b ↦ .inr (.inr b), fun h ↦ h⟩

private theorem treeGraph_reachable_root {V : Type*} :
    ∀ (t : RootedBinTree V) (x : TreeNode t), (treeGraph t).Reachable (rootNode t) x
  | .leaf _, () => SimpleGraph.Reachable.refl ()
  | .join _ _, .inl () => SimpleGraph.Reachable.refl (Sum.inl ())
  | .join l r, .inr (.inl a) =>
    (SimpleGraph.Adj.reachable
      (show (treeGraph (.join l r)).Adj (.inl ()) (.inr (.inl (rootNode l))) from rfl)).trans
      ((treeGraph_reachable_root l a).map (treeLeftHom l r))
  | .join l r, .inr (.inr b) =>
    (SimpleGraph.Adj.reachable
      (show (treeGraph (.join l r)).Adj (.inl ()) (.inr (.inr (rootNode r))) from rfl)).trans
      ((treeGraph_reachable_root r b).map (treeRightHom l r))

private theorem treeGraph_connected {V : Type*} (t : RootedBinTree V) :
    (treeGraph t).Connected :=
  (SimpleGraph.connected_iff _).mpr
    ⟨fun x y ↦ (treeGraph_reachable_root t x).symm.trans (treeGraph_reachable_root t y),
      ⟨rootNode t⟩⟩

private theorem treeGraph_isTree {V : Type*} :
    ∀ (t : RootedBinTree V), (treeGraph t).IsTree := by
  intro t
  induction t with
  | leaf v =>
    let _ : Fintype (TreeNode (.leaf v)) := treeNodeFintype (.leaf v)
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨treeGraph_connected _, ?_⟩
    have hemp : (treeGraph (.leaf v)).edgeSet = ∅ := by
      ext e; refine Sym2.ind (fun _ _ ↦ by simp [treeGraph]) e
    rw [hemp]
    simp [TreeNode]
  | join l r ihl ihr =>
    classical
    let _ : Fintype (TreeNode l) := treeNodeFintype l
    let _ : Fintype (TreeNode r) := treeNodeFintype r
    let _ : Fintype (TreeNode (.join l r)) := treeNodeFintype (.join l r)
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨treeGraph_connected _, ?_⟩
    have hl_card : Nat.card (treeGraph l).edgeSet + 1 = Nat.card (TreeNode l) :=
      (SimpleGraph.isTree_iff_connected_and_card.mp ihl).2
    have hr_card : Nat.card (treeGraph r).edgeSet + 1 = Nat.card (TreeNode r) :=
      (SimpleGraph.isTree_iff_connected_and_card.mp ihr).2
    have hV : Nat.card (TreeNode (.join l r)) =
        1 + Nat.card (TreeNode l) + Nat.card (TreeNode r) := by
      simp only [TreeNode, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit]
      omega
    let eL : Sym2 (TreeNode (.join l r)) := s(.inl (), .inr (.inl (rootNode l)))
    let eR : Sym2 (TreeNode (.join l r)) := s(.inl (), .inr (.inr (rootNode r)))
    let imgL : Set (Sym2 (TreeNode (.join l r))) :=
      (Sym2.map fun a ↦ (.inr (.inl a) : TreeNode (.join l r))) '' (treeGraph l).edgeSet
    let imgR : Set (Sym2 (TreeNode (.join l r))) :=
      (Sym2.map fun b ↦ (.inr (.inr b) : TreeNode (.join l r))) '' (treeGraph r).edgeSet
    have hmemL : ∀ x y : TreeNode (.join l r),
        s(x, y) ∈ imgL ↔
          ∃ a a' : TreeNode l, (treeGraph l).Adj a a' ∧
            x = .inr (.inl a) ∧ y = .inr (.inl a') := by
      intro x y
      constructor
      · rintro ⟨e', he', heq⟩
        refine Sym2.ind (fun u v h1 h2 ↦ ?_) e' he' heq
        change s(Sum.inr (Sum.inl u), Sum.inr (Sum.inl v)) = s(x, y) at h2
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, v, h1, rfl, rfl⟩
        · exact ⟨v, u, h1.symm, rfl, rfl⟩
      · rintro ⟨a, a', hadj, rfl, rfl⟩
        exact ⟨s(a, a'), hadj, rfl⟩
    have hmemR : ∀ x y : TreeNode (.join l r),
        s(x, y) ∈ imgR ↔
          ∃ b b' : TreeNode r, (treeGraph r).Adj b b' ∧
            x = .inr (.inr b) ∧ y = .inr (.inr b') := by
      intro x y
      constructor
      · rintro ⟨e', he', heq⟩
        refine Sym2.ind (fun u v h1 h2 ↦ ?_) e' he' heq
        change s(Sum.inr (Sum.inr u), Sum.inr (Sum.inr v)) = s(x, y) at h2
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, v, h1, rfl, rfl⟩
        · exact ⟨v, u, h1.symm, rfl, rfl⟩
      · rintro ⟨b, b', hadj, rfl, rfl⟩
        exact ⟨s(b, b'), hadj, rfl⟩
    have hE_eq : (treeGraph (.join l r)).edgeSet = ({eL, eR} : Set _) ∪ (imgL ∪ imgR) := by
      ext e
      refine Sym2.ind (fun x y ↦ ?_) e
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        hmemL, hmemR]
      rcases x with ⟨⟩ | a | b <;> rcases y with ⟨⟩ | a' | b' <;>
        simp [treeGraph, eL, eR]
    have hdisj1 : Disjoint ({eL, eR} : Set _) (imgL ∪ imgR) := by
      rw [Set.disjoint_left]
      rintro e (rfl | rfl) (h | h)
      · rcases (hmemL _ _).mp h with ⟨_, _, _, h1, _⟩; cases h1
      · rcases (hmemR _ _).mp h with ⟨_, _, _, h1, _⟩; cases h1
      · rcases (hmemL _ _).mp h with ⟨_, _, _, h1, _⟩; cases h1
      · rcases (hmemR _ _).mp h with ⟨_, _, _, h1, _⟩; cases h1
    have hdisj2 : Disjoint imgL imgR := by
      rw [Set.disjoint_left]
      rintro e h1 h2
      refine Sym2.ind (fun x y hx hy ↦ ?_) e h1 h2
      rcases (hmemL x y).mp hx with ⟨_, _, _, rfl, _⟩
      rcases (hmemR _ y).mp hy with ⟨_, _, _, h, _⟩
      cases h
    have hne_eLR : eL ≠ eR := by simp [eL, eR]
    have hinjL : Function.Injective (Sym2.map fun a ↦ (.inr (.inl a) : TreeNode (.join l r))) :=
      Sym2.map.injective (Sum.inr_injective.comp Sum.inl_injective)
    have hinjR : Function.Injective (Sym2.map fun b ↦ (.inr (.inr b) : TreeNode (.join l r))) :=
      Sym2.map.injective (Sum.inr_injective.comp Sum.inr_injective)
    have hE_ncard : (treeGraph (.join l r)).edgeSet.ncard =
        2 + (treeGraph l).edgeSet.ncard + (treeGraph r).edgeSet.ncard := by
      rw [hE_eq, Set.ncard_union_eq hdisj1, Set.ncard_union_eq hdisj2, Set.ncard_pair hne_eLR]
      dsimp only [imgL, imgR]
      rw [Set.ncard_image_of_injective _ hinjL, Set.ncard_image_of_injective _ hinjR, add_assoc]
    rw [Nat.card_coe_set_eq, hE_ncard, hV]
    rw [Nat.card_coe_set_eq] at hl_card hr_card
    omega

private theorem treeGraph_deg_bounds {V : Type*} :
    ∀ (t : RootedBinTree V),
      ((treeGraph t).neighborSet (rootNode t)).ncard ≤ 2 ∧
      ∀ x : TreeNode t, ((treeGraph t).neighborSet x).ncard ≤ 3 := by
  intro t
  induction t with
  | leaf v =>
    refine ⟨?_, fun x ↦ ?_⟩
    · have hemp : (treeGraph (.leaf v)).neighborSet () = ∅ := by
        ext ⟨⟩; simp [treeGraph]
      rw [rootNode, hemp]; simp
    · have hemp : (treeGraph (.leaf v)).neighborSet x = ∅ := by
        ext ⟨⟩; simp [treeGraph]
      rw [hemp]; simp
  | join l r ihl ihr =>
    let _ : Fintype (TreeNode l) := treeNodeFintype l
    let _ : Fintype (TreeNode r) := treeNodeFintype r
    let _ : Fintype (TreeNode (.join l r)) := treeNodeFintype (.join l r)
    have hinjL : Function.Injective (fun u : TreeNode l ↦ (.inr (.inl u) : TreeNode (.join l r))) :=
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
    have hinjR : Function.Injective (fun u : TreeNode r ↦ (.inr (.inr u) : TreeNode (.join l r))) :=
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
    have hroot : (treeGraph (.join l r)).neighborSet (.inl ()) =
        {.inr (.inl (rootNode l)), .inr (.inr (rootNode r))} := by
      ext y; rcases y with ⟨⟩ | a | b <;> simp [SimpleGraph.mem_neighborSet, treeGraph]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [rootNode, hroot]
      have h1 := Set.ncard_insert_le (Sum.inr (Sum.inl (rootNode l)))
        ({Sum.inr (Sum.inr (rootNode r))} : Set (TreeNode (.join l r)))
      rw [Set.ncard_singleton] at h1
      omega
    · rcases x with ⟨⟩ | a | b
      · rw [hroot]
        have h1 := Set.ncard_insert_le (Sum.inr (Sum.inl (rootNode l)))
          ({Sum.inr (Sum.inr (rootNode r))} : Set (TreeNode (.join l r)))
        rw [Set.ncard_singleton] at h1
        omega
      · by_cases ha : a = rootNode l
        · subst ha
          have hnb : (treeGraph (.join l r)).neighborSet (.inr (.inl (rootNode l))) =
              insert (.inl ()) ((fun u ↦ .inr (.inl u)) ''
                (treeGraph l).neighborSet (rootNode l)) := by
            ext y; rcases y with ⟨⟩ | u | v <;> simp [SimpleGraph.mem_neighborSet, treeGraph]
          rw [hnb]
          exact (Set.ncard_insert_le _ _).trans (by
            rw [Set.ncard_image_of_injective _ hinjL]
            have := ihl.1; omega)
        · have hnb : (treeGraph (.join l r)).neighborSet (.inr (.inl a)) =
              (fun u ↦ .inr (.inl u)) '' (treeGraph l).neighborSet a := by
            ext y; rcases y with ⟨⟩ | u | v <;> simp [SimpleGraph.mem_neighborSet, treeGraph, ha]
          rw [hnb, Set.ncard_image_of_injective _ hinjL]
          exact ihl.2 a
      · by_cases hb : b = rootNode r
        · subst hb
          have hnb : (treeGraph (.join l r)).neighborSet (.inr (.inr (rootNode r))) =
              insert (.inl ()) ((fun u ↦ .inr (.inr u)) ''
                (treeGraph r).neighborSet (rootNode r)) := by
            ext y; rcases y with ⟨⟩ | u | v <;> simp [SimpleGraph.mem_neighborSet, treeGraph]
          rw [hnb]
          exact (Set.ncard_insert_le _ _).trans (by
            rw [Set.ncard_image_of_injective _ hinjR]
            have := ihr.1; omega)
        · have hnb : (treeGraph (.join l r)).neighborSet (.inr (.inr b)) =
              (fun u ↦ .inr (.inr u)) '' (treeGraph r).neighborSet b := by
            ext y; rcases y with ⟨⟩ | u | v <;> simp [SimpleGraph.mem_neighborSet, treeGraph, hb]
          rw [hnb, Set.ncard_image_of_injective _ hinjR]
          exact ihr.2 b

/-- Map each vertex in `t.leafSet` to its leaf node in `TreeNode t`. -/
private noncomputable def leafToNode {V : Type*} :
    (t : RootedBinTree V) → t.leafSet → TreeNode t
  | .leaf _, _ => ()
  | .join l r, ⟨v, hv⟩ =>
    let _ := Classical.propDecidable (v ∈ l.leafSet)
    if hL : v ∈ l.leafSet then .inr (.inl (leafToNode l ⟨v, hL⟩))
    else .inr (.inr (leafToNode r ⟨v, (RootedBinTree.leafSet_join l r ▸ hv).resolve_left hL⟩))

private theorem leafToNode_join_left {V : Type*} (l r : RootedBinTree V) {v : V}
    (hv : v ∈ (l.join r).leafSet) (hL : v ∈ l.leafSet) :
    leafToNode (.join l r) ⟨v, hv⟩ = .inr (.inl (leafToNode l ⟨v, hL⟩)) := by
  let _ := Classical.propDecidable (v ∈ l.leafSet)
  change (if h : v ∈ l.leafSet then _ else _) = _
  split_ifs
  rfl

private theorem leafToNode_join_right {V : Type*} (l r : RootedBinTree V) {v : V}
    (hv : v ∈ (l.join r).leafSet) (hL : v ∉ l.leafSet) (hR : v ∈ r.leafSet) :
    leafToNode (.join l r) ⟨v, hv⟩ = .inr (.inr (leafToNode r ⟨v, hR⟩)) := by
  let _ := Classical.propDecidable (v ∈ l.leafSet)
  change (if h : v ∈ l.leafSet then _ else _) = _
  split_ifs
  rfl

private theorem leafToNode_injective {V : Type*} :
    ∀ (t : RootedBinTree V), t.leafList.Nodup → Function.Injective (leafToNode t)
  | .leaf v, _ => fun ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ by
    simp only [RootedBinTree.leafSet_leaf, Set.mem_singleton_iff] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  | .join l r, hnd => by
    simp only [RootedBinTree.leafList_join, List.nodup_append] at hnd
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    unfold leafToNode at heq
    dsimp only at heq
    split_ifs at heq with haL hbL hbL'
    · have h : (⟨a, haL⟩ : l.leafSet) = ⟨b, hbL⟩ :=
        leafToNode_injective l hnd.1 (Sum.inl.inj (Sum.inr.inj heq))
      exact Subtype.ext (Subtype.mk.inj h)
    · cases Sum.inr.inj heq
    · cases Sum.inr.inj heq
    · have h : (⟨a, (RootedBinTree.leafSet_join l r ▸ ha).resolve_left haL⟩ : r.leafSet) =
          ⟨b, (RootedBinTree.leafSet_join l r ▸ hb).resolve_left hbL'⟩ :=
        leafToNode_injective r hnd.2.1 (Sum.inr.inj (Sum.inr.inj heq))
      exact Subtype.ext (Subtype.mk.inj h)

private theorem leafToNode_deg_le_one {V : Type*} :
    ∀ (t : RootedBinTree V) (v : t.leafSet),
      ((treeGraph t).neighborSet (leafToNode t v)).ncard ≤ 1 := by
  intro t
  induction t with
  | leaf w =>
    intro ⟨v, hv⟩
    have hemp : (treeGraph (.leaf w)).neighborSet () = ∅ := by
      ext ⟨⟩; simp [treeGraph]
    rw [leafToNode, hemp]; simp
  | join l r ihl ihr =>
    intro ⟨v, hv⟩
    let _ : Fintype (TreeNode l) := treeNodeFintype l
    let _ : Fintype (TreeNode r) := treeNodeFintype r
    let _ : Fintype (TreeNode (.join l r)) := treeNodeFintype (.join l r)
    have hinjL : Function.Injective (fun u : TreeNode l ↦ (.inr (.inl u) : TreeNode (.join l r))) :=
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
    have hinjR : Function.Injective (fun u : TreeNode r ↦ (.inr (.inr u) : TreeNode (.join l r))) :=
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
    unfold leafToNode
    dsimp only
    split_ifs with hL
    · by_cases hrt : leafToNode l ⟨v, hL⟩ = rootNode l
      · cases l with
        | leaf w =>
          have hnb : (treeGraph (.join (.leaf w) r)).neighborSet (.inr (.inl ())) = {.inl ()} := by
            ext y; rcases y with ⟨⟩ | ⟨⟩ | b <;>
              simp [SimpleGraph.mem_neighborSet, treeGraph, rootNode]
          have heq : leafToNode (.leaf w) ⟨v, hL⟩ = () := rfl
          rw [heq, hnb, Set.ncard_singleton]
        | join ll lr =>
          exfalso
          unfold leafToNode at hrt
          dsimp only at hrt
          split_ifs at hrt <;> cases hrt
      · have hnb : (treeGraph (.join l r)).neighborSet (.inr (.inl (leafToNode l ⟨v, hL⟩))) =
            (fun u ↦ .inr (.inl u)) '' (treeGraph l).neighborSet (leafToNode l ⟨v, hL⟩) := by
          ext y; rcases y with ⟨⟩ | u | w <;> simp [SimpleGraph.mem_neighborSet, treeGraph, hrt]
        rw [hnb, Set.ncard_image_of_injective _ hinjL]
        exact ihl ⟨v, hL⟩
    · have hvR : v ∈ r.leafSet := (RootedBinTree.leafSet_join l r ▸ hv).resolve_left hL
      by_cases hrt : leafToNode r ⟨v, hvR⟩ = rootNode r
      · cases r with
        | leaf w =>
          have hnb : (treeGraph (.join l (.leaf w))).neighborSet (.inr (.inr ())) = {.inl ()} := by
            ext y; rcases y with ⟨⟩ | a | ⟨⟩ <;>
              simp [SimpleGraph.mem_neighborSet, treeGraph, rootNode]
          have heq : leafToNode (.leaf w) ⟨v, hvR⟩ = () := rfl
          rw [heq, hnb, Set.ncard_singleton]
        | join rl rr =>
          exfalso
          unfold leafToNode at hrt
          dsimp only at hrt
          split_ifs at hrt <;> cases hrt
      · have hnb : (treeGraph (.join l r)).neighborSet
            (.inr (.inr (leafToNode r ⟨v, hvR⟩))) =
            (fun u ↦ .inr (.inr u)) ''
              (treeGraph r).neighborSet (leafToNode r ⟨v, hvR⟩) := by
          ext y; rcases y with ⟨⟩ | u | w <;> simp [SimpleGraph.mem_neighborSet, treeGraph, hrt]
        rw [hnb, Set.ncard_image_of_injective _ hinjR]
        exact ihr ⟨v, hvR⟩

/-- For every edge `s ~ u` of `treeGraph t` whose `s`-side avoids `rootNode t`, the vertices
mapping into `treeEdgeSide s u` have cut-rank `≤ t.cutWidth G`. -/
private theorem treeGraph_edge_cutRank_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ (t : RootedBinTree V) (_ht : t.leafList.Nodup) (s u : TreeNode t),
      (treeGraph t).Adj s u → rootNode t ∉ (treeGraph t).treeEdgeSide s u →
      G.cutRank (Subtype.val '' (leafToNode t ⁻¹' (treeGraph t).treeEdgeSide s u)) ≤
        t.cutWidth G := by
  intro t
  induction t with
  | leaf _ => intro _ _ _ hadj _; exact hadj.elim
  | join l r ihl ihr =>
    intro hnd s u hadj hnot_root
    simp only [RootedBinTree.leafList_join, List.nodup_append] at hnd
    have hdisjLR : Disjoint l.leafSet r.leafSet := by
      rw [Set.disjoint_left]
      intro v hvL hvR
      exact hnd.2.2 v ((l.mem_leafSet_iff_mem_leafList v).mp hvL) v
        ((r.mem_leafSet_iff_mem_leafList v).mp hvR) rfl
    have hpre_left_univ :
        Subtype.val '' (leafToNode (.join l r) ⁻¹'
          {x : TreeNode (.join l r) | ∃ a, x = .inr (.inl a)}) = l.leafSet := by
      ext v
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨w, hw, ⟨a, ha⟩, rfl⟩
        unfold leafToNode at ha; dsimp only at ha
        split_ifs at ha with hwL
        · exact hwL
        · cases Sum.inr.inj ha
      · intro hvL
        refine ⟨v, RootedBinTree.leafSet_join l r ▸ Or.inl hvL, ⟨leafToNode l ⟨v, hvL⟩, ?_⟩, rfl⟩
        exact leafToNode_join_left l r _ hvL
    have hpre_right_univ :
        Subtype.val '' (leafToNode (.join l r) ⁻¹'
          {x : TreeNode (.join l r) | ∃ b, x = .inr (.inr b)}) = r.leafSet := by
      ext v
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨w, hw, ⟨b, hb⟩, rfl⟩
        unfold leafToNode at hb; dsimp only at hb
        split_ifs at hb with hwL
        · cases Sum.inr.inj hb
        · exact (RootedBinTree.leafSet_join l r ▸ hw).resolve_left hwL
      · intro hvR
        have hvL : v ∉ l.leafSet := Set.disjoint_right.mp hdisjLR hvR
        refine ⟨v, RootedBinTree.leafSet_join l r ▸ Or.inr hvR, ⟨leafToNode r ⟨v, hvR⟩, ?_⟩, rfl⟩
        exact leafToNode_join_right l r _ hvL hvR
    have hside_left_root :
        (treeGraph (.join l r)).treeEdgeSide (.inr (.inl (rootNode l))) (.inl ()) =
          {x : TreeNode (.join l r) | ∃ a, x = .inr (.inl a)} := by
      ext x
      simp only [SimpleGraph.mem_treeEdgeSide_iff, Set.mem_ofPred_eq]
      constructor
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hstay : ∀ {y z : TreeNode (.join l r)}
            (w : ((treeGraph (.join l r)).deleteEdges
              {s(.inr (.inl (rootNode l)), .inl ())}).Walk y z),
            (∃ a, y = .inr (.inl a)) → ∃ a', z = .inr (.inl a') := by
          intro y z w
          induction w with
          | nil => exact id
          | @cons y₁ y₂ _ hstep _ ihw =>
            rintro ⟨a, rfl⟩
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp hstep
            rcases y₂ with ⟨⟩ | a₂ | b₂
            · have ha_rt : a = rootNode l := hadj'
              subst ha_rt
              exact (hne rfl).elim
            · exact ihw ⟨a₂, rfl⟩
            · exact hadj'.elim
        exact hstay p ⟨rootNode l, rfl⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨p⟩ := treeGraph_reachable_root l a
        refine SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨p.map (treeLeftHom l r), fun hmem ↦ ?_⟩
        have hsupp : (.inl () : TreeNode (.join l r)) ∈ (p.map (treeLeftHom l r)).support :=
          (p.map (treeLeftHom l r)).snd_mem_support_of_mem_edges hmem
        rw [SimpleGraph.Walk.support_map] at hsupp
        rcases List.mem_map.mp hsupp with ⟨_, _, heq⟩
        cases heq
    have hside_right_root :
        (treeGraph (.join l r)).treeEdgeSide (.inr (.inr (rootNode r))) (.inl ()) =
          {x : TreeNode (.join l r) | ∃ b, x = .inr (.inr b)} := by
      ext x
      simp only [SimpleGraph.mem_treeEdgeSide_iff, Set.mem_ofPred_eq]
      constructor
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hstay : ∀ {y z : TreeNode (.join l r)}
            (w : ((treeGraph (.join l r)).deleteEdges
              {s(.inr (.inr (rootNode r)), .inl ())}).Walk y z),
            (∃ b, y = .inr (.inr b)) → ∃ b', z = .inr (.inr b') := by
          intro y z w
          induction w with
          | nil => exact id
          | @cons y₁ y₂ _ hstep _ ihw =>
            rintro ⟨b, rfl⟩
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp hstep
            rcases y₂ with ⟨⟩ | a₂ | b₂
            · have hb_rt : b = rootNode r := hadj'
              subst hb_rt
              exact (hne rfl).elim
            · exact hadj'.elim
            · exact ihw ⟨b₂, rfl⟩
        exact hstay p ⟨rootNode r, rfl⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨p⟩ := treeGraph_reachable_root r b
        refine SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨p.map (treeRightHom l r), fun hmem ↦ ?_⟩
        have hsupp : (.inl () : TreeNode (.join l r)) ∈ (p.map (treeRightHom l r)).support :=
          (p.map (treeRightHom l r)).snd_mem_support_of_mem_edges hmem
        rw [SimpleGraph.Walk.support_map] at hsupp
        rcases List.mem_map.mp hsupp with ⟨_, _, heq⟩
        cases heq
    have hside_lift_left : ∀ {a₁ a₂ : TreeNode l} (_h : (treeGraph l).Adj a₁ a₂),
        rootNode l ∉ (treeGraph l).treeEdgeSide a₁ a₂ →
        (treeGraph (.join l r)).treeEdgeSide (.inr (.inl a₁)) (.inr (.inl a₂)) =
          (fun a ↦ .inr (.inl a)) '' (treeGraph l).treeEdgeSide a₁ a₂ := by
      intro a₁ a₂ h12 hnotrt
      ext x
      simp only [SimpleGraph.mem_treeEdgeSide_iff, Set.mem_image]
      constructor
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hwalk : ∀ {y z : TreeNode (.join l r)}
            (w : ((treeGraph (.join l r)).deleteEdges
              {s(.inr (.inl a₁), .inr (.inl a₂))}).Walk y z),
            ∀ (a : TreeNode l), y = .inr (.inl a) →
              ((treeGraph l).deleteEdges {s(a₁, a₂)}).Reachable a₁ a →
              ∃ a', z = .inr (.inl a') ∧
                ((treeGraph l).deleteEdges {s(a₁, a₂)}).Reachable a₁ a' := by
          intro y z w
          induction w with
          | nil => intro a hy hr; exact ⟨a, hy, hr⟩
          | @cons y₁ y₂ _ hstep _ ihw =>
            intro a hy hr
            subst hy
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp hstep
            rcases y₂ with ⟨⟩ | a' | b'
            · have ha_rt : a = rootNode l := hadj'
              subst ha_rt
              exact (hnotrt hr).elim
            · have hne' : s(a, a') ≠ s(a₁, a₂) := fun heq ↦ hne (by
                rw [Set.mem_singleton_iff, Sym2.eq_iff]
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩)
              have hr' : ((treeGraph l).deleteEdges {s(a₁, a₂)}).Reachable a₁ a' :=
                hr.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj', hne'⟩))
              exact ihw a' rfl hr'
            · exact hadj'.elim
        obtain ⟨a', rfl, hr'⟩ := hwalk p a₁ rfl (SimpleGraph.Reachable.refl a₁)
        exact ⟨a', hr', rfl⟩
      · rintro ⟨a', ha', rfl⟩
        obtain ⟨p⟩ := ha'
        let hom : (treeGraph l).deleteEdges {s(a₁, a₂)} →g
            (treeGraph (.join l r)).deleteEdges {s(.inr (.inl a₁), .inr (.inl a₂))} :=
          ⟨fun a ↦ .inr (.inl a), fun {u₁ u₂} h ↦ by
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp h
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj', fun heq ↦ hne ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2)⟩
            · exact Or.inr ⟨Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2)⟩⟩
        exact ⟨p.map hom⟩
    have hside_lift_right : ∀ {b₁ b₂ : TreeNode r} (_h : (treeGraph r).Adj b₁ b₂),
        rootNode r ∉ (treeGraph r).treeEdgeSide b₁ b₂ →
        (treeGraph (.join l r)).treeEdgeSide (.inr (.inr b₁)) (.inr (.inr b₂)) =
          (fun b ↦ .inr (.inr b)) '' (treeGraph r).treeEdgeSide b₁ b₂ := by
      intro b₁ b₂ h12 hnotrt
      ext x
      simp only [SimpleGraph.mem_treeEdgeSide_iff, Set.mem_image]
      constructor
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hwalk : ∀ {y z : TreeNode (.join l r)}
            (w : ((treeGraph (.join l r)).deleteEdges
              {s(.inr (.inr b₁), .inr (.inr b₂))}).Walk y z),
            ∀ (b : TreeNode r), y = .inr (.inr b) →
              ((treeGraph r).deleteEdges {s(b₁, b₂)}).Reachable b₁ b →
              ∃ b', z = .inr (.inr b') ∧
                ((treeGraph r).deleteEdges {s(b₁, b₂)}).Reachable b₁ b' := by
          intro y z w
          induction w with
          | nil => intro b hy hr; exact ⟨b, hy, hr⟩
          | @cons y₁ y₂ _ hstep _ ihw =>
            intro b hy hr
            subst hy
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp hstep
            rcases y₂ with ⟨⟩ | a' | b'
            · have hb_rt : b = rootNode r := hadj'
              subst hb_rt
              exact (hnotrt hr).elim
            · exact hadj'.elim
            · have hne' : s(b, b') ≠ s(b₁, b₂) := fun heq ↦ hne (by
                rw [Set.mem_singleton_iff, Sym2.eq_iff]
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩)
              have hr' : ((treeGraph r).deleteEdges {s(b₁, b₂)}).Reachable b₁ b' :=
                hr.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj', hne'⟩))
              exact ihw b' rfl hr'
        obtain ⟨b', rfl, hr'⟩ := hwalk p b₁ rfl (SimpleGraph.Reachable.refl b₁)
        exact ⟨b', hr', rfl⟩
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨p⟩ := hb'
        let hom : (treeGraph r).deleteEdges {s(b₁, b₂)} →g
            (treeGraph (.join l r)).deleteEdges {s(.inr (.inr b₁), .inr (.inr b₂))} :=
          ⟨fun b ↦ .inr (.inr b), fun {u₁ u₂} h ↦ by
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp h
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj', fun heq ↦ hne ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Sum.inr.inj (Sum.inr.inj h1), Sum.inr.inj (Sum.inr.inj h2)⟩
            · exact Or.inr ⟨Sum.inr.inj (Sum.inr.inj h1), Sum.inr.inj (Sum.inr.inj h2)⟩⟩
        exact ⟨p.map hom⟩
    rcases s with ⟨⟩ | a₁ | b₁ <;> rcases u with ⟨⟩ | a₂ | b₂
    · exact hadj.elim
    · exact (hnot_root (SimpleGraph.self_mem_treeEdgeSide _ _ _)).elim
    · exact (hnot_root (SimpleGraph.self_mem_treeEdgeSide _ _ _)).elim
    · have ha₁ : a₁ = rootNode l := hadj
      subst ha₁
      rw [hside_left_root, hpre_left_univ, RootedBinTree.cutWidth_join]
      exact (l.cutRank_le_cutWidth G).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hrt_not : rootNode l ∉ (treeGraph l).treeEdgeSide a₁ a₂ := by
        intro hrt_in
        apply hnot_root
        obtain ⟨p⟩ := hrt_in
        let hom : (treeGraph l).deleteEdges {s(a₁, a₂)} →g
            (treeGraph (.join l r)).deleteEdges {s(.inr (.inl a₁), .inr (.inl a₂))} :=
          ⟨fun a ↦ .inr (.inl a), fun {u₁ u₂} h ↦ by
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp h
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj', fun heq ↦ hne ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2)⟩
            · exact Or.inr ⟨Sum.inl.inj (Sum.inr.inj h1), Sum.inl.inj (Sum.inr.inj h2)⟩⟩
        have hstep : ((treeGraph (.join l r)).deleteEdges
            {s(.inr (.inl a₁), .inr (.inl a₂))}).Adj (.inr (.inl (rootNode l))) (.inl ()) :=
          SimpleGraph.deleteEdges_adj.mpr ⟨rfl, by simp⟩
        exact (SimpleGraph.Reachable.trans ⟨p.map hom⟩ hstep.reachable)
      have hS_eq :
          Subtype.val '' (leafToNode (.join l r) ⁻¹'
            (treeGraph (.join l r)).treeEdgeSide (.inr (.inl a₁)) (.inr (.inl a₂))) =
          Subtype.val '' (leafToNode l ⁻¹' (treeGraph l).treeEdgeSide a₁ a₂) := by
        rw [hside_lift_left hadj hrt_not]
        ext v
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨w, hw, ⟨a, ha, heq⟩, rfl⟩
          unfold leafToNode at heq; dsimp only at heq
          split_ifs at heq with hwL
          · exact ⟨w, hwL, (Sum.inl.inj (Sum.inr.inj heq)) ▸ ha, rfl⟩
          · cases Sum.inr.inj heq
        · rintro ⟨w, hwL, ha, rfl⟩
          refine ⟨w, RootedBinTree.leafSet_join l r ▸ Or.inl hwL,
            ⟨leafToNode l ⟨w, hwL⟩, ha, ?_⟩, rfl⟩
          exact (leafToNode_join_left l r _ hwL).symm
      rw [hS_eq, RootedBinTree.cutWidth_join]
      exact (ihl hnd.1 a₁ a₂ hadj hrt_not).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hadj.elim
    · have hb₁ : b₁ = rootNode r := hadj
      subst hb₁
      rw [hside_right_root, hpre_right_univ, RootedBinTree.cutWidth_join]
      exact (r.cutRank_le_cutWidth G).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact hadj.elim
    · have hrt_not : rootNode r ∉ (treeGraph r).treeEdgeSide b₁ b₂ := by
        intro hrt_in
        apply hnot_root
        obtain ⟨p⟩ := hrt_in
        let hom : (treeGraph r).deleteEdges {s(b₁, b₂)} →g
            (treeGraph (.join l r)).deleteEdges {s(.inr (.inr b₁), .inr (.inr b₂))} :=
          ⟨fun b ↦ .inr (.inr b), fun {u₁ u₂} h ↦ by
            obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.mp h
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj', fun heq ↦ hne ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Sum.inr.inj (Sum.inr.inj h1), Sum.inr.inj (Sum.inr.inj h2)⟩
            · exact Or.inr ⟨Sum.inr.inj (Sum.inr.inj h1), Sum.inr.inj (Sum.inr.inj h2)⟩⟩
        have hstep : ((treeGraph (.join l r)).deleteEdges
            {s(.inr (.inr b₁), .inr (.inr b₂))}).Adj (.inr (.inr (rootNode r))) (.inl ()) :=
          SimpleGraph.deleteEdges_adj.mpr ⟨rfl, by simp⟩
        exact (SimpleGraph.Reachable.trans ⟨p.map hom⟩ hstep.reachable)
      have hS_eq :
          Subtype.val '' (leafToNode (.join l r) ⁻¹'
            (treeGraph (.join l r)).treeEdgeSide (.inr (.inr b₁)) (.inr (.inr b₂))) =
          Subtype.val '' (leafToNode r ⁻¹' (treeGraph r).treeEdgeSide b₁ b₂) := by
        rw [hside_lift_right hadj hrt_not]
        ext v
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨w, hw, ⟨b, hb, heq⟩, rfl⟩
          unfold leafToNode at heq; dsimp only at heq
          split_ifs at heq with hwL
          · cases Sum.inr.inj heq
          · exact ⟨w, (RootedBinTree.leafSet_join l r ▸ hw).resolve_left hwL,
              (Sum.inr.inj (Sum.inr.inj heq)) ▸ hb, rfl⟩
        · rintro ⟨w, hwR, hb, rfl⟩
          have hwL : w ∉ l.leafSet := Set.disjoint_right.mp hdisjLR hwR
          refine ⟨w, RootedBinTree.leafSet_join l r ▸ Or.inr hwR,
            ⟨leafToNode r ⟨w, hwR⟩, hb, ?_⟩, rfl⟩
          exact (leafToNode_join_right l r _ hwL hwR).symm
      rw [hS_eq, RootedBinTree.cutWidth_join]
      exact (ihr hnd.2.1 b₁ b₂ hadj hrt_not).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Every rooted rank-decomposition `D : RootedRankDecomp G` yields an unrooted subcubic rank
layout witnessing `G.HasRankwidthLe D.width`. -/
theorem hasRankwidthLe_of_rootedRankDecomp {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : RootedRankDecomp G) : G.HasRankwidthLe D.width := by
  let _ : Fintype (TreeNode D.tree) := treeNodeFintype D.tree
  let lam : V → TreeNode D.tree := fun v ↦
    leafToNode D.tree ⟨v, (D.tree.mem_leafSet_iff_mem_leafList v).mpr (D.complete v)⟩
  have hL : SimpleGraph.IsRankLayout (treeGraph D.tree) lam := by
    refine ⟨⟨inferInstance, treeGraph_isTree D.tree, (treeGraph_deg_bounds D.tree).2⟩, ?_, ?_⟩
    · intro u v huv
      exact congrArg Subtype.val (leafToNode_injective D.tree D.nodup huv)
    · intro v
      exact leafToNode_deg_le_one D.tree _
  refine SimpleGraph.HasRankwidthLe.of_finite hL fun s u hadj ↦ ?_
  have hpre : ∀ x y : TreeNode D.tree,
      lam ⁻¹' (treeGraph D.tree).treeEdgeSide x y =
        Subtype.val '' (leafToNode D.tree ⁻¹' (treeGraph D.tree).treeEdgeSide x y) := by
    intro x y
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, lam]
    exact ⟨fun hv ↦ ⟨v, (D.tree.mem_leafSet_iff_mem_leafList v).mpr (D.complete v), hv, rfl⟩,
      fun ⟨_, _, hv, h⟩ ↦ h ▸ hv⟩
  by_cases hrt : rootNode D.tree ∉ (treeGraph D.tree).treeEdgeSide s u
  · rw [hpre s u, RootedRankDecomp.width_eq]
    exact treeGraph_edge_cutRank_le G D.tree D.nodup s u hadj hrt
  · push Not at hrt
    have hT := treeGraph_isTree D.tree
    have hrt2 : rootNode D.tree ∉ (treeGraph D.tree).treeEdgeSide u s :=
      Set.disjoint_left.mp (hT.disjoint_treeEdgeSide hadj) hrt
    have hcompl : (lam ⁻¹' (treeGraph D.tree).treeEdgeSide s u)ᶜ =
        lam ⁻¹' (treeGraph D.tree).treeEdgeSide u s := by
      rw [← Set.preimage_compl, hT.compl_treeEdgeSide hadj]
    rw [← G.cutRank_compl_set, hcompl, hpre u s, RootedRankDecomp.width_eq]
    exact treeGraph_edge_cutRank_le G D.tree D.nodup u s hadj.symm hrt2

/-- The rank-width of `G` is at most the width of any rooted rank-decomposition `D`. -/
theorem rankwidth_le_rootedRankDecomp_width {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : RootedRankDecomp G) : G.rankwidth ≤ D.width :=
  SimpleGraph.rankwidth_le_iff.mpr (hasRankwidthLe_of_rootedRankDecomp D)

/-- Every finite nonempty graph with `G.HasRankwidthLe k` admits a rooted binary
rank-decomposition `D : RootedRankDecomp G` of width at most `k` (Section 4.1). -/
theorem exists_rootedRankDecomp_of_hasRankwidthLe {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (h : G.HasRankwidthLe k) :
    ∃ D : RootedRankDecomp G, D.width ≤ k := by
  classical
  rcases h with hsub | ⟨m, T, lam, hL, hcut⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨⟨.leaf v₀, by simp, fun v ↦ ?_⟩, ?_⟩
    · rw [Subsingleton.elim v v₀]; simp
    · rw [RootedRankDecomp.width_eq, RootedBinTree.cutWidth_leaf]
      have huniv : ({v₀} : Set V) = Set.univ := by
        ext v; simp [Subsingleton.elim v v₀]
      rw [huniv, G.cutRank_univ]
      exact Nat.zero_le k
  · -- Subdivide/prune the subcubic tree `(T, lam)` into a full rooted binary tree by induction on
    -- `(T.treeEdgeSide x p).ncard`.
    have hT : T.IsTree := hL.1.2.1
    have hbuild : ∀ (N : ℕ) (x p : Fin m), T.Adj x p → (T.treeEdgeSide x p).ncard ≤ N →
        (lam ⁻¹' T.treeEdgeSide x p = ∅) ∨
        ∃ t : RootedBinTree V,
          t.leafList.Nodup ∧
          t.leafSet = lam ⁻¹' T.treeEdgeSide x p ∧
          t.cutWidth G ≤ k := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro x p hadj hcardN
        by_cases hx_leaf : ∃ v : V, lam v = x
        · obtain ⟨v, hvx⟩ := hx_leaf
          have hsub1 : (T.neighborSet x).Subsingleton := by
            have h1 : (T.neighborSet x).ncard ≤ 1 := hvx ▸ hL.2.2 v
            exact Set.encard_le_one_iff_subsingleton.mp
              ((Set.coe_ncard_eq_encard _).symm.le.trans (WithTop.coe_le_coe.mpr h1))
          have hemp : T.neighborSet x \ {p} = ∅ := by
            ext z; simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            exact fun hz hzp ↦ hzp (hsub1 hz hadj)
          have hside : T.treeEdgeSide x p = {x} := by
            rw [hT.treeEdgeSide_eq_singleton_union_biUnion hadj, hemp]; simp
          have hpre : lam ⁻¹' T.treeEdgeSide x p = {v} := by
            rw [hside]; ext w; simp [← hvx, hL.2.1.eq_iff]
          refine Or.inr ⟨.leaf v, by simp, ?_, ?_⟩
          · rw [RootedBinTree.leafSet_leaf, hpre]
          · rw [RootedBinTree.cutWidth_leaf, ← hpre]; exact hcut hadj
        · push Not at hx_leaf
          let C : Finset (Fin m) := (T.neighborSet x \ {p}).toFinset
          have hC_card : C.card ≤ 2 := by
            have hp_mem : p ∈ T.neighborSet x := hadj
            have hdeg : (T.neighborSet x).ncard ≤ 3 := hL.1.2.2 x
            have hdiff : (T.neighborSet x \ {p}).ncard = (T.neighborSet x).ncard - 1 := by
              rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hp_mem), Set.ncard_singleton]
            have h1 : C.card = (T.neighborSet x \ {p}).ncard := by
              rw [← Set.ncard_coe_finset]; simp [C]
            omega
          have hside_eq : T.treeEdgeSide x p =
              {x} ∪ ⋃ y ∈ (C : Set (Fin m)), T.treeEdgeSide y x := by
            simpa [C] using hT.treeEdgeSide_eq_singleton_union_biUnion hadj
          have hpre_eq : lam ⁻¹' T.treeEdgeSide x p =
              ⋃ y ∈ (C : Set (Fin m)), lam ⁻¹' T.treeEdgeSide y x := by
            rw [hside_eq]; ext v
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
            exact ⟨fun h ↦ h.resolve_left (hx_leaf v), Or.inr⟩
          have hchild : ∀ y ∈ C,
              (lam ⁻¹' T.treeEdgeSide y x = ∅) ∨
              ∃ t : RootedBinTree V,
                t.leafList.Nodup ∧ t.leafSet = lam ⁻¹' T.treeEdgeSide y x ∧ t.cutWidth G ≤ k := by
            intro y hy
            have hy' : T.Adj x y ∧ y ≠ p := by simpa [C] using hy
            have hss : T.treeEdgeSide y x ⊂ T.treeEdgeSide x p :=
              hT.treeEdgeSide_ssubset_of_adj hy'.1.symm hy'.2
            have hlt : (T.treeEdgeSide y x).ncard < (T.treeEdgeSide x p).ncard :=
              Set.ncard_lt_ncard hss
            exact ih (T.treeEdgeSide y x).ncard (lt_of_lt_of_le hlt hcardN) y x hy'.1.symm le_rfl
          have hdisj_children : ∀ y₁ ∈ C, ∀ y₂ ∈ C, y₁ ≠ y₂ →
              Disjoint (T.treeEdgeSide y₁ x) (T.treeEdgeSide y₂ x) := by
            intro y₁ hy₁ y₂ hy₂ hne
            have h1 : T.Adj x y₁ := (by simpa [C] using hy₁ : T.Adj x y₁ ∧ y₁ ≠ p).1
            have h2 : T.Adj x y₂ := (by simpa [C] using hy₂ : T.Adj x y₂ ∧ y₂ ≠ p).1
            have hsub2 : T.treeEdgeSide y₂ x ⊆ T.treeEdgeSide x y₁ :=
              hT.treeEdgeSide_subset_of_adj h2.symm hne.symm
            exact (hT.disjoint_treeEdgeSide h1.symm).mono_right hsub2
          -- Case split on `C.card ≤ 2`: 0, 1, or 2 elements.
          have hcard_cases : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 := by omega
          rcases hcard_cases with hC0 | hC1 | hC2
          · left
            rw [Finset.card_eq_zero.mp hC0] at hpre_eq
            simpa using hpre_eq
          · obtain ⟨y, hCeq⟩ := Finset.card_eq_one.mp hC1
            have hpre1 : lam ⁻¹' T.treeEdgeSide x p = lam ⁻¹' T.treeEdgeSide y x := by
              rw [hCeq] at hpre_eq
              simpa using hpre_eq
            rw [hpre1]
            exact hchild y (hCeq ▸ Finset.mem_singleton_self y)
          · obtain ⟨y₁, y₂, hne12, hCeq⟩ := Finset.card_eq_two.mp hC2
            have hpre2 : lam ⁻¹' T.treeEdgeSide x p =
                (lam ⁻¹' T.treeEdgeSide y₁ x) ∪ (lam ⁻¹' T.treeEdgeSide y₂ x) := by
              rw [hCeq] at hpre_eq; rw [hpre_eq]; ext v; simp
            have hy1C : y₁ ∈ C := hCeq ▸ by simp
            have hy2C : y₂ ∈ C := hCeq ▸ by simp
            rcases hchild y₁ hy1C with hemp1 | ⟨t₁, hnd1, hset1, hw1⟩ <;>
            rcases hchild y₂ hy2C with hemp2 | ⟨t₂, hnd2, hset2, hw2⟩
            · left; rw [hpre2, hemp1, hemp2, Set.union_empty]
            · right; refine ⟨t₂, hnd2, ?_, hw2⟩
              rw [hpre2, hemp1, Set.empty_union, hset2]
            · right; refine ⟨t₁, hnd1, ?_, hw1⟩
              rw [hpre2, hemp2, Set.union_empty, hset1]
            · right
              have hdisj_sets : Disjoint t₁.leafSet t₂.leafSet := by
                rw [hset1, hset2]
                exact (hdisj_children y₁ hy1C y₂ hy2C hne12).preimage lam
              refine ⟨.join t₁ t₂, ?_, ?_, ?_⟩
              · rw [RootedBinTree.leafList_join, List.nodup_append]
                refine ⟨hnd1, hnd2, fun u hu v hv huv ↦ ?_⟩
                subst huv
                exact Set.disjoint_left.mp hdisj_sets
                  ((t₁.mem_leafSet_iff_mem_leafList u).mpr hu)
                  ((t₂.mem_leafSet_iff_mem_leafList u).mpr hv)
              · rw [RootedBinTree.leafSet_join, hset1, hset2, ← hpre2]
              · rw [RootedBinTree.cutWidth_join, hset1, hset2, ← hpre2]
                exact max_le (hcut hadj) (max_le hw1 hw2)
    by_cases hsub : Subsingleton V
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      refine ⟨⟨.leaf v₀, by simp, fun v ↦ ?_⟩, ?_⟩
      · rw [Subsingleton.elim v v₀]; simp
      · rw [RootedRankDecomp.width_eq, RootedBinTree.cutWidth_leaf]
        have huniv : ({v₀} : Set V) = Set.univ := by ext v; simp [Subsingleton.elim v v₀]
        rw [huniv, G.cutRank_univ]; exact Nat.zero_le k
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨v₀, v₁, hv01⟩ := exists_pair_ne V
      have : Nontrivial (Fin m) := ⟨lam v₀, lam v₁, hL.2.1.ne hv01⟩
      obtain ⟨p₀, hp0_adj⟩ := hT.1.preconnected.exists_adj_of_nontrivial (lam v₀)
      have hsub1 : (T.neighborSet (lam v₀)).Subsingleton := by
        have h1 : (T.neighborSet (lam v₀)).ncard ≤ 1 := hL.2.2 v₀
        exact Set.encard_le_one_iff_subsingleton.mp
          ((Set.coe_ncard_eq_encard _).symm.le.trans (WithTop.coe_le_coe.mpr h1))
      have hemp0 : T.neighborSet (lam v₀) \ {p₀} = ∅ := by
        ext z; simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hz hzp ↦ hzp (hsub1 hz hp0_adj)
      have hside0 : T.treeEdgeSide (lam v₀) p₀ = {lam v₀} := by
        rw [hT.treeEdgeSide_eq_singleton_union_biUnion hp0_adj, hemp0]; simp
      have hpre0 : lam ⁻¹' T.treeEdgeSide (lam v₀) p₀ = {v₀} := by
        rw [hside0]; ext w; simp [hL.2.1.eq_iff]
      have hpreR : lam ⁻¹' T.treeEdgeSide p₀ (lam v₀) = {v₀}ᶜ := by
        rw [← hT.compl_treeEdgeSide hp0_adj, Set.preimage_compl, hpre0]
      rcases hbuild (T.treeEdgeSide p₀ (lam v₀)).ncard p₀ (lam v₀) hp0_adj.symm le_rfl with
          hempR | ⟨tR, hndR, hsetR, hwR⟩
      · exfalso
        have hv1_mem : v₁ ∈ lam ⁻¹' T.treeEdgeSide p₀ (lam v₀) := by
          rw [hpreR]; simp [hv01.symm]
        rw [hempR] at hv1_mem; exact hv1_mem
      · refine ⟨⟨.join (.leaf v₀) tR, ?_, ?_⟩, ?_⟩
        · rw [RootedBinTree.leafList_join, RootedBinTree.leafList_leaf, List.nodup_append]
          refine ⟨List.nodup_singleton v₀, hndR, fun u hu v hv huv ↦ ?_⟩
          have hu0 : u = v₀ := by simpa using hu
          subst hu0; subst huv
          have hmem : u ∈ tR.leafSet := (tR.mem_leafSet_iff_mem_leafList u).mpr hv
          rw [hsetR, hpreR] at hmem
          exact hmem rfl
        · intro v
          rw [← RootedBinTree.mem_leafSet_iff_mem_leafList, RootedBinTree.leafSet_join,
            RootedBinTree.leafSet_leaf, hsetR, hpreR]
          by_cases hv : v = v₀
          · exact Or.inl hv
          · exact Or.inr hv
        · rw [RootedRankDecomp.width_eq, RootedBinTree.cutWidth_join, RootedBinTree.leafSet_leaf,
            hsetR, hpreR, Set.union_compl_self, G.cutRank_univ, RootedBinTree.cutWidth_leaf,
            ← hpre0]
          exact max_le (Nat.zero_le k) (max_le (hcut hp0_adj) hwR)

/-- Build a left-leaning caterpillar `RootedBinTree V` from a prefix of a linear ordering `π`. -/
private def linearCaterpillar {V : Type*} {n : ℕ} (π : Fin n ≃ V) :
    (i : ℕ) → i < n → RootedBinTree V
  | 0, h0 => .leaf (π ⟨0, h0⟩)
  | i + 1, hi => .join (linearCaterpillar π i (Nat.lt_of_succ_lt hi)) (.leaf (π ⟨i + 1, hi⟩))

private theorem linearCaterpillar_leafSet {V : Type*} {n : ℕ} (π : Fin n ≃ V) :
    ∀ (i : ℕ) (hi : i < n), (linearCaterpillar π i hi).leafSet = linearPrefix π (i + 1) := by
  intro i
  induction i with
  | zero =>
    intro h0
    ext v
    simp only [linearCaterpillar, RootedBinTree.leafSet_leaf, Set.mem_singleton_iff,
      mem_linearPrefix_iff]
    constructor
    · rintro rfl; simp
    · intro hlt
      have h0' : (π.symm v).val = 0 := by omega
      have hfin : π.symm v = ⟨0, h0⟩ := Fin.ext h0'
      simp [← hfin]
  | succ i ih =>
    intro hi
    ext v
    simp only [linearCaterpillar, RootedBinTree.leafSet_join, RootedBinTree.leafSet_leaf,
      Set.mem_union, Set.mem_singleton_iff, ih (Nat.lt_of_succ_lt hi), mem_linearPrefix_iff]
    constructor
    · rintro (hlt | rfl)
      · omega
      · simp
    · intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact Or.inl hlt'
      · right
        have hfin : π.symm v = ⟨i + 1, hi⟩ := Fin.ext heq
        simp [← hfin]

private theorem linearCaterpillar_nodup {V : Type*} {n : ℕ} (π : Fin n ≃ V) :
    ∀ (i : ℕ) (hi : i < n), (linearCaterpillar π i hi).leafList.Nodup := by
  intro i
  induction i with
  | zero => intro h0; simp [linearCaterpillar]
  | succ i ih =>
    intro hi
    rw [linearCaterpillar, RootedBinTree.leafList_join, RootedBinTree.leafList_leaf,
      List.nodup_append]
    refine ⟨ih (Nat.lt_of_succ_lt hi), List.nodup_singleton _, fun u hu v hv huv ↦ ?_⟩
    have hv' : v = π ⟨i + 1, hi⟩ := by simpa using hv
    subst huv
    subst hv'
    have hmem : π ⟨i + 1, hi⟩ ∈ (linearCaterpillar π i (Nat.lt_of_succ_lt hi)).leafSet :=
      (RootedBinTree.mem_leafSet_iff_mem_leafList _ _).mpr hu
    rw [linearCaterpillar_leafSet] at hmem
    simp only [mem_linearPrefix_iff, Equiv.symm_apply_apply] at hmem
    omega

/-- Every linear layout `π : Fin n ≃ V` of a finite nonempty graph `G` yields a caterpillar
`RootedRankDecomp G` of width at most `linearLayoutWidth G π`. -/
theorem exists_rootedRankDecomp_of_linearLayout {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {n : ℕ} (π : Fin n ≃ V) :
    ∃ D : RootedRankDecomp G, D.width ≤ linearLayoutWidth G π := by
  have hn_pos : 0 < n := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (π.symm v₀).isLt
  have hsingle : ∀ v : V, G.cutRank {v} ≤ linearLayoutWidth G π := by
    intro v
    by_cases hbot : G = ⊥
    · subst hbot
      have h0 : (⊥ : SimpleGraph V).cutRank {v} = 0 :=
        SimpleGraph.cutRank_eq_zero_iff.mpr fun _ _ _ _ h ↦ h
      rw [h0]; exact Nat.zero_le _
    · have h1 : G.cutRank {v} ≤ 1 := by
        simpa using G.cutRank_le_ncard {v}
      have hex_edge : ∃ a b : V, G.Adj a b := by
        by_contra hno
        push Not at hno
        apply hbot; ext a b; exact ⟨hno a b, False.elim⟩
      obtain ⟨a, b, hab⟩ := hex_edge
      have hne : (π.symm a).val ≠ (π.symm b).val := fun h ↦
        hab.ne (π.symm.injective (Fin.ext h))
      have hge1 : 1 ≤ linearLayoutWidth G π := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let idx : Fin (n + 1) := ⟨(π.symm a).val + 1, Nat.succ_lt_succ (π.symm a).isLt⟩
          have hpos : 0 < G.cutRank (linearPrefix π idx.val) := by
            by_contra h0
            have hz : G.cutRank (linearPrefix π idx.val) = 0 := by omega
            exact SimpleGraph.cutRank_eq_zero_iff.mp hz a (by simp [idx]) b
              (by simp [idx]; omega) hab
          exact lt_of_lt_of_le hpos (cutRank_linearPrefix_le_linearLayoutWidth G π idx)
        · let idx : Fin (n + 1) := ⟨(π.symm b).val + 1, Nat.succ_lt_succ (π.symm b).isLt⟩
          have hpos : 0 < G.cutRank (linearPrefix π idx.val) := by
            by_contra h0
            have hz : G.cutRank (linearPrefix π idx.val) = 0 := by omega
            exact SimpleGraph.cutRank_eq_zero_iff.mp hz b (by simp [idx]) a
              (by simp [idx]; omega) hab.symm
          exact lt_of_lt_of_le hpos (cutRank_linearPrefix_le_linearLayoutWidth G π idx)
      exact h1.trans hge1
  have hcw : ∀ (i : ℕ) (hi : i < n),
      (linearCaterpillar π i hi).cutWidth G ≤ linearLayoutWidth G π := by
    intro i
    induction i with
    | zero =>
      intro h0
      rw [linearCaterpillar, RootedBinTree.cutWidth_leaf]
      exact hsingle _
    | succ i ih =>
      intro hi
      rw [linearCaterpillar, RootedBinTree.cutWidth_join]
      have hset : (linearCaterpillar π i (Nat.lt_of_succ_lt hi)).leafSet ∪
          (RootedBinTree.leaf (π ⟨i + 1, hi⟩)).leafSet = linearPrefix π (i + 2) := by
        simpa [linearCaterpillar, RootedBinTree.leafSet_join] using
          linearCaterpillar_leafSet π (i + 1) hi
      rw [hset, RootedBinTree.cutWidth_leaf]
      let idx : Fin (n + 1) := ⟨i + 2, by omega⟩
      exact max_le (cutRank_linearPrefix_le_linearLayoutWidth G π idx)
        (max_le (ih (Nat.lt_of_succ_lt hi)) (hsingle _))
  refine ⟨⟨linearCaterpillar π (n - 1) (by omega), linearCaterpillar_nodup π (n - 1) (by omega),
    fun v ↦ ?_⟩, ?_⟩
  · rw [← RootedBinTree.mem_leafSet_iff_mem_leafList, linearCaterpillar_leafSet,
      mem_linearPrefix_iff]
    have := (π.symm v).isLt; omega
  · rw [RootedRankDecomp.width_eq]
    exact hcw (n - 1) (by omega)

/-- **Rank-width is bounded by linear rank-width** (`rw(G) ≤ lrw(G)`, Section 2.1 / Corollary 1). -/
theorem rankwidth_le_linearRankwidth {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.rankwidth ≤ linearRankwidth G := by
  by_cases hne : Nonempty V
  · obtain ⟨n, π, hπ⟩ := hasLinearRankwidthLe_iff.mp (hasLinearRankwidthLe_linearRankwidth G)
    obtain ⟨D, hD⟩ := exists_rootedRankDecomp_of_linearLayout (G := G) π
    exact (rankwidth_le_rootedRankDecomp_width D).trans (hD.trans hπ)
  · have : Subsingleton V := ⟨fun a _ ↦ (hne ⟨a⟩).elim⟩
    have h0 : G.rankwidth = 0 :=
      Nat.le_zero.mp (SimpleGraph.rankwidth_le_iff.mpr (Or.inl inferInstance))
    omega

end RootedRankBridge

end Papers.arxiv_2605_29944

end
