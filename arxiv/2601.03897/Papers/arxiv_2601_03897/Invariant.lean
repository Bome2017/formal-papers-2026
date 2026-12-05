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
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Host-Graph BST Representation Invariant, Bounded-Degree Bounds, and Reachability

This module defines the Section 3 input specification (`InstListSpec`, `IsValidInput`), the
execution invariant `GraphState` maintained by `repairedMainProg`, the bounded-degree and
constant rooted-matching work bounds, and the exact unmarked-edge reachability characterization of
garbage nodes (`main.tex:102`, footnote 3).

## Main definitions

- `listEdgePairs`, `InstListSpec`, `IsValidInput`: Section 3 linked-list input specification.
- `Phase`, `GraphState`: host-graph representation invariant across all execution phases.
- `ruleWorkConst`: explicit constant bound on `rootedMatchWork` for every rule of
  `repairedMainProg`.
- `UnmarkedStep`, `UnmarkedReach`: unmarked-edge reachability from the green dummy node.

## Main results

- `GraphState.roots_card_le_four`, `GraphState.maxCoreDeg_le_four`,
  `GraphState.rootedMatchWork_le_const`, `GraphState.maxTotalDeg_le_of_dashed_bound`.
- `GraphState.unmarkedReach_from_green_iff`: grey nodes reachable from `g` are precisely the
  active BST nodes `NodeTree.ids nt`.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Instruction Linked List and Host-Graph Representation Invariant -/

/-- Consecutive vertex pairs along a linked list of instruction vertex IDs. -/
@[expose] public def listEdgePairs : List ℕ → Finset (ℕ × ℕ)
  | [] => ∅
  | [_] => ∅
  | u :: v :: rest => insert (u, v) (listEdgePairs (v :: rest))

/-- Membership in `listEdgePairs l` characterizes consecutive indices `(l[i], l[i+1])`. -/
public theorem mem_listEdgePairs_iff {l : List ℕ} {u v : ℕ} :
    (u, v) ∈ listEdgePairs l ↔
      ∃ (i : ℕ) (h : i + 1 < l.length), l[i] = u ∧ l[i + 1] = v := by
  induction l with
  | nil => simp [listEdgePairs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [listEdgePairs]
    | cons b rest =>
      simp only [listEdgePairs, Finset.mem_insert, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨i, hi, h1, h2⟩)
        · exact ⟨0, by simp, rfl, rfl⟩
        · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        cases i with
        | zero => exact Or.inl ⟨h1.symm, h2.symm⟩
        | succ i' =>
          exact Or.inr ⟨i', by simp only [List.length_cons] at hi ⊢; omega, h1, h2⟩

/-- Endpoints of every pair in `listEdgePairs l` belong to `l`. -/
public theorem mem_of_mem_listEdgePairs {l : List ℕ} {u v : ℕ} (h : (u, v) ∈ listEdgePairs l) :
    u ∈ l ∧ v ∈ l := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_listEdgePairs_iff.mp h
  exact ⟨List.getElem_mem (by omega), List.getElem_mem hi⟩

/-- In a duplicate-free list `l`, each vertex has at most 1 outgoing pair in `listEdgePairs l`. -/
public theorem listEdgePairs_out_card_le_one {l : List ℕ} (hnd : l.Nodup) (u : ℕ) :
    ((listEdgePairs l).filter (fun p ↦ p.1 = u)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only at ha hb
  rcases ha with ⟨ha1, rfl⟩; rcases hb with ⟨hb1, rfl⟩
  obtain ⟨i, hi, hi1, hi2⟩ := mem_listEdgePairs_iff.mp ha1
  obtain ⟨j, hj, hj1, hj2⟩ := mem_listEdgePairs_iff.mp hb1
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp (hi1.trans hj1.symm)
  subst hij
  exact Prod.ext rfl (hi2.symm.trans hj2)

/-- In a duplicate-free list `l`, each vertex has at most 1 incoming pair in `listEdgePairs l`. -/
public theorem listEdgePairs_in_card_le_one {l : List ℕ} (hnd : l.Nodup) (v : ℕ) :
    ((listEdgePairs l).filter (fun p ↦ p.2 = v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only at ha hb
  rcases ha with ⟨ha1, rfl⟩; rcases hb with ⟨hb1, rfl⟩
  obtain ⟨i, hi, hi1, hi2⟩ := mem_listEdgePairs_iff.mp ha1
  obtain ⟨j, hj, hj1, hj2⟩ := mem_listEdgePairs_iff.mp hb1
  have hij : i + 1 = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hi2.trans hj2.symm)
  have hij' : i = j := Nat.succ.inj hij
  subst hij'
  exact Prod.ext (hi1.symm.trans hj1) rfl

/-- Specification of the instruction linked list in `G` (Section 3, Input items 1–6). -/
public structure InstListSpec (G : HostGraph) (instIds : List ℕ) (ops : List Op) : Prop where
  /-- Instruction node IDs are pairwise distinct. -/
  nodup : instIds.Nodup
  /-- One vertex per user instruction. -/
  len_eq : instIds.length = ops.length
  /-- Nonempty instruction sequence. -/
  nonempty : instIds ≠ []
  /-- Every instruction node lies in `G.nodes` and is unmarked. -/
  mem_nodes : ∀ v ∈ instIds, v ∈ G.nodes ∧ G.nodeMark v = .none
  /-- Unmarked host nodes are precisely the instruction nodes. -/
  only_none : ∀ v ∈ G.nodes, G.nodeMark v = .none → v ∈ instIds
  /-- Instruction node labels match the operation sequence. -/
  labels : ∀ (i : ℕ) (hi : i < ops.length),
    G.nodeLabel (instIds[i]'(len_eq.symm ▸ hi)) = (ops[i]).toLabel

/-- Valid input graph to `bst` (Section 3, Input items 1–6):
a linked list of unmarked instruction nodes and unmarked unlabelled edges with the head rooted. -/
public structure IsValidInput (G : HostGraph) (instIds : List ℕ) (ops : List Op) : Prop where
  /-- Instruction linked-list node specification. -/
  inst : InstListSpec G instIds ops
  /-- All vertices in the input graph are unmarked instruction nodes. -/
  all_none : ∀ v ∈ G.nodes, G.nodeMark v = .none
  /-- The head of the linked list is the unique rooted node. -/
  roots_eq : G.roots = {instIds[0]'(List.length_pos_of_ne_nil inst.nonempty)}
  /-- Every input edge is unmarked and unlabelled, connecting consecutive instructions. -/
  edges_unmarked : ∀ e ∈ G.edges, G.edgeMark e = .none ∧ G.edgeLabel e = [] ∧
    (G.src e, G.tgt e) ∈ listEdgePairs instIds
  /-- No parallel edges in the input linked list. -/
  edges_unique : ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges,
    G.src e₁ = G.src e₂ → G.tgt e₁ = G.tgt e₂ → e₁ = e₂
  /-- Every consecutive pair `(instIds[i], instIds[i+1])` has an unmarked edge. -/
  edges_complete : ∀ p ∈ listEdgePairs instIds,
    ∃ e ∈ G.edges, G.src e = p.1 ∧ G.tgt e = p.2

/-- Execution phase of `repairedMainProg` determining the active root set and red marker node. -/
public inductive Phase where
  /-- Between instructions: green node and current instruction node are rooted; no red node. -/
  | quiescent
  /-- Traversing or editing at grey BST cursor node `u`; no red node. -/
  | cursor (u : ℕ)
  /-- Inside `Case3`: saved target `s`, current grey cursor `u`, and rooted red marker `r`. -/
  | saved (s u r : ℕ)

/-- Exact host-graph representation invariant maintained across every step of `repairedMainProg`. -/
public structure GraphState (G : HostGraph) (instIds : List ℕ) (ops : List Op)
    (idx : ℕ) (g : ℕ) (nt : NodeTree) (phase : Phase) : Prop where
  /-- Instruction linked list invariant. -/
  inst : InstListSpec G instIds ops
  /-- Current instruction index is in bounds. -/
  idx_lt : idx < instIds.length
  /-- The green dummy node is present, green-marked, and empty-labelled. -/
  green_mem : g ∈ G.nodes ∧ G.nodeMark g = .green ∧ G.nodeLabel g = []
  /-- `g` is the unique green node in `G`. -/
  green_unique : ∀ v ∈ G.nodes, G.nodeMark v = .green → v = g
  /-- BST node IDs are distinct and disjoint from `g`. -/
  nt_distinct : (NodeTree.IdsDistinct nt)
  /-- `g` is not a BST vertex. -/
  green_notMem_nt : g ∉ (NodeTree.ids nt)
  /-- Every BST node in `nt` is a grey host vertex carrying its integer key label. -/
  bst_nodes : ∀ v ∈ (NodeTree.ids nt),
    v ∈ G.nodes ∧ G.nodeMark v = .grey ∧ G.nodeLabel v = [.int ((NodeTree.keyAt v nt).getD 0)]
  /-- No blue vertices occur in `G`. -/
  no_blue_nodes : ∀ v ∈ G.nodes, G.nodeMark v ≠ .blue
  /-- Every host edge is unmarked, dashed, or red. -/
  edge_marks : ∀ e ∈ G.edges,
    G.edgeMark e = .none ∨ G.edgeMark e = .dashed ∨ G.edgeMark e = .red
  /-- Unmarked edges are unlabelled and correspond exactly to `listEdgePairs ∪ bstEdgePairs`. -/
  unmarked_mem : ∀ e ∈ G.edges, G.edgeMark e = .none →
    G.edgeLabel e = [] ∧ (G.src e, G.tgt e) ∈ listEdgePairs instIds ∪ bstEdgePairs g nt
  /-- Unmarked edges have no parallel duplicates. -/
  unmarked_unique : ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges,
    G.edgeMark e₁ = .none → G.edgeMark e₂ = .none →
    G.src e₁ = G.src e₂ → G.tgt e₁ = G.tgt e₂ → e₁ = e₂
  /-- Every pair in `listEdgePairs ∪ bstEdgePairs` is realized by an unmarked unlabelled edge. -/
  unmarked_complete : ∀ p ∈ listEdgePairs instIds ∪ bstEdgePairs g nt,
    ∃ e ∈ G.edges, G.src e = p.1 ∧ G.tgt e = p.2 ∧ G.edgeMark e = .none ∧ G.edgeLabel e = []
  /-- Every dashed edge is unlabelled and goes from an instruction node to a grey node. -/
  dashed_spec : ∀ e ∈ G.edges, G.edgeMark e = .dashed →
    G.edgeLabel e = [] ∧ G.src e ∈ instIds ∧ G.tgt e ∈ G.nodes ∧ G.nodeMark (G.tgt e) = .grey
  /-- Phase-specific root set and red marker node/edge invariants. -/
  phase_spec : match phase with
    | .quiescent =>
      G.roots = {g, instIds[idx]'idx_lt} ∧
      (∀ v ∈ G.nodes, G.nodeMark v ≠ .red) ∧
      (∀ e ∈ G.edges, G.edgeMark e ≠ .red)
    | .cursor u =>
      u ∈ (NodeTree.ids nt) ∧
      G.roots = {g, instIds[idx]'idx_lt, u} ∧
      (∀ v ∈ G.nodes, G.nodeMark v ≠ .red) ∧
      (∀ e ∈ G.edges, G.edgeMark e ≠ .red)
    | .saved s u r =>
      s ∈ (NodeTree.ids nt) ∧ u ∈ (NodeTree.ids nt) ∧
      r ∈ G.nodes ∧ G.nodeMark r = .red ∧ G.nodeLabel r = [] ∧
      (∀ v ∈ G.nodes, G.nodeMark v = .red → v = r) ∧
      (∃ er ∈ G.edges, G.src er = r ∧ G.tgt er = s ∧ G.edgeMark er = .red ∧ G.edgeLabel er = [] ∧
        ∀ e ∈ G.edges, G.edgeMark e = .red → e = er) ∧
      G.roots = {g, instIds[idx]'idx_lt, u, r}

/-- Every `GraphState` has at most 4 rooted vertices. -/
public theorem GraphState.roots_card_le_four {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) : G.roots.card ≤ 4 := by
  have hp := hs.phase_spec
  cases phase with
  | quiescent =>
    rw [hp.1]
    exact (Finset.card_insert_le _ _).trans (by simp)
  | cursor u =>
    rw [hp.2.1]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  | saved s u r =>
    rw [hp.2.2.2.2.2.2.2]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))

/-- Every vertex in a `GraphState` has unmarked-or-red incident degree at most 4. -/
public theorem GraphState.coreDeg_le_four {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) (v : ℕ) : G.coreDeg v ≤ 4 := by
  classical
  let unmarkedInc := G.edges.filter (fun e ↦ (G.src e = v ∨ G.tgt e = v) ∧ G.edgeMark e = .none)
  let redInc := G.edges.filter (fun e ↦ (G.src e = v ∨ G.tgt e = v) ∧ G.edgeMark e = .red)
  have hsub : G.coreIncidentEdges v ⊆ unmarkedInc ∪ redInc := by
    intro e he
    rw [HostGraph.mem_coreIncidentEdges] at he
    simp only [unmarkedInc, redInc, Finset.mem_union, Finset.mem_filter]
    rcases he.2.2 with h1 | h2
    · exact Or.inl ⟨he.1, he.2.1, h1⟩
    · exact Or.inr ⟨he.1, he.2.1, h2⟩
  have hred_le : redInc.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    simp only [redInc, Finset.mem_filter] at h₁ h₂
    have hp := hs.phase_spec
    cases phase with
    | quiescent => exact absurd h₁.2.2 (hp.2.2 e₁ h₁.1)
    | cursor u => exact absurd h₁.2.2 (hp.2.2.2 e₁ h₁.1)
    | saved s u r =>
      obtain ⟨er, _, _, _, _, _, huniq⟩ := hp.2.2.2.2.2.2.1
      exact (huniq e₁ h₁.1 h₁.2.2).trans (huniq e₂ h₂.1 h₂.2.2).symm
  have hunm_le : unmarkedInc.card ≤ 3 := by
    let pairOf (e : ℕ) : ℕ × ℕ := (G.src e, G.tgt e)
    have hinj : Set.InjOn pairOf (unmarkedInc : Set ℕ) := by
      intro e₁ h₁ e₂ h₂ heq
      simp only [Finset.mem_coe, unmarkedInc, Finset.mem_filter] at h₁ h₂
      have hp := Prod.mk.inj heq
      exact hs.unmarked_unique e₁ h₁.1 e₂ h₂.1 h₁.2.2 h₂.2.2 hp.1 hp.2
    have hcard_eq : unmarkedInc.card = (unmarkedInc.image pairOf).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    by_cases hvInst : v ∈ instIds
    · have hsubInst : unmarkedInc.image pairOf ⊆
          (listEdgePairs instIds).filter (fun p ↦ p.1 = v) ∪
          (listEdgePairs instIds).filter (fun p ↦ p.2 = v) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        simp only [unmarkedInc, Finset.mem_filter] at he
        have hmem := (hs.unmarked_mem e he.1 he.2.2).2
        have hnotBst : (G.src e, G.tgt e) ∉ bstEdgePairs g nt := by
          intro hbst
          obtain ⟨hsrc, htgt⟩ := mem_bstEdgePairs_endpoints hbst
          have hvNone : G.nodeMark v = .none := (hs.inst.mem_nodes v hvInst).2
          rcases he.2.1 with hsv | htv
          · rw [hsv] at hsrc
            rcases hsrc with rfl | hmemNt
            · rw [hs.green_mem.2.1] at hvNone; cases hvNone
            · rw [(hs.bst_nodes v hmemNt).2.1] at hvNone; cases hvNone
          · rw [htv] at htgt
            rw [(hs.bst_nodes v htgt).2.1] at hvNone; cases hvNone
        have hli : (G.src e, G.tgt e) ∈ listEdgePairs instIds :=
          (Finset.mem_union.mp hmem).resolve_right hnotBst
        simp only [Finset.mem_union, Finset.mem_filter, pairOf]
        rcases he.2.1 with hsv | htv
        · exact Or.inl ⟨hli, hsv⟩
        · exact Or.inr ⟨hli, htv⟩
      calc (unmarkedInc.image pairOf).card
          ≤ (((listEdgePairs instIds).filter (fun p ↦ p.1 = v)) ∪
              ((listEdgePairs instIds).filter (fun p ↦ p.2 = v))).card :=
            Finset.card_le_card hsubInst
        _ ≤ ((listEdgePairs instIds).filter (fun p ↦ p.1 = v)).card +
              ((listEdgePairs instIds).filter (fun p ↦ p.2 = v)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (listEdgePairs_out_card_le_one hs.inst.nodup v)
              (listEdgePairs_in_card_le_one hs.inst.nodup v)
        _ ≤ 3 := by omega
    · have hsubBst : unmarkedInc.image pairOf ⊆
          (bstEdgePairs g nt).filter (fun p ↦ p.1 = v) ∪
          (bstEdgePairs g nt).filter (fun p ↦ p.2 = v) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        simp only [unmarkedInc, Finset.mem_filter] at he
        have hmem := (hs.unmarked_mem e he.1 he.2.2).2
        have hnotList : (G.src e, G.tgt e) ∉ listEdgePairs instIds := by
          intro hli
          obtain ⟨h1, h2⟩ := mem_of_mem_listEdgePairs hli
          rcases he.2.1 with hsv | htv
          · exact hvInst (hsv ▸ h1)
          · exact hvInst (htv ▸ h2)
        have hbst : (G.src e, G.tgt e) ∈ bstEdgePairs g nt :=
          (Finset.mem_union.mp hmem).resolve_left hnotList
        simp only [Finset.mem_union, Finset.mem_filter, pairOf]
        rcases he.2.1 with hsv | htv
        · exact Or.inl ⟨hbst, hsv⟩
        · exact Or.inr ⟨hbst, htv⟩
      calc (unmarkedInc.image pairOf).card
          ≤ (((bstEdgePairs g nt).filter (fun p ↦ p.1 = v)) ∪
              ((bstEdgePairs g nt).filter (fun p ↦ p.2 = v))).card :=
            Finset.card_le_card hsubBst
        _ ≤ ((bstEdgePairs g nt).filter (fun p ↦ p.1 = v)).card +
              ((bstEdgePairs g nt).filter (fun p ↦ p.2 = v)).card := Finset.card_union_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add
              (bstEdgePairs_out_card_le_two hs.nt_distinct hs.green_notMem_nt v)
              (bstEdgePairs_in_card_le_one hs.nt_distinct v)
        _ = 3 := rfl
  calc G.coreDeg v = (G.coreIncidentEdges v).card := rfl
    _ ≤ (unmarkedInc ∪ redInc).card := Finset.card_le_card hsub
    _ ≤ unmarkedInc.card + redInc.card := Finset.card_union_le _ _
    _ ≤ 3 + 1 := Nat.add_le_add hunm_le hred_le
    _ = 4 := rfl

/-- Maximum unmarked/red incident degree of any `GraphState` is at most 4. -/
public theorem GraphState.maxCoreDeg_le_four {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) : G.maxCoreDeg ≤ 4 :=
  G.maxCoreDeg_le 4 (fun v _ ↦ hs.coreDeg_le_four v)

/-- Absolute constant upper bound on `rootedMatchWork G r` for every rule of `repairedMainProg`
on every reachable `GraphState` (`5^2 * 5^8 + 13 + 1 = 9765639`). -/
@[expose] public def ruleWorkConst : ℕ :=
  (4 + 1) ^ 2 * (4 + 1) ^ 8 + 13 + 1

/-- `ruleWorkConst` is at least `3` (sufficient to bound `ruleMakeRoot` on any input graph). -/
public theorem three_le_ruleWorkConst : 3 ≤ ruleWorkConst := by decide

/-- Every rule in `allRepairedRules` has `O(1)` rooted-matching work `≤ ruleWorkConst` on any
`GraphState`. -/
public theorem GraphState.rootedMatchWork_le_const {G : HostGraph} {instIds : List ℕ}
    {ops : List Op} {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) {r : Rule} (hr : r ∈ allRepairedRules) :
    rootedMatchWork G r ≤ ruleWorkConst := by
  obtain ⟨hK, hN, hM⟩ := sizeBounds_repairedRules r hr
  exact rootedMatchWork_le hs.roots_card_le_four hs.maxCoreDeg_le_four hK hN hM

/-- If every vertex in a `GraphState` has at most `D` incident dashed edges, then `G.maxTotalDeg`
is at most `4 + D`. -/
public theorem GraphState.maxTotalDeg_le_of_dashed_bound {G : HostGraph} {instIds : List ℕ}
    {ops : List Op} {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) (D : ℕ)
    (hD : ∀ v ∈ G.nodes,
      (G.edges.filter (fun e ↦ (G.src e = v ∨ G.tgt e = v) ∧ G.edgeMark e = .dashed)).card ≤ D) :
    G.maxTotalDeg ≤ 4 + D := by
  apply G.maxTotalDeg_le
  intro v hv
  let dashedInc := G.edges.filter (fun e ↦ (G.src e = v ∨ G.tgt e = v) ∧ G.edgeMark e = .dashed)
  have hsub : G.incidentEdges v ⊆ G.coreIncidentEdges v ∪ dashedInc := by
    intro e he
    rw [HostGraph.mem_incidentEdges] at he
    simp only [Finset.mem_union, HostGraph.mem_coreIncidentEdges, dashedInc, Finset.mem_filter]
    rcases hs.edge_marks e he.1 with h1 | h2 | h3
    · exact Or.inl ⟨he.1, he.2, Or.inl h1⟩
    · exact Or.inr ⟨he.1, he.2, h2⟩
    · exact Or.inl ⟨he.1, he.2, Or.inr h3⟩
  calc G.totalDeg v = (G.incidentEdges v).card := rfl
    _ ≤ (G.coreIncidentEdges v ∪ dashedInc).card := Finset.card_le_card hsub
    _ ≤ (G.coreIncidentEdges v).card + dashedInc.card := Finset.card_union_le _ _
    _ ≤ 4 + D := Nat.add_le_add (hs.coreDeg_le_four v) (hD v hv)

/-! ### Reachability from the Green Dummy Node and Garbage-Node Characterization -/

/-- One-step unmarked directed edge relation in `G`. -/
@[expose] public def UnmarkedStep (G : HostGraph) (u v : ℕ) : Prop :=
  ∃ e ∈ G.edges, G.src e = u ∧ G.tgt e = v ∧ G.edgeMark e = .none

/-- Directed reachability along unmarked edges in `G` (used in Section 3 footnote 3 to define
garbage nodes as non-instruction nodes unreachable from the green node). -/
@[expose] public def UnmarkedReach (G : HostGraph) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (UnmarkedStep G)

/-- A grey node in a `GraphState` is reachable from the green node `g` along unmarked edges
iff it belongs to the active BST `NodeTree.ids nt`; hence unreachable grey nodes are precisely
the garbage nodes (`main.tex:102` footnote 3). -/
public theorem GraphState.unmarkedReach_from_green_iff {G : HostGraph} {instIds : List ℕ}
    {ops : List Op} {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) {v : ℕ}
    (hgrey : G.nodeMark v = .grey) :
    UnmarkedReach G g v ↔ v ∈ (NodeTree.ids nt) := by
  constructor
  · intro hreach
    have hclosed : ∀ x, UnmarkedReach G g x → x = g ∨ x ∈ (NodeTree.ids nt) := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
        rename_i a b
        rcases hstep with ⟨e, he, rfl, rfl, hmk⟩
        have hpair := (hs.unmarked_mem e he hmk).2
        have hnotList : (G.src e, G.tgt e) ∉ listEdgePairs instIds := by
          intro hli
          have h1 := (mem_of_mem_listEdgePairs hli).1
          have hnone := (hs.inst.mem_nodes (G.src e) h1).2
          rcases ih with hEq | hMem
          · rw [hEq, hs.green_mem.2.1] at hnone; cases hnone
          · rw [(hs.bst_nodes _ hMem).2.1] at hnone; cases hnone
        have hbst : (G.src e, G.tgt e) ∈ bstEdgePairs g nt :=
          (Finset.mem_union.mp hpair).resolve_left hnotList
        exact Or.inr (mem_bstEdgePairs_endpoints hbst).2
    rcases hclosed v hreach with rfl | hmem
    · rw [hs.green_mem.2.1] at hgrey; cases hgrey
    · exact hmem
  · intro hvNt
    have htree : ∀ (t : NodeTree) (p : ℕ),
        (∀ x y, (x, y) ∈ bstEdgePairs p t → UnmarkedStep G x y) →
        ∀ w ∈ (NodeTree.ids t), UnmarkedReach G p w := by
      intro t
      induction t with
      | nil => intro _ _ w hw; simp at hw
      | node q l r ihl ihr =>
        intro p hedges w hw
        have hstepTop : UnmarkedStep G p q.1 := hedges p q.1 (by simp [bstEdgePairs_node])
        simp only [NodeTree.ids_node, Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with rfl | hl | hr
        · exact Relation.ReflTransGen.single hstepTop
        · have hsubL : UnmarkedReach G q.1 w := by
            apply ihl q.1 _ w hl
            intro x y hxy
            apply hedges
            cases l with
            | nil => simp at hxy
            | node pl ll lr =>
              simp only [bstEdgePairs_node, NodeTree.internalEdges_node, Finset.mem_insert,
                Prod.mk.injEq] at hxy ⊢
              right
              rcases hxy with ⟨rfl, rfl⟩ | hi
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
          exact Relation.ReflTransGen.head hstepTop hsubL
        · have hsubR : UnmarkedReach G q.1 w := by
            apply ihr q.1 _ w hr
            intro x y hxy
            apply hedges
            cases r with
            | nil => simp at hxy
            | node pr rl rr =>
              simp only [bstEdgePairs_node, NodeTree.internalEdges_node, Finset.mem_insert,
                Prod.mk.injEq] at hxy ⊢
              right
              rcases hxy with ⟨rfl, rfl⟩ | hi
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
              · exact Finset.mem_union_right _ hi
          exact Relation.ReflTransGen.head hstepTop hsubR
    apply htree nt g _ v hvNt
    intro x y hxy
    obtain ⟨e, he, hsrc, htgt, hmk, _⟩ :=
      hs.unmarked_complete (x, y) (Finset.mem_union_right _ hxy)
    exact ⟨e, he, hsrc, htgt, hmk⟩

end Papers.arxiv_2601_03897

end
