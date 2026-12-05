module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout
public import Papers.arxiv_2606_09785.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# DFS Preorder Shortcutting of Spanning Trees

Shared tree-traversal and shortcutting infrastructure for both the Welzl-order bounds
(`thm:VCalt`, `thm:widthcont`, `main.tex:384-396`) and the double-tree shortcutting algorithm
(`lem:mstlb`, `main.tex:432-449`) of
Jean Cardinal, Rose McCarty, and Yelena Yuditsky,
*Biclique decompositions from Welzl orders* (`arXiv:2606.09785`):

- **Rooted trees** (`RootedTree V`) with linear-time `O(n)` DFS preorder traversal in
  `Cslib.Algorithms.Lean.TimeM` (`RootedTree.preorderTimeM`).
- **Per-predicate shortcutting inequality** (`RootedTree.listTransitions_preorder_add_close_le`):
  for any boolean predicate `c : V → Bool`, the number of `c`-transitions along `t.preorder`
  plus the closing transition from the last visited vertex back to the root is at most twice the
  number of tree edges whose endpoints disagree on `c`.
- **Conversion from `SimpleGraph.IsTree`** (`rootedTreeOfTree`), built on
  `PaperLib.Combinatorics.StructuralDecomposition.RankLayout` (`SimpleGraph.treeEdgeSide`).
- **Main consequences**:
  - `exists_ordering_of_isTree_perVertex`: for any spanning tree `T` on `V`, there is a linear
    ordering `σ : Fin (Fintype.card V) ≃ V` with `intervalCount G σ v ≤ cross_T(v) + 1` for every
    vertex `v`.
  - `sum_intervalCount_of_dfsPreorder_le`: the same DFS preorder ordering satisfies
    `∑ v, intervalCount G σ v ≤ spanningTreeHammingWeight G T + Fintype.card V` (`lem:mstlb`).
-/

public section

namespace Papers.arxiv_2606_09785

open Finset Cslib.Algorithms.Lean

/-! ### 1. List Transitions and Equivalence to `finBreakpointCount` -/

section ListTransitions

variable {V : Type*}

/-- Number of adjacent transitions `c x ≠ c y` in a list `l : List V`. -/
def listTransitions (c : V → Bool) : List V → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if c x ≠ c y then 1 else 0) + listTransitions c (y :: rest)

/-- Additive decomposition of `listTransitions` across concatenation of non-empty lists. -/
theorem listTransitions_append (c : V → Bool) (l₁ l₂ : List V) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listTransitions c (l₁ ++ l₂) =
      listTransitions c l₁ +
        (if c (l₁.getLast h₁) ≠ c (l₂.head h₂) then 1 else 0) +
        listTransitions c l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons b rest₂ =>
        by_cases h : c a = c b <;> simp [listTransitions, h]
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      simp only [List.cons_append, listTransitions, List.getLast_cons hne] at ih' ⊢
      omega

/-- Exact identity connecting `listTransitions c l` and `finBreakpointCount` for the indexing
map `fun i : Fin l.length ↦ l[i]`. -/
theorem finBreakpointCount_list_getElem (c : V → Bool) (l : List V) :
    finBreakpointCount (fun i : Fin l.length ↦ c l[i] = true) = listTransitions c l := by
  classical
  induction l with
  | nil =>
    rw [finBreakpointCount_eq_card_filter]
    simp [listTransitions]
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [finBreakpointCount_eq_card_filter]
      simp [listTransitions]
    | cons b rest' =>
      rw [finBreakpointCount_eq_card_filter] at ih ⊢
      let l1 := a :: b :: rest'
      let l2 := b :: rest'
      have hcard :
          (Finset.univ.filter fun t : Fin (l1.length - 1) ↦
            (c l1[(⟨t.1, by have := t.2; omega⟩ : Fin l1.length)] = true) ↔
              ¬ (c l1[(⟨t.1 + 1, by have := t.2; omega⟩ : Fin l1.length)] = true)).card =
            (if c a ≠ c b then 1 else 0) +
              (Finset.univ.filter fun t : Fin (l2.length - 1) ↦
                (c l2[(⟨t.1, by have := t.2; omega⟩ : Fin l2.length)] = true) ↔
                  ¬ (c l2[(⟨t.1 + 1, by have := t.2; omega⟩ : Fin l2.length)] = true)).card := by
        rw [Finset.card_filter, Finset.card_filter]
        have hlen1 : l1.length - 1 = rest'.length + 1 := by simp [l1]
        have hlen2 : l2.length - 1 = rest'.length := by simp [l2]
        let e1 : Fin (l1.length - 1) ≃ Fin (rest'.length + 1) := finCongr hlen1
        let e2 : Fin (l2.length - 1) ≃ Fin rest'.length := finCongr hlen2
        rw [Fintype.sum_equiv e1 _ (fun t : Fin (rest'.length + 1) ↦
          if (c (l1[t.1]'(by simp [l1])) = true) ↔
              ¬ (c (l1[t.1 + 1]'(by simp [l1]; omega)) = true)
            then 1 else 0) (fun t ↦ by rfl)]
        rw [Fintype.sum_equiv e2 _ (fun t : Fin rest'.length ↦
          if (c (l2[t.1]'(by simp [l2])) = true) ↔
              ¬ (c (l2[t.1 + 1]'(by simp [l2])) = true)
            then 1 else 0) (fun t ↦ by rfl)]
        rw [Fin.sum_univ_succ]
        congr 1
        cases hca : c a <;> cases hcb : c b <;> simp [l1, hca, hcb]
      exact hcard.trans (by rw [ih]; rfl)

end ListTransitions

/-! ### 2. Rooted Trees, Linear-Time DFS Preorder, and Per-Predicate Shortcutting -/

section RootedTree

/-- A finite rooted ordered tree with vertex labels in `V`. -/
inductive RootedTree (V : Type*) where
  | node (root : V) (children : List (RootedTree V)) : RootedTree V

variable {V : Type*}

/-- Root vertex of a `RootedTree`. -/
def RootedTree.root : RootedTree V → V
  | .node r _ => r

mutual
  /-- Preorder traversal (first-visit DFS order) of a `RootedTree`. -/
  def RootedTree.preorder : RootedTree V → List V
    | .node r cs => r :: RootedTree.preorderList cs

  /-- Concatenated preorder traversal of a forest (list of rooted trees). -/
  def RootedTree.preorderList : List (RootedTree V) → List V
    | [] => []
    | t :: ts => t.preorder ++ RootedTree.preorderList ts
end

mutual
  /-- Last vertex visited by `RootedTree.preorder`. -/
  def RootedTree.lastPreorder : RootedTree V → V
    | .node r cs => RootedTree.lastPreorderList r cs

  /-- Last vertex of a forest preorder, falling back to `fallback` if empty. -/
  def RootedTree.lastPreorderList (fallback : V) : List (RootedTree V) → V
    | [] => fallback
    | t :: ts => RootedTree.lastPreorderList t.lastPreorder ts
end

mutual
  /-- List of directed `(parent, child)` edges of a `RootedTree`. -/
  def RootedTree.edges : RootedTree V → List (V × V)
    | .node r cs => RootedTree.edgesList r cs

  /-- Directed edges attaching parent `r` to each child in `cs`, plus child subtree edges. -/
  def RootedTree.edgesList (r : V) : List (RootedTree V) → List (V × V)
    | [] => []
    | t :: ts => (r, t.root) :: t.edges ++ RootedTree.edgesList r ts
end

mutual
  /-- Number of nodes in a `RootedTree`. -/
  def RootedTree.size : RootedTree V → ℕ
    | .node _ cs => 1 + RootedTree.sizeList cs

  /-- Total number of nodes in a forest. -/
  def RootedTree.sizeList : List (RootedTree V) → ℕ
    | [] => 0
    | t :: ts => t.size + RootedTree.sizeList ts
end

mutual
  /-- Linear-time DFS preorder traversal in `TimeM ℕ` using an accumulator (`1` tick per node). -/
  def RootedTree.preorderAccTimeM : RootedTree V → List V → TimeM ℕ (List V)
    | .node r cs, acc => do
        TimeM.tick 1
        let rest ← RootedTree.preorderListAccTimeM cs acc
        return r :: rest

  /-- Linear-time forest preorder traversal with accumulator. -/
  def RootedTree.preorderListAccTimeM : List (RootedTree V) → List V → TimeM ℕ (List V)
    | [], acc => pure acc
    | t :: ts, acc => do
        let acc' ← RootedTree.preorderListAccTimeM ts acc
        t.preorderAccTimeM acc'
end

/-- `O(n)`-time DFS preorder computation on a `RootedTree V` (`main.tex:434`). -/
def RootedTree.preorderTimeM (t : RootedTree V) : TimeM ℕ (List V) :=
  t.preorderAccTimeM []

theorem RootedTree.preorder_ne_nil (t : RootedTree V) : t.preorder ≠ [] := by
  cases t with
  | node r cs => simp [RootedTree.preorder]

theorem RootedTree.preorder_head (t : RootedTree V) :
    t.preorder.head (t.preorder_ne_nil) = t.root := by
  cases t with
  | node r cs => rfl

mutual
  private lemma RootedTree.preorder_length_and_last :
      ∀ t : RootedTree V,
        t.preorder.length = t.size ∧ t.preorder.getLast t.preorder_ne_nil = t.lastPreorder
    | .node r cs =>
        let h := RootedTree.preorderList_length_and_last r cs
        ⟨by simp [RootedTree.preorder, RootedTree.size, h.1, Nat.add_comm], h.2⟩

  private lemma RootedTree.preorderList_length_and_last :
      ∀ (fallback : V) (l : List (RootedTree V)),
        (RootedTree.preorderList l).length = RootedTree.sizeList l ∧
        (fallback :: RootedTree.preorderList l).getLast (List.cons_ne_nil _ _) =
          RootedTree.lastPreorderList fallback l
    | fallback, [] =>
        ⟨rfl, rfl⟩
    | fallback, t :: ts => by
        have ht := RootedTree.preorder_length_and_last t
        have iht := RootedTree.preorderList_length_and_last t.lastPreorder ts
        constructor
        · simp [RootedTree.preorderList, RootedTree.sizeList, ht.1, iht.1]
        · simp only [RootedTree.preorderList, RootedTree.lastPreorderList]
          by_cases hts : RootedTree.preorderList ts = []
          · have hlast_nil : (t.lastPreorder :: RootedTree.preorderList ts).getLast
                (List.cons_ne_nil _ _) = t.lastPreorder := by simp [hts]
            rw [← iht.2, hlast_nil]
            simp only [hts, List.append_nil, List.getLast_cons t.preorder_ne_nil, ht.2]
          · have hne_app : t.preorder ++ RootedTree.preorderList ts ≠ [] :=
              List.append_ne_nil_of_right_ne_nil _ hts
            rw [List.getLast_cons hne_app, List.getLast_append_of_ne_nil _ hts]
            have hts_last : (t.lastPreorder :: RootedTree.preorderList ts).getLast
                (List.cons_ne_nil _ _) = (RootedTree.preorderList ts).getLast hts :=
              List.getLast_cons hts
            rw [← hts_last, iht.2]
end

theorem RootedTree.preorder_length (t : RootedTree V) : t.preorder.length = t.size :=
  (preorder_length_and_last t).1

theorem RootedTree.preorder_getLast (t : RootedTree V) :
    t.preorder.getLast t.preorder_ne_nil = t.lastPreorder :=
  (preorder_length_and_last t).2

mutual
  private lemma RootedTree.preorderAccTimeM_spec :
      ∀ (t : RootedTree V) (acc : List V),
        (t.preorderAccTimeM acc).ret = t.preorder ++ acc ∧
        (t.preorderAccTimeM acc).time = t.size
    | .node r cs, acc => by
        have h := RootedTree.preorderListAccTimeM_spec cs acc
        simp [RootedTree.preorderAccTimeM, RootedTree.preorder, RootedTree.size, h.1, h.2]

  private lemma RootedTree.preorderListAccTimeM_spec :
      ∀ (l : List (RootedTree V)) (acc : List V),
        (RootedTree.preorderListAccTimeM l acc).ret = RootedTree.preorderList l ++ acc ∧
        (RootedTree.preorderListAccTimeM l acc).time = RootedTree.sizeList l
    | [], acc => by
        simp [RootedTree.preorderListAccTimeM, RootedTree.preorderList, RootedTree.sizeList]
    | t :: ts, acc => by
        have ihts := RootedTree.preorderListAccTimeM_spec ts acc
        have iht := RootedTree.preorderAccTimeM_spec t (RootedTree.preorderList ts ++ acc)
        simp only [RootedTree.preorderListAccTimeM, TimeM.ret_bind, TimeM.time_bind,
          RootedTree.preorderList, RootedTree.sizeList, ihts.1, ihts.2, iht.1, iht.2,
          List.append_assoc]
        exact ⟨trivial, Nat.add_comm _ _⟩
end

/-- `preorderTimeM` returns `t.preorder`. -/
theorem RootedTree.preorderTimeM_ret (t : RootedTree V) : t.preorderTimeM.ret = t.preorder := by
  have h := (preorderAccTimeM_spec t []).1
  simpa [RootedTree.preorderTimeM] using h

/-- `preorderTimeM` runs in exact `t.size` ticks (`O(n)`, `main.tex:434`). -/
theorem RootedTree.preorderTimeM_time (t : RootedTree V) : t.preorderTimeM.time = t.size :=
  (preorderAccTimeM_spec t []).2

private lemma bool_ne_triangle (a b d : Bool) :
    (if a ≠ d then (1 : ℕ) else 0) ≤ (if a ≠ b then 1 else 0) + (if b ≠ d then 1 else 0) := by
  cases a <;> cases b <;> cases d <;> decide

mutual
  /-- **Per-predicate double-tree shortcutting inequality** (`main.tex:438-442`):
  for any boolean predicate `c : V → Bool` on the vertices of a `RootedTree`, the number of
  `c`-transitions along `t.preorder` plus the closing transition from `t.lastPreorder` back to
  `t.root` is at most twice the number of tree edges whose endpoints disagree under `c`. -/
  theorem RootedTree.listTransitions_preorder_add_close_le (c : V → Bool) :
      ∀ t : RootedTree V,
        listTransitions c t.preorder + (if c t.lastPreorder ≠ c t.root then 1 else 0) ≤
          2 * t.edges.countP (fun e ↦ decide (c e.1 ≠ c e.2))
    | .node r cs => by
        have h' := RootedTree.listTransitions_preorderList_add_close_le c r cs [r]
          (List.cons_ne_nil _ _)
        simp only [List.singleton_append, List.getLast_singleton, ne_eq, not_true_eq_false,
          ↓reduceIte, listTransitions, Nat.add_zero, Nat.zero_add] at h'
        exact h'

  private theorem RootedTree.listTransitions_preorderList_add_close_le (c : V → Bool) (r : V) :
      ∀ (l : List (RootedTree V)) (pre : List V) (hpre : pre ≠ []),
        listTransitions c (pre ++ RootedTree.preorderList l) +
          (if c (RootedTree.lastPreorderList (pre.getLast hpre) l) ≠ c r then 1 else 0) ≤
          listTransitions c pre + (if c (pre.getLast hpre) ≠ c r then 1 else 0) +
            2 * (RootedTree.edgesList r l).countP (fun e ↦ decide (c e.1 ≠ c e.2))
    | [], pre, hpre => by
        simp only [RootedTree.preorderList, List.append_nil, RootedTree.lastPreorderList,
          RootedTree.edgesList, List.countP_nil, Nat.mul_zero, Nat.add_zero]
        exact le_rfl
    | t :: ts, pre, hpre => by
        have ht := RootedTree.listTransitions_preorder_add_close_le c t
        have hne_app : pre ++ t.preorder ≠ [] := List.append_ne_nil_of_left_ne_nil hpre _
        have ih' := RootedTree.listTransitions_preorderList_add_close_le c r ts
          (pre ++ t.preorder) hne_app
        have hlast_app : (pre ++ t.preorder).getLast hne_app = t.lastPreorder := by
          rw [List.getLast_append_of_ne_nil _ t.preorder_ne_nil, t.preorder_getLast]
        rw [hlast_app] at ih'
        have htrans_app := listTransitions_append c pre t.preorder hpre t.preorder_ne_nil
        rw [t.preorder_head] at htrans_app
        have htri1 := bool_ne_triangle (c (pre.getLast hpre)) (c r) (c t.root)
        have htri2 := bool_ne_triangle (c t.lastPreorder) (c t.root) (c r)
        have hsym : (if c t.root ≠ c r then (1 : ℕ) else 0) =
            if c r ≠ c t.root then 1 else 0 := by
          cases c t.root <;> cases c r <;> decide
        have hdec : (if decide (c r ≠ c t.root) = true then (1 : ℕ) else 0) =
            if c r ≠ c t.root then 1 else 0 := by
          cases c r <;> cases c t.root <;> decide
        simp only [RootedTree.preorderList, RootedTree.lastPreorderList, RootedTree.edgesList,
          List.cons_append, List.countP_cons, List.countP_append, ← List.append_assoc]
        by_cases hlast : c (RootedTree.lastPreorderList t.lastPreorder ts) = c r
        · simp only [ne_eq, hlast, not_true_eq_false, ↓reduceIte] at ih' ⊢
          linarith
        · simp only [ne_eq, hlast, not_false_eq_true, ↓reduceIte] at ih' ⊢
          linarith
end

end RootedTree

/-! ### 3. Converting a `SimpleGraph.IsTree` into a `RootedTree` -/

section TreeToRootedTree

variable {V : Type*}

/-- Recursively build a `RootedTree V` from a finite simple graph `T` starting at `s` with
optional parent `parent` and depth fuel `fuel`. -/
noncomputable def rootedTreeOfGraphAux [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : ℕ → V → Option V → RootedTree V
  | 0, s, _ => .node s []
  | fuel + 1, s, parent =>
      let kids := ((T.neighborFinset s).filter fun u ↦ some u ≠ parent).toList
      .node s (kids.map fun u ↦ rootedTreeOfGraphAux T fuel u (some s))

/-- Convert a finite spanning tree `T` rooted at `r : V` into a `RootedTree V`. -/
noncomputable def rootedTreeOfTree [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (r : V) : RootedTree V :=
  rootedTreeOfGraphAux T (Fintype.card V) r none

private lemma preorderList_map {α : Type*} (l : List α) (f : α → RootedTree V) :
    RootedTree.preorderList (l.map f) = l.flatMap (fun a ↦ (f a).preorder) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [RootedTree.preorderList, ih]

private lemma edgesList_map {α : Type*} (r : V) (l : List α) (f : α → RootedTree V) :
    RootedTree.edgesList r (l.map f) =
      l.flatMap (fun a ↦ (r, (f a).root) :: (f a).edges) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [RootedTree.edgesList, ih]

private lemma rootedTreeOfGraphAux_root [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (fuel : ℕ) (s : V) (parent : Option V) :
    (rootedTreeOfGraphAux T fuel s parent).root = s := by
  cases fuel <;> rfl

private lemma mem_treeEdgeSide_disjoint_children {T : SimpleGraph V} (hT : T.IsTree)
    {s u₁ u₂ : V} (h1 : T.Adj s u₁) (h2 : T.Adj s u₂) (hne : u₁ ≠ u₂) :
    Disjoint (T.treeEdgeSide u₁ s) (T.treeEdgeSide u₂ s) := by
  have hsub : T.treeEdgeSide u₁ s ⊆ T.treeEdgeSide s u₂ :=
    hT.treeEdgeSide_subset_of_adj h1.symm hne
  exact Disjoint.mono_left hsub (hT.disjoint_treeEdgeSide h2)

/-- Specification of `rootedTreeOfGraphAux T fuel s (some p)` on a tree `T`: whenever `T.Adj s p`
and `|treeEdgeSide s p| ≤ fuel + 1`, the preorder is a `Nodup` listing of `T.treeEdgeSide s p`,
and the undirected edges are a `Nodup` listing of all edges of `T` with both endpoints in
`T.treeEdgeSide s p`. -/
private theorem rootedTreeOfGraphAux_spec [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) :
    ∀ (fuel : ℕ) (s p : V), T.Adj s p →
      (@Finset.filter _ (fun x : V ↦ x ∈ T.treeEdgeSide s p)
        (Classical.decPred _) Finset.univ).card ≤ fuel + 1 →
      let t := rootedTreeOfGraphAux T fuel s (some p)
      t.preorder.Nodup ∧
      (∀ x : V, x ∈ t.preorder ↔ x ∈ T.treeEdgeSide s p) ∧
      (t.edges.map fun xy ↦ s(xy.1, xy.2)).Nodup ∧
      (∀ e : Sym2 V, e ∈ t.edges.map (fun xy ↦ s(xy.1, xy.2)) ↔
        e ∈ T.edgeFinset ∧ ∀ x ∈ e, x ∈ T.treeEdgeSide s p) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro s p hsp hcard
    have hs_in : s ∈ Finset.univ.filter (fun x : V ↦ x ∈ T.treeEdgeSide s p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.self_mem_treeEdgeSide s p⟩
    have hsing : ∀ x : V, x ∈ T.treeEdgeSide s p → x = s := by
      intro x hx
      have hx_in : x ∈ Finset.univ.filter (fun x : V ↦ x ∈ T.treeEdgeSide s p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact Finset.card_le_one.mp hcard x hx_in s hs_in
    refine ⟨by simp [rootedTreeOfGraphAux, RootedTree.preorder, RootedTree.preorderList],
      fun x ↦ ?_, by simp [rootedTreeOfGraphAux, RootedTree.edges, RootedTree.edgesList],
      fun e ↦ ?_⟩
    · simp only [rootedTreeOfGraphAux, RootedTree.preorder, RootedTree.preorderList,
        List.mem_singleton]
      exact ⟨fun h ↦ h ▸ T.self_mem_treeEdgeSide s p, hsing x⟩
    · simp only [rootedTreeOfGraphAux, RootedTree.edges, RootedTree.edgesList, List.map_nil,
        List.not_mem_nil, false_iff, not_and]
      intro he hall
      induction e using Sym2.ind with
      | _ a b =>
        have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have ha : a = s := hsing a (hall a (Sym2.mem_mk_left a b))
        have hb : b = s := hsing b (hall b (Sym2.mem_mk_right a b))
        exact T.ne_of_adj hab (ha.trans hb.symm)
  | succ fuel ih =>
    intro s p hsp hcard
    let kidsFin : Finset V := (T.neighborFinset s).filter fun u ↦ some u ≠ some p
    let kids : List V := kidsFin.toList
    have hkids_nodup : kids.Nodup := Finset.nodup_toList kidsFin
    have hkids_mem : ∀ u : V, u ∈ kids ↔ T.Adj s u ∧ u ≠ p := by
      intro u
      simp only [kids, kidsFin, Finset.mem_toList, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset, ne_eq, Option.some.injEq]
    have hkid_spec : ∀ u ∈ kids,
        let tu := rootedTreeOfGraphAux T fuel u (some s)
        tu.preorder.Nodup ∧
        (∀ x : V, x ∈ tu.preorder ↔ x ∈ T.treeEdgeSide u s) ∧
        (tu.edges.map fun xy ↦ s(xy.1, xy.2)).Nodup ∧
        (∀ e : Sym2 V, e ∈ tu.edges.map (fun xy ↦ s(xy.1, xy.2)) ↔
          e ∈ T.edgeFinset ∧ ∀ x ∈ e, x ∈ T.treeEdgeSide u s) := by
      intro u hu
      obtain ⟨hsu, hup⟩ := (hkids_mem u).mp hu
      have hssub : (Finset.univ.filter fun x : V ↦ x ∈ T.treeEdgeSide u s) ⊂
          (Finset.univ.filter fun x : V ↦ x ∈ T.treeEdgeSide s p) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hT.treeEdgeSide_subset_of_adj hsu.symm hup hx.2⟩
        · have hs_in : s ∈ Finset.univ.filter (fun x : V ↦ x ∈ T.treeEdgeSide s p) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.self_mem_treeEdgeSide s p⟩
          rw [← hEq, Finset.mem_filter] at hs_in
          exact hT.notMem_treeEdgeSide hsu.symm hs_in.2
      have hcard_u : (Finset.univ.filter fun x : V ↦ x ∈ T.treeEdgeSide u s).card ≤ fuel + 1 := by
        have hlt := Finset.card_lt_card hssub
        omega
      exact ih u s hsu.symm hcard_u
    have hdecomp : T.treeEdgeSide s p = {s} ∪ ⋃ u ∈ kids, T.treeEdgeSide u s := by
      rw [hT.treeEdgeSide_eq_singleton_union_biUnion hsp]
      congr 1
      ext x
      simp only [Set.mem_iUnion, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
        Set.mem_singleton_iff, hkids_mem]
    have hpre_eq : (rootedTreeOfGraphAux T (fuel + 1) s (some p)).preorder =
        s :: kids.flatMap (fun u ↦ (rootedTreeOfGraphAux T fuel u (some s)).preorder) := by
      simp [rootedTreeOfGraphAux, RootedTree.preorder, preorderList_map, kids, kidsFin]
    have hedges_eq : (rootedTreeOfGraphAux T (fuel + 1) s (some p)).edges =
        kids.flatMap (fun u ↦ (s, u) :: (rootedTreeOfGraphAux T fuel u (some s)).edges) := by
      simp [rootedTreeOfGraphAux, RootedTree.edges, edgesList_map, rootedTreeOfGraphAux_root,
        kids, kidsFin]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpre_eq, List.nodup_cons, List.nodup_flatMap]
      refine ⟨?_, fun u hu ↦ (hkid_spec u hu).1, ?_⟩
      · simp only [List.mem_flatMap, not_exists, not_and]
        intro u hu hs_in
        have := ((hkid_spec u hu).2.1 s).mp hs_in
        exact hT.notMem_treeEdgeSide ((hkids_mem u).mp hu).1.symm this
      · refine hkids_nodup.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne ↦ ?_
        change List.Disjoint _ _
        rw [List.disjoint_iff_ne]
        intro x hx₁ y hx₂ hxy
        subst hxy
        have h1 := ((hkid_spec u₁ hu₁).2.1 x).mp hx₁
        have h2 := ((hkid_spec u₂ hu₂).2.1 x).mp hx₂
        exact Set.disjoint_left.mp
          (mem_treeEdgeSide_disjoint_children hT ((hkids_mem u₁).mp hu₁).1
            ((hkids_mem u₂).mp hu₂).1 hne) h1 h2
    · intro x
      rw [hpre_eq, hdecomp]
      simp only [List.mem_cons, List.mem_flatMap, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion]
      refine or_congr_right ?_
      refine exists_congr fun u ↦ ?_
      by_cases hu : u ∈ kids
      · simp [hu, (hkid_spec u hu).2.1 x]
      · simp [hu]
    · rw [hedges_eq, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, (hkid_spec u hu).2.2.1⟩
        have hall := ((hkid_spec u hu).2.2.2 s(s, u)).mp hmem
        exact hT.notMem_treeEdgeSide ((hkids_mem u).mp hu).1.symm
          (hall.2 s (Sym2.mem_mk_left s u))
      · refine hkids_nodup.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne ↦ ?_
        change List.Disjoint _ _
        rw [List.disjoint_iff_ne]
        intro e₁ he₁ e₂ he₂ hEq
        subst hEq
        simp only [List.map_cons, List.mem_cons] at he₁ he₂
        have hdisj := mem_treeEdgeSide_disjoint_children hT ((hkids_mem u₁).mp hu₁).1
          ((hkids_mem u₂).mp hu₂).1 hne
        rcases he₁ with rfl | he₁ <;> rcases he₂ with h2 | he₂
        · rcases Sym2.eq_iff.mp h2 with ⟨_, hEq⟩ | ⟨hEq, _⟩
          · exact hne hEq
          · exact ((hkids_mem u₂).mp hu₂).1.ne hEq
        · have hall := ((hkid_spec u₂ hu₂).2.2.2 s(s, u₁)).mp he₂
          exact hT.notMem_treeEdgeSide ((hkids_mem u₂).mp hu₂).1.symm
            (hall.2 s (Sym2.mem_mk_left s u₁))
        · rw [h2] at he₁
          have hall := ((hkid_spec u₁ hu₁).2.2.2 s(s, u₂)).mp he₁
          exact hT.notMem_treeEdgeSide ((hkids_mem u₁).mp hu₁).1.symm
            (hall.2 s (Sym2.mem_mk_left s u₂))
        · have hall₁ := ((hkid_spec u₁ hu₁).2.2.2 e₁).mp he₁
          have hall₂ := ((hkid_spec u₂ hu₂).2.2.2 e₁).mp he₂
          induction e₁ using Sym2.ind with
          | _ v w =>
            exact Set.disjoint_left.mp hdisj
              (hall₁.2 v (Sym2.mem_mk_left v w)) (hall₂.2 v (Sym2.mem_mk_left v w))
    · intro e
      rw [hedges_eq, List.map_flatMap, List.mem_flatMap]
      constructor
      · rintro ⟨u, hu, he⟩
        simp only [List.map_cons, List.mem_cons] at he
        obtain ⟨hsu, hup⟩ := (hkids_mem u).mp hu
        rcases he with heEq | he
        · rw [heEq]
          refine ⟨SimpleGraph.mem_edgeFinset.mpr hsu, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with hx' | hx'
          · rw [hx']; exact T.self_mem_treeEdgeSide s p
          · rw [hx']; exact hT.treeEdgeSide_subset_of_adj hsu.symm hup (T.self_mem_treeEdgeSide u s)
        · have hall := ((hkid_spec u hu).2.2.2 e).mp he
          exact ⟨hall.1, fun x hx ↦ hT.treeEdgeSide_subset_of_adj hsu.symm hup (hall.2 x hx)⟩
      · rintro ⟨he, hall⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          have ha : a ∈ T.treeEdgeSide s p := hall a (Sym2.mem_mk_left a b)
          have hb : b ∈ T.treeEdgeSide s p := hall b (Sym2.mem_mk_right a b)
          rw [hdecomp] at ha hb
          rcases ha with (rfl : a = s) | ha'
          · have hbp : b ≠ p := fun hEq ↦
              hT.notMem_treeEdgeSide hsp (hEq ▸ hall b (Sym2.mem_mk_right _ b))
            have hb_kid : b ∈ kids := (hkids_mem b).mpr ⟨hab, hbp⟩
            exact ⟨b, hb_kid, by simp⟩
          · rcases hb with (rfl : b = s) | hb'
            · have hap : a ≠ p := fun hEq ↦
                hT.notMem_treeEdgeSide hsp (hEq ▸ hall a (Sym2.mem_mk_left a b))
              have ha_kid : a ∈ kids := (hkids_mem a).mpr ⟨hab.symm, hap⟩
              exact ⟨a, ha_kid, by simp [Sym2.eq_swap]⟩
            · simp only [Set.mem_iUnion] at ha' hb'
              obtain ⟨u₁, hu₁, ha₁⟩ := ha'
              obtain ⟨u₂, hu₂, hb₂⟩ := hb'
              have hu_eq : u₁ = u₂ := by
                by_contra hne
                have hne_edge : s(a, b) ≠ s(u₁, s) := by
                  intro hEq
                  rcases Sym2.eq_iff.mp hEq with ⟨_, hEq2⟩ | ⟨hEq1, _⟩
                  · exact hT.notMem_treeEdgeSide ((hkids_mem u₂).mp hu₂).1.symm (hEq2 ▸ hb₂)
                  · exact hT.notMem_treeEdgeSide ((hkids_mem u₁).mp hu₁).1.symm (hEq1 ▸ ha₁)
                have hreach : b ∈ T.treeEdgeSide u₁ s := by
                  rw [SimpleGraph.mem_treeEdgeSide_iff] at ha₁ ⊢
                  exact ha₁.trans (SimpleGraph.Adj.reachable
                    (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hne_edge⟩))
                exact Set.disjoint_left.mp
                  (mem_treeEdgeSide_disjoint_children hT ((hkids_mem u₁).mp hu₁).1
                    ((hkids_mem u₂).mp hu₂).1 hne) hreach hb₂
              subst hu_eq
              refine ⟨u₁, hu₁, ?_⟩
              simp only [List.map_cons, List.mem_cons]
              right
              refine ((hkid_spec u₁ hu₁).2.2.2 s(a, b)).mpr ⟨he, fun x hx ↦ ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact ha₁
              · exact hb₂

/-- Full specification of `rootedTreeOfTree T hT r`:
its preorder is a `Nodup` listing of all vertices of `V`, and its undirected edge list is a
`Nodup` listing of `T.edgeFinset`. -/
theorem rootedTreeOfTree_spec [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) :
    let t := rootedTreeOfTree T r
    t.preorder.Nodup ∧
    (∀ x : V, x ∈ t.preorder) ∧
    t.preorder.length = Fintype.card V ∧
    (t.edges.map fun xy ↦ s(xy.1, xy.2)).Nodup ∧
    (∀ e : Sym2 V, e ∈ t.edges.map (fun xy ↦ s(xy.1, xy.2)) ↔ e ∈ T.edgeFinset) := by
  classical
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let kidsFin : Finset V := (T.neighborFinset r).filter fun u ↦ some u ≠ none
  let kids : List V := kidsFin.toList
  have hkids_nodup : kids.Nodup := Finset.nodup_toList kidsFin
  have hkids_mem : ∀ u : V, u ∈ kids ↔ T.Adj r u := by
    intro u; simp [kids, kidsFin]
  have hkid_spec : ∀ u ∈ kids,
      let tu := rootedTreeOfGraphAux T m u (some r)
      tu.preorder.Nodup ∧
      (∀ x : V, x ∈ tu.preorder ↔ x ∈ T.treeEdgeSide u r) ∧
      (tu.edges.map fun xy ↦ s(xy.1, xy.2)).Nodup ∧
      (∀ e : Sym2 V, e ∈ tu.edges.map (fun xy ↦ s(xy.1, xy.2)) ↔
        e ∈ T.edgeFinset ∧ ∀ x ∈ e, x ∈ T.treeEdgeSide u r) := by
    intro u hu
    have hru : T.Adj r u := (hkids_mem u).mp hu
    have hcard_u : (Finset.univ.filter fun x : V ↦ x ∈ T.treeEdgeSide u r).card ≤ m + 1 := by
      have hle := Finset.card_filter_le (Finset.univ : Finset V) (fun x ↦ x ∈ T.treeEdgeSide u r)
      have hcard_univ : (Finset.univ : Finset V).card = m + 1 := by rw [Finset.card_univ, hm]
      omega
    exact rootedTreeOfGraphAux_spec T hT m u r hru.symm hcard_u
  have hcover : ∀ x : V, x = r ∨ ∃ u ∈ kids, x ∈ T.treeEdgeSide u r := by
    intro x
    by_cases hxr : x = r
    · exact Or.inl hxr
    · right
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath r x
      cases p with
      | nil => exact absurd rfl hxr
      | @cons _ u _ hru q =>
        have hr_not : r ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hru q).mp hp |>.2
        refine ⟨u, (hkids_mem u).mpr hru, ?_⟩
        rw [SimpleGraph.mem_treeEdgeSide_iff]
        refine SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun he ↦ ?_⟩
        have hr_in : r ∈ q.support := q.snd_mem_support_of_mem_edges he
        exact hr_not hr_in
  have hpre_eq : (rootedTreeOfTree T r).preorder =
      r :: kids.flatMap (fun u ↦ (rootedTreeOfGraphAux T m u (some r)).preorder) := by
    simp [rootedTreeOfTree, hm, rootedTreeOfGraphAux, RootedTree.preorder, preorderList_map,
      kids, kidsFin]
  have hedges_eq : (rootedTreeOfTree T r).edges =
      kids.flatMap (fun u ↦ (r, u) :: (rootedTreeOfGraphAux T m u (some r)).edges) := by
    simp [rootedTreeOfTree, hm, rootedTreeOfGraphAux, RootedTree.edges, edgesList_map,
      rootedTreeOfGraphAux_root, kids, kidsFin]
  have hpre_nodup : (rootedTreeOfTree T r).preorder.Nodup := by
    rw [hpre_eq, List.nodup_cons, List.nodup_flatMap]
    refine ⟨?_, fun u hu ↦ (hkid_spec u hu).1, ?_⟩
    · simp only [List.mem_flatMap, not_exists, not_and]
      intro u hu hr_in
      exact hT.notMem_treeEdgeSide ((hkids_mem u).mp hu).symm (((hkid_spec u hu).2.1 r).mp hr_in)
    · refine hkids_nodup.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne ↦ ?_
      change List.Disjoint _ _
      rw [List.disjoint_iff_ne]
      intro x hx₁ y hx₂ hxy
      subst hxy
      exact Set.disjoint_left.mp
        (mem_treeEdgeSide_disjoint_children hT ((hkids_mem u₁).mp hu₁)
          ((hkids_mem u₂).mp hu₂) hne)
        (((hkid_spec u₁ hu₁).2.1 x).mp hx₁) (((hkid_spec u₂ hu₂).2.1 x).mp hx₂)
  have hpre_mem : ∀ x : V, x ∈ (rootedTreeOfTree T r).preorder := by
    intro x
    rw [hpre_eq, List.mem_cons, List.mem_flatMap]
    rcases hcover x with rfl | ⟨u, hu, hxu⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨u, hu, ((hkid_spec u hu).2.1 x).mpr hxu⟩
  have hpre_len : (rootedTreeOfTree T r).preorder.length = Fintype.card V := by
    have hto : (rootedTreeOfTree T r).preorder.toFinset = Finset.univ := by
      ext x; simp [hpre_mem x]
    rw [← List.toFinset_card_of_nodup hpre_nodup, hto, Finset.card_univ]
  refine ⟨hpre_nodup, hpre_mem, hpre_len, ?_, ?_⟩
  · rw [hedges_eq, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, (hkid_spec u hu).2.2.1⟩
      have hall := ((hkid_spec u hu).2.2.2 s(r, u)).mp hmem
      exact hT.notMem_treeEdgeSide ((hkids_mem u).mp hu).symm (hall.2 r (Sym2.mem_mk_left r u))
    · refine hkids_nodup.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne ↦ ?_
      change List.Disjoint _ _
      rw [List.disjoint_iff_ne]
      intro e₁ he₁ e₂ he₂ hEq
      subst hEq
      simp only [List.map_cons, List.mem_cons] at he₁ he₂
      have hdisj := mem_treeEdgeSide_disjoint_children hT ((hkids_mem u₁).mp hu₁)
        ((hkids_mem u₂).mp hu₂) hne
      rcases he₁ with rfl | he₁ <;> rcases he₂ with h2 | he₂
      · rcases Sym2.eq_iff.mp h2 with ⟨_, hEq⟩ | ⟨hEq, _⟩
        · exact hne hEq
        · exact ((hkids_mem u₂).mp hu₂).ne hEq
      · have hall := ((hkid_spec u₂ hu₂).2.2.2 s(r, u₁)).mp he₂
        exact hT.notMem_treeEdgeSide ((hkids_mem u₂).mp hu₂).symm
          (hall.2 r (Sym2.mem_mk_left r u₁))
      · rw [h2] at he₁
        have hall := ((hkid_spec u₁ hu₁).2.2.2 s(r, u₂)).mp he₁
        exact hT.notMem_treeEdgeSide ((hkids_mem u₁).mp hu₁).symm
          (hall.2 r (Sym2.mem_mk_left r u₂))
      · have hall₁ := ((hkid_spec u₁ hu₁).2.2.2 e₁).mp he₁
        have hall₂ := ((hkid_spec u₂ hu₂).2.2.2 e₁).mp he₂
        induction e₁ using Sym2.ind with
        | _ v w =>
          exact Set.disjoint_left.mp hdisj
            (hall₁.2 v (Sym2.mem_mk_left v w)) (hall₂.2 v (Sym2.mem_mk_left v w))
  · intro e
    rw [hedges_eq, List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, he⟩
      simp only [List.map_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact SimpleGraph.mem_edgeFinset.mpr ((hkids_mem u).mp hu)
      · exact (((hkid_spec u hu).2.2.2 e).mp he).1
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        rcases hcover a with rfl | ⟨u₁, hu₁, ha₁⟩
        · exact ⟨b, (hkids_mem b).mpr hab, by simp⟩
        · rcases hcover b with rfl | ⟨u₂, hu₂, hb₂⟩
          · exact ⟨a, (hkids_mem a).mpr hab.symm, by simp [Sym2.eq_swap]⟩
          · have hu_eq : u₁ = u₂ := by
              by_contra hne
              have hne_edge : s(a, b) ≠ s(u₁, r) := by
                intro hEq
                rcases Sym2.eq_iff.mp hEq with ⟨_, hEq2⟩ | ⟨hEq1, _⟩
                · exact hT.notMem_treeEdgeSide ((hkids_mem u₂).mp hu₂).symm (hEq2 ▸ hb₂)
                · exact hT.notMem_treeEdgeSide ((hkids_mem u₁).mp hu₁).symm (hEq1 ▸ ha₁)
              have hreach : b ∈ T.treeEdgeSide u₁ r := by
                rw [SimpleGraph.mem_treeEdgeSide_iff] at ha₁ ⊢
                exact ha₁.trans (SimpleGraph.Adj.reachable
                  (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hne_edge⟩))
              exact Set.disjoint_left.mp
                (mem_treeEdgeSide_disjoint_children hT ((hkids_mem u₁).mp hu₁)
                  ((hkids_mem u₂).mp hu₂) hne) hreach hb₂
            subst hu_eq
            refine ⟨u₁, hu₁, ?_⟩
            simp only [List.map_cons, List.mem_cons]
            right
            refine ((hkid_spec u₁ hu₁).2.2.2 s(a, b)).mpr ⟨he, fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact ha₁
            · exact hb₂

/-- Build the bijection `Fin (Fintype.card V) ≃ V` corresponding to a `Nodup` complete list. -/
noncomputable def equivOfNodupCompleteList [Fintype V] (l : List V) (hnd : l.Nodup)
    (hmem : ∀ v : V, v ∈ l) (hlen : l.length = Fintype.card V) : Fin (Fintype.card V) ≃ V :=
  Equiv.ofBijective (fun i : Fin (Fintype.card V) ↦ l[i.1]'(by rw [hlen]; exact i.2))
    ⟨fun i j hEq ↦ by
      have := (List.Nodup.getElem_inj_iff hnd).mp hEq
      exact Fin.ext this,
     fun v ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem v)
      exact ⟨⟨k, hlen ▸ hk⟩, rfl⟩⟩

/-- **Per-predicate tree shortcutting theorem**: for any spanning tree `T` on a finite type `V`
and any chosen root `r : V`, the DFS preorder bijection `σ : Fin (Fintype.card V) ≃ V` of
`rootedTreeOfTree T r` satisfies `finBreakpointCount (c ∘ σ) ≤ 2 * cross_T(c)` for EVERY
boolean predicate `c : V → Bool`. -/
theorem exists_dfsPreorder_of_isTree [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      (∀ i : Fin (Fintype.card V), σ i = (rootedTreeOfTree T r).preorder[i.1]'(by
        rw [(rootedTreeOfTree_spec T hT r).2.2.1]; exact i.2)) ∧
      ∀ c : V → Bool,
        finBreakpointCount (fun i : Fin (Fintype.card V) ↦ c (σ i) = true) ≤
          2 * (@Finset.filter _ (fun e ↦
            Sym2.lift ⟨fun x y ↦ c x ≠ c y, fun _ _ ↦ propext ne_comm⟩ e)
            (Classical.decPred _) T.edgeFinset).card := by
  classical
  have hspec := rootedTreeOfTree_spec T hT r
  set t := rootedTreeOfTree T r
  let σ : Fin (Fintype.card V) ≃ V :=
    equivOfNodupCompleteList t.preorder hspec.1 hspec.2.1 hspec.2.2.1
  have hσ_apply : ∀ i : Fin (Fintype.card V), σ i = t.preorder[i.1]'(by
      rw [hspec.2.2.1]; exact i.2) := fun _ ↦ rfl
  refine ⟨σ, hσ_apply, fun c ↦ ?_⟩
  have hbp : finBreakpointCount (fun i : Fin (Fintype.card V) ↦ c (σ i) = true) =
      listTransitions c t.preorder := by
    have hfin := finBreakpointCount_list_getElem c t.preorder
    rw [← hfin, finBreakpointCount_eq_card_filter, finBreakpointCount_eq_card_filter]
    have hlen : t.preorder.length = Fintype.card V := hspec.2.2.1
    refine Finset.card_bij (fun i _ ↦ (⟨i.1, by have := i.2; omega⟩ : Fin (t.preorder.length - 1)))
      (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ hEq ↦ Fin.ext (congrArg (Fin.val (n := t.preorder.length - 1)) hEq))
      (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [hσ_apply] using hi
    · refine ⟨⟨j.1, by have := j.2; omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [hσ_apply] using hj
  rw [hbp]
  have htrans := RootedTree.listTransitions_preorder_add_close_le c t
  have hcount_eq : t.edges.countP (fun xy ↦ decide (c xy.1 ≠ c xy.2)) =
      (T.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun x y ↦ c x ≠ c y, fun _ _ ↦ propext ne_comm⟩ e).card := by
    let P : Sym2 V → Bool := fun e ↦
      decide (Sym2.lift ⟨fun x y ↦ c x ≠ c y, fun _ _ ↦ propext ne_comm⟩ e)
    have hmap : t.edges.countP (fun xy ↦ decide (c xy.1 ≠ c xy.2)) =
        (t.edges.map fun xy ↦ s(xy.1, xy.2)).countP P := by
      rw [List.countP_map]
      congr 1
      funext xy
      simp only [Function.comp_apply, P, Sym2.lift_mk]
      by_cases h : c xy.1 ≠ c xy.2 <;> simp [h]
    rw [hmap, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hspec.2.2.2.1.filter P)]
    congr 1
    ext e
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, P, decide_eq_true_eq,
      hspec.2.2.2.2]
  omega

/-- **Per-vertex spanning-tree contiguity bound** (used in `WelzlOrders.lean` for `thm:VCalt` and
`thm:widthcont`): for any graph `G` and any spanning tree `T` on `V`, there is a linear ordering
`σ : Fin (Fintype.card V) ≃ V` such that for every `v : V`,
`intervalCount G σ v ≤ #{e ∈ E(T) | e crosses N_G(v)} + 1`. -/
theorem exists_ordering_of_isTree_perVertex [Fintype V] (G T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ v : V, intervalCount G σ v ≤
        (@Finset.filter _ (fun e ↦
          Sym2.lift ⟨fun x y ↦ G.Adj v x ↔ ¬ G.Adj v y,
            fun _ _ ↦ propext (by tauto)⟩ e)
          (Classical.decPred _) T.edgeFinset).card + 1 := by
  classical
  rcases isEmpty_or_nonempty V with hEmp | hNe
  · exact ⟨(Fintype.equivFin V).symm, fun v ↦ hEmp.elim v⟩
  · obtain ⟨r⟩ := hNe
    obtain ⟨σ, _, hσ⟩ := exists_dfsPreorder_of_isTree T hT r
    refine ⟨σ, fun v ↦ ?_⟩
    have h2 := two_mul_intervalCount_le_breakpointCount_add_two G σ v
    have hbp := hσ (fun u ↦ decide (G.Adj v u))
    have hbp_eq : breakpointCount G σ v =
        finBreakpointCount (fun i : Fin (Fintype.card V) ↦ decide (G.Adj v (σ i)) = true) := by
      rw [breakpointCount_eq]
      congr 1; funext i; simp
    have hfilt_eq :
        (T.edgeFinset.filter fun e ↦
          Sym2.lift ⟨fun x y ↦ decide (G.Adj v x) ≠ decide (G.Adj v y),
            fun _ _ ↦ propext ne_comm⟩ e) =
        (T.edgeFinset.filter fun e ↦
          Sym2.lift ⟨fun x y ↦ G.Adj v x ↔ ¬ G.Adj v y,
            fun _ _ ↦ propext (by tauto)⟩ e) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, Sym2.lift_mk, ne_eq, decide_eq_decide]
        tauto
    rw [hbp_eq] at h2
    rw [hfilt_eq] at hbp
    omega

/-- **Total-contiguity spanning-tree bound** (`lem:mstlb`, `main.tex:432-449`):
given any spanning tree `T` on `V`, its DFS preorder ordering `σ` (computable in `t.size = |V|`
ticks via `RootedTree.preorderTimeM`) satisfies
`∑ v : V, intervalCount G σ v ≤ spanningTreeHammingWeight G T + Fintype.card V`. -/
theorem sum_intervalCount_of_dfsPreorder_le [Fintype V] [DecidableEq V] (G T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    let t := rootedTreeOfTree T r
    let hspec := rootedTreeOfTree_spec T hT r
    let σ := equivOfNodupCompleteList t.preorder hspec.1 hspec.2.1 hspec.2.2.1
    (t.preorderTimeM.ret = t.preorder ∧ t.preorderTimeM.time = Fintype.card V) ∧
      ∑ v : V, intervalCount G σ v ≤ spanningTreeHammingWeight G T + Fintype.card V := by
  classical
  have hspec := rootedTreeOfTree_spec T hT r
  set t := rootedTreeOfTree T r
  let σ : Fin (Fintype.card V) ≃ V :=
    equivOfNodupCompleteList t.preorder hspec.1 hspec.2.1 hspec.2.2.1
  have htime : t.preorderTimeM.ret = t.preorder ∧ t.preorderTimeM.time = Fintype.card V :=
    ⟨t.preorderTimeM_ret, by rw [t.preorderTimeM_time, ← t.preorder_length, hspec.2.2.1]⟩
  refine ⟨htime, ?_⟩
  obtain ⟨σ', hσ'_eq, hσ'_bp⟩ := exists_dfsPreorder_of_isTree T hT r
  have hσ_eq : σ' = σ := Equiv.ext fun i ↦ hσ'_eq i
  have hsum_bp : ∑ v : V, breakpointCount G σ v ≤ 2 * spanningTreeHammingWeight G T := by
    rw [← hσ_eq]
    have hv_le : ∀ v : V, breakpointCount G σ' v ≤
        2 * (T.edgeFinset.filter fun e ↦
          Sym2.lift ⟨fun x y ↦ G.Adj v x ↔ ¬ G.Adj v y,
            fun _ _ ↦ propext (by tauto)⟩ e).card := fun v ↦ by
      have hbp := hσ'_bp (fun u ↦ decide (G.Adj v u))
      have hbp_eq : breakpointCount G σ' v =
          finBreakpointCount (fun i : Fin (Fintype.card V) ↦ decide (G.Adj v (σ' i)) = true) := by
        rw [breakpointCount_eq]; congr 1; funext i; simp
      have hfilt_eq :
          (T.edgeFinset.filter fun e ↦
            Sym2.lift ⟨fun x y ↦ decide (G.Adj v x) ≠ decide (G.Adj v y),
              fun _ _ ↦ propext ne_comm⟩ e) =
          (T.edgeFinset.filter fun e ↦
            Sym2.lift ⟨fun x y ↦ G.Adj v x ↔ ¬ G.Adj v y,
              fun _ _ ↦ propext (by tauto)⟩ e) := by
        ext e; induction e using Sym2.ind with
        | _ x y => simp only [Finset.mem_filter, Sym2.lift_mk, ne_eq, decide_eq_decide]; tauto
      rw [hbp_eq, ← hfilt_eq]
      exact hbp
    have hdouble :
        (∑ v : V, (T.edgeFinset.filter fun e ↦
            Sym2.lift ⟨fun x y ↦ G.Adj v x ↔ ¬ G.Adj v y,
              fun _ _ ↦ propext (by tauto)⟩ e).card) =
          spanningTreeHammingWeight G T := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, spanningTreeHammingWeight_eq]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.lift_mk]
        rw [neighborhoodHammingDist_eq_card_filter, Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ ↦ by
          by_cases h : G.Adj v x ↔ ¬ G.Adj v y <;> simp [h]
    calc ∑ v : V, breakpointCount G σ' v
        ≤ ∑ v : V, 2 * (T.edgeFinset.filter fun e ↦
            Sym2.lift ⟨fun x y ↦ G.Adj v x ↔ ¬ G.Adj v y,
              fun _ _ ↦ propext (by tauto)⟩ e).card := Finset.sum_le_sum fun v _ ↦ hv_le v
      _ = 2 * ∑ v : V, (T.edgeFinset.filter fun e ↦
            Sym2.lift ⟨fun x y ↦ G.Adj v x ↔ ¬ G.Adj v y,
              fun _ _ ↦ propext (by tauto)⟩ e).card := (Finset.mul_sum ..).symm
      _ = 2 * spanningTreeHammingWeight G T := by rw [hdouble]
  have h2sum : 2 * ∑ v : V, intervalCount G σ v ≤
      (∑ v : V, breakpointCount G σ v) + 2 * Fintype.card V := by
    rw [Finset.mul_sum]
    calc ∑ v : V, 2 * intervalCount G σ v
        ≤ ∑ v : V, (breakpointCount G σ v + 2) :=
          Finset.sum_le_sum fun v _ ↦ two_mul_intervalCount_le_breakpointCount_add_two G σ v
      _ = (∑ v : V, breakpointCount G σ v) + 2 * Fintype.card V := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  change ∑ v : V, intervalCount G σ v ≤ spanningTreeHammingWeight G T + Fintype.card V
  omega

end TreeToRootedTree

end Papers.arxiv_2606_09785
