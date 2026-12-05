module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19081.Subtraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Iterative DFS Spanning Forests and the Postorder Parity Forest Lemma

This module formalizes the mathematical core of the Forest Lemma (`main.tex` Section 2, Lemma)
for *Space-Efficient Hierholzer for Undirected Graphs* (`arXiv:2608.19081`):

- `DfsData`, `dfsStep`, `dfsMeasure`, `dfsExec`: iterative explicit-stack DFS computing a
  spanning forest `parent : Fin n → Option (Fin n)` and a valid postorder `post : List (Fin n)`
  for any symmetric adjacency-list multigraph `G : AdjArrayGraph n` in at most
  `3 * n + 2 * G.numEdges` steps.
- `parentReach`: symmetric reachability in the parent-pointer forest, proved to coincide with
  connectedness/reachability in `G` and to have a unique root (`parent r = none`) per component.
- `parityPass`, `forestLemmaEdges`: postorder parity pass selecting a forest `F ⊆ T ⊆ G` such
  that `G - F` has even degree at every vertex (`main.tex` Section 2, proof of Forest Lemma).
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Parent-Pointer Reachability and List-Position Ordering -/

section ParentReach

/-- Symmetric reachability in the undirected forest determined by `parent : Fin n → Option (Fin n)`:
the reflexive-symmetric-transitive closure of `{ (u, p) | parent u = some p }`. -/
inductive ParentReach {n : ℕ} (parent : Fin n → Option (Fin n)) : Fin n → Fin n → Prop where
  /-- Every vertex reaches itself. -/
  | refl (u : Fin n) : ParentReach parent u u
  /-- Stepping from a child `u` to its parent `p`. -/
  | up {u p w : Fin n} : parent u = some p → ParentReach parent p w → ParentReach parent u w
  /-- Stepping from a parent `p` to its child `u`. -/
  | down {u p w : Fin n} : parent u = some p → ParentReach parent u w → ParentReach parent p w

/-- `ParentReach` is transitive. -/
theorem ParentReach.trans {n : ℕ} {parent : Fin n → Option (Fin n)} {a b c : Fin n}
    (h₁ : ParentReach parent a b) (h₂ : ParentReach parent b c) :
    ParentReach parent a c := by
  induction h₁ with
  | refl _ => exact h₂
  | up hp _ ih => exact ParentReach.up hp (ih h₂)
  | down hp _ ih => exact ParentReach.down hp (ih h₂)

/-- `ParentReach` is symmetric. -/
theorem ParentReach.symm {n : ℕ} {parent : Fin n → Option (Fin n)} {a b : Fin n}
    (h : ParentReach parent a b) : ParentReach parent b a := by
  induction h with
  | refl _ => exact ParentReach.refl _
  | up hp _ ih => exact ih.trans (ParentReach.down hp (ParentReach.refl _))
  | down hp _ ih => exact ih.trans (ParentReach.up hp (ParentReach.refl _))

/-- Single child-to-parent step in `ParentReach`. -/
theorem ParentReach.of_parent {n : ℕ} {parent : Fin n → Option (Fin n)} {u p : Fin n}
    (h : parent u = some p) : ParentReach parent u p :=
  ParentReach.up h (ParentReach.refl p)

/-- Monotonicity of `ParentReach` when setting `parent u := some v` for a previously parentless
vertex `u`. -/
theorem ParentReach.mono_update {n : ℕ} {parent : Fin n → Option (Fin n)} {u v a b : Fin n}
    (hnone : parent u = none) (h : ParentReach parent a b) :
    ParentReach (Function.update parent u (some v)) a b := by
  induction h with
  | refl x => exact ParentReach.refl x
  | @up x p w hp _ ih =>
    have hxu : x ≠ u := fun hEq ↦ by rw [hEq, hnone] at hp; cases hp
    exact ParentReach.up (by rw [Function.update_of_ne hxu]; exact hp) ih
  | @down x p w hp _ ih =>
    have hxu : x ≠ u := fun hEq ↦ by rw [hEq, hnone] at hp; cases hp
    exact ParentReach.down (by rw [Function.update_of_ne hxu]; exact hp) ih

/-- `Before l a b` holds when `a` appears strictly before `b` in list `l`. -/
def Before {α : Type*} (l : List α) (a b : α) : Prop :=
  ∃ i j : ℕ, ∃ (hi : i < l.length) (hj : j < l.length),
    i < j ∧ l[i]'hi = a ∧ l[j]'hj = b

/-- Prepending `x` preserves `Before l a b`. -/
theorem Before.cons {α : Type*} {l : List α} {x a b : α} (h : Before l a b) :
    Before (x :: l) a b := by
  obtain ⟨i, j, hi, hj, hij, hia, hjb⟩ := h
  exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, hia, hjb⟩

/-- The head `x` appears strictly before every element `b ∈ l` in `x :: l`. -/
theorem before_cons_head {α : Type*} {l : List α} {x b : α} (hb : b ∈ l) :
    Before (x :: l) x b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, Nat.zero_lt_succ j, rfl, rfl⟩

/-- If `Before (x :: l) a b` and `a ≠ x`, then `Before l a b` (and `b ∈ l`). -/
theorem Before.of_cons_ne {α : Type*} {l : List α} {x a b : α} (h : Before (x :: l) a b)
    (hne : a ≠ x) : Before l a b := by
  obtain ⟨i, j, hi, hj, hij, hia, hjb⟩ := h
  cases i with
  | zero => exact absurd hia.symm hne
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' =>
      exact ⟨i', j', Nat.lt_of_succ_lt_succ hi, Nat.lt_of_succ_lt_succ hj,
        Nat.lt_of_succ_lt_succ hij, hia, hjb⟩

/-- No element can satisfy `Before (x :: l) a x` when `x ∉ l`. -/
theorem not_before_cons_head {α : Type*} {l : List α} {x a : α} (hx : x ∉ l) :
    ¬ Before (x :: l) a x := by
  intro ⟨i, j, hi, hj, hij, _, hjx⟩
  cases j with
  | zero => omega
  | succ j' =>
    have hmem : (x :: l)[j' + 1]'hj ∈ l := List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    rw [hjx] at hmem
    exact hx hmem

/-- Reversing a list reverses the strict `Before` relation. -/
theorem Before.reverse {α : Type*} {l : List α} {a b : α} (h : Before l a b) :
    Before l.reverse b a := by
  obtain ⟨i, j, hi, hj, hij, hia, hjb⟩ := h
  refine ⟨l.length - 1 - j, l.length - 1 - i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_reverse]; omega
  · rw [List.length_reverse]; omega
  · omega
  · rw [List.getElem_reverse]
    have heq : l.length - 1 - (l.length - 1 - j) = j := by omega
    simp only [heq, hjb]
  · rw [List.getElem_reverse]
    have heq : l.length - 1 - (l.length - 1 - i) = i := by omega
    simp only [heq, hia]

/-- Position index of `v` in a list `l : List (Fin n)`, returning `l.length` if absent. -/
def listPos {n : ℕ} (l : List (Fin n)) (v : Fin n) : ℕ :=
  l.idxOf v

private theorem idxOf_getElem_of_nodup {n : ℕ} {l : List (Fin n)} (hnd : l.Nodup)
    {i : ℕ} (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [List.idxOf_cons_self]
    | succ i' =>
      have hne : a ≠ t[i']'(Nat.lt_of_succ_lt_succ hi) := by
        intro hEq
        exact hnd.1 (hEq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne]
      exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi))

/-- On a duplicate-free list `l`, `Before l a b` implies `listPos l a < listPos l b`. -/
theorem Before.listPos_lt {n : ℕ} {l : List (Fin n)} (hnd : l.Nodup) {a b : Fin n}
    (h : Before l a b) : listPos l a < listPos l b := by
  obtain ⟨i, j, hi, hj, hij, rfl, rfl⟩ := h
  rw [listPos, listPos, idxOf_getElem_of_nodup hnd hi, idxOf_getElem_of_nodup hnd hj]
  exact hij

private def climbParent {n : ℕ} (parent : Fin n → Option (Fin n)) : ℕ → Fin n → Fin n
  | 0, u => u
  | k + 1, u =>
    match parent u with
    | none => u
    | some p => climbParent parent k p

/-- In a finite forest with strict acyclic parent ordering `ord u < ord p`, every connected
component (`ParentReach parent r u`) contains a unique root (`parent r = none`). -/
theorem unique_root_in_component {n : ℕ} {parent : Fin n → Option (Fin n)} {ord : Fin n → ℕ}
    (hord : ∀ u p : Fin n, parent u = some p → ord u < ord p)
    {r₁ r₂ : Fin n} (hreach : ParentReach parent r₁ r₂)
    (hr₁ : parent r₁ = none) (hr₂ : parent r₂ = none) : r₁ = r₂ := by
  let B := (∑ v : Fin n, ord v) + 1
  have hclimb_none : ∀ k u, parent u = none → climbParent parent k u = u := by
    intro k u hu; cases k with
    | zero => rfl
    | succ k => simp [climbParent, hu]
  have hclimb_stable : ∀ k₁ k₂ u, B - ord u ≤ k₁ → k₁ ≤ k₂ →
      climbParent parent k₁ u = climbParent parent k₂ u := by
    intro k₁
    induction k₁ with
    | zero =>
      intro _ u hk _
      have hle : ord u ≤ ∑ v : Fin n, ord v :=
        Finset.single_le_sum (f := ord) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      omega
    | succ k₁ ih =>
      intro k₂ u hk hle12
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        simp only [climbParent]
        cases hp : parent u with
        | none => rfl
        | some p =>
          have hlt := hord u p hp
          exact ih k₂ p (by omega) (by omega)
  have hclimb_parent : ∀ u p, parent u = some p →
      climbParent parent B u = climbParent parent B p := by
    intro u p hp
    have hlt := hord u p hp
    have hstep : climbParent parent B u = climbParent parent (B - 1) p := by
      simp [B, climbParent, hp]
    rw [hstep]
    exact hclimb_stable (B - 1) B p (by omega) (Nat.sub_le B 1)
  have hclimb_reach : ∀ a b, ParentReach parent a b →
      climbParent parent B a = climbParent parent B b := by
    intro a b hr
    induction hr with
    | refl _ => rfl
    | up hp _ ih => rw [hclimb_parent _ _ hp, ih]
    | down hp _ ih => rw [← hclimb_parent _ _ hp, ih]
  have hEq := hclimb_reach r₁ r₂ hreach
  rw [hclimb_none B r₁ hr₁, hclimb_none B r₂ hr₂] at hEq
  exact hEq

end ParentReach

/-! ### 2. Pure Functional Iterative DFS Spanning Forest (`dfsStep`, `dfsExec`) -/

section FunctionalDFS

/-- Working state of iterative explicit-stack DFS on `Fin n`. -/
structure DfsData (n : ℕ) where
  /-- Visited flag per vertex. -/
  visited : Fin n → Bool
  /-- Spanning-forest parent pointer (`none` for roots). -/
  parent : Fin n → Option (Fin n)
  /-- Next unread adjacency-list index per vertex. -/
  nextIdx : Fin n → ℕ
  /-- Explicit DFS stack (top vertex at head, duplicate-free). -/
  stack : List (Fin n)
  /-- Reversed postorder list of completed vertices (duplicate-free, disjoint from `stack`). -/
  postRev : List (Fin n)
  /-- Next candidate root index (`0 ≤ scanRoot ≤ n`). -/
  scanRoot : ℕ

/-- Initial DFS state before exploring any vertices. -/
@[expose]
def DfsData.init (n : ℕ) : DfsData n where
  visited _ := false
  parent _ := none
  nextIdx _ := 0
  stack := []
  postRev := []
  scanRoot := 0

/-- Initial DFS stack is empty. -/
@[simp]
theorem DfsData.init_stack (n : ℕ) : (DfsData.init n).stack = [] := by rfl

/-- Initial DFS reverse-postorder list is empty. -/
@[simp]
theorem DfsData.init_postRev (n : ℕ) : (DfsData.init n).postRev = [] := by rfl

/-- Halting predicate of iterative DFS: stack is empty and all candidate roots are scanned. -/
def DfsData.isHalted {n : ℕ} (s : DfsData n) : Bool :=
  s.stack.isEmpty && decide (n ≤ s.scanRoot)

/-- Single step of iterative DFS on adjacency lists `adj : Fin n → List (Fin n)`. -/
def dfsStep {n : ℕ} (adj : Fin n → List (Fin n)) (s : DfsData n) : DfsData n :=
  match s.stack with
  | [] =>
    if hr : s.scanRoot < n then
      let r : Fin n := ⟨s.scanRoot, hr⟩
      if s.visited r then
        { s with scanRoot := s.scanRoot + 1 }
      else
        { s with
          visited := Function.update s.visited r true,
          stack := [r],
          scanRoot := s.scanRoot + 1 }
    else s
  | v :: rest =>
    if hidx : s.nextIdx v < (adj v).length then
      let u : Fin n := (adj v)[s.nextIdx v]'hidx
      let next' := Function.update s.nextIdx v (s.nextIdx v + 1)
      if s.visited u then
        { s with nextIdx := next' }
      else
        { s with
          visited := Function.update s.visited u true,
          parent := Function.update s.parent u (some v),
          nextIdx := next',
          stack := u :: v :: rest }
    else
      { s with stack := rest, postRev := v :: s.postRev }

/-- Strictly decreasing termination measure for `dfsStep`. -/
def dfsMeasure {n : ℕ} (adj : Fin n → List (Fin n)) (s : DfsData n) : ℕ :=
  (n - s.scanRoot) +
    2 * (Finset.univ.filter fun v : Fin n ↦ s.visited v = false).card +
    (∑ v : Fin n, ((adj v).length - s.nextIdx v)) +
    s.stack.length

/-- Initial value of `dfsMeasure` is `3 * n + ∑ v, (adj v).length`. -/
theorem dfsMeasure_init {n : ℕ} (adj : Fin n → List (Fin n)) :
    dfsMeasure adj (DfsData.init n) = 3 * n + ∑ v : Fin n, (adj v).length := by
  have hcard : (Finset.univ.filter fun v : Fin n ↦ (DfsData.init n).visited v = false).card = n :=
    by simp [DfsData.init]
  simp only [dfsMeasure]
  rw [hcard]
  simp only [DfsData.init, Nat.sub_zero, List.length_nil, add_zero]
  omega

/-- Every non-halted `dfsStep` strictly decreases `dfsMeasure`. -/
theorem dfsMeasure_step_lt {n : ℕ} (adj : Fin n → List (Fin n)) {s : DfsData n}
    (hnot : s.isHalted = false) :
    dfsMeasure adj (dfsStep adj s) < dfsMeasure adj s := by
  cases hs : s.stack with
  | nil =>
    have hlt : s.scanRoot < n := by
      simp only [DfsData.isHalted, hs, List.isEmpty_nil, Bool.true_and,
        decide_eq_false_iff_not, not_le] at hnot
      exact hnot
    simp only [dfsStep, hs, dite_eq_left hlt]
    set r : Fin n := ⟨s.scanRoot, hlt⟩
    by_cases hvis : s.visited r = true
    · rw [ite_eq_left hvis]
      simp only [dfsMeasure, hs]
      omega
    · have hvisF : s.visited r = false := Bool.eq_false_iff.mpr hvis
      rw [ite_eq_right hvis]
      simp only [dfsMeasure, hs, List.length_singleton, List.length_nil]
      have hcard := card_filter_update_true s.visited hvisF
      omega
  | cons v rest =>
    simp only [dfsStep, hs]
    by_cases hidx : s.nextIdx v < (adj v).length
    · rw [dite_eq_left hidx]
      set u : Fin n := (adj v)[s.nextIdx v]'hidx
      have hsum := sum_sub_update_succ adj s.nextIdx hidx
      by_cases hvis : s.visited u = true
      · rw [ite_eq_left hvis]
        simp only [dfsMeasure, hs]
        omega
      · have hvisF : s.visited u = false := Bool.eq_false_iff.mpr hvis
        rw [ite_eq_right hvis]
        simp only [dfsMeasure, hs, List.length_cons]
        have hcard := card_filter_update_true s.visited hvisF
        omega
    · rw [dite_eq_right hidx]
      simp only [dfsMeasure, hs, List.length_cons]
      omega

/-- Loop invariant of iterative DFS on a symmetric adjacency-list multigraph `adj`. -/
structure DfsInv {n : ℕ} (adj : Fin n → List (Fin n)) (s : DfsData n) : Prop where
  /-- Root scan cursor stays within `[0, n]`. -/
  scanRoot_le : s.scanRoot ≤ n
  /-- Every vertex's neighbor cursor stays within its adjacency list length. -/
  nextIdx_le : ∀ v : Fin n, s.nextIdx v ≤ (adj v).length
  /-- A vertex is marked visited iff it lies on `stack` or in `postRev`. -/
  visited_iff : ∀ v : Fin n, s.visited v = true ↔ v ∈ s.stack ∨ v ∈ s.postRev
  /-- Active DFS stack is duplicate-free. -/
  stack_nodup : s.stack.Nodup
  /-- Completed reverse-postorder list is duplicate-free. -/
  postRev_nodup : s.postRev.Nodup
  /-- Active stack and completed vertices are disjoint. -/
  disjoint_stack_post : ∀ v : Fin n, v ∈ s.stack → v ∉ s.postRev
  /-- All candidate roots strictly below `scanRoot` have been visited. -/
  scanned_visited : ∀ v : Fin n, v.val < s.scanRoot → s.visited v = true
  /-- Unvisited vertices have `parent = none` and `nextIdx = 0`. -/
  unvisited_parent : ∀ v : Fin n, s.visited v = false → s.parent v = none
  /-- Completed vertices have exhausted their adjacency lists. -/
  post_exhausted : ∀ v : Fin n, v ∈ s.postRev → s.nextIdx v = (adj v).length
  /-- Every parent edge is a genuine non-loop edge of `adj`. -/
  parent_valid : ∀ u p : Fin n, s.parent u = some p → u ≠ p ∧ u ∈ adj p
  /-- Strict topological ordering of children vs. parents along `stack` and `postRev`. -/
  parent_order : ∀ u p : Fin n, s.parent u = some p →
    (u ∈ s.stack ∧ p ∈ s.stack ∧ Before s.stack u p) ∨
    (u ∈ s.postRev ∧ (p ∈ s.stack ∨ (p ∈ s.postRev ∧ Before s.postRev p u)))
  /-- All vertices currently on `stack` lie in the same parent-tree component. -/
  stack_reach : ∀ u v : Fin n, u ∈ s.stack → v ∈ s.stack → ParentReach s.parent u v
  /-- Every already-scanned neighbor `(adj v)[k]` (`k < nextIdx v`) is visited and reachable
  from `v` in the parent forest. -/
  scanned_edge_reach : ∀ (v : Fin n) (k : ℕ) (hk : k < s.nextIdx v),
    let u := (adj v)[k]'(lt_of_lt_of_le hk (nextIdx_le v))
    s.visited u = true ∧ ParentReach s.parent v u

/-- The initial DFS state satisfies `DfsInv`. -/
theorem dfsInv_init {n : ℕ} (adj : Fin n → List (Fin n)) : DfsInv adj (DfsData.init n) where
  scanRoot_le := Nat.zero_le n
  nextIdx_le _ := Nat.zero_le _
  visited_iff _ := by simp [DfsData.init]
  stack_nodup := List.nodup_nil
  postRev_nodup := List.nodup_nil
  disjoint_stack_post _ h := (List.not_mem_nil h).elim
  scanned_visited _ h := (Nat.not_lt_zero _ h).elim
  unvisited_parent _ _ := by rfl
  post_exhausted _ h := (List.not_mem_nil h).elim
  parent_valid _ _ h := by cases h
  parent_order _ _ h := by cases h
  stack_reach _ _ h := (List.not_mem_nil h).elim
  scanned_edge_reach _ _ hk := (Nat.not_lt_zero _ hk).elim

/-- `dfsStep` preserves `DfsInv` on any symmetric adjacency-list multigraph
(`u ∈ adj v ↔ v ∈ adj u`). -/
theorem dfsInv_step {n : ℕ} {adj : Fin n → List (Fin n)}
    (hsym : ∀ u v : Fin n, u ∈ adj v ↔ v ∈ adj u)
    {s : DfsData n} (inv : DfsInv adj s) :
    DfsInv adj (dfsStep adj s) := by
  cases hs : s.stack with
  | nil =>
    simp only [dfsStep, hs]
    by_cases hr : s.scanRoot < n
    · rw [dite_eq_left hr]
      set r : Fin n := ⟨s.scanRoot, hr⟩
      by_cases hvis : s.visited r = true
      · rw [ite_eq_left hvis]
        refine
          { scanRoot_le := hr
            nextIdx_le := inv.nextIdx_le
            visited_iff := by simpa [hs] using inv.visited_iff
            stack_nodup := List.nodup_nil
            postRev_nodup := inv.postRev_nodup
            disjoint_stack_post := fun _ h ↦ (List.not_mem_nil h).elim
            scanned_visited := fun v hv ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | hEq
              · exact inv.scanned_visited v hlt
              · have hvr : v = r := Fin.ext hEq
                exact hvr ▸ hvis
            unvisited_parent := inv.unvisited_parent
            post_exhausted := inv.post_exhausted
            parent_valid := inv.parent_valid
            parent_order := by simpa [hs] using inv.parent_order
            stack_reach := fun _ _ h _ ↦ (List.not_mem_nil h).elim
            scanned_edge_reach := inv.scanned_edge_reach }
      · rw [ite_eq_right hvis]
        have hvisF : s.visited r = false := Bool.eq_false_iff.mpr hvis
        have hr_not_post : r ∉ s.postRev := fun hmem ↦
          hvis ((inv.visited_iff r).mpr (Or.inr hmem))
        refine
          { scanRoot_le := hr
            nextIdx_le := inv.nextIdx_le
            visited_iff := fun v ↦ by
              dsimp only
              by_cases hvr : v = r
              · subst hvr; simp [Function.update_self]
              · simp [inv.visited_iff v, hs, hvr]
            stack_nodup := List.nodup_singleton r
            postRev_nodup := inv.postRev_nodup
            disjoint_stack_post := fun v hv ↦ by
              rw [List.mem_singleton.mp hv]; exact hr_not_post
            scanned_visited := fun v hv ↦ by
              dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | hEq
              · by_cases hvr : v = r
                · subst hvr; simp [Function.update_self]
                · rw [Function.update_of_ne hvr]; exact inv.scanned_visited v hlt
              · have hvr : v = r := Fin.ext hEq
                subst hvr; simp [Function.update_self]
            unvisited_parent := fun v hv ↦ by
              dsimp only at hv ⊢
              by_cases hvr : v = r
              · subst hvr; simp [Function.update_self] at hv
              · rw [Function.update_of_ne hvr] at hv; exact inv.unvisited_parent v hv
            post_exhausted := inv.post_exhausted
            parent_valid := inv.parent_valid
            parent_order := fun u p hp ↦ by
              rcases inv.parent_order u p hp with ⟨hu, _⟩ | ⟨hu, hpS | hpP⟩
              · rw [hs] at hu; exact (List.not_mem_nil hu).elim
              · rw [hs] at hpS; exact (List.not_mem_nil hpS).elim
              · exact Or.inr ⟨hu, Or.inr hpP⟩
            stack_reach := fun u v hu hv ↦ by
              rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
              exact ParentReach.refl r
            scanned_edge_reach := fun v k hk ↦ by
              dsimp only
              obtain ⟨hvVis, hvReach⟩ := inv.scanned_edge_reach v k hk
              refine ⟨?_, hvReach⟩
              by_cases hEq : (adj v)[k]'(lt_of_lt_of_le hk (inv.nextIdx_le v)) = r
              · rw [hEq, Function.update_self]
              · rw [Function.update_of_ne hEq]; exact hvVis }
    · rw [dite_eq_right hr]; exact inv
  | cons v rest =>
    simp only [dfsStep, hs]
    have hv_stack : v ∈ s.stack := by rw [hs]; exact List.mem_cons_self
    have hv_not_post : v ∉ s.postRev := inv.disjoint_stack_post v hv_stack
    by_cases hidx : s.nextIdx v < (adj v).length
    · rw [dite_eq_left hidx]
      set u : Fin n := (adj v)[s.nextIdx v]'hidx
      set next' := Function.update s.nextIdx v (s.nextIdx v + 1)
      have hnext'_le : ∀ w : Fin n, next' w ≤ (adj w).length := fun w ↦ by
        dsimp only [next']
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hwv]; exact inv.nextIdx_le w
      by_cases hvis : s.visited u = true
      · rw [ite_eq_left hvis]
        have hreach_vu : ParentReach s.parent v u := by
          rcases (inv.visited_iff u).mp hvis with huS | huP
          · exact inv.stack_reach v u hv_stack huS
          · have hvu_mem : v ∈ adj u := (hsym u v).mp (List.getElem_mem hidx)
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvu_mem
            have hk' : k < s.nextIdx u := by rw [inv.post_exhausted u huP]; exact hk
            have hr := (inv.scanned_edge_reach u k hk').2
            simp only [hget] at hr
            exact hr.symm
        refine
          { scanRoot_le := inv.scanRoot_le
            nextIdx_le := hnext'_le
            visited_iff := by simpa [hs] using inv.visited_iff
            stack_nodup := by simpa [hs] using inv.stack_nodup
            postRev_nodup := inv.postRev_nodup
            disjoint_stack_post := by simpa [hs] using inv.disjoint_stack_post
            scanned_visited := inv.scanned_visited
            unvisited_parent := inv.unvisited_parent
            post_exhausted := fun w hw ↦ by
              dsimp only [next']
              have hwv : w ≠ v := fun hEq ↦ hv_not_post (hEq ▸ hw)
              rw [Function.update_of_ne hwv]; exact inv.post_exhausted w hw
            parent_valid := inv.parent_valid
            parent_order := by simpa [hs] using inv.parent_order
            stack_reach := by simpa [hs] using inv.stack_reach
            scanned_edge_reach := fun w k hk ↦ by
              dsimp only at hk ⊢
              by_cases hwv : w = v
              · subst hwv
                simp only [next', Function.update_self] at hk
                rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
                · exact inv.scanned_edge_reach w k hlt
                · subst hEq
                  exact ⟨hvis, hreach_vu⟩
              · simp only [next', Function.update_of_ne hwv] at hk
                exact inv.scanned_edge_reach w k hk }
      · rw [ite_eq_right hvis]
        have hvisF : s.visited u = false := Bool.eq_false_iff.mpr hvis
        have hu_not_stack : u ∉ s.stack := fun hmem ↦ hvis ((inv.visited_iff u).mpr (Or.inl hmem))
        have hu_not_post : u ∉ s.postRev := fun hmem ↦ hvis ((inv.visited_iff u).mpr (Or.inr hmem))
        have huv : u ≠ v := fun hEq ↦ hu_not_stack (hEq ▸ hv_stack)
        have hu_none : s.parent u = none := inv.unvisited_parent u hvisF
        set parent' := Function.update s.parent u (some v)
        have hreach_uv : ParentReach parent' u v :=
          ParentReach.of_parent (by simp [parent', Function.update_self])
        refine
          { scanRoot_le := inv.scanRoot_le
            nextIdx_le := hnext'_le
            visited_iff := fun w ↦ by
              dsimp only
              by_cases hwu : w = u
              · subst hwu; simp [Function.update_self]
              · simp [inv.visited_iff w, hs, hwu]
            stack_nodup := List.nodup_cons.mpr ⟨by rwa [← hs], hs ▸ inv.stack_nodup⟩
            postRev_nodup := inv.postRev_nodup
            disjoint_stack_post := fun w hw ↦ by
              rcases List.mem_cons.mp hw with rfl | hrest
              · exact hu_not_post
              · exact inv.disjoint_stack_post w (hs ▸ hrest)
            scanned_visited := fun w hw ↦ by
              dsimp only
              by_cases hwu : w = u
              · subst hwu; simp [Function.update_self]
              · rw [Function.update_of_ne hwu]; exact inv.scanned_visited w hw
            unvisited_parent := fun w hw ↦ by
              dsimp only [parent'] at hw ⊢
              by_cases hwu : w = u
              · subst hwu; simp [Function.update_self] at hw
              · rw [Function.update_of_ne hwu] at hw ⊢
                exact inv.unvisited_parent w hw
            post_exhausted := fun w hw ↦ by
              dsimp only [next']
              have hwv : w ≠ v := fun hEq ↦ hv_not_post (hEq ▸ hw)
              rw [Function.update_of_ne hwv]; exact inv.post_exhausted w hw
            parent_valid := fun x p hp ↦ by
              dsimp only at hp
              by_cases hxu : x = u
              · subst hxu
                simp only [parent', Function.update_self, Option.some.injEq] at hp
                subst hp
                exact ⟨huv, List.getElem_mem hidx⟩
              · simp only [parent', Function.update_of_ne hxu] at hp
                exact inv.parent_valid x p hp
            parent_order := fun x p hp ↦ by
              dsimp only at hp
              by_cases hxu : x = u
              · subst hxu
                simp only [parent', Function.update_self, Option.some.injEq] at hp
                subst hp
                refine Or.inl ⟨List.mem_cons_self, List.mem_cons_of_mem u List.mem_cons_self, ?_⟩
                exact before_cons_head List.mem_cons_self
              · simp only [parent', Function.update_of_ne hxu] at hp
                rcases inv.parent_order x p hp with ⟨hxS, hpS, hbef⟩ | ⟨hxP, hpS | hpP⟩
                · rw [hs] at hxS hpS hbef
                  exact Or.inl ⟨List.mem_cons_of_mem u hxS, List.mem_cons_of_mem u hpS, hbef.cons⟩
                · rw [hs] at hpS
                  exact Or.inr ⟨hxP, Or.inl (List.mem_cons_of_mem u hpS)⟩
                · exact Or.inr ⟨hxP, Or.inr hpP⟩
            stack_reach := fun x y hx hy ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · rcases List.mem_cons.mp hy with rfl | hy'
                · exact ParentReach.refl _
                · exact hreach_uv.trans
                    ((inv.stack_reach v y hv_stack (hs ▸ hy')).mono_update hu_none)
              · rcases List.mem_cons.mp hy with rfl | hy'
                · exact ((inv.stack_reach x v (hs ▸ hx') hv_stack).mono_update hu_none).trans
                    hreach_uv.symm
                · exact (inv.stack_reach x y (hs ▸ hx') (hs ▸ hy')).mono_update hu_none
            scanned_edge_reach := fun w k hk ↦ by
              dsimp only at hk ⊢
              by_cases hwv : w = v
              · subst hwv
                simp only [next', Function.update_self] at hk
                rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
                · obtain ⟨h1, h2⟩ := inv.scanned_edge_reach w k hlt
                  refine ⟨?_, h2.mono_update hu_none⟩
                  by_cases hwu : (adj w)[k]'(lt_of_lt_of_le hlt (inv.nextIdx_le w)) = u
                  · rw [hwu, Function.update_self]
                  · rw [Function.update_of_ne hwu]; exact h1
                · subst hEq
                  exact ⟨by dsimp only [u]; rw [Function.update_self], hreach_uv.symm⟩
              · simp only [next', Function.update_of_ne hwv] at hk
                obtain ⟨h1, h2⟩ := inv.scanned_edge_reach w k hk
                refine ⟨?_, h2.mono_update hu_none⟩
                by_cases hwu : (adj w)[k]'(lt_of_lt_of_le hk (inv.nextIdx_le w)) = u
                · rw [hwu, Function.update_self]
                · rw [Function.update_of_ne hwu]; exact h1 }
    · rw [dite_eq_right hidx]
      have hnv : s.nextIdx v = (adj v).length := le_antisymm (inv.nextIdx_le v) (not_lt.mp hidx)
      have hv_not_rest : v ∉ rest := (List.nodup_cons.mp (hs ▸ inv.stack_nodup)).1
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp (hs ▸ inv.stack_nodup)).2
      refine
        { scanRoot_le := inv.scanRoot_le
          nextIdx_le := inv.nextIdx_le
          visited_iff := fun w ↦ by
            rw [inv.visited_iff w, hs]
            simp only [List.mem_cons]
            tauto
          stack_nodup := hrest_nodup
          postRev_nodup := List.nodup_cons.mpr ⟨hv_not_post, inv.postRev_nodup⟩
          disjoint_stack_post := fun w hw ↦ by
            simp only [List.mem_cons, not_or]
            refine ⟨fun hEq ↦ hv_not_rest (hEq ▸ hw),
              inv.disjoint_stack_post w (hs ▸ List.mem_cons_of_mem v hw)⟩
          scanned_visited := inv.scanned_visited
          unvisited_parent := inv.unvisited_parent
          post_exhausted := fun w hw ↦ by
            rcases List.mem_cons.mp hw with rfl | hwP
            · exact hnv
            · exact inv.post_exhausted w hwP
          parent_valid := inv.parent_valid
          parent_order := fun x p hp ↦ by
            rcases inv.parent_order x p hp with ⟨hxS, hpS, hbef⟩ | ⟨hxP, hpS | hpP⟩
            · rw [hs] at hxS hpS hbef
              by_cases hxv : x = v
              · subst hxv
                have hp_rest : p ∈ rest := by
                  rcases List.mem_cons.mp hpS with rfl | hp'
                  · exact absurd hbef (not_before_cons_head hv_not_rest)
                  · exact hp'
                exact Or.inr ⟨List.mem_cons_self, Or.inl hp_rest⟩
              · have hp_ne_v : p ≠ v := fun hEq ↦
                  not_before_cons_head hv_not_rest (hEq ▸ hbef)
                have hx_rest : x ∈ rest := (List.mem_cons.mp hxS).resolve_left hxv
                have hp_rest : p ∈ rest := (List.mem_cons.mp hpS).resolve_left hp_ne_v
                exact Or.inl ⟨hx_rest, hp_rest, hbef.of_cons_ne hxv⟩
            · rw [hs] at hpS
              rcases List.mem_cons.mp hpS with rfl | hp_rest
              · exact Or.inr ⟨List.mem_cons_of_mem _ hxP,
                  Or.inr ⟨List.mem_cons_self, before_cons_head hxP⟩⟩
              · exact Or.inr ⟨List.mem_cons_of_mem v hxP, Or.inl hp_rest⟩
            · exact Or.inr ⟨List.mem_cons_of_mem v hxP,
                Or.inr ⟨List.mem_cons_of_mem v hpP.1, hpP.2.cons⟩⟩
          stack_reach := fun x y hx hy ↦
            inv.stack_reach x y (hs ▸ List.mem_cons_of_mem v hx) (hs ▸ List.mem_cons_of_mem v hy)
          scanned_edge_reach := inv.scanned_edge_reach }

/-- Iterated `dfsStep` for `k` steps. -/
def dfsIter {n : ℕ} (adj : Fin n → List (Fin n)) : ℕ → DfsData n → DfsData n
  | 0, s => s
  | k + 1, s => if s.isHalted then s else dfsIter adj k (dfsStep adj s)

/-- Running `dfsIter` for `dfsMeasure adj s` steps always reaches a halted state. -/
theorem dfsIter_halts {n : ℕ} (adj : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (s : DfsData n), dfsMeasure adj s ≤ k → (dfsIter adj k s).isHalted = true := by
  intro k
  induction k with
  | zero =>
    intro s hk
    by_contra hnot
    simp only [dfsIter] at hnot
    have hlt := dfsMeasure_step_lt adj (Bool.eq_false_iff.mpr hnot)
    omega
  | succ k ih =>
    intro s hk
    simp only [dfsIter]
    by_cases hh : s.isHalted = true
    · rw [ite_eq_left hh]; exact hh
    · have hhF : s.isHalted = false := Bool.eq_false_iff.mpr hh
      rw [ite_eq_right hh]
      have hlt := dfsMeasure_step_lt adj hhF
      exact ih (dfsStep adj s) (by omega)

/-- `dfsIter` preserves `DfsInv`. -/
theorem dfsIter_inv {n : ℕ} {adj : Fin n → List (Fin n)}
    (hsym : ∀ u v : Fin n, u ∈ adj v ↔ v ∈ adj u) :
    ∀ (k : ℕ) (s : DfsData n), DfsInv adj s → DfsInv adj (dfsIter adj k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    simp only [dfsIter]
    split_ifs
    · exact h
    · exact ih _ (dfsInv_step hsym h)

/-- `dfsIter` is idempotent on halted states. -/
theorem dfsIter_of_halted {n : ℕ} (adj : Fin n → List (Fin n)) (k : ℕ) {s : DfsData n}
    (h : s.isHalted = true) : dfsIter adj k s = s := by
  cases k with
  | zero => rfl
  | succ k' => simp [dfsIter, h]

/-- `dfsIter` is additive in the step count. -/
theorem dfsIter_add {n : ℕ} (adj : Fin n → List (Fin n)) (k₁ k₂ : ℕ) (s : DfsData n) :
    dfsIter adj (k₁ + k₂) s = dfsIter adj k₂ (dfsIter adj k₁ s) := by
  induction k₁ generalizing s with
  | zero => simp [dfsIter]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    simp only [dfsIter]
    by_cases hh : s.isHalted = true
    · rw [ite_eq_left hh, ite_eq_left hh, dfsIter_of_halted adj k₂ hh]
    · rw [ite_eq_right hh, ite_eq_right hh, ih]

/-- Canonical DFS execution on `G : AdjArrayGraph n`, running `3 * n + ∑ v, (G.row v).length`
steps from `DfsData.init n`. -/
def dfsExec {n : ℕ} (G : AdjArrayGraph n) : DfsData n :=
  dfsIter G.row (3 * n + ∑ v : Fin n, (G.row v).length) (DfsData.init n)

/-- Any step count `k` at which `dfsIter G.row k (DfsData.init n)` halts yields `dfsExec G`. -/
theorem dfsIter_eq_dfsExec_of_halted {n : ℕ} (G : AdjArrayGraph n) (k : ℕ)
    (hk : (dfsIter G.row k (DfsData.init n)).isHalted = true) :
    dfsIter G.row k (DfsData.init n) = dfsExec G := by
  let M := 3 * n + ∑ v : Fin n, (G.row v).length
  have hM : (dfsIter G.row M (DfsData.init n)).isHalted = true :=
    dfsIter_halts G.row M (DfsData.init n) (by rw [dfsMeasure_init])
  rcases le_total k M with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    change dfsIter G.row k (DfsData.init n) = dfsIter G.row M (DfsData.init n)
    rw [hd, dfsIter_add, dfsIter_of_halted G.row d hk]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    change dfsIter G.row k (DfsData.init n) = dfsIter G.row M (DfsData.init n)
    rw [hd, dfsIter_add, dfsIter_of_halted G.row d hM]

/-- Postorder vertex list extracted from `dfsExec G`. -/
def dfsPost {n : ℕ} (G : AdjArrayGraph n) : List (Fin n) :=
  (dfsExec G).postRev.reverse

/-- Symmetry of adjacency-list membership on any `AdjArrayGraph n`. -/
theorem AdjArrayGraph.mem_row_symm {n : ℕ} (G : AdjArrayGraph n) (u v : Fin n) :
    u ∈ G.row v ↔ v ∈ G.row u := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, ← G.mult_eq v u, ← G.mult_eq u v, G.mult_symm]

/-- **DFS Spanning Forest & Postorder Specification**: `dfsExec G` halts with `post := dfsPost G`
a duplicate-free permutation of `Fin n`, every parent edge a real non-loop edge of `G` with
strictly increasing `listPos post`, and `ParentReach` agreeing with reachability in `G`. -/
theorem dfsExec_spec {n : ℕ} (G : AdjArrayGraph n) :
    let d := dfsExec G
    let post := dfsPost G
    d.isHalted = true ∧
    post.Nodup ∧
    (∀ v : Fin n, v ∈ post) ∧
    post.length = n ∧
    (∀ u p : Fin n, d.parent u = some p →
      u ≠ p ∧ 0 < G.mult u p ∧ Before post u p ∧ listPos post u < listPos post p) ∧
    (∀ u v : Fin n, 0 < G.mult u v → ParentReach d.parent u v) := by
  have hsym : ∀ u v : Fin n, u ∈ G.row v ↔ v ∈ G.row u := G.mem_row_symm
  have hinv : DfsInv G.row (dfsExec G) :=
    dfsIter_inv hsym _ _ (dfsInv_init G.row)
  have hhalt : (dfsExec G).isHalted = true :=
    dfsIter_halts G.row _ _ (by rw [dfsMeasure_init])
  have hstackNil : (dfsExec G).stack = [] := by
    simp only [DfsData.isHalted, Bool.and_eq_true, List.isEmpty_iff] at hhalt
    exact hhalt.1
  have hscanN : n ≤ (dfsExec G).scanRoot := by
    simp only [DfsData.isHalted, Bool.and_eq_true, decide_eq_true_eq] at hhalt
    exact hhalt.2
  have hallPost : ∀ v : Fin n, v ∈ (dfsExec G).postRev := fun v ↦ by
    have hvis : (dfsExec G).visited v = true :=
      hinv.scanned_visited v (lt_of_lt_of_le v.isLt hscanN)
    rcases (hinv.visited_iff v).mp hvis with hS | hP
    · rw [hstackNil] at hS; exact (List.not_mem_nil hS).elim
    · exact hP
  have hpostNd : (dfsPost G).Nodup := List.nodup_reverse.mpr hinv.postRev_nodup
  have hpostMem : ∀ v : Fin n, v ∈ dfsPost G := fun v ↦ List.mem_reverse.mpr (hallPost v)
  have hpostLen : (dfsPost G).length = n := by
    have htoFin : (dfsPost G).toFinset = Finset.univ := by
      ext v; simp [hpostMem v]
    have hcard := congrArg Finset.card htoFin
    rwa [List.toFinset_card_of_nodup hpostNd, Finset.card_univ, Fintype.card_fin] at hcard
  refine ⟨hhalt, hpostNd, hpostMem, hpostLen, fun u p hp ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨hne, hmem⟩ := hinv.parent_valid u p hp
    have hmult : 0 < G.mult u p := by
      rw [G.mult_symm u p, AdjArrayGraph.mult_eq]
      exact List.count_pos_iff.mpr hmem
    have hbef : Before (dfsPost G) u p := by
      rcases hinv.parent_order u p hp with ⟨huS, _⟩ | ⟨_, hpS | ⟨_, hbefRev⟩⟩
      · rw [hstackNil] at huS; exact (List.not_mem_nil huS).elim
      · rw [hstackNil] at hpS; exact (List.not_mem_nil hpS).elim
      · exact hbefRev.reverse
    exact ⟨hne, hmult, hbef, hbef.listPos_lt hpostNd⟩
  · rw [G.mult_eq] at huv
    have hvMem : v ∈ G.row u := List.count_pos_iff.mp huv
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvMem
    have hk' : k < (dfsExec G).nextIdx u := by
      rw [hinv.post_exhausted u (hallPost u)]; exact hk
    have hr := (hinv.scanned_edge_reach u k hk').2
    simp only [hget] at hr
    exact hr

/-- The list of all parent edges of a spanning forest `parent : Fin n → Option (Fin n)`. -/
def parentEdges {n : ℕ} (parent : Fin n → Option (Fin n)) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun u ↦ (parent u).map fun p ↦ (u, p)

/-- Characterization of `parentEdges` as a `filterMap` over `List.finRange n`. -/
theorem parentEdges_eq {n : ℕ} (parent : Fin n → Option (Fin n)) :
    parentEdges parent =
      (List.finRange n).filterMap fun u ↦ (parent u).map fun p ↦ (u, p) := by rfl

/-- If `parent u = some p`, then `(u, p) ∈ parentEdges parent`. -/
theorem mem_parentEdges_of_parent {n : ℕ} {parent : Fin n → Option (Fin n)} {u p : Fin n}
    (hp : parent u = some p) : (u, p) ∈ parentEdges parent := by
  simp only [parentEdges, List.mem_filterMap]
  exact ⟨u, List.mem_finRange u, by simp [hp]⟩

/-- Any edge list `E` containing the DFS spanning tree `parentEdges (dfsExec G).parent` of a
connected multigraph `G` induces a connected multigraph `(edgesToAdjArray E).toGraph`. -/
theorem connected_of_parentEdges_le {n : ℕ} (G : AdjArrayGraph n) (E : List (Fin n × Fin n))
    (hconn : G.toGraph.Connected)
    (hle : ∀ u v : Fin n, edgeCount (parentEdges (dfsExec G).parent) u v ≤ edgeCount E u v) :
    (edgesToAdjArray E).toGraph.Connected := by
  obtain ⟨_, _, _, _, _, hreach⟩ := dfsExec_spec G
  let d := dfsExec G
  have hreachAll : ∀ a b : Fin n, ParentReach d.parent a b := by
    intro a b
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hconn.reachable (x := a) (y := b) trivial trivial)
    induction w with
    | nil => exact ParentReach.refl _
    | @cons x y _ e hlink _ ih =>
      rw [AdjArrayGraph.isLink_toGraph] at hlink
      exact (hreach x y (Nat.zero_lt_of_lt hlink.2)).trans (ih trivial)
  have hprToGraph : ∀ a b : Fin n, ParentReach d.parent a b →
      (edgesToAdjArray E).toGraph.Reachable a b := by
    intro a b hr
    induction hr with
    | refl x => exact Graph.Reachable.refl (G := (edgesToAdjArray E).toGraph) (x := x) trivial
    | @up u p _ hp _ ih =>
      have hposT : 0 < edgeCount (parentEdges d.parent) u p :=
        (edgeCount_pos_iff _ u p).mpr ⟨(u, p), mem_parentEdges_of_parent hp, rfl⟩
      have hposE : 0 < (edgesToAdjArray E).mult u p := by
        rw [edgesToAdjArray_mult]; exact lt_of_lt_of_le hposT (hle u p)
      have hlink : (edgesToAdjArray E).toGraph.IsLink (s(u, p), 0) u p :=
        (AdjArrayGraph.isLink_toGraph _ _ _ _).mpr ⟨rfl, hposE⟩
      exact hlink.reachable.trans ih
    | @down u p _ hp _ ih =>
      have hposT : 0 < edgeCount (parentEdges d.parent) u p :=
        (edgeCount_pos_iff _ u p).mpr ⟨(u, p), mem_parentEdges_of_parent hp, rfl⟩
      have hposE : 0 < (edgesToAdjArray E).mult p u := by
        rw [AdjArrayGraph.mult_symm, edgesToAdjArray_mult]
        exact lt_of_lt_of_le hposT (hle u p)
      have hlink : (edgesToAdjArray E).toGraph.IsLink (s(u, p), 0) p u :=
        (AdjArrayGraph.isLink_toGraph _ _ _ _).mpr ⟨Sym2.eq_swap, hposE⟩
      exact hlink.reachable.trans ih
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨?_, fun x y _ _ ↦ hprToGraph x y (hreachAll x y)⟩
  obtain ⟨v, _⟩ := hconn.nonempty
  exact ⟨v, trivial⟩

/-- Spanning-forest edges of `dfsExec G` form a forest edge list contained in `G`. -/
theorem dfsExec_parentEdges_spec {n : ℕ} (G : AdjArrayGraph n) :
    let T := parentEdges (dfsExec G).parent
    IsForestEdges T ∧
    (∀ u v : Fin n, edgeCount T u v ≤ G.mult u v) ∧
    (G.toGraph.Connected → T.length + 1 = n) := by
  obtain ⟨_, hnd, hmem, _, hpar, hreach⟩ := dfsExec_spec G
  let d := dfsExec G
  let post := dfsPost G
  let T := parentEdges d.parent
  have hmemT : ∀ e ∈ T, d.parent e.1 = some e.2 := by
    intro e he
    simp only [T, parentEdges, List.mem_filterMap] at he
    obtain ⟨u, _, hu⟩ := he
    cases hp : d.parent u with
    | none => rw [hp] at hu; simp at hu
    | some p =>
      rw [hp] at hu
      simp only [Option.map_some, Option.some.injEq] at hu
      rw [← hu]; exact hp
  have hcnt_le_one : ∀ x y : Fin n, edgeCount T x y ≤ 1 := by
    intro x y
    have hndT : T.Nodup := by
      -- First projections of `T` come injectively from `List.finRange n`
      have hndFin : (List.finRange n).Nodup := List.nodup_finRange n
      have hfst : (T.map Prod.fst).Nodup := by
        have hsub : (T.map Prod.fst).Sublist (List.finRange n) := by
          simp only [T, parentEdges]
          clear hndFin
          induction (List.finRange n) with
          | nil => simp
          | cons u rest ih =>
            simp only [List.filterMap_cons]
            cases d.parent u with
            | none => exact List.Sublist.cons u ih
            | some p => exact List.Sublist.cons_cons u ih
        have hnodup_sub : ∀ {l₁ l₂ : List (Fin n)}, l₁.Sublist l₂ → l₂.Nodup → l₁.Nodup := by
          intro l₁ l₂ hs hnd₂
          induction hs with
          | slnil => exact List.nodup_nil
          | cons _ _ ih => exact ih (List.nodup_cons.mp hnd₂).2
          | cons_cons a hs' ih =>
            obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd₂
            exact List.nodup_cons.mpr ⟨fun hm ↦ ha (hs'.subset hm), ih ht⟩
        exact hnodup_sub hsub hndFin
      exact List.Nodup.of_map Prod.fst hfst
    have hsub1 : (T.filter fun e ↦ decide (s(e.1, e.2) = s(x, y))).length ≤ 1 := by
      cases hfilt : T.filter (fun e ↦ decide (s(e.1, e.2) = s(x, y))) with
      | nil => simp
      | cons e₁ rest =>
        cases rest with
        | nil => simp
        | cons e₂ rest' =>
          have hndF : (e₁ :: e₂ :: rest').Nodup := hfilt ▸ hndT.filter _
          have hne12 : e₁ ≠ e₂ := (List.nodup_cons.mp hndF).1 ∘ fun h ↦ h ▸ List.mem_cons_self
          have hm1 := List.mem_filter.mp (hfilt ▸ List.mem_cons_self)
          have hm2 := List.mem_filter.mp (hfilt ▸ List.mem_cons_of_mem e₁ List.mem_cons_self)
          have hp1 := hmemT e₁ hm1.1
          have hp2 := hmemT e₂ hm2.1
          have hs12 : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) :=
            (decide_eq_true_eq.mp hm1.2).trans (decide_eq_true_eq.mp hm2.2).symm
          rcases Sym2.eq_iff.mp hs12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (Prod.ext h1 h2) hne12
          · have hord1 := (hpar e₁.1 e₁.2 hp1).2.2.2
            have hord2 := (hpar e₂.1 e₂.2 hp2).2.2.2
            rw [h1, h2] at hord1
            omega
    rw [edgeCount_eq_pairEdgeCount, pairEdgeCount_eq_count_map, list_count_map_eq_countP,
      List.countP_eq_length_filter]
    exact hsub1
  have hforest : IsForestEdges T :=
    isForestEdges_iff.mpr ⟨fun e he ↦ (hpar e.1 e.2 (hmemT e he)).1, hcnt_le_one, d.parent,
      listPos post, fun e he ↦ Or.inl ⟨hmemT e he, (hpar e.1 e.2 (hmemT e he)).2.2.2⟩⟩
  refine ⟨hforest, fun x y ↦ ?_, fun hconn ↦ ?_⟩
  · change edgeCount T x y ≤ G.mult x y
    by_cases hpos : 0 < edgeCount T x y
    · obtain ⟨e, heT, hsym⟩ := (edgeCount_pos_iff T x y).mp hpos
      have hm := (hpar e.1 e.2 (hmemT e heT)).2.1
      have hmxy : 0 < G.mult x y := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hm
        · rw [G.mult_symm]; exact hm
      have hle1 := hcnt_le_one x y
      omega
    · omega
  · -- When `G` is connected, `d.parent` has a unique root, so `T.length = n - 1`.
    have hreachAll : ∀ a b : Fin n, ParentReach d.parent a b := by
      intro a b
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hconn.reachable (x := a) (y := b) trivial trivial)
      induction w with
      | nil => exact ParentReach.refl _
      | @cons x y _ e hlink _ ih =>
        rw [AdjArrayGraph.isLink_toGraph] at hlink
        exact (hreach x y (Nat.zero_lt_of_lt hlink.2)).trans (ih trivial)
    have hneN : 0 < n := by
      obtain ⟨v, _⟩ := hconn.nonempty
      exact Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ v))
    have huniqRoot : ∀ r₁ r₂ : Fin n, d.parent r₁ = none → d.parent r₂ = none → r₁ = r₂ :=
      fun r₁ r₂ h₁ h₂ ↦ unique_root_in_component (fun u p hp ↦ (hpar u p hp).2.2.2)
        (hreachAll r₁ r₂) h₁ h₂
    -- At least one root exists (the vertex with maximum `listPos post`).
    obtain ⟨r₀, _, hr₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (listPos post)
      ⟨⟨0, hneN⟩, Finset.mem_univ _⟩
    have hr₀ : d.parent r₀ = none := by
      cases hp : d.parent r₀ with
      | none => rfl
      | some p =>
        have hlt := (hpar r₀ p hp).2.2.2
        have hle := hr₀max p (Finset.mem_univ p)
        dsimp only [post] at hle
        omega
    -- Every vertex `u ≠ r₀` has `d.parent u ≠ none`, so `T.length = n - 1`.
    have hlenT : T.length = (Finset.univ.filter fun u : Fin n ↦ (d.parent u).isSome).card := by
      have hfilt : ∀ l : List (Fin n), l.Nodup →
          (l.filterMap fun u ↦ (d.parent u).map fun p ↦ (u, p)).length =
            (l.toFinset.filter fun u ↦ (d.parent u).isSome).card := by
        intro l hndl
        induction l with
        | nil => simp
        | cons u rest ih =>
          rw [List.nodup_cons] at hndl
          simp only [List.filterMap_cons, List.toFinset_cons, Finset.filter_insert]
          have hnotMem : u ∉ rest.toFinset.filter fun x ↦ (d.parent x).isSome := by
            intro hm; exact hndl.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
          cases hp : d.parent u with
          | none => simp [ih hndl.2]
          | some p =>
            simp only [Option.map_some, List.length_cons, Option.isSome_some, ↓reduceIte,
              Finset.card_insert_of_notMem hnotMem, ih hndl.2]
      have h1 := hfilt (List.finRange n) (List.nodup_finRange n)
      have htoFin : (List.finRange n).toFinset = Finset.univ := by
        ext v; simp
      rw [htoFin] at h1
      exact h1
    have hcardSome : (Finset.univ.filter fun u : Fin n ↦ (d.parent u).isSome) =
        Finset.univ.erase r₀ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      cases hp : d.parent u with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_not]
        exact huniqRoot u r₀ hp hr₀
      | some p =>
        simp only [Option.isSome_some, true_iff]
        intro hEq; rw [hEq, hr₀] at hp; cases hp
    rw [hlenT, hcardSome, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
      Fintype.card_fin]
    omega

end FunctionalDFS

/-! ### 3. Postorder Parity Pass and the Forest Lemma (`main.tex` Section 2) -/

section PostorderParity

/-- Postorder parity pass (`main.tex` Section 2, proof of Forest Lemma): iterates through `post`
(children before parents), selecting parent edge `(v, p)` whenever `par v = true` and flipping
`par p`. -/
def parityPassAux {n : ℕ} (parent : Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → Bool) → List (Fin n × Fin n) → List (Fin n × Fin n)
  | [], _, acc => acc
  | v :: rest, par, acc =>
    if par v then
      match parent v with
      | some p =>
        parityPassAux parent rest (Function.update par p (!par p)) ((v, p) :: acc)
      | none =>
        parityPassAux parent rest par acc
    else
      parityPassAux parent rest par acc

/-- Forest edges selected by the Forest Lemma algorithm on `G : AdjArrayGraph n`. -/
def forestLemmaEdges {n : ℕ} (G : AdjArrayGraph n) : List (Fin n × Fin n) :=
  parityPassAux (dfsExec G).parent (dfsPost G) (fun v ↦ decide (Odd (G.degree v))) []

private theorem component_handshake_even {n : ℕ} (G : AdjArrayGraph n) (S : Finset (Fin n))
    (hclosed : ∀ u v : Fin n, u ∈ S → 0 < G.mult u v → v ∈ S) :
    Even (∑ u ∈ S, G.degree u) := by
  have hsum : ∑ u ∈ S, G.degree u =
      2 * (∑ u ∈ S, ∑ v ∈ S, if u ≤ v then G.mult u v else 0) := by
    have hpt : ∀ u v : Fin n,
        G.mult u v + (if u = v then G.mult u v else 0) =
          (if u ≤ v then G.mult u v else 0) + (if v ≤ u then G.mult u v else 0) := by
      intro u v
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · rw [ite_eq_right (ne_of_lt hlt), ite_eq_left (le_of_lt hlt),
          ite_eq_right (not_le_of_gt hlt), add_zero]
      · rw [ite_eq_left rfl, ite_eq_left (le_refl u)]
      · rw [ite_eq_right (ne_of_gt hgt), ite_eq_right (not_le_of_gt hgt),
          ite_eq_left (le_of_lt hgt), add_zero, zero_add]
    have hrowS : ∀ u ∈ S, G.degree u = ∑ v ∈ S, (G.mult u v + if u = v then G.mult u v else 0) := by
      intro u hu
      rw [G.degree_eq_sum_mult_add_self u, Finset.sum_add_distrib]
      have h1 : ∑ v : Fin n, G.mult u v = ∑ v ∈ S, G.mult u v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun v _ hvNot ↦ ?_
        by_contra hnz
        exact hvNot (hclosed u v hu (Nat.pos_of_ne_zero hnz))
      have h2 : ∑ v ∈ S, (if u = v then G.mult u v else 0) = G.mult u u := by
        rw [Finset.sum_ite_eq S u (fun v ↦ G.mult u v), ite_eq_left hu]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hrowS,
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hpt u v]
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ u ∈ S, ∑ v ∈ S, if v ≤ u then G.mult u v else 0) =
        ∑ u ∈ S, ∑ v ∈ S, if u ≤ v then G.mult u v else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [G.mult_symm u v]
    rw [hswap, two_mul]
  rw [hsum]
  exact even_two_mul _

/-- **Correctness of the Algorithmic Forest Lemma (`main.tex` Section 2, Lemma)**: for any
`G : AdjArrayGraph n`, `F := forestLemmaEdges G` is a forest subgraph of `G` (hence
`F.length < n` when `0 < n` and `(edgesToAdjArray F).toGraph.IsForest`) such that `G - F` has
even degree at every vertex. -/
theorem forestLemmaEdges_spec {n : ℕ} (G : AdjArrayGraph n) :
    let F := forestLemmaEdges G
    IsForestEdges F ∧
    (∀ u v : Fin n, edgeCount F u v ≤ G.mult u v) ∧
    (∀ v : Fin n, Even (G.degree v - edgeListDegree F v)) := by
  obtain ⟨_, hnd, hmem, _, hpar, hreach⟩ := dfsExec_spec G
  obtain ⟨hTforest, hTle, _⟩ := dfsExec_parentEdges_spec G
  let d := dfsExec G
  let post := dfsPost G
  let initPar : Fin n → Bool := fun v ↦ decide (Odd (G.degree v))
  -- Main induction invariant for `parityPassAux` over split `post = done ++ rem`.
  have hpass : ∀ (done rem : List (Fin n)) (par : Fin n → Bool) (acc : List (Fin n × Fin n)),
      done ++ rem = post →
      (∀ e ∈ acc, e.1 ∈ done ∧ d.parent e.1 = some e.2) →
      (acc.map Prod.fst).Nodup →
      (∀ v ∈ done, d.parent v ≠ none → (Odd (edgeListDegree acc v) ↔ Odd (G.degree v))) →
      (∀ v ∈ rem, par v = decide (Odd (G.degree v + edgeListDegree acc v))) →
      let F := parityPassAux d.parent rem par acc
      (∀ e ∈ F, d.parent e.1 = some e.2) ∧
      (F.map Prod.fst).Nodup ∧
      (∀ v : Fin n, d.parent v ≠ none → (Odd (edgeListDegree F v) ↔ Odd (G.degree v))) := by
    intro done rem
    induction rem generalizing done with
    | nil =>
      intro par acc hsplit hacc hndF hdone _
      rw [List.append_nil] at hsplit
      refine ⟨fun e he ↦ (hacc e he).2, hndF, fun v hv ↦ hdone v (hsplit ▸ hmem v) hv⟩
    | cons v rest ih =>
      intro par acc hsplit hacc hndF hdone hrem
      have hv_not_done : v ∉ done := by
        have hndSplit : (done ++ v :: rest).Nodup := hsplit ▸ hnd
        intro hvD
        exact (List.nodup_append.mp hndSplit).2.2 v hvD v List.mem_cons_self rfl
      have hparV : par v = decide (Odd (G.degree v + edgeListDegree acc v)) :=
        hrem v List.mem_cons_self
      have hsplit' : (done ++ [v]) ++ rest = post := by rw [List.append_assoc]; exact hsplit
      simp only [parityPassAux]
      by_cases hpv : par v = true
      · rw [ite_eq_left hpv]
        have hoddSum : Odd (G.degree v + edgeListDegree acc v) := by
          rw [hparV, decide_eq_true_eq] at hpv; exact hpv
        cases hparentV : d.parent v with
        | none =>
          refine ih (done ++ [v]) par acc hsplit'
            (fun e he ↦ ⟨List.mem_append_left [v] (hacc e he).1, (hacc e he).2⟩)
            hndF (fun w hw hne ↦ ?_) (fun w hw ↦ hrem w (List.mem_cons_of_mem v hw))
          rcases List.mem_append.mp hw with hwD | hwV
          · exact hdone w hwD hne
          · rw [List.mem_singleton.mp hwV] at hne; exact absurd hparentV hne
        | some p =>
          have hvp : v ≠ p := (hpar v p hparentV).1
          have hbef_vp : Before post v p := (hpar v p hparentV).2.2.1
          have hp_not_done : p ∉ done := by
            intro hpD
            have hbef_pv : Before post p v := by
              have hbef' : Before (done ++ v :: rest) p v := by
                obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hpD
                refine ⟨i, done.length, ?_, ?_, hi, ?_, ?_⟩
                · rw [List.length_append, List.length_cons]; omega
                · rw [List.length_append, List.length_cons]; omega
                · rw [List.getElem_append_left hi]; exact hget
                · rw [List.getElem_append_right (le_refl done.length)]
                  simp
              rwa [hsplit] at hbef'
            have h1 := hbef_vp.listPos_lt hnd
            have h2 := hbef_pv.listPos_lt hnd
            omega
          have hv_not_fst : v ∉ acc.map Prod.fst := by
            intro hm
            obtain ⟨e, heA, rfl⟩ := List.mem_map.mp hm
            exact hv_not_done (hacc e heA).1
          refine ih (done ++ [v]) (Function.update par p (!par p)) ((v, p) :: acc) hsplit'
            (fun e he ↦ ?_) (List.nodup_cons.mpr ⟨hv_not_fst, hndF⟩)
            (fun w hw hne ↦ ?_) (fun w hw ↦ ?_)
          · rcases List.mem_cons.mp he with rfl | heA
            · exact ⟨List.mem_append_right done List.mem_cons_self, hparentV⟩
            · exact ⟨List.mem_append_left [v] (hacc e heA).1, (hacc e heA).2⟩
          · rw [edgeListDegree_cons]
            rcases List.mem_append.mp hw with hwD | hwV
            · have hwv : v ≠ w := fun hEq ↦ hv_not_done (hEq ▸ hwD)
              have hwp : p ≠ w := fun hEq ↦ hp_not_done (hEq ▸ hwD)
              rw [ite_eq_right hwv, ite_eq_right hwp, add_zero, add_zero]
              exact hdone w hwD hne
            · rw [List.mem_singleton.mp hwV, ite_eq_left rfl, ite_eq_right hvp.symm, add_zero]
              simp only [Nat.odd_iff] at hoddSum ⊢
              omega
          · have hwv : v ≠ w := by
              intro hEq
              have hndSplit : (done ++ v :: rest).Nodup := hsplit ▸ hnd
              have hndTail := (List.nodup_append.mp hndSplit).2.1
              exact (List.nodup_cons.mp hndTail).1 (hEq ▸ hw)
            rw [edgeListDegree_cons, ite_eq_right hwv, add_zero]
            by_cases hwp : w = p
            · subst hwp
              rw [Function.update_self, ite_eq_left rfl, hrem w (List.mem_cons_of_mem v hw)]
              cases hodd : decide (Odd (G.degree w + edgeListDegree acc w)) with
              | true =>
                have ho : Odd (G.degree w + edgeListDegree acc w) := decide_eq_true_eq.mp hodd
                have hne : ¬ Odd (G.degree w + (edgeListDegree acc w + 1)) := by
                  rw [Nat.odd_iff] at ho ⊢; omega
                simp [hne]
              | false =>
                have hno : ¬ Odd (G.degree w + edgeListDegree acc w) :=
                  decide_eq_false_iff_not.mp hodd
                have ho : Odd (G.degree w + (edgeListDegree acc w + 1)) := by
                  rw [Nat.odd_iff] at hno ⊢; omega
                simp [ho]
            · rw [Function.update_of_ne hwp, ite_eq_right (Ne.symm hwp), add_zero]
              exact hrem w (List.mem_cons_of_mem v hw)
      · rw [ite_eq_right hpv]
        have hevenSum : ¬ Odd (G.degree v + edgeListDegree acc v) := by
          have hpvF : par v = false := Bool.eq_false_iff.mpr hpv
          rw [hparV] at hpvF
          exact decide_eq_false_iff_not.mp hpvF
        refine ih (done ++ [v]) par acc hsplit'
          (fun e he ↦ ⟨List.mem_append_left [v] (hacc e he).1, (hacc e he).2⟩)
          hndF (fun w hw hne ↦ ?_) (fun w hw ↦ hrem w (List.mem_cons_of_mem v hw))
        rcases List.mem_append.mp hw with hwD | hwV
        · exact hdone w hwD hne
        · rw [List.mem_singleton.mp hwV]
          simp only [Nat.odd_iff] at hevenSum ⊢
          omega
  obtain ⟨hFpar, hFnd, hFnonroot⟩ := hpass [] post initPar [] rfl
    (fun _ h ↦ (List.not_mem_nil h).elim) List.nodup_nil
    (fun _ h ↦ (List.not_mem_nil h).elim) (fun v _ ↦ by simp [initPar])
  let F := forestLemmaEdges G
  -- `F` is a sub-edge-list of `parentEdges d.parent`, hence a forest contained in `G`.
  have hF_le_T : ∀ x y : Fin n, edgeCount F x y ≤ edgeCount (parentEdges d.parent) x y := by
    intro x y
    -- Show `edgeCount F x y ≤ 1`, and if `> 0` then `edgeCount (parentEdges d.parent) x y ≥ 1`.
    have hF_le_one : edgeCount F x y ≤ 1 := by
      rw [edgeCount_eq_pairEdgeCount, pairEdgeCount_eq_count_map, list_count_map_eq_countP,
        List.countP_eq_length_filter]
      have hndF : F.Nodup := List.Nodup.of_map Prod.fst hFnd
      cases hfilt : F.filter (fun e ↦ decide (s(e.1, e.2) = s(x, y))) with
      | nil => simp
      | cons e₁ rest =>
        cases rest with
        | nil => simp
        | cons e₂ rest' =>
          have hndFilt : (e₁ :: e₂ :: rest').Nodup := hfilt ▸ hndF.filter _
          have hne12 : e₁ ≠ e₂ := (List.nodup_cons.mp hndFilt).1 ∘ fun h ↦ h ▸ List.mem_cons_self
          have hm1 := List.mem_filter.mp (hfilt ▸ List.mem_cons_self)
          have hm2 := List.mem_filter.mp (hfilt ▸ List.mem_cons_of_mem e₁ List.mem_cons_self)
          have hs12 : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) :=
            (decide_eq_true_eq.mp hm1.2).trans (decide_eq_true_eq.mp hm2.2).symm
          rcases Sym2.eq_iff.mp hs12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (Prod.ext h1 h2) hne12
          · have h1' := (hpar e₁.1 e₁.2 (hFpar e₁ hm1.1)).2.2.2
            have h2' := (hpar e₂.1 e₂.2 (hFpar e₂ hm2.1)).2.2.2
            rw [h1, h2] at h1'
            omega
    by_cases hpos : 0 < edgeCount F x y
    · obtain ⟨e, heF, hsym⟩ := (edgeCount_pos_iff F x y).mp hpos
      have heT : e ∈ parentEdges d.parent := by
        simp only [parentEdges, List.mem_filterMap]
        refine ⟨e.1, List.mem_finRange e.1, ?_⟩
        rw [hFpar e heF]
        rfl
      have hposT : 0 < edgeCount (parentEdges d.parent) x y :=
        (edgeCount_pos_iff _ x y).mpr ⟨e, heT, hsym⟩
      omega
    · omega
  have hFforest : IsForestEdges F := hTforest.of_le hF_le_T
  have hFleG : ∀ u v : Fin n, edgeCount F u v ≤ G.mult u v :=
    fun u v ↦ le_trans (hF_le_T u v) (hTle u v)
  -- Finally verify parity at roots using the Component Handshake Lemma.
  have hFparity : ∀ v : Fin n, Odd (edgeListDegree F v) ↔ Odd (G.degree v) := by
    intro v
    by_cases hparV : d.parent v = none
    · classical
      let S : Finset (Fin n) := Finset.univ.filter fun u ↦ ParentReach d.parent v u
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ParentReach.refl v⟩
      have hclosedG : ∀ a b : Fin n, a ∈ S → 0 < G.mult a b → b ∈ S := fun a b ha hab ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ b,
          (Finset.mem_filter.mp ha).2.trans (hreach a b hab)⟩
      have hclosedF : ∀ a b : Fin n, a ∈ S → 0 < (edgesToAdjArray F).mult a b → b ∈ S :=
        fun a b ha hab ↦ by
          rw [edgesToAdjArray_mult] at hab
          exact hclosedG a b ha (lt_of_lt_of_le hab (hFleG a b))
      have hevenG : Even (∑ u ∈ S, G.degree u) := component_handshake_even G S hclosedG
      have hevenF : Even (∑ u ∈ S, edgeListDegree F u) := by
        have heq : (∑ u ∈ S, edgeListDegree F u) = ∑ u ∈ S, (edgesToAdjArray F).degree u :=
          Finset.sum_congr rfl fun u _ ↦ (edgesToAdjArray_degree F u).symm
        rw [heq]
        exact component_handshake_even (edgesToAdjArray F) S hclosedF
      have hrestMod : (∑ u ∈ S.erase v, G.degree u) % 2 =
          (∑ u ∈ S.erase v, edgeListDegree F u) % 2 := by
        have hstep : ∀ T : Finset (Fin n),
            (∀ u ∈ T, G.degree u % 2 = edgeListDegree F u % 2) →
            (∑ u ∈ T, G.degree u) % 2 = (∑ u ∈ T, edgeListDegree F u) % 2 := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
              hT a (Finset.mem_insert_self a s),
              ih (fun u hu ↦ hT u (Finset.mem_insert_of_mem hu)), ← Nat.add_mod]
        refine hstep (S.erase v) fun u hu ↦ ?_
        have huS : u ∈ S := Finset.mem_of_mem_erase hu
        have huv : u ≠ v := Finset.ne_of_mem_erase hu
        have hneNone : d.parent u ≠ none := fun huNone ↦
          huv (unique_root_in_component (fun a b hab ↦ (hpar a b hab).2.2.2)
            (Finset.mem_filter.mp huS).2.symm huNone hparV)
        have hiff := hFnonroot u hneNone
        change G.degree u % 2 = edgeListDegree (parityPassAux d.parent post initPar []) u % 2
        simp only [Nat.odd_iff] at hiff
        omega
      rw [← Finset.add_sum_erase _ _ hvS] at hevenG hevenF
      rw [Nat.even_iff] at hevenG hevenF
      simp only [Nat.odd_iff]
      omega
    · exact hFnonroot v hparV
  refine ⟨hFforest, hFleG, fun v ↦ ?_⟩
  have hdegLe : edgeListDegree F v ≤ G.degree v := by
    rw [edgeListDegree_eq_sum_add_self, G.degree_eq_sum_mult_add_self v]
    have hsum : ∑ u : Fin n, edgeCount F v u ≤ ∑ u : Fin n, G.mult v u :=
      Finset.sum_le_sum fun u _ ↦ hFleG v u
    have hself := hFleG v v
    omega
  have hp := hFparity v
  dsimp only [F] at hdegLe hp
  simp only [Nat.odd_iff] at hp
  rw [Nat.even_iff]
  omega

/-- Equation lemma for `dfsIter` at `0`. -/
@[simp]
theorem dfsIter_zero {n : ℕ} (adj : Fin n → List (Fin n)) (s : DfsData n) :
    dfsIter adj 0 s = s := by rfl

/-- Equation lemma for `dfsIter` at `k + 1`. -/
theorem dfsIter_succ {n : ℕ} (adj : Fin n → List (Fin n)) (k : ℕ) (s : DfsData n) :
    dfsIter adj (k + 1) s = if s.isHalted then s else dfsIter adj k (dfsStep adj s) := by rfl

/-- Characterization of `DfsData.isHalted`. -/
theorem DfsData.isHalted_eq {n : ℕ} (s : DfsData n) :
    s.isHalted = (s.stack.isEmpty && decide (n ≤ s.scanRoot)) := by rfl

/-- Evaluation of `dfsPost`. -/
theorem dfsPost_eq {n : ℕ} (G : AdjArrayGraph n) :
    dfsPost G = (dfsExec G).postRev.reverse := by rfl

/-- `dfsStep` when `s.stack = []`. -/
theorem dfsStep_nil {n : ℕ} (adj : Fin n → List (Fin n)) {s : DfsData n} (hs : s.stack = []) :
    dfsStep adj s =
      if hr : s.scanRoot < n then
        let r : Fin n := ⟨s.scanRoot, hr⟩
        if s.visited r then
          { s with scanRoot := s.scanRoot + 1 }
        else
          { s with
            visited := Function.update s.visited r true,
            stack := [r],
            scanRoot := s.scanRoot + 1 }
      else s := by
  simp only [dfsStep, hs]

/-- `dfsStep` when `s.stack = v :: rest` and `s.nextIdx v < (adj v).length`. -/
theorem dfsStep_cons_lt {n : ℕ} (adj : Fin n → List (Fin n)) {s : DfsData n}
    {v : Fin n} {rest : List (Fin n)} (hs : s.stack = v :: rest)
    (hidx : s.nextIdx v < (adj v).length) :
    let u : Fin n := (adj v)[s.nextIdx v]'hidx
    let next' := Function.update s.nextIdx v (s.nextIdx v + 1)
    dfsStep adj s =
      if s.visited u then { s with nextIdx := next' }
      else
        { s with
          visited := Function.update s.visited u true,
          parent := Function.update s.parent u (some v),
          nextIdx := next',
          stack := u :: v :: rest } := by
  simp only [dfsStep, hs, dite_eq_left hidx]

/-- `dfsStep` when `s.stack = v :: rest` and `(adj v).length ≤ s.nextIdx v`. -/
theorem dfsStep_cons_ge {n : ℕ} (adj : Fin n → List (Fin n)) {s : DfsData n}
    {v : Fin n} {rest : List (Fin n)} (hs : s.stack = v :: rest)
    (hidx : ¬ s.nextIdx v < (adj v).length) :
    dfsStep adj s = { s with stack := rest, postRev := v :: s.postRev } := by
  simp only [dfsStep, hs, dite_eq_right hidx]

/-- Equation lemma for `parityPassAux` on `[]`. -/
@[simp]
theorem parityPassAux_nil {n : ℕ} (parent : Fin n → Option (Fin n)) (par : Fin n → Bool)
    (acc : List (Fin n × Fin n)) :
    parityPassAux parent [] par acc = acc := by rfl

/-- Equation lemma for `parityPassAux` on `v :: rest`. -/
theorem parityPassAux_cons {n : ℕ} (parent : Fin n → Option (Fin n)) (v : Fin n)
    (rest : List (Fin n)) (par : Fin n → Bool) (acc : List (Fin n × Fin n)) :
    parityPassAux parent (v :: rest) par acc =
      if par v then
        match parent v with
        | some p =>
          parityPassAux parent rest (Function.update par p (!par p)) ((v, p) :: acc)
        | none =>
          parityPassAux parent rest par acc
      else
        parityPassAux parent rest par acc := by rfl

/-- Evaluation of `forestLemmaEdges`. -/
theorem forestLemmaEdges_eq {n : ℕ} (G : AdjArrayGraph n) :
    forestLemmaEdges G =
      parityPassAux (dfsExec G).parent (dfsPost G) (fun v ↦ decide (Odd (G.degree v))) [] := by rfl

/-- The first endpoints of `forestLemmaEdges G` are pairwise distinct (`Nodup`), enabling `O(1)`
parent-array lookup during weighted forest splitting in Section 3.3. -/
theorem forestLemmaEdges_nodup_fst {n : ℕ} (G : AdjArrayGraph n) :
    ((forestLemmaEdges G).map Prod.fst).Nodup := by
  have haux : ∀ (parent : Fin n → Option (Fin n)) (rem : List (Fin n)) (par : Fin n → Bool)
      (acc : List (Fin n × Fin n)),
      rem.Nodup → (acc.map Prod.fst).Nodup → (∀ x ∈ acc.map Prod.fst, x ∉ rem) →
      ((parityPassAux parent rem par acc).map Prod.fst).Nodup := by
    intro parent rem
    induction rem with
    | nil => intro _ acc _ hnd _; exact hnd
    | cons v rest ih =>
      intro par acc hndR hndA hdisj
      rw [List.nodup_cons] at hndR
      rw [parityPassAux_cons]
      split_ifs
      · cases parent v with
        | none =>
          exact ih par acc hndR.2 hndA fun x hx hxR ↦ hdisj x hx (List.mem_cons_of_mem v hxR)
        | some p =>
          have hvNot : v ∉ acc.map Prod.fst := fun hm ↦ hdisj v hm List.mem_cons_self
          refine ih (Function.update par p (!par p)) ((v, p) :: acc) hndR.2
            (by rw [List.map_cons]; exact List.nodup_cons.mpr ⟨hvNot, hndA⟩) fun x hx hxR ↦ ?_
          rw [List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | hxA
          · exact hndR.1 hxR
          · exact hdisj x hxA (List.mem_cons_of_mem v hxR)
      · exact ih par acc hndR.2 hndA fun x hx hxR ↦ hdisj x hx (List.mem_cons_of_mem v hxR)
  exact haux (dfsExec G).parent (dfsPost G) _ [] (dfsExec_spec G).2.1 List.nodup_nil
    fun _ h ↦ (List.not_mem_nil h).elim

end PostorderParity

end Papers.arxiv_2608_19081
