module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjan Dutta, Anish Chakrabarty, Swagatam
   Das, "Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity",
   arXiv:2608.11716, https://arxiv.org/abs/2608.11716. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2608_11716.TreesAndPaths

import Mathlib.Tactic.Linarith

/-!
# Path-to-Tree Reconstruction (Algorithm 1)

This module formalizes Algorithm 1 (`algo:pathtotree`) and its correctness proof from
*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`,
`main.tex:500-520`, `696-698`):

## Main definitions

* `Papers.arxiv_2608_11716.PathToTreeState`, `pathToTreeStep`, `pathToTreeRun`, `pathToTreeAdj`:
  Algorithm 1 (`algo:pathtotree`), reconstructing the adjacency matrix of `ψ(w)` from a Dyck word
  `w` in `2(m - 1)` steps.
* `Papers.arxiv_2608_11716.dyckTreeGraph`: the simple graph on `Fin (w.semilength + 1)` defined
  by `pathToTreeAdj w`.
* `Papers.arxiv_2608_11716.adjToOrderedTree`: ordered-tree reconstruction from a DFS-preorder
  adjacency matrix.

## Main results

* `Papers.arxiv_2608_11716.pathToTreeRun_stackInv`,
  `Papers.arxiv_2608_11716.pathToTreeRun_D_unique_parent`,
  `Papers.arxiv_2608_11716.pathToTreeRun_creation_unique`: step-by-step invariants of
  Algorithm 1 (including unique parent lookup on `D` steps and earliest-creation-token parent
  retrieval used in `thm:cotpathtotree`).
* `Papers.arxiv_2608_11716.dyckTreeGraph_isTree`: `dyckTreeGraph w` is a tree.
* `Papers.arxiv_2608_11716.adjToOrderedTree_pathToTreeAdj` and
  `Papers.arxiv_2608_11716.pathToTreeAdj_injective`: Algorithm 1 reconstructs the exact ordered
  tree `ψ(w) = dyckToTree w`, and `w ↦ pathToTreeAdj w` is injective on Dyck words of fixed length.
-/

public section

namespace Papers.arxiv_2608_11716

/-- State `(A_w, nl, i)` of Algorithm 1 (`algo:pathtotree`, `main.tex:500-520`) on an `m`-node
tree. -/
@[ext]
structure PathToTreeState (m : ℕ) where
  /-- Current symmetric `0/1` adjacency matrix `A_w`. -/
  adj : Matrix (Fin m) (Fin m) ℕ
  /-- Highest vertex label allocated so far (`nl`). -/
  nl : ℕ
  /-- Current vertex pointer (`i`). -/
  cur : ℕ

/-- Initial state of Algorithm 1: zero adjacency matrix, `nl = 0`, `i = 0`. -/
def pathToTreeInit (m : ℕ) : PathToTreeState m where
  adj := 0
  nl := 0
  cur := 0

theorem pathToTreeInit_adj (m : ℕ) : (pathToTreeInit m).adj = 0 := by rfl
theorem pathToTreeInit_nl (m : ℕ) : (pathToTreeInit m).nl = 0 := by rfl
theorem pathToTreeInit_cur (m : ℕ) : (pathToTreeInit m).cur = 0 := by rfl

/-- Insert the undirected edge `{u, v}` into `A` when `u, v < m`. -/
def addSymmEdge {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (u v : ℕ) : Matrix (Fin m) (Fin m) ℕ :=
  fun a b ↦ if (a.val = u ∧ b.val = v) ∨ (a.val = v ∧ b.val = u) then 1 else A a b

theorem addSymmEdge_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (u v : ℕ) (a b : Fin m) :
    addSymmEdge A u v a b =
      if (a.val = u ∧ b.val = v) ∨ (a.val = v ∧ b.val = u) then 1 else A a b := by
  rfl

/-- Search for `j < i` with `A[j, i] = 1` (line 9 of Algorithm 1). -/
def findParentInAdj {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (i : ℕ) : ℕ :=
  ((List.range i).find? fun j ↦
    if hj : j < m then
      if hi : i < m then decide (A ⟨j, hj⟩ ⟨i, hi⟩ = 1) else false
    else false).getD 0

theorem findParentInAdj_eq_of_unique {m : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} {i p : ℕ}
    (hi : i < m) (hp : p < i)
    (huniq : ∀ j : Fin m, j.val < i → (A j ⟨i, hi⟩ = 1 ↔ j.val = p)) :
    findParentInAdj A i = p := by
  unfold findParentInAdj
  set f : ℕ → Bool := fun j ↦
    if hj : j < m then
      if hi' : i < m then decide (A ⟨j, hj⟩ ⟨i, hi'⟩ = 1) else false
    else false
  have hmem : p ∈ List.range i := List.mem_range.mpr hp
  have hfp : f p = true := by
    have hpm : p < m := lt_trans hp hi
    simp only [f, hpm, hi, ↓reduceDIte, decide_eq_true_eq]
    exact (huniq ⟨p, hpm⟩ hp).mpr rfl
  cases hfind : (List.range i).find? f with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hfind p hmem
      simp [hfp] at this
  | some q =>
      have hqmem : q ∈ List.range i := List.mem_of_find?_eq_some hfind
      have hqlt : q < i := List.mem_range.mp hqmem
      have hfq : f q = true := List.find?_some hfind
      have hqm : q < m := lt_trans hqlt hi
      simp only [f, hqm, hi, ↓reduceDIte, decide_eq_true_eq] at hfq
      have hqp : q = p := (huniq ⟨q, hqm⟩ hqlt).mp hfq
      simp [hqp]

/-- One iteration of Algorithm 1 (`algo:pathtotree`) on a single Dyck step `c`. -/
def pathToTreeStep {m : ℕ} (st : PathToTreeState m) (c : DyckStep) : PathToTreeState m :=
  match c with
  | .U =>
      let nl' := st.nl + 1
      { adj := addSymmEdge st.adj st.cur nl'
        nl := nl'
        cur := nl' }
  | .D =>
      { adj := st.adj
        nl := st.nl
        cur := findParentInAdj st.adj st.cur }

theorem pathToTreeStep_U {m : ℕ} (st : PathToTreeState m) :
    pathToTreeStep st .U =
      { adj := addSymmEdge st.adj st.cur (st.nl + 1)
        nl := st.nl + 1
        cur := st.nl + 1 } := by
  rfl

theorem pathToTreeStep_D {m : ℕ} (st : PathToTreeState m) :
    pathToTreeStep st .D =
      { adj := st.adj
        nl := st.nl
        cur := findParentInAdj st.adj st.cur } := by
  rfl

/-- State of Algorithm 1 after processing the first `t` steps of `w`. -/
def pathToTreeRun (w : DyckWord) (t : ℕ) : PathToTreeState (w.semilength + 1) :=
  (w.toList.take t).foldl pathToTreeStep (pathToTreeInit (w.semilength + 1))

theorem pathToTreeRun_zero (w : DyckWord) :
    pathToTreeRun w 0 = pathToTreeInit (w.semilength + 1) := by
  simp [pathToTreeRun]

theorem pathToTreeRun_succ (w : DyckWord) {t : ℕ} (ht : t < w.toList.length) :
    pathToTreeRun w (t + 1) = pathToTreeStep (pathToTreeRun w t) w.toList[t] := by
  unfold pathToTreeRun
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Final adjacency matrix returned by Algorithm 1 on a Dyck word `w`. -/
def pathToTreeAdj (w : DyckWord) :
    Matrix (Fin (w.semilength + 1)) (Fin (w.semilength + 1)) ℕ :=
  (pathToTreeRun w w.toList.length).adj

theorem pathToTreeAdj_eq (w : DyckWord) :
    pathToTreeAdj w = (pathToTreeRun w w.toList.length).adj := by
  rfl

/-- Stack invariant capturing Algorithm 1's execution on prefixes of a Dyck word. -/
structure PathToTreeStackInv (m : ℕ) (st : PathToTreeState m) (stk : List ℕ) : Prop where
  /-- Allocated count stays below `m`. -/
  nl_lt : st.nl < m
  /-- Active ancestor stack is nonempty. -/
  stk_ne : stk ≠ []
  /-- Stack top is the current pointer `st.cur`. -/
  stk_head : stk.head? = some st.cur
  /-- Stack bottom is the root `0`. -/
  stk_last : stk.getLast? = some 0
  /-- Stack entries strictly decrease from current node to root. -/
  stk_dec : stk.IsChain (· > ·)
  /-- All stack entries are at most `st.nl`. -/
  stk_le : ∀ x ∈ stk, x ≤ st.nl
  /-- Adjacency entries are `0` or `1`. -/
  adj_01 : ∀ u v : Fin m, st.adj u v = 0 ∨ st.adj u v = 1
  /-- Adjacency matrix is symmetric. -/
  adj_symm : ∀ u v : Fin m, st.adj u v = st.adj v u
  /-- Adjacency matrix has zero diagonal. -/
  adj_diag : ∀ u : Fin m, st.adj u u = 0
  /-- Every present edge connects allocated vertices `≤ st.nl`. -/
  adj_bound : ∀ u v : Fin m, st.adj u v = 1 → u.val ≤ st.nl ∧ v.val ≤ st.nl
  /-- Every allocated non-root vertex has a unique smaller neighbor (its parent). -/
  unique_parent : ∀ v : Fin m, 1 ≤ v.val → v.val ≤ st.nl →
    ∃! j : Fin m, j.val < v.val ∧ st.adj j v = 1
  /-- Consecutive stack entries are adjacent in `st.adj`. -/
  stk_edges :
    stk.IsChain (fun a b ↦ ∃ (ha : a < m) (hb : b < m), st.adj ⟨b, hb⟩ ⟨a, ha⟩ = 1)

theorem PathToTreeStackInv.cur_le_nl {m : ℕ} {st : PathToTreeState m} {stk : List ℕ}
    (h : PathToTreeStackInv m st stk) : st.cur ≤ st.nl :=
  h.stk_le st.cur (List.mem_of_head? h.stk_head)

theorem PathToTreeStackInv.cur_lt {m : ℕ} {st : PathToTreeState m} {stk : List ℕ}
    (h : PathToTreeStackInv m st stk) : st.cur < m :=
  lt_of_le_of_lt h.cur_le_nl h.nl_lt

theorem pathToTreeInit_stackInv {m : ℕ} (hm : 0 < m) :
    PathToTreeStackInv m (pathToTreeInit m) [0] where
  nl_lt := hm
  stk_ne := by simp
  stk_head := rfl
  stk_last := rfl
  stk_dec := by simp
  stk_le := fun x hx ↦ by simp at hx; omega
  adj_01 := fun _ _ ↦ Or.inl rfl
  adj_symm := fun _ _ ↦ rfl
  adj_diag := fun _ ↦ rfl
  adj_bound := fun _ _ h ↦ by simp [pathToTreeInit] at h
  unique_parent := fun _ h1 h2 ↦ by simp [pathToTreeInit] at h2; omega
  stk_edges := by simp

theorem pathToTreeStep_U_stackInv {m : ℕ} {st : PathToTreeState m} {stk : List ℕ}
    (hinv : PathToTreeStackInv m st stk) (hnl : st.nl + 1 < m) :
    PathToTreeStackInv m (pathToTreeStep st .U) ((st.nl + 1) :: stk) := by
  have hcur_le : st.cur ≤ st.nl := hinv.cur_le_nl
  have hcur_lt : st.cur < m := hinv.cur_lt
  refine ⟨hnl, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases stk with
    | nil => exact (hinv.stk_ne rfl).elim
    | cons a rest => simpa using hinv.stk_last
  · cases stk with
    | nil => exact (hinv.stk_ne rfl).elim
    | cons a rest =>
        have ha : a = st.cur := Option.some.inj hinv.stk_head
        subst ha
        exact List.isChain_cons_cons.mpr ⟨by omega, hinv.stk_dec⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (hinv.stk_le x hx).trans (Nat.le_succ _)
  · intro u v
    simp only [pathToTreeStep_U, addSymmEdge_apply]
    split_ifs
    · right; rfl
    · exact hinv.adj_01 u v
  · intro u v
    simp only [pathToTreeStep_U, addSymmEdge_apply]
    by_cases hcond : (u.val = st.cur ∧ v.val = st.nl + 1) ∨ (u.val = st.nl + 1 ∧ v.val = st.cur)
    · have hcond' : (v.val = st.cur ∧ u.val = st.nl + 1) ∨ (v.val = st.nl + 1 ∧ u.val = st.cur) :=
        by tauto
      simp [hcond, hcond']
    · have hcond' : ¬ ((v.val = st.cur ∧ u.val = st.nl + 1) ∨
          (v.val = st.nl + 1 ∧ u.val = st.cur)) := by tauto
      simp [hcond, hcond', hinv.adj_symm u v]
  · intro u
    simp only [pathToTreeStep_U, addSymmEdge_apply]
    have hfalse : ¬ ((u.val = st.cur ∧ u.val = st.nl + 1) ∨
        (u.val = st.nl + 1 ∧ u.val = st.cur)) := by omega
    simp [hfalse, hinv.adj_diag u]
  · intro u v huv
    simp only [pathToTreeStep_U, addSymmEdge_apply] at huv ⊢
    split_ifs at huv with hcond
    · rcases hcond with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
    · have := hinv.adj_bound u v huv
      omega
  · intro v hv1 hvle
    simp only [pathToTreeStep_U] at hvle ⊢
    by_cases hveq : v.val = st.nl + 1
    · refine ⟨⟨st.cur, hcur_lt⟩, ⟨by dsimp only; omega, ?_⟩, ?_⟩
      · simp [addSymmEdge_apply, hveq]
      · intro j ⟨hjlt, hjadj⟩
        simp only [addSymmEdge_apply] at hjadj
        split_ifs at hjadj with hcond
        · rcases hcond with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Fin.ext h1
          · omega
        · have := hinv.adj_bound j v hjadj
          omega
    · have hvold : v.val ≤ st.nl := by omega
      obtain ⟨p, ⟨hplt, hpadj⟩, hpuniq⟩ := hinv.unique_parent v hv1 hvold
      refine ⟨p, ⟨hplt, ?_⟩, ?_⟩
      · simp only [addSymmEdge_apply]
        have hno : ¬ ((p.val = st.cur ∧ v.val = st.nl + 1) ∨
            (p.val = st.nl + 1 ∧ v.val = st.cur)) := by omega
        simp [hno, hpadj]
      · intro j ⟨hjlt, hjadj⟩
        simp only [addSymmEdge_apply] at hjadj
        have hno : ¬ ((j.val = st.cur ∧ v.val = st.nl + 1) ∨
            (j.val = st.nl + 1 ∧ v.val = st.cur)) := by omega
        simp only [hno, ↓reduceIte] at hjadj
        exact hpuniq j ⟨hjlt, hjadj⟩
  · cases stk with
    | nil => exact (hinv.stk_ne rfl).elim
    | cons a rest =>
        have ha : a = st.cur := Option.some.inj hinv.stk_head
        subst ha
        refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
        · refine ⟨hnl, hcur_lt, ?_⟩
          simp [pathToTreeStep_U, addSymmEdge_apply]
        · refine hinv.stk_edges.imp fun x y hxy ↦ ?_
          rcases hxy with ⟨hx, hy, hadj⟩
          refine ⟨hx, hy, ?_⟩
          simp only [pathToTreeStep_U, addSymmEdge_apply]
          split_ifs
          · rfl
          · exact hadj

theorem pathToTreeStep_D_stackInv {m : ℕ} {st : PathToTreeState m} {a b : ℕ} {rest : List ℕ}
    (hinv : PathToTreeStackInv m st (a :: b :: rest)) :
    PathToTreeStackInv m (pathToTreeStep st .D) (b :: rest) ∧
    (pathToTreeStep st .D).cur = b ∧
    0 < st.cur ∧
    ∃! j : Fin m, j.val < st.cur ∧ st.adj j ⟨st.cur, hinv.cur_lt⟩ = 1 := by
  have ha : a = st.cur := Option.some.inj hinv.stk_head
  subst ha
  have hab : b < st.cur := (List.isChain_cons_cons.mp hinv.stk_dec).1
  have hdec' : (b :: rest).IsChain (· > ·) := (List.isChain_cons_cons.mp hinv.stk_dec).2
  have hedge_ab : ∃ (ha : st.cur < m) (hb : b < m), st.adj ⟨b, hb⟩ ⟨st.cur, ha⟩ = 1 :=
    (List.isChain_cons_cons.mp hinv.stk_edges).1
  have hedge' : (b :: rest).IsChain
      (fun x y ↦ ∃ (hx : x < m) (hy : y < m), st.adj ⟨y, hy⟩ ⟨x, hx⟩ = 1) :=
    (List.isChain_cons_cons.mp hinv.stk_edges).2
  rcases hedge_ab with ⟨hcur_lt, hb_lt, hbadj⟩
  have hcur_le : st.cur ≤ st.nl := hinv.cur_le_nl
  have hcur_pos : 1 ≤ st.cur := by omega
  obtain ⟨p, ⟨hplt, hpadj⟩, hpuniq⟩ := hinv.unique_parent ⟨st.cur, hcur_lt⟩ hcur_pos hcur_le
  have hbp : (⟨b, hb_lt⟩ : Fin m) = p := hpuniq ⟨b, hb_lt⟩ ⟨hab, hbadj⟩
  have hpeq : p.val = b := congrArg Fin.val hbp.symm
  have hfind : findParentInAdj st.adj st.cur = b := by
    refine findParentInAdj_eq_of_unique hcur_lt hab fun j hjlt ↦ ?_
    constructor
    · intro hjadj
      have hjp := hpuniq j ⟨hjlt, hjadj⟩
      exact (congrArg Fin.val hjp).trans hpeq
    · intro hjb
      have : j = ⟨b, hb_lt⟩ := Fin.ext hjb
      subst this
      exact hbadj
  have hcur' : (pathToTreeStep st .D).cur = b := by
    simp [pathToTreeStep_D, hfind]
  refine ⟨?_, hcur', by omega, p, ⟨hplt, hpadj⟩, hpuniq⟩
  refine ⟨hinv.nl_lt, by simp, ?_, ?_, hdec', ?_, hinv.adj_01, hinv.adj_symm, hinv.adj_diag,
    hinv.adj_bound, hinv.unique_parent, hedge'⟩
  · simp [hcur']
  · simpa using hinv.stk_last
  · intro x hx
    exact hinv.stk_le x (List.mem_cons_of_mem _ hx)

theorem pathToTreeRun_stackInv (w : DyckWord) :
    ∀ {t : ℕ}, t ≤ w.toList.length →
      ∃ stk : List ℕ,
        PathToTreeStackInv (w.semilength + 1) (pathToTreeRun w t) stk ∧
        stk.length = dyckOrdinate w t + 1 ∧
        (pathToTreeRun w t).nl = (w.toList.take t).count .U := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨[0], pathToTreeInit_stackInv (Nat.succ_pos _), by simp, ?_⟩
      simp [pathToTreeRun_zero, pathToTreeInit_nl]
  | succ t ih =>
      intro ht
      obtain ⟨stk, hinv, hlen, hnl⟩ := ih (Nat.le_of_succ_le ht)
      have htlt : t < w.toList.length := Nat.lt_of_succ_le ht
      rw [pathToTreeRun_succ w htlt]
      cases hstep : w.toList[t] with
      | U =>
          have hcnt_succ : (w.toList.take (t + 1)).count .U = (w.toList.take t).count .U + 1 := by
            rw [List.take_succ_eq_append_getElem htlt, hstep, List.count_append,
              List.count_singleton_self]
          have hcnt_le : (w.toList.take (t + 1)).count .U ≤ w.semilength := by
            have hsub : (w.toList.take (t + 1)).Sublist w.toList := List.take_sublist _ _
            have := hsub.count_le .U
            have hU := dyckWord_count_U_eq_semilength w
            omega
          have hnl_lt : (pathToTreeRun w t).nl + 1 < w.semilength + 1 := by omega
          have hord := dyckOrdinate_succ_U htlt hstep
          refine ⟨((pathToTreeRun w t).nl + 1) :: stk,
            pathToTreeStep_U_stackInv hinv hnl_lt, ?_, ?_⟩
          · simp [hlen, hord]
          · simp [pathToTreeStep_U, hnl, hcnt_succ]
      | D =>
          have hord := dyckOrdinate_succ_D htlt hstep
          have hge2 : 2 ≤ stk.length := by omega
          cases stk with
          | nil => simp at hge2
          | cons a rest =>
              cases rest with
              | nil => simp at hge2
              | cons b rest' =>
                  obtain ⟨hinv', _, _, _⟩ := pathToTreeStep_D_stackInv hinv
                  have hcnt_succ :
                      (w.toList.take (t + 1)).count .U = (w.toList.take t).count .U := by
                    rw [List.take_succ_eq_append_getElem htlt, hstep, List.count_append,
                      List.count_singleton]
                    simp
                  refine ⟨b :: rest', hinv', ?_, ?_⟩
                  · simp only [List.length_cons] at hlen ⊢
                    omega
                  · simp [pathToTreeStep_D, hnl, hcnt_succ]

theorem pathToTreeRun_nl_lt (w : DyckWord) {t : ℕ} (ht : t ≤ w.toList.length) :
    (pathToTreeRun w t).nl < w.semilength + 1 :=
  (pathToTreeRun_stackInv w ht).choose_spec.1.nl_lt

theorem pathToTreeRun_cur_le_nl (w : DyckWord) {t : ℕ} (ht : t ≤ w.toList.length) :
    (pathToTreeRun w t).cur ≤ (pathToTreeRun w t).nl :=
  (pathToTreeRun_stackInv w ht).choose_spec.1.cur_le_nl

theorem pathToTreeRun_cur_lt (w : DyckWord) {t : ℕ} (ht : t ≤ w.toList.length) :
    (pathToTreeRun w t).cur < w.semilength + 1 :=
  (pathToTreeRun_stackInv w ht).choose_spec.1.cur_lt

theorem pathToTreeRun_nl_mono (w : DyckWord) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ w.toList.length) :
    (pathToTreeRun w s).nl ≤ (pathToTreeRun w t).nl := by
  obtain ⟨_, _, _, hs⟩ := pathToTreeRun_stackInv w (le_trans hst ht)
  obtain ⟨_, _, _, ht'⟩ := pathToTreeRun_stackInv w ht
  rw [hs, ht']
  exact (List.take_sublist_take_left hst).count_le DyckStep.U

theorem pathToTreeRun_adj_mono (w : DyckWord) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ w.toList.length)
    {u v : Fin (w.semilength + 1)} (hu : u.val ≤ (pathToTreeRun w s).nl)
    (hv : v.val ≤ (pathToTreeRun w s).nl) :
    (pathToTreeRun w t).adj u v = (pathToTreeRun w s).adj u v := by
  induction t with
  | zero =>
      have : s = 0 := by omega
      subst this; rfl
  | succ t ih =>
      by_cases hst' : s ≤ t
      · have htlt : t < w.toList.length := Nat.lt_of_succ_le ht
        have hnl_le : (pathToTreeRun w s).nl ≤ (pathToTreeRun w t).nl :=
          pathToTreeRun_nl_mono w hst' (Nat.le_of_succ_le ht)
        rw [pathToTreeRun_succ w htlt]
        cases w.toList[t] with
        | U =>
            simp only [pathToTreeStep_U, addSymmEdge_apply]
            have hno : ¬ ((u.val = (pathToTreeRun w t).cur ∧
                v.val = (pathToTreeRun w t).nl + 1) ∨
                (u.val = (pathToTreeRun w t).nl + 1 ∧
                v.val = (pathToTreeRun w t).cur)) := by omega
            rw [ite_eq_right hno]
            exact ih hst' (Nat.le_of_succ_le ht)
        | D =>
            simp only [pathToTreeStep_D]
            exact ih hst' (Nat.le_of_succ_le ht)
      · have : s = t + 1 := by omega
        subst this; rfl

theorem pathToTreeRun_cur_eq_zero_iff (w : DyckWord) {t : ℕ} (ht : t ≤ w.toList.length) :
    (pathToTreeRun w t).cur = 0 ↔ dyckOrdinate w t = 0 := by
  obtain ⟨stk, hinv, hlen, _⟩ := pathToTreeRun_stackInv w ht
  cases stk with
  | nil => exact (hinv.stk_ne rfl).elim
  | cons a rest =>
      have ha : a = (pathToTreeRun w t).cur := Option.some.inj hinv.stk_head
      subst ha
      cases rest with
      | nil =>
          have hlast := hinv.stk_last
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          simp only [List.length_singleton] at hlen
          omega
      | cons b rest' =>
          have hab : b < (pathToTreeRun w t).cur := (List.isChain_cons_cons.mp hinv.stk_dec).1
          simp only [List.length_cons] at hlen
          omega

/-- Implicit invariants of Algorithm 1 (`main.tex:697`): at every `D` step `w[t] = D`,
the current vertex is nonzero (`cur > 0`) and admits a unique smaller neighbor `j < cur` in
`A_w`, which `findParentInAdj` returns. -/
theorem pathToTreeRun_D_unique_parent (w : DyckWord) {t : ℕ} (ht : t < w.toList.length)
    (hD : w.toList[t] = .D) :
    0 < (pathToTreeRun w t).cur ∧
    ∃! j : Fin (w.semilength + 1),
      j.val < (pathToTreeRun w t).cur ∧
      (pathToTreeRun w t).adj j ⟨(pathToTreeRun w t).cur,
        pathToTreeRun_cur_lt w (Nat.le_of_lt ht)⟩ = 1 := by
  obtain ⟨stk, hinv, hlen, _⟩ := pathToTreeRun_stackInv w (Nat.le_of_lt ht)
  have hord := dyckOrdinate_succ_D ht hD
  have hge2 : 2 ≤ stk.length := by omega
  cases stk with
  | nil => simp at hge2
  | cons a rest =>
      cases rest with
      | nil => simp at hge2
      | cons b rest' =>
          obtain ⟨_, _, hpos, huniq⟩ := pathToTreeStep_D_stackInv hinv
          exact ⟨hpos, huniq⟩

/-- Creation-step uniqueness invariant used by `thm:cotpathtotree`: for every vertex
`1 ≤ v ≤ nl_t` created by step `t`, there is a unique earliest step `k + 1 ≤ t` at which `cur = v`
(the `U` step `k` that allocated `v`), and its parent `(pathToTreeRun w k).cur` is the unique
smaller neighbor of `v` in `(pathToTreeRun w t).adj`. -/
theorem pathToTreeRun_creation_unique (w : DyckWord) :
    ∀ {t : ℕ}, t ≤ w.toList.length →
      ∀ v : Fin (w.semilength + 1), 1 ≤ v.val → v.val ≤ (pathToTreeRun w t).nl →
        ∃ k : ℕ, k < t ∧
          w.toList[k]? = some .U ∧
          (pathToTreeRun w (k + 1)).cur = v.val ∧
          (∀ s ≤ k, (pathToTreeRun w s).cur < v.val) ∧
          (∀ j : Fin (w.semilength + 1), j.val < v.val →
            ((pathToTreeRun w t).adj j v = 1 ↔ j.val = (pathToTreeRun w k).cur)) := by
  intro t
  induction t with
  | zero =>
      intro _ v hv1 hvle
      rw [pathToTreeRun_zero, pathToTreeInit_nl] at hvle
      omega
  | succ t ih =>
      intro ht v hv1 hvle
      have htlt : t < w.toList.length := Nat.lt_of_succ_le ht
      rw [pathToTreeRun_succ w htlt] at hvle ⊢
      cases hstep : w.toList[t] with
      | U =>
          rw [hstep, pathToTreeStep_U] at hvle
          rw [pathToTreeStep_U]
          dsimp only at hvle ⊢
          by_cases hveq : v.val = (pathToTreeRun w t).nl + 1
          · refine ⟨t, Nat.lt_succ_self t, ?_, ?_, ?_, ?_⟩
            · rw [List.getElem?_eq_getElem htlt, hstep]
            · rw [pathToTreeRun_succ w htlt, hstep, pathToTreeStep_U]
              exact hveq.symm
            · intro s hs
              have hcur_le := pathToTreeRun_cur_le_nl w (le_trans hs (Nat.le_of_lt htlt))
              have hnl_le := pathToTreeRun_nl_mono w hs (Nat.le_of_lt htlt)
              omega
            · intro j hjlt
              simp only [addSymmEdge_apply]
              have hbound := (pathToTreeRun_stackInv w (Nat.le_of_lt htlt)).choose_spec.1.adj_bound
              constructor
              · intro hjadj
                split_ifs at hjadj with hcond
                · rcases hcond with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact h1
                  · omega
                · have := hbound j v hjadj
                  omega
              · intro hjeq
                have hcond : (j.val = (pathToTreeRun w t).cur ∧
                    v.val = (pathToTreeRun w t).nl + 1) ∨
                    (j.val = (pathToTreeRun w t).nl + 1 ∧
                    v.val = (pathToTreeRun w t).cur) := Or.inl ⟨hjeq, hveq⟩
                simp [hcond]
          · have hvold : v.val ≤ (pathToTreeRun w t).nl := by omega
            obtain ⟨k, hkt, hU, hcur, hlt, hadj⟩ := ih (Nat.le_of_lt htlt) v hv1 hvold
            refine ⟨k, Nat.lt_succ_of_lt hkt, hU, hcur, hlt, ?_⟩
            intro j hjlt
            simp only [addSymmEdge_apply]
            have hno : ¬ ((j.val = (pathToTreeRun w t).cur ∧
                v.val = (pathToTreeRun w t).nl + 1) ∨
                (j.val = (pathToTreeRun w t).nl + 1 ∧
                v.val = (pathToTreeRun w t).cur)) := by omega
            simp only [hno, ↓reduceIte]
            exact hadj j hjlt
      | D =>
          rw [hstep, pathToTreeStep_D] at hvle
          rw [pathToTreeStep_D]
          dsimp only at hvle ⊢
          obtain ⟨k, hkt, hU, hcur, hlt, hadj⟩ := ih (Nat.le_of_lt htlt) v hv1 hvle
          exact ⟨k, Nat.lt_succ_of_lt hkt, hU, hcur, hlt, hadj⟩

theorem pathToTreeRun_final (w : DyckWord) :
    (pathToTreeRun w w.toList.length).nl = w.semilength ∧
    (pathToTreeRun w w.toList.length).cur = 0 ∧
    (∀ u v : Fin (w.semilength + 1), pathToTreeAdj w u v = pathToTreeAdj w v u) ∧
    (∀ u : Fin (w.semilength + 1), pathToTreeAdj w u u = 0) ∧
    (∀ v : Fin (w.semilength + 1), 0 < v.val →
      ∃! j : Fin (w.semilength + 1), j.val < v.val ∧ pathToTreeAdj w j v = 1) := by
  obtain ⟨stk, hinv, _, hnl⟩ := pathToTreeRun_stackInv w le_rfl
  have hnl_eq : (pathToTreeRun w w.toList.length).nl = w.semilength := by
    rw [hnl, List.take_length, dyckWord_count_U_eq_semilength]
  have hcur_eq : (pathToTreeRun w w.toList.length).cur = 0 :=
    (pathToTreeRun_cur_eq_zero_iff w le_rfl).mpr (dyckOrdinate_length w)
  refine ⟨hnl_eq, hcur_eq, hinv.adj_symm, hinv.adj_diag, ?_⟩
  intro v hv
  exact hinv.unique_parent v hv (by omega)

/-- The simple graph `ψ(w)` on `Fin (w.semilength + 1)` defined by `pathToTreeAdj w`. -/
def dyckTreeGraph (w : DyckWord) : SimpleGraph (Fin (w.semilength + 1)) where
  Adj u v := pathToTreeAdj w u v = 1
  symm := ⟨fun u v h ↦ by rw [← (pathToTreeRun_final w).2.2.1 u v]; exact h⟩
  loopless := ⟨fun u h ↦ by have := (pathToTreeRun_final w).2.2.2.1 u; omega⟩

/-- Any simple graph on `Fin m` (`m > 0`) in which every positive vertex has a unique smaller
neighbor is a tree. -/
theorem isTree_of_unique_smaller_neighbor {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m))
    (huniq : ∀ v : Fin m, 0 < v.val → ∃! j : Fin m, j.val < v.val ∧ G.Adj j v) :
    G.IsTree := by
  have hreach0 : ∀ v : Fin m, G.Reachable ⟨0, hm⟩ v := by
    intro v
    rcases v with ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact SimpleGraph.Reachable.refl _
        · obtain ⟨j, ⟨hjlt, hjadj⟩, _⟩ := huniq ⟨k, hk⟩ (Nat.pos_of_ne_zero hk0)
          exact (ih j.val hjlt j.isLt).trans hjadj.reachable
  have hconn : G.Connected := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
  let Gpref (k : ℕ) : SimpleGraph (Fin m) :=
    { Adj := fun u v ↦ G.Adj u v ∧ u.val < k ∧ v.val < k
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  have hacyc_pref : ∀ k ≤ m, (Gpref k).IsAcyclic := by
    intro k
    induction k with
    | zero =>
        intro _
        have hbot : Gpref 0 = ⊥ := by ext u v; simp [Gpref]
        rw [hbot]
        exact SimpleGraph.isAcyclic_bot
    | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0
          have hbot : Gpref 1 = ⊥ := by
            ext u v
            simp only [Gpref, SimpleGraph.bot_adj, iff_false, not_and]
            intro hadj hu hv
            have huv : u = v := Fin.ext (by omega)
            exact hadj.ne huv
          rw [hbot]
          exact SimpleGraph.isAcyclic_bot
        · have hklt : k < m := Nat.lt_of_succ_le hk
          obtain ⟨p, ⟨hplt, hpadj⟩, hpuniq⟩ := huniq ⟨k, hklt⟩ (Nat.pos_of_ne_zero hk0)
          have hplt' : p.val < k := hplt
          have hpne : p ≠ ⟨k, hklt⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hsup : Gpref (k + 1) = Gpref k ⊔ SimpleGraph.edge p ⟨k, hklt⟩ := by
            ext u v
            simp only [Gpref, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
            constructor
            · rintro ⟨hadj, hu, hv⟩
              by_cases hu' : u.val < k
              · by_cases hv' : v.val < k
                · exact Or.inl ⟨hadj, hu', hv'⟩
                · have hveq : v = ⟨k, hklt⟩ := Fin.ext (by dsimp only; omega)
                  subst hveq
                  have hup : u = p := hpuniq u ⟨hu', hadj⟩
                  subst hup
                  exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hpne⟩
              · have hueq : u = ⟨k, hklt⟩ := Fin.ext (by dsimp only; omega)
                subst hueq
                have hv' : v.val < k := by
                  have hne := hadj.ne
                  have : v.val ≠ k := fun h ↦ hne (Fin.ext h.symm)
                  omega
                have hvp : v = p := hpuniq v ⟨hv', hadj.symm⟩
                subst hvp
                exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hpne.symm⟩
            · rintro (⟨hadj, hu, hv⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
              · exact ⟨hadj, by omega, by omega⟩
              · exact ⟨hpadj, by omega, by dsimp only; omega⟩
              · exact ⟨hpadj.symm, by dsimp only; omega, by omega⟩
          have hnreach : ¬ (Gpref k).Reachable p ⟨k, hklt⟩ := by
            intro hreach
            obtain ⟨walk⟩ := hreach
            have hrev := walk.reverse
            cases hrev with
            | nil => exact hpne rfl
            | @cons _ w _ hadj _ =>
                exact (Nat.lt_irrefl k) hadj.2.1
          rw [hsup]
          exact (ih (Nat.le_of_succ_le hk)).sup_edge_of_not_reachable hnreach
  have hGm : Gpref m = G := by
    ext u v
    simp [Gpref, u.isLt, v.isLt]
  refine ⟨hconn, ?_⟩
  rw [← hGm]
  exact hacyc_pref m le_rfl

/-- Correctness of Algorithm 1 (tree property): for every Dyck word `w`, `dyckTreeGraph w` is a
tree (`SimpleGraph.IsTree`). -/
theorem dyckTreeGraph_isTree (w : DyckWord) : (dyckTreeGraph w).IsTree :=
  isTree_of_unique_smaller_neighbor (Nat.succ_pos _) (dyckTreeGraph w)
    (pathToTreeRun_final w).2.2.2.2

/-- Reconstruct an ordered tree from a DFS-preorder adjacency matrix `A` starting at vertex `u`
with recursion budget `fuel`. -/
def adjToOrderedTree {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (u : ℕ) : ℕ → OrderedTree
  | 0 => OrderedTree.node []
  | fuel + 1 =>
      let children := (List.range m).filter fun v ↦
        if hu : u < m then
          if hv : v < m then decide (u < v ∧ A ⟨u, hu⟩ ⟨v, hv⟩ = 1) else false
        else false
      OrderedTree.node (children.map fun v ↦ adjToOrderedTree A v fuel)

private theorem adjToOrderedTree_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℕ}
    {lo hi u fuel : ℕ} (hu : u ≤ hi) (hhi : hi < m)
    (hchildrenA : ∀ v : Fin m, u < v.val → A ⟨u, lt_of_le_of_lt hu hhi⟩ v = 1 →
      lo ≤ v.val ∧ v.val ≤ hi)
    (hchildrenB : ∀ v : Fin m, u < v.val → B ⟨u, lt_of_le_of_lt hu hhi⟩ v = 1 →
      lo ≤ v.val ∧ v.val ≤ hi)
    (hagree : ∀ a b : Fin m, a.val ≤ hi → b.val ≤ hi → A a b = B a b)
    (hsubA : ∀ a b : Fin m, lo ≤ a.val → a.val ≤ hi → a.val < b.val → A a b = 1 →
      lo ≤ b.val ∧ b.val ≤ hi)
    (hsubB : ∀ a b : Fin m, lo ≤ a.val → a.val ≤ hi → a.val < b.val → B a b = 1 →
      lo ≤ b.val ∧ b.val ≤ hi) :
    adjToOrderedTree A u fuel = adjToOrderedTree B u fuel := by
  induction fuel generalizing u with
  | zero => rfl
  | succ fuel ih =>
      simp only [adjToOrderedTree]
      congr 1
      have hfilt :
          (List.range m).filter (fun v ↦
            if hu' : u < m then
              if hv' : v < m then decide (u < v ∧ A ⟨u, hu'⟩ ⟨v, hv'⟩ = 1) else false
            else false) =
          (List.range m).filter (fun v ↦
            if hu' : u < m then
              if hv' : v < m then decide (u < v ∧ B ⟨u, hu'⟩ ⟨v, hv'⟩ = 1) else false
            else false) := by
        apply List.filter_congr
        intro v hv
        rw [List.mem_range] at hv
        have hum : u < m := lt_of_le_of_lt hu hhi
        simp only [hum, hv, ↓reduceDIte, decide_eq_decide]
        constructor
        · rintro ⟨huv, hA⟩
          have hvhi := (hchildrenA ⟨v, hv⟩ huv hA).2
          exact ⟨huv, by rw [← hagree ⟨u, hum⟩ ⟨v, hv⟩ hu hvhi]; exact hA⟩
        · rintro ⟨huv, hB⟩
          have hvhi := (hchildrenB ⟨v, hv⟩ huv hB).2
          exact ⟨huv, by rw [hagree ⟨u, hum⟩ ⟨v, hv⟩ hu hvhi]; exact hB⟩
      rw [hfilt]
      apply List.map_congr_left
      intro v hv
      rw [List.mem_filter, List.mem_range] at hv
      have hvm : v < m := hv.1
      have hum : u < m := lt_of_le_of_lt hu hhi
      have hpred := hv.2
      simp only [hum, hvm, ↓reduceDIte, decide_eq_true_eq] at hpred
      have hvlo := (hchildrenB ⟨v, hvm⟩ hpred.1 hpred.2).1
      have hvhi := (hchildrenB ⟨v, hvm⟩ hpred.1 hpred.2).2
      exact ih hvhi (fun x hxv hAx ↦ hsubA ⟨v, hvm⟩ x hvlo hvhi hxv hAx)
        (fun x hxv hBx ↦ hsubB ⟨v, hvm⟩ x hvlo hvhi hxv hBx)

private theorem adjToOrderedTree_fuel_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℕ}
    {u fuel₁ fuel₂ : ℕ} (hu : u < m) (hf₁ : m - u ≤ fuel₁) (hf₂ : m - u ≤ fuel₂) :
    adjToOrderedTree A u fuel₁ = adjToOrderedTree A u fuel₂ := by
  have hgen : ∀ k u, u < m → m - u ≤ k →
      ∀ fuel₁ fuel₂, m - u ≤ fuel₁ → m - u ≤ fuel₂ →
        adjToOrderedTree A u fuel₁ = adjToOrderedTree A u fuel₂ := by
    intro k
    induction k with
    | zero => intro u hu hle; omega
    | succ k ih =>
        intro u hu hle fuel₁ fuel₂ hf₁ hf₂
        cases fuel₁ with
        | zero => omega
        | succ f₁ =>
            cases fuel₂ with
            | zero => omega
            | succ f₂ =>
                simp only [adjToOrderedTree]
                congr 1
                apply List.map_congr_left
                intro v hv
                rw [List.mem_filter, List.mem_range] at hv
                have hvm : v < m := hv.1
                have hpred := hv.2
                simp only [hu, hvm, ↓reduceDIte, decide_eq_true_eq] at hpred
                exact ih v hvm (by omega) f₁ f₂ (by omega) (by omega)
  exact hgen m u hu (by omega) fuel₁ fuel₂ hf₁ hf₂

private theorem pathToTreeFold_dyckWord {m : ℕ} (w : DyckWord) :
    ∀ (st : PathToTreeState m) (stk : List ℕ),
      PathToTreeStackInv m st stk →
      st.nl + w.semilength < m →
      let st' := w.toList.foldl pathToTreeStep st
      PathToTreeStackInv m st' stk ∧
      st'.nl = st.nl + w.semilength ∧
      st'.cur = st.cur ∧
      (∀ u v : Fin m, u.val ≤ st.nl → v.val ≤ st.nl → st'.adj u v = st.adj u v) ∧
      (∀ u v : Fin m, st'.adj u v = 1 → st.adj u v = 0 →
        (u.val = st.cur ∨ st.nl < u.val) ∧ (v.val = st.cur ∨ st.nl < v.val)) ∧
      (((List.range m).filter fun v ↦
        if hu : st.cur < m then
          if hv : v < m then
            decide (st.nl < v ∧ st'.adj ⟨st.cur, hu⟩ ⟨v, hv⟩ = 1)
          else false
        else false).map (fun v ↦ adjToOrderedTree st'.adj v m) = dyckToForest w) := by
  intro st stk hinv hfit
  by_cases hw : w = 0
  · subst hw
    dsimp only
    rw [dyck_toList_zero, List.foldl_nil, DyckWord.semilength_zero, add_zero, dyckToForest_zero]
    refine ⟨hinv, rfl, rfl, fun _ _ _ _ ↦ rfl, fun _ _ h1 h0 ↦ by omega, ?_⟩
    have hnil : ((List.range m).filter fun v ↦
      if hu : st.cur < m then
        if hv : v < m then
          decide (st.nl < v ∧ st.adj ⟨st.cur, hu⟩ ⟨v, hv⟩ = 1)
        else false
      else false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      rw [List.mem_range] at hv
      have hcur_lt : st.cur < m := hinv.cur_lt
      simp only [hcur_lt, hv, ↓reduceDIte, decide_eq_true_eq, not_and]
      intro hgt hadj
      have hb := hinv.adj_bound ⟨st.cur, hcur_lt⟩ ⟨v, hv⟩ hadj
      dsimp only at hb
      omega
    rw [hnil, List.map_nil]
  · set p := w.insidePart
    set q := w.outsidePart
    have hdecomp : p.nest + q = w := DyckWord.nest_insidePart_add_outsidePart hw
    have hsemi : p.semilength + 1 + q.semilength = w.semilength := by
      have := congrArg DyckWord.semilength hdecomp
      simpa [DyckWord.semilength_add, DyckWord.semilength_nest] using this
    have hlist : w.toList = [.U] ++ p.toList ++ [.D] ++ q.toList := by
      rw [← hdecomp, dyck_toList_add, dyck_toList_nest]
    have hcur_le : st.cur ≤ st.nl := hinv.cur_le_nl
    have hcur_lt : st.cur < m := hinv.cur_lt
    set v0 := st.nl + 1
    have hv0_lt : v0 < m := by omega
    set st1 := pathToTreeStep st .U
    have hinv1 : PathToTreeStackInv m st1 (v0 :: stk) := pathToTreeStep_U_stackInv hinv hv0_lt
    have hst1_nl : st1.nl = v0 := rfl
    have hst1_cur : st1.cur = v0 := rfl
    have hp_ih := pathToTreeFold_dyckWord p st1 (v0 :: stk) hinv1 (by omega)
    set st2 := p.toList.foldl pathToTreeStep st1
    rcases hp_ih with ⟨hinv2, hnl2, hcur2, hpres2, hnew2, hfor2⟩
    have hstk_cons : ∃ rest, stk = st.cur :: rest := by
      cases stk with
      | nil => exact (hinv.stk_ne rfl).elim
      | cons a rest =>
          have : a = st.cur := Option.some.inj hinv.stk_head
          exact ⟨rest, by rw [this]⟩
    rcases hstk_cons with ⟨rest, hstk_eq⟩
    rw [hstk_eq] at hinv2
    obtain ⟨hinv3, hcur3, _, _⟩ := pathToTreeStep_D_stackInv hinv2
    set st3 := pathToTreeStep st2 .D
    have hst3_adj : st3.adj = st2.adj := rfl
    have hst3_nl : st3.nl = st2.nl := rfl
    have hst3_cur : st3.cur = st.cur := hcur3
    rw [← hstk_eq] at hinv3
    have hq_ih := pathToTreeFold_dyckWord q st3 stk hinv3 (by omega)
    set st4 := q.toList.foldl pathToTreeStep st3
    rcases hq_ih with ⟨hinv4, hnl4, hcur4, hpres4, hnew4, hfor4⟩
    have hfold_eq : w.toList.foldl pathToTreeStep st = st4 := by
      rw [hlist, List.foldl_append, List.foldl_append, List.foldl_append]
      rfl
    dsimp only
    rw [hfold_eq]
    have hst4_nl : st4.nl = st.nl + w.semilength := by omega
    have hst4_cur : st4.cur = st.cur := by rw [hcur4, hst3_cur]
    have hst1_pres : ∀ u v : Fin m, u.val ≤ st.nl → v.val ≤ st.nl →
        st1.adj u v = st.adj u v := by
      intro u v hu hv
      simp only [st1, pathToTreeStep_U, addSymmEdge_apply]
      have hno : ¬ ((u.val = st.cur ∧ v.val = st.nl + 1) ∨
          (u.val = st.nl + 1 ∧ v.val = st.cur)) := by omega
      simp [hno]
    have hpres4_all : ∀ u v : Fin m, u.val ≤ st.nl → v.val ≤ st.nl →
        st4.adj u v = st.adj u v := by
      intro u v hu hv
      rw [hpres4 u v (by omega) (by omega), hst3_adj,
        hpres2 u v (by omega) (by omega), hst1_pres u v hu hv]
    have hnew4_all : ∀ u v : Fin m, st4.adj u v = 1 → st.adj u v = 0 →
        (u.val = st.cur ∨ st.nl < u.val) ∧ (v.val = st.cur ∨ st.nl < v.val) := by
      intro u v h4 h0
      by_cases h3 : st3.adj u v = 0
      · have hq := hnew4 u v h4 h3
        rw [hst3_cur, hst3_nl, hnl2, hst1_nl] at hq
        omega
      · have h2_1 : st2.adj u v = 1 := by
          rcases hinv2.adj_01 u v with h | h
          · exact (h3 h).elim
          · exact h
        by_cases h1 : st1.adj u v = 0
        · have hp := hnew2 u v h2_1 h1
          rw [hst1_cur, hst1_nl] at hp
          omega
        · simp only [st1, pathToTreeStep_U, addSymmEdge_apply] at h1
          split_ifs at h1 with hcond
          · rcases hcond with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
          · exact (h1 h0).elim
    refine ⟨hinv4, hst4_nl, hst4_cur, hpres4_all, hnew4_all, ?_⟩
    rw [← hdecomp, dyckToForest_nest_add]
    have hfilt_split :
        ((List.range m).filter fun v ↦
          if hu : st.cur < m then
            if hv : v < m then
              decide (st.nl < v ∧ st4.adj ⟨st.cur, hu⟩ ⟨v, hv⟩ = 1)
            else false
          else false) =
        v0 :: ((List.range m).filter fun v ↦
          if hu : st3.cur < m then
            if hv : v < m then
              decide (st3.nl < v ∧ st4.adj ⟨st3.cur, hu⟩ ⟨v, hv⟩ = 1)
            else false
          else false) := by
      have hpart : List.range m =
          List.range (st3.nl + 1) ++ (List.range (m - (st3.nl + 1))).map (· + (st3.nl + 1)) := by
        have hsum : (st3.nl + 1) + (m - (st3.nl + 1)) = m := by omega
        conv_lhs => rw [← hsum, List.range_add]
        simp [Nat.add_comm]
      have hleft_eq :
          ((List.range (st3.nl + 1)).filter fun v ↦
            if hu : st.cur < m then
              if hv : v < m then
                decide (st.nl < v ∧ st4.adj ⟨st.cur, hu⟩ ⟨v, hv⟩ = 1)
              else false
            else false) = [v0] := by
        have hv0_mem : v0 ∈ List.range (st3.nl + 1) := List.mem_range.mpr (by omega)
        have hpred : ∀ v ∈ List.range (st3.nl + 1),
            (if hu : st.cur < m then
              if hv : v < m then
                decide (st.nl < v ∧ st4.adj ⟨st.cur, hu⟩ ⟨v, hv⟩ = 1)
              else false
            else false) = decide (v = v0) := by
          intro v hv
          rw [List.mem_range] at hv
          have hvm : v < m := by omega
          simp only [hcur_lt, hvm, ↓reduceDIte, decide_eq_decide]
          constructor
          · rintro ⟨hgt, hadj4⟩
            rw [hpres4 ⟨st.cur, hcur_lt⟩ ⟨v, hvm⟩ (by dsimp only; omega) (by dsimp only; omega),
              hst3_adj] at hadj4
            by_cases h1 : st1.adj ⟨st.cur, hcur_lt⟩ ⟨v, hvm⟩ = 0
            · have hp := hnew2 ⟨st.cur, hcur_lt⟩ ⟨v, hvm⟩ hadj4 h1
              rw [hst1_cur, hst1_nl] at hp
              dsimp only at hp
              omega
            · simp only [st1, pathToTreeStep_U, addSymmEdge_apply] at h1
              split_ifs at h1 with hcond
              · rcases hcond with ⟨_, hveq⟩ | ⟨h1', _⟩
                · exact hveq
                · omega
              · have hb := hinv.adj_bound ⟨st.cur, hcur_lt⟩ ⟨v, hvm⟩
                  (by rcases hinv.adj_01 ⟨st.cur, hcur_lt⟩ ⟨v, hvm⟩ with h | h <;>
                    [exact (h1 h).elim; exact h])
                dsimp only at hb
                omega
          · intro hveq
            subst hveq
            refine ⟨by omega, ?_⟩
            rw [hpres4 ⟨st.cur, hcur_lt⟩ ⟨v0, hv0_lt⟩ (by dsimp only; omega)
                (by dsimp only; omega), hst3_adj,
              hpres2 ⟨st.cur, hcur_lt⟩ ⟨v0, hv0_lt⟩ (by dsimp only; omega)
                (by dsimp only; omega)]
            simp [st1, pathToTreeStep_U, addSymmEdge_apply, v0]
        rw [List.filter_congr hpred]
        have hnodup := List.nodup_range (n := st3.nl + 1)
        have hall : ∀ x ∈ (List.range (st3.nl + 1)).filter (fun v ↦ decide (v = v0)),
            x = v0 := by
          intro x hx
          rw [List.mem_filter, decide_eq_true_eq] at hx
          exact hx.2
        have hmem' : v0 ∈ (List.range (st3.nl + 1)).filter (fun v ↦ decide (v = v0)) := by
          rw [List.mem_filter]
          exact ⟨hv0_mem, by simp⟩
        have hnd : ((List.range (st3.nl + 1)).filter (fun v ↦ decide (v = v0))).Nodup :=
          hnodup.filter _
        cases hf : (List.range (st3.nl + 1)).filter (fun v ↦ decide (v = v0)) with
        | nil => rw [hf] at hmem'; simp at hmem'
        | cons x xs =>
            have hx : x = v0 := hall x (by rw [hf]; simp)
            subst hx
            cases xs with
            | nil => rfl
            | cons y ys =>
                have hy : y = v0 := hall y (by rw [hf]; simp)
                rw [hf, hy] at hnd
                simp at hnd
      have hleft_zero :
          ((List.range (st3.nl + 1)).filter fun v ↦
            if hu : st3.cur < m then
              if hv : v < m then
                decide (st3.nl < v ∧ st4.adj ⟨st3.cur, hu⟩ ⟨v, hv⟩ = 1)
              else false
            else false) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv
        rw [List.mem_range] at hv
        simp only [hst3_cur, hcur_lt, ↓reduceDIte]
        split_ifs
        · simp only [decide_eq_true_eq, not_and]; omega
        · simp
      have hright_eq :
          (((List.range (m - (st3.nl + 1))).map (· + (st3.nl + 1))).filter fun v ↦
            if hu : st.cur < m then
              if hv : v < m then
                decide (st.nl < v ∧ st4.adj ⟨st.cur, hu⟩ ⟨v, hv⟩ = 1)
              else false
            else false) =
          (((List.range (m - (st3.nl + 1))).map (· + (st3.nl + 1))).filter fun v ↦
            if hu : st3.cur < m then
              if hv : v < m then
                decide (st3.nl < v ∧ st4.adj ⟨st3.cur, hu⟩ ⟨v, hv⟩ = 1)
              else false
            else false) := by
        apply List.filter_congr
        intro v hv
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
        simp only [hst3_cur, hcur_lt, ↓reduceDIte]
        split_ifs
        · simp only [decide_eq_decide]
          constructor <;> rintro ⟨_, h⟩ <;> exact ⟨by omega, h⟩
        · rfl
      conv_lhs => rw [hpart, List.filter_append, hleft_eq, hright_eq]
      conv_rhs => rw [hpart, List.filter_append, hleft_zero, List.nil_append]
      rfl
    rw [hfilt_split, List.map_cons, hfor4]
    congr 1
    have htree_p : adjToOrderedTree st2.adj v0 m = dyckToTree p := by
      have hfuel : adjToOrderedTree st2.adj v0 m = adjToOrderedTree st2.adj v0 (m + 1) :=
        adjToOrderedTree_fuel_eq hv0_lt (by omega) (by omega)
      rw [hfuel, dyckToTree_eq]
      simp only [adjToOrderedTree]
      exact congrArg OrderedTree.node hfor2
    rw [← htree_p]
    refine adjToOrderedTree_congr (lo := v0) (hi := st2.nl) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · intro x hxv h4
      by_cases hxle : x.val ≤ st2.nl
      · exact ⟨by omega, hxle⟩
      · have h3 : st3.adj ⟨v0, hv0_lt⟩ x = 0 := by
          rcases hinv3.adj_01 ⟨v0, hv0_lt⟩ x with h | h
          · exact h
          · have := hinv3.adj_bound ⟨v0, hv0_lt⟩ x h; omega
        have hq := hnew4 ⟨v0, hv0_lt⟩ x h4 h3
        rw [hst3_cur, hst3_nl] at hq
        dsimp only at hq
        omega
    · intro x _ h2
      have hb := hinv2.adj_bound ⟨v0, hv0_lt⟩ x h2
      exact ⟨by omega, hb.2⟩
    · intro a b ha hb
      exact hpres4 a b (by omega) (by omega)
    · intro a b halo hahi hab h4
      by_cases hble : b.val ≤ st2.nl
      · exact ⟨by omega, hble⟩
      · have h3 : st3.adj a b = 0 := by
          rcases hinv3.adj_01 a b with h | h
          · exact h
          · have := hinv3.adj_bound a b h; omega
        have hq := hnew4 a b h4 h3
        rw [hst3_cur, hst3_nl] at hq
        omega
    · intro a b halo hahi hab h2
      have hb := hinv2.adj_bound a b h2
      exact ⟨by omega, hb.2⟩
termination_by w.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt hw
  · exact DyckWord.semilength_outsidePart_lt hw

/-- Correctness of Algorithm 1 (exact ordered-tree reconstruction, `main.tex:696-698`):
reading the adjacency matrix `pathToTreeAdj w` in DFS preorder reproduces `ψ(w) = dyckToTree w`. -/
theorem adjToOrderedTree_pathToTreeAdj (w : DyckWord) :
    adjToOrderedTree (pathToTreeAdj w) 0 (w.semilength + 1) = dyckToTree w := by
  set m := w.semilength + 1
  have hmain := pathToTreeFold_dyckWord (m := m) w (pathToTreeInit m) [0]
    (pathToTreeInit_stackInv (Nat.succ_pos _)) (by simp [pathToTreeInit_nl, m])
  have hfold : w.toList.foldl pathToTreeStep (pathToTreeInit m) =
      pathToTreeRun w w.toList.length := by
    simp [pathToTreeRun, m]
  have hfor := hmain.2.2.2.2.2
  rw [hfold] at hfor
  have hfuel : adjToOrderedTree (pathToTreeAdj w) 0 m =
      adjToOrderedTree (pathToTreeAdj w) 0 (m + 1) :=
    adjToOrderedTree_fuel_eq (Nat.succ_pos _) (by omega) (by omega)
  rw [hfuel, dyckToTree_eq]
  simp only [adjToOrderedTree]
  exact congrArg OrderedTree.node (by
    simpa [pathToTreeAdj_eq, pathToTreeInit_cur, pathToTreeInit_nl, m] using hfor)

/-- Injectivity of Algorithm 1's adjacency matrix on Dyck words of equal semilength:
if `w₁.semilength = w₂.semilength` and `pathToTreeAdj w₁` equals `pathToTreeAdj w₂` (up to index
equality), then `w₁ = w₂`. -/
theorem pathToTreeAdj_injective {w₁ w₂ : DyckWord} (hlen : w₁.semilength = w₂.semilength)
    (hadj : ∀ i j : Fin (w₁.semilength + 1),
      pathToTreeAdj w₁ i j =
        pathToTreeAdj w₂ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) :
    w₁ = w₂ := by
  have htree : dyckToTree w₁ = dyckToTree w₂ := by
    rw [← adjToOrderedTree_pathToTreeAdj w₁, ← adjToOrderedTree_pathToTreeAdj w₂]
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (A₁ : Matrix (Fin m₁) (Fin m₁) ℕ)
        (A₂ : Matrix (Fin m₂) (Fin m₂) ℕ),
        (∀ i j : Fin m₁, A₁ i j = A₂ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) →
        adjToOrderedTree A₁ 0 m₁ = adjToOrderedTree A₂ 0 m₂ := by
      rintro m₁ _ rfl A₁ A₂ h
      have hA : A₁ = A₂ := by ext i j; exact h i j
      rw [hA]
    exact hcast _ _ (by omega) _ _ hadj
  exact dyckToTree_injective htree

end Papers.arxiv_2608_11716
