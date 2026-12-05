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
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Papers.arxiv_2608_11716.Prelims

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Simple Directed Graphs and Depth-First Traversal Dynamics (`eq:dfsdynamic`)

This module formalizes simple directed graphs and the depth-first search dynamic `DFS^{(t)}`
(`ssec:prelimgraphs`, `eq:dfsdynamic`, `main.tex:268-278`) from
*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`),
shared by both `thm:cotdfs` (`DfsCoT.lean`) and `thm:cottreestrahler` (`TreeStrahlerCoT.lean`).

## Main definitions

* `Papers.arxiv_2608_11716.SimpleDigraph`: simple (loopless) directed graph on `Fin n`.
* `Papers.arxiv_2608_11716.DfsState`, `nextUnvisitedNeighbor`, `dfsInit`, `dfsStep`, `dfsRun`:
  the DFS dynamic `DFS^{(t)}` with smallest-index unvisited-neighbor tie-breaking.

## Main results

* `Papers.arxiv_2608_11716.dfsRun_stackInv`, `dfsRun_vis_mono`, `dfsRun_par_stable`,
  `dfsRun_visited_appeared`: structural invariants of `dfsRun`.
* `Papers.arxiv_2608_11716.dfsRun_terminates`: DFS visits precisely the vertices reachable from
  `s` and terminates at step `T = 2 |R(G, s)| - 1 ≤ 2n - 1` (`2n - 1` on connected graphs/trees).
-/

public section

namespace Papers.arxiv_2608_11716

/-- A simple (loopless) directed graph `G = (V, E, A)` on `V = Fin n`. -/
@[ext]
structure SimpleDigraph (n : ℕ) where
  /-- Boolean adjacency matrix `A(i, j)`. -/
  adj : Fin n → Fin n → Bool
  /-- No self-loops (`G` is simple). -/
  loopless : ∀ i : Fin n, adj i i = false

/-- Real `0/1` adjacency row `A_{i,:} ∈ ℝ^n` of vertex `i`. -/
def SimpleDigraph.adjRow {n : ℕ} (G : SimpleDigraph n) (i : Fin n) : Fin n → ℝ :=
  fun j ↦ if G.adj i j then 1 else 0

theorem SimpleDigraph.adjRow_apply {n : ℕ} (G : SimpleDigraph n) (i j : Fin n) :
    G.adjRow i j = if G.adj i j then 1 else 0 := by rfl

theorem SimpleDigraph.adjRow_nonneg {n : ℕ} (G : SimpleDigraph n) (i j : Fin n) :
    0 ≤ G.adjRow i j := by
  unfold adjRow
  split_ifs <;> norm_num

/-- Convert a simple undirected graph `T` on `Fin n` to a symmetric `SimpleDigraph n`. -/
def SimpleDigraph.ofSimpleGraph {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    SimpleDigraph n where
  adj u v := decide (T.Adj u v)
  loopless u := by simp

theorem SimpleDigraph.ofSimpleGraph_adj {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (u v : Fin n) : (SimpleDigraph.ofSimpleGraph T).adj u v = decide (T.Adj u v) := by rfl

/-- Directed reachability `G.Reachable s v` via a directed path of length `≥ 0`. -/
def SimpleDigraph.Reachable {n : ℕ} (G : SimpleDigraph n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun u v ↦ G.adj u v = true)

/-- Finset of vertices reachable from `s` in `G`. -/
noncomputable def SimpleDigraph.reachableFinset {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ G.Reachable s v

theorem SimpleDigraph.mem_reachableFinset {n : ℕ} (G : SimpleDigraph n) (s v : Fin n) :
    v ∈ G.reachableFinset s ↔ G.Reachable s v := by
  classical
  simp [reachableFinset]

theorem SimpleDigraph.self_mem_reachableFinset {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    s ∈ G.reachableFinset s :=
  (G.mem_reachableFinset s s).mpr Relation.ReflTransGen.refl

theorem SimpleDigraph.card_reachableFinset_pos {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    1 ≤ (G.reachableFinset s).card :=
  Finset.one_le_card.mpr ⟨s, G.self_mem_reachableFinset s⟩

theorem SimpleDigraph.card_reachableFinset_le {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    (G.reachableFinset s).card ≤ n := by
  simpa using Finset.card_le_univ (G.reachableFinset s)

theorem SimpleDigraph.reachableFinset_ofSimpleGraph_connected {n : ℕ}
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hconn : T.Connected) (r : Fin n) :
    (SimpleDigraph.ofSimpleGraph T).reachableFinset r = Finset.univ := by
  ext v
  simp only [mem_reachableFinset, Finset.mem_univ, iff_true]
  obtain ⟨walk⟩ := hconn r v
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | @cons u w z hadj _ ih =>
      exact Relation.ReflTransGen.head (by simp [ofSimpleGraph, hadj]) ih

/-- Instantaneous DFS state `(cur, par, vis, lastMove)` (`eq:dfsdynamic`, `main.tex:268-278`). -/
@[ext]
structure DfsState (n : ℕ) where
  /-- Current vertex (`none` after backtracking from source `s`). -/
  cur : Option (Fin n)
  /-- Parent map (`none` for `ϕ`). -/
  par : Fin n → Option (Fin n)
  /-- Visited indicator. -/
  vis : Fin n → Bool
  /-- Control flag of the move that produced this state: `-1` init, `1` traverse, `0` backtrack. -/
  lastMove : ℤ

/-- Lowest-indexed unvisited out-neighbor of `u` in `G`. -/
def nextUnvisitedNeighbor {n : ℕ} (G : SimpleDigraph n) (vis : Fin n → Bool) (u : Fin n) :
    Option (Fin n) :=
  ((List.finRange n).filter fun j ↦ G.adj u j && !vis j).head?

theorem nextUnvisitedNeighbor_eq_some_iff {n : ℕ} (G : SimpleDigraph n) (vis : Fin n → Bool)
    (u j : Fin n) :
    nextUnvisitedNeighbor G vis u = some j ↔
      G.adj u j = true ∧ vis j = false ∧
        ∀ i : Fin n, i < j → ¬ (G.adj u i = true ∧ vis i = false) := by
  unfold nextUnvisitedNeighbor
  set P : Fin n → Bool := fun x ↦ G.adj u x && !vis x
  set xs := (List.finRange n).filter P
  have hP : ∀ x, P x = true ↔ G.adj u x = true ∧ vis x = false := by
    intro x; simp [P]
  have hsorted : xs.Pairwise (· < ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [Fin.lt_def] using hab
  constructor
  · intro hhead
    cases hxs : xs with
    | nil => rw [hxs] at hhead; simp at hhead
    | cons a rest =>
        rw [hxs] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have ha_mem : a ∈ xs := by rw [hxs]; simp
        have ha_prop := (hP a).mp (List.mem_filter.mp ha_mem).2
        refine ⟨ha_prop.1, ha_prop.2, fun i hij hi ↦ ?_⟩
        have hi_mem : i ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange i, (hP i).mpr hi⟩
        rw [hxs] at hi_mem hsorted
        simp only [List.mem_cons] at hi_mem
        rcases hi_mem with rfl | hi_rest
        · exact (lt_irrefl _ hij).elim
        · have hlt := (List.pairwise_cons.mp hsorted).1 i hi_rest
          exact (lt_asymm hij hlt).elim
  · rintro ⟨hadj, hvis, hmin⟩
    have hj_mem : j ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange j, (hP j).mpr ⟨hadj, hvis⟩⟩
    cases hxs : xs with
    | nil => rw [hxs] at hj_mem; simp at hj_mem
    | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq]
        have ha_mem : a ∈ xs := by rw [hxs]; simp
        have ha_prop := (hP a).mp (List.mem_filter.mp ha_mem).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin a hlt ha_prop
        · rw [hxs] at hj_mem hsorted
          simp only [List.mem_cons] at hj_mem
          rcases hj_mem with rfl | hj_rest
          · exact hne rfl
          · have hlt' := (List.pairwise_cons.mp hsorted).1 j hj_rest
            exact (lt_asymm hgt hlt').elim

theorem nextUnvisitedNeighbor_eq_none_iff {n : ℕ} (G : SimpleDigraph n) (vis : Fin n → Bool)
    (u : Fin n) :
    nextUnvisitedNeighbor G vis u = none ↔
      ∀ j : Fin n, G.adj u j = true → vis j = true := by
  unfold nextUnvisitedNeighbor
  rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
  constructor
  · intro h j hj
    have := h j (List.mem_finRange j)
    simp only [hj, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at this
    exact this
  · intro h j _
    by_cases hadj : G.adj u j = true
    · simp [hadj, h j hadj]
    · have : G.adj u j = false := Bool.eq_false_iff.mpr hadj
      simp [this]

/-- Initial DFS state `DFS^{(0)}(s)`. -/
def dfsInit (n : ℕ) (s : Fin n) : DfsState n where
  cur := some s
  par := fun _ ↦ none
  vis := fun i ↦ decide (i = s)
  lastMove := -1

theorem dfsInit_eq (n : ℕ) (s : Fin n) :
    dfsInit n s = ⟨some s, fun _ ↦ none, fun i ↦ decide (i = s), -1⟩ := by rfl

/-- One transition of `DFS^{(t)}` (`eq:dfsdynamic`). -/
def dfsStep {n : ℕ} (G : SimpleDigraph n) (st : DfsState n) : DfsState n :=
  match st.cur with
  | none =>
      { cur := none
        par := st.par
        vis := st.vis
        lastMove := 0 }
  | some u =>
      match nextUnvisitedNeighbor G st.vis u with
      | some j =>
          { cur := some j
            par := Function.update st.par j (some u)
            vis := Function.update st.vis j true
            lastMove := 1 }
      | none =>
          { cur := st.par u
            par := st.par
            vis := st.vis
            lastMove := 0 }

theorem dfsStep_of_none {n : ℕ} (G : SimpleDigraph n) {st : DfsState n} (h : st.cur = none) :
    dfsStep G st = ⟨none, st.par, st.vis, 0⟩ := by
  unfold dfsStep; rw [h]

theorem dfsStep_of_traverse {n : ℕ} (G : SimpleDigraph n) {st : DfsState n} {u j : Fin n}
    (hc : st.cur = some u) (hn : nextUnvisitedNeighbor G st.vis u = some j) :
    dfsStep G st = ⟨some j, Function.update st.par j (some u),
      Function.update st.vis j true, 1⟩ := by
  simp [dfsStep, hc, hn]

theorem dfsStep_of_backtrack {n : ℕ} (G : SimpleDigraph n) {st : DfsState n} {u : Fin n}
    (hc : st.cur = some u) (hn : nextUnvisitedNeighbor G st.vis u = none) :
    dfsStep G st = ⟨st.par u, st.par, st.vis, 0⟩ := by
  simp [dfsStep, hc, hn]

/-- `t`-th DFS state `DFS^{(t)}(s)`. -/
def dfsRun {n : ℕ} (G : SimpleDigraph n) (s : Fin n) : ℕ → DfsState n
  | 0 => dfsInit n s
  | t + 1 => dfsStep G (dfsRun G s t)

theorem dfsRun_zero {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    dfsRun G s 0 = dfsInit n s := by rfl

theorem dfsRun_succ {n : ℕ} (G : SimpleDigraph n) (s : Fin n) (t : ℕ) :
    dfsRun G s (t + 1) = dfsStep G (dfsRun G s t) := by rfl

/-- Stack-and-closed invariant for `dfsRun G s t`. -/
structure DfsStackInv {n : ℕ} (G : SimpleDigraph n) (s : Fin n) (st : DfsState n)
    (stk : List (Fin n)) (closed : Finset (Fin n)) : Prop where
  /-- Stack head matches `st.cur`. -/
  head_eq : stk.head? = st.cur
  /-- Stack vertices are distinct. -/
  stk_nodup : stk.Nodup
  /-- Stack and finished vertices are disjoint. -/
  disjoint : ∀ u ∈ stk, u ∉ closed
  /-- Visited vertices are precisely the active stack plus finished vertices. -/
  vis_iff : ∀ u : Fin n, st.vis u = true ↔ u ∈ stk ∨ u ∈ closed
  /-- Source `s` is always visited and has no parent. -/
  src_vis : st.vis s = true
  /-- Source `s` has no parent. -/
  src_par : st.par s = none
  /-- If active, the bottom of the stack is `s`. -/
  stk_last : stk ≠ [] → stk.getLast? = some s
  /-- Consecutive stack entries follow parent edges. -/
  stk_par : stk.IsChain (fun a b ↦ st.par a = some b)
  /-- Every parent link is a real directed edge (hence `par u ≠ some u`). -/
  par_edge : ∀ u p : Fin n, st.par u = some p → G.adj p u = true ∧ st.vis p = true
  /-- Every finished vertex has all out-neighbors already visited. -/
  closed_done : ∀ u ∈ closed, ∀ v : Fin n, G.adj u v = true → st.vis v = true
  /-- Every visited vertex is reachable from `s`. -/
  vis_reach : ∀ u : Fin n, st.vis u = true → G.Reachable s u
  /-- `lastMove` is in `{-1, 0, 1}`. -/
  move_mem : st.lastMove = -1 ∨ st.lastMove = 0 ∨ st.lastMove = 1

private theorem isChain_par_update {n : ℕ} {par : Fin n → Option (Fin n)} {j : Fin n}
    {val : Option (Fin n)} :
    ∀ {l : List (Fin n)}, j ∉ l → l.IsChain (fun a b ↦ par a = some b) →
      l.IsChain (fun a b ↦ Function.update par j val a = some b) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a rest ih =>
      intro hnot hch
      cases rest with
      | nil => simp
      | cons b rest' =>
          have haj : a ≠ j := fun h ↦ hnot (by simp [h])
          have hnot' : j ∉ b :: rest' := fun h ↦ hnot (List.mem_cons_of_mem _ h)
          rcases List.isChain_cons_cons.mp hch with ⟨hab, hrest⟩
          exact List.isChain_cons_cons.mpr ⟨by rw [Function.update_of_ne haj, hab], ih hnot' hrest⟩

theorem dfsInit_stackInv {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    DfsStackInv G s (dfsInit n s) [s] ∅ where
  head_eq := rfl
  stk_nodup := List.nodup_singleton s
  disjoint := fun _ _ h ↦ (Finset.notMem_empty _ h).elim
  vis_iff := fun u ↦ by simp [dfsInit]
  src_vis := by simp [dfsInit]
  src_par := rfl
  stk_last := fun _ ↦ rfl
  stk_par := by simp
  par_edge := fun _ _ h ↦ by simp [dfsInit] at h
  closed_done := fun _ h ↦ (Finset.notMem_empty _ h).elim
  vis_reach := fun u hu ↦ by
    simp only [dfsInit, decide_eq_true_eq] at hu
    subst hu
    exact Relation.ReflTransGen.refl
  move_mem := Or.inl rfl

theorem dfsStep_stackInv {n : ℕ} (G : SimpleDigraph n) (s : Fin n) {st : DfsState n}
    {stk : List (Fin n)} {closed : Finset (Fin n)} (hinv : DfsStackInv G s st stk closed) :
    ∃ (stk' : List (Fin n)) (closed' : Finset (Fin n)),
      DfsStackInv G s (dfsStep G st) stk' closed' ∧
      (stk ≠ [] → 2 * closed'.card + stk'.length = 2 * closed.card + stk.length + 1) ∧
      (stk = [] → stk' = [] ∧ closed' = closed) := by
  cases hcur : st.cur with
  | none =>
      have hstk : stk = [] := List.head?_eq_none_iff.mp (hinv.head_eq.trans hcur)
      subst hstk
      rw [dfsStep_of_none G hcur]
      refine ⟨[], closed, ?_, fun h ↦ (h rfl).elim, fun _ ↦ ⟨rfl, rfl⟩⟩
      refine ⟨rfl, List.nodup_nil, hinv.disjoint, hinv.vis_iff, hinv.src_vis, hinv.src_par,
        fun h ↦ (h rfl).elim, by simp, hinv.par_edge, hinv.closed_done, hinv.vis_reach,
        Or.inr (Or.inl rfl)⟩
  | some u =>
      have hstk_cons : ∃ rest, stk = u :: rest := by
        cases stk with
        | nil =>
            have h := hinv.head_eq.trans hcur
            simp at h
        | cons a rest =>
            have ha : a = u := Option.some.inj (hinv.head_eq.trans hcur)
            exact ⟨rest, by rw [ha]⟩
      rcases hstk_cons with ⟨rest, hstk_eq⟩
      subst hstk_eq
      cases hnext : nextUnvisitedNeighbor G st.vis u with
      | some j =>
          rw [dfsStep_of_traverse G hcur hnext]
          obtain ⟨hadj_uj, hvis_j, _⟩ := (nextUnvisitedNeighbor_eq_some_iff G st.vis u j).mp hnext
          have hj_not_vis : st.vis j ≠ true := by simp [hvis_j]
          have hj_not_stk : j ∉ u :: rest := fun hm ↦
            hj_not_vis ((hinv.vis_iff j).mpr (Or.inl hm))
          have hj_not_cl : j ∉ closed := fun hm ↦
            hj_not_vis ((hinv.vis_iff j).mpr (Or.inr hm))
          have hu_vis : st.vis u = true := (hinv.vis_iff u).mpr (Or.inl (by simp))
          have hj_ne_s : j ≠ s := fun h ↦ by subst h; exact hj_not_vis hinv.src_vis
          refine ⟨j :: u :: rest, closed, ?_, ?_, fun h ↦ by simp at h⟩
          · refine ⟨rfl, List.nodup_cons.mpr ⟨hj_not_stk, hinv.stk_nodup⟩, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_, ?_, ?_, Or.inr (Or.inr rfl)⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hj_not_cl
              · exact hinv.disjoint x hx'
            · intro x
              dsimp only
              by_cases hxj : x = j
              · subst hxj; simp [Function.update]
              · rw [Function.update_of_ne hxj, hinv.vis_iff x]
                simp [hxj]
            · simp [Function.update_of_ne hj_ne_s.symm, hinv.src_vis]
            · simp [Function.update_of_ne hj_ne_s.symm, hinv.src_par]
            · intro _
              simpa using hinv.stk_last (by simp)
            · exact List.isChain_cons_cons.mpr ⟨by simp, isChain_par_update hj_not_stk hinv.stk_par⟩
            · intro x p hxp
              dsimp only at hxp ⊢
              by_cases hxj : x = j
              · subst hxj
                simp only [Function.update_self, Option.some.injEq] at hxp
                subst hxp
                refine ⟨hadj_uj, ?_⟩
                by_cases hux : u = x
                · subst hux; simp
                · rw [Function.update_of_ne hux]; exact hu_vis
              · rw [Function.update_of_ne hxj] at hxp
                obtain ⟨he, hpv⟩ := hinv.par_edge x p hxp
                refine ⟨he, ?_⟩
                by_cases hpj : p = j
                · subst hpj; simp
                · rw [Function.update_of_ne hpj]; exact hpv
            · intro x hx v hv
              dsimp only
              have hv_old := hinv.closed_done x hx v hv
              by_cases hvj : v = j
              · subst hvj; simp
              · rw [Function.update_of_ne hvj]; exact hv_old
            · intro x hx
              dsimp only at hx
              by_cases hxj : x = j
              · subst hxj
                exact (hinv.vis_reach u hu_vis).tail hadj_uj
              · rw [Function.update_of_ne hxj] at hx
                exact hinv.vis_reach x hx
          · intro _; simp; omega
      | none =>
          rw [dfsStep_of_backtrack G hcur hnext]
          have hno_unvis := (nextUnvisitedNeighbor_eq_none_iff G st.vis u).mp hnext
          have hu_not_cl : u ∉ closed := hinv.disjoint u (by simp)
          have hpar_u : st.par u = rest.head? := by
            cases rest with
            | nil =>
                have hlast := hinv.stk_last (by simp)
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast
                exact hinv.src_par
            | cons b rest' =>
                exact (List.isChain_cons_cons.mp hinv.stk_par).1
          refine ⟨rest, insert u closed, ?_, ?_, fun h ↦ by simp at h⟩
          · refine ⟨hpar_u.symm, (List.nodup_cons.mp hinv.stk_nodup).2, ?_, ?_, hinv.src_vis,
              hinv.src_par, ?_, ?_, hinv.par_edge, ?_, hinv.vis_reach, Or.inr (Or.inl rfl)⟩
            · intro x hx hmem
              rw [Finset.mem_insert] at hmem
              rcases hmem with rfl | hcl
              · exact (List.nodup_cons.mp hinv.stk_nodup).1 hx
              · exact hinv.disjoint x (List.mem_cons_of_mem _ hx) hcl
            · intro x
              rw [hinv.vis_iff x, List.mem_cons, Finset.mem_insert]
              tauto
            · intro hrest_ne
              have := hinv.stk_last (by simp)
              cases rest with
              | nil => exact (hrest_ne rfl).elim
              | cons b rest' => simpa using this
            · cases rest with
              | nil => simp
              | cons b rest' => exact (List.isChain_cons_cons.mp hinv.stk_par).2
            · intro x hx v hv
              rw [Finset.mem_insert] at hx
              rcases hx with rfl | hcl
              · exact hno_unvis v hv
              · exact hinv.closed_done x hcl v hv
          · intro _
            rw [Finset.card_insert_of_notMem hu_not_cl, List.length_cons]
            omega

theorem dfsRun_stackInv {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    ∀ t : ℕ, ∃ (stk : List (Fin n)) (closed : Finset (Fin n)),
      DfsStackInv G s (dfsRun G s t) stk closed ∧
      (stk ≠ [] → 2 * closed.card + stk.length = t + 1) ∧
      (stk = [] → 2 * closed.card ≤ t + 1) := by
  intro t
  induction t with
  | zero =>
      exact ⟨[s], ∅, dfsInit_stackInv G s, fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | succ t ih =>
      obtain ⟨stk, closed, hinv, hact, hdone⟩ := ih
      obtain ⟨stk', closed', hinv', hstep_act, hstep_done⟩ := dfsStep_stackInv G s hinv
      refine ⟨stk', closed', hinv', ?_, ?_⟩
      · intro hne'
        have hne : stk ≠ [] := fun h0 ↦ hne' (hstep_done h0).1
        rw [hstep_act hne, hact hne]
      · intro hnil'
        by_cases hne : stk = []
        · rcases hstep_done hne with ⟨_, rfl⟩
          have := hdone hne
          omega
        · have := hstep_act hne
          rw [hnil', List.length_nil, add_zero, hact hne] at this
          omega

theorem dfsRun_vis_mono {n : ℕ} (G : SimpleDigraph n) (s : Fin n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (v : Fin n) (hv : (dfsRun G s t₁).vis v = true) :
    (dfsRun G s t₂).vis v = true := by
  induction h with
  | refl => exact hv
  | @step m _ ih =>
      rw [dfsRun_succ]
      cases hcur : (dfsRun G s m).cur with
      | none => rw [dfsStep_of_none G hcur]; exact ih
      | some u =>
          cases hnext : nextUnvisitedNeighbor G (dfsRun G s m).vis u with
          | none => rw [dfsStep_of_backtrack G hcur hnext]; exact ih
          | some j =>
              rw [dfsStep_of_traverse G hcur hnext]
              dsimp only
              by_cases hvj : v = j
              · subst hvj; simp
              · rw [Function.update_of_ne hvj]; exact ih

theorem dfsRun_par_stable {n : ℕ} (G : SimpleDigraph n) (s : Fin n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (v : Fin n) (hv : (dfsRun G s t₁).vis v = true) :
    (dfsRun G s t₂).par v = (dfsRun G s t₁).par v := by
  induction h with
  | refl => rfl
  | @step m hle ih =>
      have hv_m : (dfsRun G s m).vis v = true := dfsRun_vis_mono G s hle v hv
      rw [dfsRun_succ]
      cases hcur : (dfsRun G s m).cur with
      | none => rw [dfsStep_of_none G hcur]; exact ih
      | some u =>
          cases hnext : nextUnvisitedNeighbor G (dfsRun G s m).vis u with
          | none => rw [dfsStep_of_backtrack G hcur hnext]; exact ih
          | some j =>
              rw [dfsStep_of_traverse G hcur hnext]
              dsimp only
              have hj_false := ((nextUnvisitedNeighbor_eq_some_iff G _ u j).mp hnext).2.1
              have hvj : v ≠ j := fun h ↦ by subst h; rw [hv_m] at hj_false; simp at hj_false
              rw [Function.update_of_ne hvj]; exact ih

theorem dfsRun_visited_appeared {n : ℕ} (G : SimpleDigraph n) (s : Fin n) (t : ℕ) (v : Fin n)
    (hv : (dfsRun G s t).vis v = true) :
    ∃ k ≤ t, (dfsRun G s k).cur = some v := by
  induction t with
  | zero =>
      simp only [dfsRun_zero, dfsInit_eq, decide_eq_true_eq] at hv
      subst hv
      exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
      rw [dfsRun_succ] at hv
      cases hcur : (dfsRun G s t).cur with
      | none =>
          rw [dfsStep_of_none G hcur] at hv
          obtain ⟨k, hkt, hkcur⟩ := ih hv
          exact ⟨k, Nat.le_succ_of_le hkt, hkcur⟩
      | some u =>
          cases hnext : nextUnvisitedNeighbor G (dfsRun G s t).vis u with
          | none =>
              rw [dfsStep_of_backtrack G hcur hnext] at hv
              obtain ⟨k, hkt, hkcur⟩ := ih hv
              exact ⟨k, Nat.le_succ_of_le hkt, hkcur⟩
          | some j =>
              rw [dfsStep_of_traverse G hcur hnext] at hv
              dsimp only at hv
              by_cases hvj : v = j
              · subst hvj
                refine ⟨t + 1, le_rfl, ?_⟩
                rw [dfsRun_succ, dfsStep_of_traverse G hcur hnext]
              · rw [Function.update_of_ne hvj] at hv
                obtain ⟨k, hkt, hkcur⟩ := ih hv
                exact ⟨k, Nat.le_succ_of_le hkt, hkcur⟩

/-- Exact termination and reachability characterization of `dfsRun`: DFS terminates at step
`T = 2 |R(G, s)| - 1 ≤ 2n - 1` (`O(|V| + |E|)`) with `vis = R(G, s)` and `cur = none`. -/
theorem dfsRun_terminates {n : ℕ} (G : SimpleDigraph n) (s : Fin n) :
    let T := 2 * (G.reachableFinset s).card - 1
    T ≤ 2 * n - 1 ∧
    (dfsRun G s T).cur = none ∧
    (∀ t < T, (dfsRun G s t).cur ≠ none) ∧
    (∀ v : Fin n, (dfsRun G s T).vis v = true ↔ G.Reachable s v) := by
  set R := G.reachableFinset s
  set T := 2 * R.card - 1
  have hRpos : 1 ≤ R.card := G.card_reachableFinset_pos s
  have hRle : R.card ≤ n := G.card_reachableFinset_le s
  have hclosed_eq_R : ∀ t stk closed, DfsStackInv G s (dfsRun G s t) stk closed →
      stk = [] → closed = R := by
    intro t stk closed hinv hnil
    ext v
    rw [G.mem_reachableFinset]
    constructor
    · intro hv
      exact hinv.vis_reach v ((hinv.vis_iff v).mpr (Or.inr hv))
    · intro hreach
      have hs_cl : s ∈ closed := by
        have := (hinv.vis_iff s).mp hinv.src_vis
        simpa [hnil] using this
      induction hreach with
      | refl => exact hs_cl
      | @tail b c _ hbc ih =>
          have hc_vis := hinv.closed_done b ih c hbc
          have := (hinv.vis_iff c).mp hc_vis
          simpa [hnil] using this
  have hsub_R : ∀ t stk closed, DfsStackInv G s (dfsRun G s t) stk closed →
      closed.card + stk.length ≤ R.card := by
    intro t stk closed hinv
    have hcard_eq : (closed ∪ stk.toFinset).card = closed.card + stk.length := by
      rw [Finset.card_union_of_disjoint, List.toFinset_card_of_nodup hinv.stk_nodup]
      rw [Finset.disjoint_left]
      intro x hx hxm
      exact hinv.disjoint x (List.mem_toFinset.mp hxm) hx
    rw [← hcard_eq]
    apply Finset.card_le_card
    intro x hx
    rw [G.mem_reachableFinset]
    rw [Finset.mem_union, List.mem_toFinset] at hx
    exact hinv.vis_reach x ((hinv.vis_iff x).mpr hx.symm)
  have hact_before : ∀ t < T, (dfsRun G s t).cur ≠ none := by
    intro t ht hnone
    obtain ⟨stk, closed, hinv, _, hdone⟩ := dfsRun_stackInv G s t
    have hnil : stk = [] := List.head?_eq_none_iff.mp (hinv.head_eq.trans hnone)
    have hclR := hclosed_eq_R t stk closed hinv hnil
    have hle := hdone hnil
    rw [hclR] at hle
    omega
  obtain ⟨stkT, closedT, hinvT, hactT, _⟩ := dfsRun_stackInv G s T
  have hstkT_nil : stkT = [] := by
    by_contra hne
    have hpot := hactT hne
    have hsub := hsub_R T stkT closedT hinvT
    have hlen_pos : 1 ≤ stkT.length := List.length_pos_of_ne_nil hne
    omega
  have hcurT : (dfsRun G s T).cur = none := by
    rw [← hinvT.head_eq, hstkT_nil]; rfl
  have hclT : closedT = R := hclosed_eq_R T stkT closedT hinvT hstkT_nil
  refine ⟨by omega, hcurT, hact_before, ?_⟩
  intro v
  rw [hinvT.vis_iff v, hstkT_nil, hclT, G.mem_reachableFinset]
  simp

end Papers.arxiv_2608_11716
