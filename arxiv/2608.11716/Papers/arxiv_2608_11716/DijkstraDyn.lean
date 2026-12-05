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
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2608_11716.DfsDyn
public import Papers.arxiv_2608_11716.TreesAndPaths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dijkstra Dynamics, Shortest-Path Correctness, and BFS Tree Width (`obs:dynamicwidbfs`)

This module formalizes weighted simple directed graphs, the Dijkstra dynamic `dij^{(t)}`
(`ssec:prelimgraphs`, `main.tex:262-266`), its single-source shortest-path correctness in `|V| - 1`
steps, and Observation 1 (`obs:dynamicwidbfs`, `main.tex:288-291`) characterizing tree width via
level-order BFS depth differences.

## Main definitions

* `Papers.arxiv_2608_11716.WeightedDigraph`: positive-weight simple directed graph on `Fin n`.
* `Papers.arxiv_2608_11716.DirWalk`, `shortestPathDist`: directed walks and shortest-path
  distance from `s` to `v`.
* `Papers.arxiv_2608_11716.DijkstraState`, `dijkstraInit`, `dijkstraRelax`, `nextMinUnvisited`,
  `dijkstraStep`, `dijkstraRun`: the Dijkstra dynamic `dij^{(t)}`.
* `Papers.arxiv_2608_11716.treeWidth`, `bfsWidthStep`, `bfsWidthRun`: tree width on
  `SimpleGraph (Fin n)` and the `(twd, mwd)` recurrence of Observation 1.

## Main results

* `Papers.arxiv_2608_11716.dijkstraRun_inv` and `dijkstraRun_correct`: after `n - 1` steps on any
  source-connected positive-weight digraph with sentinel `λ > totalWeight G`, every vertex is
  visited with `dis v = shortestPathDist G s v`.
* `Papers.arxiv_2608_11716.obs_dynamicwidbfs`: Observation 1 (`obs:dynamicwidbfs`,
  `main.tex:288-291`), proving consecutive BFS depth increments lie in `{0, 1}` and
  `mwd^{(n-1)} = treeWidth T r`.
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Weighted Simple Directed Graphs and Shortest Paths -/

/-- A simple (loopless) directed graph `G = (V, E, A)` on `Fin n` with strictly positive edge
weights `A(u, v) > 0` for `(u, v) ∈ E`. -/
@[ext]
structure WeightedDigraph (n : ℕ) where
  /-- Boolean edge indicator. -/
  adj : Fin n → Fin n → Bool
  /-- No self-loops (`G` is simple). -/
  loopless : ∀ i : Fin n, adj i i = false
  /-- Real weight matrix. -/
  weight : Fin n → Fin n → ℝ
  /-- Every directed edge has strictly positive weight (`A = ℝ_{> 0}`). -/
  pos_weight : ∀ u v : Fin n, adj u v = true → 0 < weight u v

/-- Underlying unweighted `SimpleDigraph n`. -/
def WeightedDigraph.toSimpleDigraph {n : ℕ} (G : WeightedDigraph n) : SimpleDigraph n where
  adj := G.adj
  loopless := G.loopless

/-- Directed reachability in `G`. -/
def WeightedDigraph.Reachable {n : ℕ} (G : WeightedDigraph n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun u v ↦ G.adj u v = true)

theorem WeightedDigraph.reachable_refl {n : ℕ} (G : WeightedDigraph n) (u : Fin n) :
    G.Reachable u u :=
  Relation.ReflTransGen.refl

theorem WeightedDigraph.reachable_tail {n : ℕ} {G : WeightedDigraph n} {u v w : Fin n}
    (huv : G.Reachable u v) (hvw : G.adj v w = true) :
    G.Reachable u w :=
  Relation.ReflTransGen.tail huv hvw

/-- Outgoing weight row `A_{i,:}` with sentinel `lam` (`∞`) on non-edges. -/
def WeightedDigraph.edgeRow {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (i : Fin n) : Fin n → ℝ :=
  fun j ↦ if G.adj i j then G.weight i j else lam

theorem WeightedDigraph.edgeRow_apply {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (i j : Fin n) :
    G.edgeRow lam i j = if G.adj i j then G.weight i j else lam := by rfl

theorem WeightedDigraph.edgeRow_nonneg {n : ℕ} (G : WeightedDigraph n) {lam : ℝ} (hlam : 0 ≤ lam)
    (i j : Fin n) : 0 ≤ G.edgeRow lam i j := by
  unfold edgeRow
  split_ifs with h
  · exact le_of_lt (G.pos_weight i j h)
  · exact hlam

/-- Total sum of all directed edge weights in `G`. -/
def WeightedDigraph.totalWeight {n : ℕ} (G : WeightedDigraph n) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, if G.adj u v then G.weight u v else 0

theorem WeightedDigraph.totalWeight_eq {n : ℕ} (G : WeightedDigraph n) :
    G.totalWeight = ∑ u : Fin n, ∑ v : Fin n, if G.adj u v then G.weight u v else 0 := by rfl

theorem WeightedDigraph.totalWeight_nonneg {n : ℕ} (G : WeightedDigraph n) :
    0 ≤ G.totalWeight := by
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  split_ifs with h
  · exact le_of_lt (G.pos_weight u v h)
  · exact le_rfl

/-- Unit-weight directed graph associated to a `SimpleGraph (Fin n)` (`main.tex:266`). -/
def WeightedDigraph.ofSimpleGraph {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] :
    WeightedDigraph n where
  adj u v := decide (T.Adj u v)
  loopless u := by simp
  weight _ _ := 1
  pos_weight _ _ _ := by norm_num

theorem WeightedDigraph.reachable_ofSimpleGraph_connected {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hconn : T.Connected) (r v : Fin n) :
    (WeightedDigraph.ofSimpleGraph T).Reachable r v := by
  obtain ⟨walk⟩ := hconn r v
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | @cons u w z hadj _ ih =>
      exact Relation.ReflTransGen.head (by simp [ofSimpleGraph, hadj]) ih

theorem WeightedDigraph.totalWeight_ofSimpleGraph_le {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] :
    (WeightedDigraph.ofSimpleGraph T).totalWeight ≤ (n : ℝ) * n := by
  unfold totalWeight ofSimpleGraph
  calc
    ∑ u : Fin n, ∑ v : Fin n, (if decide (T.Adj u v) = true then (1 : ℝ) else 0)
        ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          split_ifs <;> norm_num
    _ = (n : ℝ) * n := by simp

/-- Directed walk from `u` to `v` in `G`. -/
inductive DirWalk {n : ℕ} (G : WeightedDigraph n) : Fin n → Fin n → Type
  | nil {u : Fin n} : DirWalk G u u
  | cons {u v w : Fin n} (hadj : G.adj u v = true) (p : DirWalk G v w) : DirWalk G u w

/-- Number of edges in a directed walk. -/
def DirWalk.length {n : ℕ} {G : WeightedDigraph n} : ∀ {u v : Fin n}, DirWalk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- Total weight `w(P)` of a directed walk. -/
def DirWalk.weight {n : ℕ} {G : WeightedDigraph n} : ∀ {u v : Fin n}, DirWalk G u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => G.weight u v + p.weight

/-- Vertex list visited by a directed walk. -/
def DirWalk.support {n : ℕ} {G : WeightedDigraph n} : ∀ {u v : Fin n}, DirWalk G u v → List (Fin n)
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

/-- Append two directed walks. -/
def DirWalk.append {n : ℕ} {G : WeightedDigraph n} :
    ∀ {u v w : Fin n}, DirWalk G u v → DirWalk G v w → DirWalk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

theorem DirWalk.weight_nonneg {n : ℕ} {G : WeightedDigraph n} {u v : Fin n} (p : DirWalk G u v) :
    0 ≤ p.weight := by
  induction p with
  | nil => exact le_rfl
  | cons hadj _ ih => exact add_nonneg (le_of_lt (G.pos_weight _ _ hadj)) ih

theorem DirWalk.weight_append {n : ℕ} {G : WeightedDigraph n} {u v w : Fin n}
    (p : DirWalk G u v) (q : DirWalk G v w) :
    (p.append q).weight = p.weight + q.weight := by
  induction p with
  | nil => simp [append, weight]
  | cons hadj _ ih => simp [append, weight, ih, add_assoc]

theorem DirWalk.start_mem_support {n : ℕ} {G : WeightedDigraph n} {u v : Fin n}
    (p : DirWalk G u v) : u ∈ p.support := by
  cases p <;> simp [support]

theorem DirWalk.end_mem_support {n : ℕ} {G : WeightedDigraph n} {u v : Fin n}
    (p : DirWalk G u v) : v ∈ p.support := by
  induction p with
  | nil => simp [support]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem DirWalk.dropFrom_nodup {n : ℕ} {G : WeightedDigraph n} {u v : Fin n}
    (p : DirWalk G u v) (hnd : p.support.Nodup) :
    ∀ {x : Fin n}, x ∈ p.support →
      ∃ q : DirWalk G x v, q.support.Nodup ∧ q.weight ≤ p.weight := by
  induction p with
  | nil =>
      intro x hx
      simp only [support, List.mem_singleton] at hx
      subst hx
      exact ⟨.nil, hnd, le_rfl⟩
  | @cons a b w hadj rest ih =>
      intro x hx
      simp only [support, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨.cons hadj rest, hnd, le_rfl⟩
      · obtain ⟨q, hqnd, hqw⟩ := ih (List.nodup_cons.mp hnd).2 hx'
        exact ⟨q, hqnd,
          le_trans hqw (le_add_of_nonneg_left (le_of_lt (G.pos_weight a b hadj)))⟩

theorem DirWalk.exists_nodup_le {n : ℕ} {G : WeightedDigraph n} {u v : Fin n}
    (p : DirWalk G u v) :
    ∃ q : DirWalk G u v, q.support.Nodup ∧ q.weight ≤ p.weight := by
  induction p with
  | nil => exact ⟨.nil, List.nodup_singleton _, le_rfl⟩
  | @cons a b w hadj rest ih =>
      obtain ⟨q, hqnd, hqw⟩ := ih
      by_cases ha : a ∈ q.support
      · obtain ⟨q', hq'nd, hq'w⟩ := q.dropFrom_nodup hqnd ha
        exact ⟨q', hq'nd, le_trans hq'w (le_trans hqw
          (le_add_of_nonneg_left (le_of_lt (G.pos_weight a b hadj))))⟩
      · exact ⟨.cons hadj q, List.nodup_cons.mpr ⟨ha, hqnd⟩,
          by simp only [weight]; linarith⟩

/-- Directed edge list of a walk. -/
def DirWalk.dirEdges {n : ℕ} {G : WeightedDigraph n} :
    ∀ {u v : Fin n}, DirWalk G u v → List (Fin n × Fin n)
  | _, _, .nil => []
  | u, _, .cons (v := v) _ p => (u, v) :: p.dirEdges

theorem DirWalk.weight_le_totalWeight_of_nodup {n : ℕ} {G : WeightedDigraph n} {u v : Fin n}
    (p : DirWalk G u v) (hnd : p.support.Nodup) :
    p.weight ≤ G.totalWeight := by
  have hedges_nd : p.dirEdges.Nodup := by
    induction p with
    | nil => exact List.nodup_nil
    | @cons a b w hadj rest ih =>
        have hnd' := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hnd'.2⟩
        intro hmem
        have ha_mem : ∀ {x y : Fin n} (r : DirWalk G x y), (a, b) ∈ r.dirEdges →
            a ∈ r.support := by
          intro x y r
          induction r with
          | nil => intro h; simp [dirEdges] at h
          | cons _ _ ihr =>
              intro h
              simp only [dirEdges, List.mem_cons] at h
              rcases h with heq | h'
              · have : a = _ := congrArg Prod.fst heq
                subst this; simp [support]
              · exact List.mem_cons_of_mem _ (ihr h')
        exact hnd'.1 (ha_mem rest hmem)
  have hsum : p.weight =
      ∑ e ∈ p.dirEdges.toFinset, if G.adj e.1 e.2 then G.weight e.1 e.2 else 0 := by
    induction p with
    | nil => simp [weight, dirEdges]
    | @cons a b w hadj rest ih =>
        have hnd' := List.nodup_cons.mp hnd
        have hnd_e := List.nodup_cons.mp hedges_nd
        simp only [weight, dirEdges, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hnd_e.1), ite_eq_left hadj, ih hnd'.2 hnd_e.2]
  rw [hsum, WeightedDigraph.totalWeight, ← Fintype.sum_prod_type']
  refine Finset.sum_le_univ_sum_of_nonneg fun e ↦ ?_
  split_ifs with h
  · exact le_of_lt (G.pos_weight e.1 e.2 h)
  · exact le_rfl

theorem DirWalk.of_reachable {n : ℕ} {G : WeightedDigraph n} {u v : Fin n}
    (h : G.Reachable u v) : Nonempty (DirWalk G u v) := by
  unfold WeightedDigraph.Reachable at h
  induction h with
  | refl => exact ⟨.nil⟩
  | @tail b c _ hbc ih =>
      obtain ⟨p⟩ := ih
      exact ⟨p.append (.cons hbc .nil)⟩

/-- Exact single-source shortest-path distance `min_{P ∈ P(s, v)} w(P)` (`main.tex:264`). -/
noncomputable def shortestPathDist {n : ℕ} (G : WeightedDigraph n) (s v : Fin n) : ℝ :=
  sInf { r : ℝ | ∃ p : DirWalk G s v, p.weight = r }

theorem shortestPathDist_bddBelow {n : ℕ} (G : WeightedDigraph n) (s v : Fin n) :
    BddBelow { r : ℝ | ∃ p : DirWalk G s v, p.weight = r } :=
  ⟨0, by rintro r ⟨p, rfl⟩; exact p.weight_nonneg⟩

theorem shortestPathDist_le_walk {n : ℕ} (G : WeightedDigraph n) {s v : Fin n}
    (p : DirWalk G s v) :
    shortestPathDist G s v ≤ p.weight :=
  csInf_le (shortestPathDist_bddBelow G s v) ⟨p, rfl⟩

theorem le_shortestPathDist_of_forall_walk {n : ℕ} (G : WeightedDigraph n) {s v : Fin n}
    (hreach : G.Reachable s v) {d : ℝ} (hd : ∀ p : DirWalk G s v, d ≤ p.weight) :
    d ≤ shortestPathDist G s v := by
  obtain ⟨p0⟩ := DirWalk.of_reachable hreach
  exact le_csInf ⟨p0.weight, p0, rfl⟩ fun r ⟨p, hp⟩ ↦ hp ▸ hd p

theorem shortestPathDist_nonneg {n : ℕ} (G : WeightedDigraph n) {s v : Fin n}
    (hreach : G.Reachable s v) :
    0 ≤ shortestPathDist G s v :=
  le_shortestPathDist_of_forall_walk G hreach fun p ↦ p.weight_nonneg

theorem shortestPathDist_self {n : ℕ} (G : WeightedDigraph n) (s : Fin n) :
    shortestPathDist G s s = 0 := by
  apply le_antisymm
  · exact shortestPathDist_le_walk G .nil
  · exact shortestPathDist_nonneg G (G.reachable_refl s)

theorem shortestPathDist_le_totalWeight {n : ℕ} (G : WeightedDigraph n) {s v : Fin n}
    (hreach : G.Reachable s v) :
    shortestPathDist G s v ≤ G.totalWeight := by
  obtain ⟨p⟩ := DirWalk.of_reachable hreach
  obtain ⟨q, hnd, _⟩ := p.exists_nodup_le
  exact (shortestPathDist_le_walk G q).trans (q.weight_le_totalWeight_of_nodup hnd)

theorem shortestPathDist_triangle {n : ℕ} (G : WeightedDigraph n) {s u v : Fin n}
    (hreach : G.Reachable s u) (hadj : G.adj u v = true) :
    shortestPathDist G s v ≤ shortestPathDist G s u + G.weight u v := by
  have hle : shortestPathDist G s v - G.weight u v ≤ shortestPathDist G s u := by
    apply le_shortestPathDist_of_forall_walk G hreach
    intro p
    have h1 := shortestPathDist_le_walk G (p.append (.cons hadj .nil))
    rw [DirWalk.weight_append] at h1
    simp only [DirWalk.weight, add_zero] at h1
    linarith
  linarith

/-! ### Section 2: Dijkstra Dynamic (`ssec:prelimgraphs`) and Correctness -/

/-- Instantaneous Dijkstra state `(dis, cur, vis)` (`main.tex:264`). -/
@[ext]
structure DijkstraState (n : ℕ) where
  /-- Tentative distance vector `dis ∈ ℝ^n`. -/
  dis : Fin n → ℝ
  /-- Current settled vertex `cur ∈ V`. -/
  cur : Fin n
  /-- Visited indicator `vst : V → Bool`. -/
  vis : Fin n → Bool

/-- Initial Dijkstra state `dij^{(0)}`: `cur = s`, `dis[s] = 0`, `dis[i] = λ` (`i ≠ s`),
`vis[s] = true` (`main.tex:264`). -/
def dijkstraInit (n : ℕ) (lam : ℝ) (s : Fin n) : DijkstraState n where
  dis := fun i ↦ if i = s then 0 else lam
  cur := s
  vis := fun i ↦ decide (i = s)

@[simp]
theorem dijkstraInit_dis (n : ℕ) (lam : ℝ) (s : Fin n) :
    (dijkstraInit n lam s).dis = fun i ↦ if i = s then 0 else lam := by rfl

@[simp]
theorem dijkstraInit_cur (n : ℕ) (lam : ℝ) (s : Fin n) :
    (dijkstraInit n lam s).cur = s := by rfl

@[simp]
theorem dijkstraInit_vis (n : ℕ) (lam : ℝ) (s : Fin n) :
    (dijkstraInit n lam s).vis = fun i ↦ decide (i = s) := by rfl

/-- Relaxation step `dis'[j] = min(dis[j], dis[cur] + A[cur, j])`. -/
def dijkstraRelax {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (st : DijkstraState n) : Fin n → ℝ :=
  fun j ↦ min (st.dis j) (st.dis st.cur + G.edgeRow lam st.cur j)

@[simp]
theorem dijkstraRelax_apply {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (st : DijkstraState n)
    (j : Fin n) :
    dijkstraRelax G lam st j = min (st.dis j) (st.dis st.cur + G.edgeRow lam st.cur j) := by
  rfl

/-- Smallest-index unvisited vertex minimizing `dis` (matching Layer 2 UHA tie-breaking). -/
noncomputable def nextMinUnvisited {n : ℕ} (dis : Fin n → ℝ) (vis : Fin n → Bool)
    (fallback : Fin n) : Fin n :=
  if h : (Finset.univ.filter fun j : Fin n ↦ vis j = false).Nonempty then
    let U := Finset.univ.filter fun j : Fin n ↦ vis j = false
    let m := U.inf' h dis
    let M := U.filter fun j ↦ dis j = m
    have hM : M.Nonempty := by
      obtain ⟨j, hjU, hjm⟩ := Finset.exists_mem_eq_inf' h dis
      exact ⟨j, Finset.mem_filter.mpr ⟨hjU, hjm.symm⟩⟩
    M.min' hM
  else fallback

theorem nextMinUnvisited_spec {n : ℕ} (dis : Fin n → ℝ) (vis : Fin n → Bool) (fallback : Fin n)
    (h : ∃ j : Fin n, vis j = false) :
    let jstar := nextMinUnvisited dis vis fallback
    vis jstar = false ∧
    (∀ j : Fin n, vis j = false → dis jstar ≤ dis j) ∧
    (∀ j : Fin n, j < jstar → vis j = false → dis jstar < dis j) := by
  have hne : (Finset.univ.filter fun j : Fin n ↦ vis j = false).Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  unfold nextMinUnvisited
  rw [dite_eq_left hne]
  dsimp only
  set U := Finset.univ.filter fun j : Fin n ↦ vis j = false
  set m := U.inf' hne dis
  set M := U.filter fun j ↦ dis j = m
  have hM : M.Nonempty := by
    obtain ⟨j, hjU, hjm⟩ := Finset.exists_mem_eq_inf' hne dis
    exact ⟨j, Finset.mem_filter.mpr ⟨hjU, hjm.symm⟩⟩
  set jstar := M.min' hM
  have hjstar_M : jstar ∈ M := Finset.min'_mem M hM
  have hjstar_U : jstar ∈ U := (Finset.mem_filter.mp hjstar_M).1
  have hjstar_dis : dis jstar = m := (Finset.mem_filter.mp hjstar_M).2
  refine ⟨(Finset.mem_filter.mp hjstar_U).2, ?_, ?_⟩
  · intro j hj
    rw [hjstar_dis]
    exact Finset.inf'_le dis (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  · intro j hlt hj
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hle : m ≤ dis j := Finset.inf'_le dis hjU
    rw [hjstar_dis]
    by_contra hnot
    have heq : dis j = m := le_antisymm (le_of_not_gt hnot) hle
    have hjM : j ∈ M := Finset.mem_filter.mpr ⟨hjU, heq⟩
    have hge : jstar ≤ j := Finset.min'_le M j hjM
    exact not_lt_of_ge hge hlt

/-- One transition of Dijkstra (`main.tex:264`). -/
noncomputable def dijkstraStep {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (st : DijkstraState n) :
    DijkstraState n :=
  let dis' := dijkstraRelax G lam st
  let jstar := nextMinUnvisited dis' st.vis st.cur
  { dis := dis'
    cur := jstar
    vis := Function.update st.vis jstar true }

@[simp]
theorem dijkstraStep_dis {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (st : DijkstraState n) :
    (dijkstraStep G lam st).dis = dijkstraRelax G lam st := by rfl

@[simp]
theorem dijkstraStep_cur {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (st : DijkstraState n) :
    (dijkstraStep G lam st).cur = nextMinUnvisited (dijkstraRelax G lam st) st.vis st.cur := by rfl

@[simp]
theorem dijkstraStep_vis {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (st : DijkstraState n) :
    (dijkstraStep G lam st).vis =
      Function.update st.vis (nextMinUnvisited (dijkstraRelax G lam st) st.vis st.cur) true := by
  rfl

/-- `t`-th Dijkstra state `dij^{(t)}`. -/
noncomputable def dijkstraRun {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (s : Fin n) :
    ℕ → DijkstraState n
  | 0 => dijkstraInit n lam s
  | t + 1 => dijkstraStep G lam (dijkstraRun G lam s t)

theorem dijkstraRun_zero {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (s : Fin n) :
    dijkstraRun G lam s 0 = dijkstraInit n lam s := by rfl

theorem dijkstraRun_succ {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (s : Fin n) (t : ℕ) :
    dijkstraRun G lam s (t + 1) = dijkstraStep G lam (dijkstraRun G lam s t) := by rfl

theorem dijkstraRun_vis_mono {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (s : Fin n) {k t : ℕ}
    (hkt : k ≤ t) (v : Fin n) (hv : (dijkstraRun G lam s k).vis v = true) :
    (dijkstraRun G lam s t).vis v = true := by
  induction hkt with
  | refl => exact hv
  | @step m _ ihm =>
      rw [dijkstraRun_succ, dijkstraStep_vis]
      by_cases h : v = nextMinUnvisited (dijkstraRelax G lam (dijkstraRun G lam s m))
          (dijkstraRun G lam s m).vis (dijkstraRun G lam s m).cur
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]; exact ihm

/-- Core Dijkstra invariant at step `t` (`0 ≤ t < n`). -/
structure DijkstraInv {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (s : Fin n)
    (st : DijkstraState n) (t : ℕ) : Prop where
  /-- Exactly `t + 1` vertices have been visited. -/
  vis_card : (Finset.univ.filter fun v : Fin n ↦ st.vis v = true).card = t + 1
  /-- Current vertex is visited. -/
  cur_vis : st.vis st.cur = true
  /-- Source is visited. -/
  src_vis : st.vis s = true
  /-- All tentative distances lie in `[0, lam]`. -/
  dis_nonneg : ∀ v : Fin n, 0 ≤ st.dis v
  /-- Upper bound `lam` on tentative distances. -/
  dis_le_lam : ∀ v : Fin n, st.dis v ≤ lam
  /-- Every finite (`< lam`) tentative distance is witnessed by a directed walk from `s`. -/
  dis_sound : ∀ v : Fin n, st.dis v < lam → ∃ p : DirWalk G s v, p.weight ≤ st.dis v
  /-- Every visited vertex has exact shortest-path distance `< lam`. -/
  vis_exact : ∀ v : Fin n, st.vis v = true →
    st.dis v = shortestPathDist G s v ∧ st.dis v < lam
  /-- All visited vertices other than `cur` have already been relaxed. -/
  settled_relaxed : ∀ u : Fin n, st.vis u = true → u ≠ st.cur →
    ∀ w : Fin n, G.adj u w = true → st.dis w ≤ st.dis u + G.weight u w
  /-- Current vertex has distance `≤` every unvisited vertex's tentative distance. -/
  cur_le_unvis : ∀ w : Fin n, st.vis w = false → st.dis st.cur ≤ st.dis w
  /-- Current vertex has the largest settled distance among visited vertices. -/
  vis_le_cur : ∀ u : Fin n, st.vis u = true → st.dis u ≤ st.dis st.cur

private theorem DirWalk.exists_exit_edge {n : ℕ} {G : WeightedDigraph n} {s v : Fin n}
    (vis : Fin n → Bool) (hs : vis s = true) (hv : vis v = false) (p : DirWalk G s v) :
    ∃ (u w : Fin n) (p1 : DirWalk G s u),
      vis u = true ∧ vis w = false ∧ G.adj u w = true ∧
      p1.weight + G.weight u w ≤ p.weight := by
  induction p with
  | nil => rw [hs] at hv; simp at hv
  | @cons a b z hadj rest ih =>
      cases hb : vis b with
      | false =>
          refine ⟨a, b, .nil, hs, hb, hadj, ?_⟩
          simp only [DirWalk.weight, zero_add]
          linarith [rest.weight_nonneg]
      | true =>
          obtain ⟨u, w, p1, hu, hw, hadj', hle⟩ := ih hb hv
          refine ⟨u, w, .cons hadj p1, hu, hw, hadj', ?_⟩
          simp only [DirWalk.weight]
          linarith

theorem dijkstraRun_inv {n : ℕ} (G : WeightedDigraph n) (lam : ℝ) (s : Fin n)
    (hconn : ∀ v : Fin n, G.Reachable s v) (hlam_pos : 0 < lam) (hlam : G.totalWeight < lam) :
    ∀ t : ℕ, t < n → DijkstraInv G lam s (dijkstraRun G lam s t) t := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [dijkstraRun_zero]
      refine ⟨?_, by simp [dijkstraInit], by simp [dijkstraInit], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun v : Fin n ↦ (dijkstraInit n lam s).vis v = true) =
            {s} := by
          ext v; simp [dijkstraInit]
        rw [hfilt]; simp
      · intro v; simp only [dijkstraInit]; split_ifs <;> linarith
      · intro v; simp only [dijkstraInit]; split_ifs <;> linarith
      · intro v hv
        simp only [dijkstraInit] at hv ⊢
        split_ifs at hv with hvs
        · subst hvs; simp only [↓reduceIte]; exact ⟨.nil, le_rfl⟩
        · linarith
      · intro v hv
        simp only [dijkstraInit, decide_eq_true_eq] at hv
        subst hv
        simp [dijkstraInit, shortestPathDist_self, hlam_pos]
      · intro u hu hne
        simp only [dijkstraInit, decide_eq_true_eq] at hu
        exact (hne hu).elim
      · intro w _
        simp only [dijkstraInit, ↓reduceIte]
        split_ifs <;> linarith
      · intro u hu
        simp only [dijkstraInit, decide_eq_true_eq] at hu
        subst hu; exact le_rfl
  | succ t ih =>
      intro ht
      have hinv := ih (Nat.lt_of_succ_lt ht)
      set st := dijkstraRun G lam s t
      set dis' := dijkstraRelax G lam st
      have hex_unvis : ∃ j : Fin n, st.vis j = false := by
        by_contra hall
        push Not at hall
        have hfull : (Finset.univ.filter fun v : Fin n ↦ st.vis v = true) = Finset.univ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Bool.eq_true_of_not_eq_false (hall v)
        have hcard := hinv.vis_card
        rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      set jstar := nextMinUnvisited dis' st.vis st.cur
      obtain ⟨hj_unvis, hj_min, _⟩ := nextMinUnvisited_spec dis' st.vis st.cur hex_unvis
      have hdis'_le : ∀ v : Fin n, dis' v ≤ st.dis v := fun v ↦ min_le_left _ _
      have hdis'_nonneg : ∀ v : Fin n, 0 ≤ dis' v := fun v ↦
        le_min (hinv.dis_nonneg v)
          (add_nonneg (hinv.dis_nonneg st.cur) (G.edgeRow_nonneg (le_of_lt hlam_pos) st.cur v))
      have hdis'_le_lam : ∀ v : Fin n, dis' v ≤ lam := fun v ↦
        (hdis'_le v).trans (hinv.dis_le_lam v)
      have hdis'_sound : ∀ v : Fin n, dis' v < lam → ∃ p : DirWalk G s v, p.weight ≤ dis' v := by
        intro v hv
        unfold dis' dijkstraRelax at hv ⊢
        rcases min_cases (st.dis v) (st.dis st.cur + G.edgeRow lam st.cur v) with
          ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at hv ⊢
          exact hinv.dis_sound v hv
        · rw [heq] at hv ⊢
          have hadj : G.adj st.cur v = true := by
            by_contra hno
            have hfalse : G.adj st.cur v = false := Bool.eq_false_iff.mpr hno
            rw [WeightedDigraph.edgeRow_apply, hfalse] at hv
            simp only [Bool.false_eq_true, ↓reduceIte] at hv
            linarith [hinv.dis_nonneg st.cur]
          rw [WeightedDigraph.edgeRow_apply, hadj, ite_eq_left rfl] at hv ⊢
          obtain ⟨p, hp⟩ := hinv.dis_sound st.cur (hinv.vis_exact st.cur hinv.cur_vis).2
          refine ⟨p.append (.cons hadj .nil), ?_⟩
          rw [DirWalk.weight_append]
          simp only [DirWalk.weight, add_zero]
          linarith
      have hdis'_vis : ∀ v : Fin n, st.vis v = true → dis' v = st.dis v := by
        intro v hv
        apply le_antisymm (hdis'_le v)
        have hsp := (hinv.vis_exact v hv).1
        have hlt : dis' v < lam := (hdis'_le v).trans_lt (hinv.vis_exact v hv).2
        obtain ⟨p, hp⟩ := hdis'_sound v hlt
        rw [hsp]
        exact (shortestPathDist_le_walk G p).trans hp
      have hdis'_relaxed : ∀ u : Fin n, st.vis u = true →
          ∀ w : Fin n, G.adj u w = true → dis' w ≤ dis' u + G.weight u w := by
        intro u hu w hadj
        rw [hdis'_vis u hu]
        by_cases huc : u = st.cur
        · subst huc
          exact (min_le_right _ _).trans (by simp [WeightedDigraph.edgeRow_apply, hadj])
        · exact (hdis'_le w).trans (hinv.settled_relaxed u hu huc w hadj)
      have hdis'_ge_cur : ∀ w : Fin n, st.vis w = false → st.dis st.cur ≤ dis' w := by
        intro w hw
        exact le_min (hinv.cur_le_unvis w hw)
          (le_add_of_nonneg_right (G.edgeRow_nonneg (le_of_lt hlam_pos) st.cur w))
      have hj_le_walk : ∀ p : DirWalk G s jstar, dis' jstar ≤ p.weight := by
        intro p
        obtain ⟨u, w, p1, hu, hw, hadj, hle⟩ := p.exists_exit_edge st.vis hinv.src_vis hj_unvis
        have h1 : dis' jstar ≤ dis' w := hj_min w hw
        have h2 : dis' w ≤ dis' u + G.weight u w := hdis'_relaxed u hu w hadj
        have h3 : dis' u = shortestPathDist G s u := by
          rw [hdis'_vis u hu, (hinv.vis_exact u hu).1]
        have h4 : shortestPathDist G s u ≤ p1.weight := shortestPathDist_le_walk G p1
        linarith
      have hj_le_sp : dis' jstar ≤ shortestPathDist G s jstar :=
        le_shortestPathDist_of_forall_walk G (hconn jstar) hj_le_walk
      have hj_lt_lam : dis' jstar < lam :=
        (hj_le_sp.trans (shortestPathDist_le_totalWeight G (hconn jstar))).trans_lt hlam
      have hj_exact : dis' jstar = shortestPathDist G s jstar := by
        apply le_antisymm hj_le_sp
        obtain ⟨p, hp⟩ := hdis'_sound jstar hj_lt_lam
        exact (shortestPathDist_le_walk G p).trans hp
      have hj_ne_s : jstar ≠ s := by
        intro h
        have hv : st.vis s = false := h ▸ hj_unvis
        rw [hinv.src_vis] at hv
        simp at hv
      rw [dijkstraRun_succ]
      unfold dijkstraStep
      change DijkstraInv G lam s ⟨dis', jstar, Function.update st.vis jstar true⟩ (t + 1)
      refine ⟨?_, ?_, ?_, hdis'_nonneg, hdis'_le_lam, hdis'_sound, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have hfilt :
            (Finset.univ.filter fun v : Fin n ↦ Function.update st.vis jstar true v = true) =
            insert jstar (Finset.univ.filter fun v : Fin n ↦ st.vis v = true) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hvj : v = jstar
          · subst hvj; simp
          · simp [hvj]
        have hnotmem : jstar ∉ Finset.univ.filter fun v : Fin n ↦ st.vis v = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hj_unvis]; simp
        rw [hfilt, Finset.card_insert_of_notMem hnotmem, hinv.vis_card]
      · dsimp only; simp
      · dsimp only; rw [Function.update_of_ne hj_ne_s.symm]; exact hinv.src_vis
      · intro v hv
        dsimp only at hv ⊢
        by_cases hvj : v = jstar
        · subst hvj; exact ⟨hj_exact, hj_lt_lam⟩
        · rw [Function.update_of_ne hvj] at hv
          rw [hdis'_vis v hv]
          exact hinv.vis_exact v hv
      · intro u hu hne w hadj
        dsimp only at hu hne ⊢
        rw [Function.update_of_ne hne] at hu
        exact hdis'_relaxed u hu w hadj
      · intro w hw
        dsimp only at hw ⊢
        by_cases hwj : w = jstar
        · subst hwj; simp at hw
        · rw [Function.update_of_ne hwj] at hw
          exact hj_min w hw
      · intro u hu
        dsimp only at hu ⊢
        by_cases huj : u = jstar
        · subst huj; exact le_rfl
        · rw [Function.update_of_ne huj] at hu
          rw [hdis'_vis u hu]
          exact (hinv.vis_le_cur u hu).trans (hdis'_ge_cur jstar hj_unvis)

/-- Shortest-path correctness of Dijkstra (`main.tex:264`): on any `n`-vertex (`n ≥ 1`)
source-connected positive-weight digraph with `λ > totalWeight G`, after `n - 1` steps every
vertex is visited and `dis v = shortestPathDist G s v`. -/
theorem dijkstraRun_correct {n : ℕ} (hn : 0 < n) (G : WeightedDigraph n) (lam : ℝ) (s : Fin n)
    (hconn : ∀ v : Fin n, G.Reachable s v) (hlam_pos : 0 < lam) (hlam : G.totalWeight < lam) :
    ∀ v : Fin n,
      (dijkstraRun G lam s (n - 1)).vis v = true ∧
      (dijkstraRun G lam s (n - 1)).dis v = shortestPathDist G s v := by
  have hinv := dijkstraRun_inv G lam s hconn hlam_pos hlam (n - 1) (by omega)
  have hfull : (Finset.univ.filter fun v : Fin n ↦
      (dijkstraRun G lam s (n - 1)).vis v = true) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [hinv.vis_card, Finset.card_univ, Fintype.card_fin]
    omega
  intro v
  have hv : (dijkstraRun G lam s (n - 1)).vis v = true := by
    have : v ∈ Finset.univ.filter fun w : Fin n ↦ (dijkstraRun G lam s (n - 1)).vis w = true := by
      rw [hfull]; exact Finset.mem_univ v
    exact (Finset.mem_filter.mp this).2
  exact ⟨hv, (hinv.vis_exact v hv).1⟩

/-! ### Section 3: BFS Level-Order Property and Observation 1 (`obs:dynamicwidbfs`) -/

/-- Width `wd(G_T) = max_{k ≥ 0} |{v : dep(v) = k}|` of a finite rooted graph on `Fin n`
(`main.tex:286`). -/
noncomputable def treeWidth {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) : ℕ := by
  classical
  exact ((List.range n).map fun k ↦ (Finset.univ.filter fun v : Fin n ↦ T.dist r v = k).card).foldr
    max 0

private theorem walk_to_dirWalk_ofSimpleGraph {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] :
    ∀ {a b : Fin n} (p : T.Walk a b),
      ∃ q : DirWalk (WeightedDigraph.ofSimpleGraph T) a b, q.weight = (p.length : ℝ)
  | _, _, .nil => ⟨.nil, by simp [DirWalk.weight]⟩
  | a, _, .cons (v := v) hadj rest => by
      obtain ⟨q, hq⟩ := walk_to_dirWalk_ofSimpleGraph T rest
      refine ⟨.cons (by simp [WeightedDigraph.ofSimpleGraph, hadj]) q, ?_⟩
      have hw : (WeightedDigraph.ofSimpleGraph T).weight a v = 1 := rfl
      simp only [DirWalk.weight, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      rw [hw, hq, add_comm]

theorem shortestPathDist_ofSimpleGraph_eq_dist {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hconn : T.Connected) (r v : Fin n) :
    shortestPathDist (WeightedDigraph.ofSimpleGraph T) r v = (T.dist r v : ℝ) := by
  set G := WeightedDigraph.ofSimpleGraph T
  have hreach : G.Reachable r v := WeightedDigraph.reachable_ofSimpleGraph_connected T hconn r v
  have hdir_to_walk : ∀ {a b : Fin n} (q : DirWalk G a b),
      ∃ p : T.Walk a b, (p.length : ℝ) = q.weight := by
    intro a b q
    induction q with
    | nil => exact ⟨.nil, by simp [DirWalk.weight]⟩
    | @cons x y z hadj rest ih =>
        obtain ⟨p, hp⟩ := ih
        have hadj' : T.Adj x y := by simpa [G, WeightedDigraph.ofSimpleGraph] using hadj
        refine ⟨.cons hadj' p, ?_⟩
        have hw : G.weight x y = 1 := rfl
        simp only [DirWalk.weight, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        rw [hw, hp, add_comm]
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
    obtain ⟨q, hq⟩ := walk_to_dirWalk_ofSimpleGraph T p
    rw [← hp, ← hq]
    exact shortestPathDist_le_walk G q
  · apply le_shortestPathDist_of_forall_walk G hreach
    intro q
    obtain ⟨p, hp⟩ := hdir_to_walk q
    rw [← hp]
    exact_mod_cast T.dist_le p

/-- Single-step width accumulator update `(twd, mwd)` from Observation 1 (`obs:dynamicwidbfs`,
`main.tex:290`, `lem:widsupffn`). -/
def bfsWidthStep (acc : ℕ × ℕ) (dif : ℕ) : ℕ × ℕ :=
  if dif = 0 then (acc.1 + 1, max acc.2 (acc.1 + 1)) else (1, acc.2)

theorem bfsWidthStep_eq (acc : ℕ × ℕ) (dif : ℕ) :
    bfsWidthStep acc dif =
      if dif = 0 then (acc.1 + 1, max acc.2 (acc.1 + 1)) else (1, acc.2) := by rfl

/-- Running `(twd^{(t)}, mwd^{(t)})` trajectory alongside unit-weight Dijkstra (BFS) on `(T, r)`. -/
noncomputable def bfsWidthRun {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (lam : ℝ) (r : Fin n) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | t + 1 =>
      let G := WeightedDigraph.ofSimpleGraph T
      let cur0 := (dijkstraRun G lam r t).cur
      let cur1 := (dijkstraRun G lam r (t + 1)).cur
      bfsWidthStep (bfsWidthRun T lam r t) (T.dist r cur1 - T.dist r cur0)

@[simp]
theorem bfsWidthRun_zero {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (lam : ℝ) (r : Fin n) :
    bfsWidthRun T lam r 0 = (1, 1) := by rfl

theorem bfsWidthRun_succ {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (lam : ℝ) (r : Fin n) (t : ℕ) :
    bfsWidthRun T lam r (t + 1) =
      bfsWidthStep (bfsWidthRun T lam r t)
        (T.dist r (dijkstraRun (WeightedDigraph.ofSimpleGraph T) lam r (t + 1)).cur -
          T.dist r (dijkstraRun (WeightedDigraph.ofSimpleGraph T) lam r t).cur) := by rfl

/-- Observation 1 (`obs:dynamicwidbfs`, `main.tex:288-291`): on any finite rooted tree `(T, r)`
with unit weights (`lam > totalWeight`), Dijkstra visits vertices in non-decreasing depth order
with consecutive depth steps in `{0, 1}`, and the `(twd, mwd)` dynamic yields
`mwd^{(n-1)} = treeWidth T r`. -/
theorem obs_dynamicwidbfs {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin n) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : (WeightedDigraph.ofSimpleGraph T).totalWeight < lam) :
    let G := WeightedDigraph.ofSimpleGraph T
    (∀ t, t + 1 < n →
      let c0 := (dijkstraRun G lam r t).cur
      let c1 := (dijkstraRun G lam r (t + 1)).cur
      T.dist r c0 ≤ T.dist r c1 ∧ T.dist r c1 ≤ T.dist r c0 + 1) ∧
    (∀ t, t < n →
      1 ≤ (bfsWidthRun T lam r t).1 ∧ (bfsWidthRun T lam r t).1 ≤ (bfsWidthRun T lam r t).2 ∧
      (bfsWidthRun T lam r t).2 ≤ n) ∧
    (bfsWidthRun T lam r (n - 1)).2 = treeWidth T r := by
  classical
  set G := WeightedDigraph.ofSimpleGraph T
  have hconnG : ∀ v : Fin n, G.Reachable r v :=
    WeightedDigraph.reachable_ofSimpleGraph_connected T hT.connected r
  have hinv_all : ∀ t < n, DijkstraInv G lam r (dijkstraRun G lam r t) t :=
    dijkstraRun_inv G lam r hconnG hlam_pos hlam
  have hcur_dist : ∀ t < n,
      (dijkstraRun G lam r t).dis (dijkstraRun G lam r t).cur =
        (T.dist r (dijkstraRun G lam r t).cur : ℝ) := by
    intro t ht
    have h := (hinv_all t ht).vis_exact _ (hinv_all t ht).cur_vis
    rw [h.1, shortestPathDist_ofSimpleGraph_eq_dist T hT.connected]
  have hstep_dist : ∀ t, t + 1 < n →
      T.dist r (dijkstraRun G lam r t).cur ≤ T.dist r (dijkstraRun G lam r (t + 1)).cur ∧
      T.dist r (dijkstraRun G lam r (t + 1)).cur ≤ T.dist r (dijkstraRun G lam r t).cur + 1 := by
    intro t ht
    set st := dijkstraRun G lam r t
    set st' := dijkstraRun G lam r (t + 1)
    have hinv := hinv_all t (Nat.lt_of_succ_lt ht)
    have hinv' := hinv_all (t + 1) ht
    have hcur_vis' : st'.vis st.cur = true := by
      change (dijkstraStep G lam st).vis st.cur = true
      unfold dijkstraStep; dsimp only
      by_cases heq : st.cur = nextMinUnvisited (dijkstraRelax G lam st) st.vis st.cur
      · rw [← heq, Function.update_self]
      · rw [Function.update_of_ne heq]; exact hinv.cur_vis
    have hleR : (T.dist r st.cur : ℝ) ≤ (T.dist r st'.cur : ℝ) := by
      rw [← hcur_dist (t + 1) ht, ← shortestPathDist_ofSimpleGraph_eq_dist T hT.connected,
        ← (hinv'.vis_exact st.cur hcur_vis').1]
      exact hinv'.vis_le_cur st.cur hcur_vis'
    have hle : T.dist r st.cur ≤ T.dist r st'.cur := by exact_mod_cast hleR
    have hupper : T.dist r st'.cur ≤ T.dist r st.cur + 1 := by
      by_cases h0 : T.dist r st'.cur = 0
      · omega
      · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r st'.cur
        have hp_ne : ¬ p.Nil := by
          intro hnil; rw [SimpleGraph.Walk.length_eq_zero_iff.mpr hnil] at hp; omega
        set prev := p.penultimate
        have hadj : T.Adj prev st'.cur := p.adj_penultimate hp_ne
        have hprev_dist : T.dist r prev + 1 = T.dist r st'.cur := by
          have h1 : T.dist r prev ≤ p.dropLast.length := T.dist_le p.dropLast
          have h2 : p.dropLast.length + 1 = p.length :=
            SimpleGraph.Walk.length_dropLast_add_one hp_ne
          have h3 : T.dist r st'.cur ≤ T.dist r prev + 1 := by
            obtain ⟨q0, hq0⟩ := hT.connected.exists_walk_length_eq_dist r prev
            exact (T.dist_le (q0.concat hadj)).trans (by simp [hq0])
          omega
        have hprev_vis : st.vis prev = true := by
          by_contra hnot
          have hfalse : st.vis prev = false := Bool.eq_false_iff.mpr hnot
          obtain ⟨q_min, hq_len⟩ := hT.connected.exists_walk_length_eq_dist r prev
          obtain ⟨d, hd⟩ := walk_to_dirWalk_ofSimpleGraph T q_min
          obtain ⟨u, w, p1, hu, hw, hadj_uw, hle_uw⟩ :=
            d.exists_exit_edge st.vis hinv.src_vis hfalse
          have hrel_w : dijkstraRelax G lam st w ≤ st.dis u + G.weight u w := by
            have hadj_uw' : G.adj u w = true := hadj_uw
            by_cases huc : u = st.cur
            · subst huc
              exact (min_le_right _ _).trans (by simp [WeightedDigraph.edgeRow_apply, hadj_uw'])
            · exact (min_le_left _ _).trans (hinv.settled_relaxed u hu huc w hadj_uw')
          have hmin_w : st'.dis st'.cur ≤ dijkstraRelax G lam st w := by
            have hex : ∃ j : Fin n, st.vis j = false := ⟨w, hw⟩
            exact (nextMinUnvisited_spec (dijkstraRelax G lam st) st.vis st.cur hex).2.1 w hw
          have hu_sp : st.dis u = shortestPathDist G r u := (hinv.vis_exact u hu).1
          have hp1_ge : shortestPathDist G r u ≤ p1.weight := shortestPathDist_le_walk G p1
          have hcur'_eq : st'.dis st'.cur = (T.dist r st'.cur : ℝ) := hcur_dist (t + 1) ht
          have hprev_lt : (T.dist r prev : ℝ) < (T.dist r st'.cur : ℝ) := by
            exact_mod_cast (by omega : T.dist r prev < T.dist r st'.cur)
          rw [hq_len] at hd
          linarith
        have hprev_le : (T.dist r prev : ℝ) ≤ (T.dist r st.cur : ℝ) := by
          rw [← hcur_dist t (Nat.lt_of_succ_lt ht),
            ← shortestPathDist_ofSimpleGraph_eq_dist T hT.connected,
            ← (hinv.vis_exact prev hprev_vis).1]
          exact hinv.vis_le_cur prev hprev_vis
        have : T.dist r prev ≤ T.dist r st.cur := by exact_mod_cast hprev_le
        omega
    exact ⟨hle, hupper⟩
  have hrun_inv : ∀ t < n,
      (bfsWidthRun T lam r t).1 =
        (Finset.univ.filter fun v : Fin n ↦
          (dijkstraRun G lam r t).vis v = true ∧
          T.dist r v = T.dist r (dijkstraRun G lam r t).cur).card ∧
      (bfsWidthRun T lam r t).2 =
        ((List.range (T.dist r (dijkstraRun G lam r t).cur + 1)).map fun k ↦
          (Finset.univ.filter fun v : Fin n ↦
            (dijkstraRun G lam r t).vis v = true ∧ T.dist r v = k).card).foldr max 0 ∧
      1 ≤ (bfsWidthRun T lam r t).1 ∧
      (bfsWidthRun T lam r t).1 ≤ (bfsWidthRun T lam r t).2 ∧
      (bfsWidthRun T lam r t).2 ≤ n := by
    intro t
    induction t with
    | zero =>
        intro _
        have hcur0 : (dijkstraRun G lam r 0).cur = r := rfl
        have hfilt : (Finset.univ.filter fun v : Fin n ↦
            (dijkstraRun G lam r 0).vis v = true ∧ T.dist r v = 0) = {r} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            dijkstraRun_zero, dijkstraInit, decide_eq_true_eq]
          exact ⟨And.left, fun h ↦ ⟨h, by rw [h]; exact SimpleGraph.dist_self⟩⟩
        have hrange1 : List.range (0 + 1) = [0] := rfl
        simp only [bfsWidthRun, hcur0, SimpleGraph.dist_self, hrange1, List.map_cons,
          List.map_nil, List.foldr_cons, List.foldr_nil, max_zero, hfilt, Finset.card_singleton]
        exact ⟨trivial, trivial, le_rfl, le_rfl, hn⟩
    | succ t ih =>
        intro ht
        obtain ⟨htwd, hmwd, h1, hle, hlen⟩ := ih (Nat.lt_of_succ_lt ht)
        set st := dijkstraRun G lam r t
        set st' := dijkstraRun G lam r (t + 1)
        set d0 := T.dist r st.cur
        set d1 := T.dist r st'.cur
        have hd_step := hstep_dist t ht
        have hst'_unvis : st.vis st'.cur = false := by
          have hex : ∃ j : Fin n, st.vis j = false := by
            by_contra hall
            push Not at hall
            have hfull : (Finset.univ.filter fun v : Fin n ↦ st.vis v = true) = Finset.univ := by
              ext v; simp [Bool.eq_true_of_not_eq_false (hall v)]
            have hcard := (hinv_all t (Nat.lt_of_succ_lt ht)).vis_card
            rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
            omega
          exact (nextMinUnvisited_spec (dijkstraRelax G lam st) st.vis st.cur hex).1
        have hvis_ins : ∀ k : ℕ,
            (Finset.univ.filter fun v : Fin n ↦ st'.vis v = true ∧ T.dist r v = k) =
            if d1 = k then
              insert st'.cur (Finset.univ.filter fun v : Fin n ↦ st.vis v = true ∧ T.dist r v = k)
            else
              Finset.univ.filter fun v : Fin n ↦ st.vis v = true ∧ T.dist r v = k := by
          intro k
          have hv' : ∀ v : Fin n, st'.vis v = true ↔ v = st'.cur ∨ st.vis v = true := by
            intro v
            change Function.update st.vis st'.cur true v = true ↔ _
            by_cases hveq : v = st'.cur
            · subst hveq; simp
            · simp [hveq]
          ext v
          split_ifs with hdk
          · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hv' v]
            constructor
            · rintro ⟨rfl | hv, hdv⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hv, hdv⟩
            · rintro (rfl | ⟨hv, hdv⟩)
              · exact ⟨Or.inl rfl, hdk⟩
              · exact ⟨Or.inr hv, hdv⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv' v]
            constructor
            · rintro ⟨rfl | hv, hdv⟩
              · exact (hdk hdv).elim
              · exact ⟨hv, hdv⟩
            · rintro ⟨hv, hdv⟩
              exact ⟨Or.inr hv, hdv⟩
        have hnotmem : ∀ k, st'.cur ∉ Finset.univ.filter fun v : Fin n ↦
            st.vis v = true ∧ T.dist r v = k := fun k ↦ by simp [hst'_unvis]
        have hcard_k : ∀ k : ℕ,
            (Finset.univ.filter fun v : Fin n ↦ st'.vis v = true ∧ T.dist r v = k).card =
            if d1 = k then
              (Finset.univ.filter fun v : Fin n ↦ st.vis v = true ∧ T.dist r v = k).card + 1
            else
              (Finset.univ.filter fun v : Fin n ↦ st.vis v = true ∧ T.dist r v = k).card := by
          intro k
          rw [hvis_ins k]
          split_ifs
          · rw [Finset.card_insert_of_notMem (hnotmem k)]
          · rfl
        have hcard_le_n : ∀ k, (Finset.univ.filter fun v : Fin n ↦
            st'.vis v = true ∧ T.dist r v = k).card ≤ n := fun k ↦ by
          simpa using Finset.card_le_univ
            (Finset.univ.filter fun v : Fin n ↦ st'.vis v = true ∧ T.dist r v = k)
        have hd_step' : d0 ≤ d1 ∧ d1 ≤ d0 + 1 := hd_step
        change (bfsWidthStep (bfsWidthRun T lam r t) (d1 - d0)).1 = _ ∧
          (bfsWidthStep (bfsWidthRun T lam r t) (d1 - d0)).2 = _ ∧
          1 ≤ (bfsWidthStep (bfsWidthRun T lam r t) (d1 - d0)).1 ∧
          (bfsWidthStep (bfsWidthRun T lam r t) (d1 - d0)).1 ≤
            (bfsWidthStep (bfsWidthRun T lam r t) (d1 - d0)).2 ∧
          (bfsWidthStep (bfsWidthRun T lam r t) (d1 - d0)).2 ≤ n
        unfold bfsWidthStep
        by_cases hdeq : d1 = d0
        · have hsub0 : d1 - d0 = 0 := by omega
          simp only [hsub0, ↓reduceIte]
          have htwd' : (bfsWidthRun T lam r t).1 + 1 =
              (Finset.univ.filter fun v : Fin n ↦ st'.vis v = true ∧ T.dist r v = d1).card := by
            rw [hcard_k d1, ite_eq_left rfl, hdeq, htwd]
          have hmwd' : max (bfsWidthRun T lam r t).2 ((bfsWidthRun T lam r t).1 + 1) =
              ((List.range (d1 + 1)).map fun k ↦
                (Finset.univ.filter fun v : Fin n ↦ st'.vis v = true ∧ T.dist r v = k).card).foldr
                max 0 := by
            rw [htwd', hmwd, hdeq]
            apply le_antisymm
            · refine max_le ?_ ?_
              · rw [foldr_max_le_iff]
                intro x hx
                obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
                have hle_k : (Finset.univ.filter fun v : Fin n ↦
                    st.vis v = true ∧ T.dist r v = k).card ≤
                    (Finset.univ.filter fun v : Fin n ↦
                      st'.vis v = true ∧ T.dist r v = k).card := by
                  rw [hcard_k k]; split_ifs <;> omega
                exact hle_k.trans (le_foldr_max_of_mem (List.mem_map.mpr ⟨k, hk, rfl⟩))
              · exact le_foldr_max_of_mem
                  (List.mem_map.mpr ⟨d0, List.mem_range.mpr (by omega), rfl⟩)
            · rw [foldr_max_le_iff]
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
              by_cases hkd : k = d0
              · subst hkd; exact le_max_right _ _
              · rw [hcard_k k, ite_eq_right (by omega)]
                have hk_mem : (Finset.univ.filter fun v : Fin n ↦
                    st.vis v = true ∧ T.dist r v = k).card ∈
                    (List.range (d0 + 1)).map fun k ↦
                      (Finset.univ.filter fun v : Fin n ↦
                        st.vis v = true ∧ T.dist r v = k).card :=
                  List.mem_map.mpr ⟨k, hk, rfl⟩
                exact (le_foldr_max_of_mem hk_mem).trans (le_max_left _ _)
          refine ⟨htwd', hmwd', by omega, le_max_right _ _, ?_⟩
          exact max_le hlen (htwd' ▸ hcard_le_n d1)
        · have hd1_eq : d1 = d0 + 1 := by omega
          have hsub1 : d1 - d0 ≠ 0 := by omega
          simp only [hsub1, ↓reduceIte]
          have hzero_old : (Finset.univ.filter fun v : Fin n ↦
              st.vis v = true ∧ T.dist r v = d1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _ ⟨hv, hdv⟩
            have hle_v : (T.dist r v : ℝ) ≤ (d0 : ℝ) := by
              rw [← hcur_dist t (Nat.lt_of_succ_lt ht),
                ← shortestPathDist_ofSimpleGraph_eq_dist T hT.connected,
                ← (hinv_all t (Nat.lt_of_succ_lt ht)).vis_exact v hv |>.1]
              exact (hinv_all t (Nat.lt_of_succ_lt ht)).vis_le_cur v hv
            have : T.dist r v ≤ d0 := by exact_mod_cast hle_v
            omega
          have htwd' : 1 =
              (Finset.univ.filter fun v : Fin n ↦ st'.vis v = true ∧ T.dist r v = d1).card := by
            rw [hcard_k d1, ite_eq_left rfl, hzero_old, Finset.card_empty]
          have hmwd' : (bfsWidthRun T lam r t).2 =
              ((List.range (d1 + 1)).map fun k ↦
                (Finset.univ.filter fun v : Fin n ↦ st'.vis v = true ∧ T.dist r v = k).card).foldr
                max 0 := by
            rw [hmwd, hd1_eq]
            apply le_antisymm
            · rw [foldr_max_le_iff]
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
              rw [List.mem_range] at hk
              have hkc : (Finset.univ.filter fun v : Fin n ↦
                  st'.vis v = true ∧ T.dist r v = k).card =
                  (Finset.univ.filter fun v : Fin n ↦
                    st.vis v = true ∧ T.dist r v = k).card := by
                rw [hcard_k k, ite_eq_right (by omega)]
              rw [← hkc]
              exact le_foldr_max_of_mem (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
            · rw [foldr_max_le_iff]
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
              rw [List.mem_range] at hk
              by_cases hkd : k = d0 + 1
              · have h1_eq : (Finset.univ.filter fun v : Fin n ↦
                    st'.vis v = true ∧ T.dist r v = k).card = 1 := by
                  rw [hkd, ← hd1_eq, ← htwd']
                rw [h1_eq, ← hmwd]
                omega
              · rw [hcard_k k, ite_eq_right (by omega)]
                exact le_foldr_max_of_mem
                  (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
          exact ⟨htwd', hmwd', le_rfl, by omega, hlen⟩
  refine ⟨hstep_dist, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨_, _, h1, h2, h3⟩ := hrun_inv t ht
    exact ⟨h1, h2, h3⟩
  · obtain ⟨_, hmwd, _, _, _⟩ := hrun_inv (n - 1) (by omega)
    rw [hmwd]
    have hall_vis : ∀ v : Fin n, (dijkstraRun G lam r (n - 1)).vis v = true :=
      fun v ↦ (dijkstraRun_correct hn G lam r hconnG hlam_pos hlam v).1
    set dmax := T.dist r (dijkstraRun G lam r (n - 1)).cur
    have hd_le_dmax : ∀ v : Fin n, T.dist r v ≤ dmax := by
      intro v
      have hinv := hinv_all (n - 1) (by omega)
      have hleR : (T.dist r v : ℝ) ≤ (dmax : ℝ) := by
        rw [← hcur_dist (n - 1) (by omega),
          ← shortestPathDist_ofSimpleGraph_eq_dist T hT.connected,
          ← (hinv.vis_exact v (hall_vis v)).1]
        exact hinv.vis_le_cur v (hall_vis v)
      exact_mod_cast hleR
    have hdmax_lt : dmax < n := by
      obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r (dijkstraRun G lam r (n - 1)).cur
      have hpath : p.toPath.1.length < n := by
        simpa [Nat.card_eq_fintype_card] using p.toPath.2.length_lt_natCard
      have hle : T.dist r (dijkstraRun G lam r (n - 1)).cur ≤ p.toPath.1.length := T.dist_le _
      omega
    apply le_antisymm
    · rw [foldr_max_le_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hk
      have heq : (Finset.univ.filter fun v : Fin n ↦
            (dijkstraRun G lam r (n - 1)).vis v = true ∧ T.dist r v = k) =
          (Finset.univ.filter fun v : Fin n ↦ T.dist r v = k) := by
        ext v; simp [hall_vis v]
      rw [heq]
      unfold treeWidth
      exact le_foldr_max_of_mem (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
    · unfold treeWidth
      rw [foldr_max_le_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hk
      by_cases hkle : k ≤ dmax
      · have heq : (Finset.univ.filter fun v : Fin n ↦ T.dist r v = k) =
            (Finset.univ.filter fun v : Fin n ↦
              (dijkstraRun G lam r (n - 1)).vis v = true ∧ T.dist r v = k) := by
          ext v; simp [hall_vis v]
        rw [heq]
        exact le_foldr_max_of_mem (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
      · have hemp : (Finset.univ.filter fun v : Fin n ↦ T.dist r v = k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _ hdv
          have := hd_le_dmax v
          omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _

end Papers.arxiv_2608_11716
